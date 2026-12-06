# Address aliases in the Promising model

The GC's colour bits make several virtual addresses name one physical word: on x86-64 a
periodic top-level page table (`PML4[i + 32c] = PML4[i]`, colours in bits 44-46 of
lower-half addresses), on AArch64 top byte ignore (colours in the top byte). This directory
models that as a **transformation of event trees**, added beside the existing model: no
existing definition or lemma changes.

## The transformation

`Alias.lean`. An `AliasCfg` has the colour `mask`, the bit `lowerBit` that marks the upper
half (47 on x86-64, 55 on AArch64), and `noAlias`, a static list of ranges a coloured access
must not reach.

- `coloured a`: `a` is in the lower half and has a colour bit set (bits 0-11 never count).
- `norm a`: the address the hardware translates `a` as: the colour bits cleared, for a
  coloured address; every other address unchanged. It keeps the page offset.
- `EvTree.aliasG cfg ds t`: the instruction tree `t`, built by the unchanged ISA adapter on the
  raw addresses, with every `load`/`store`/`rmw` at a coloured address replaced by a fault if
  the normalised footprint meets `noAlias`, and otherwise by the same access re-resolved at the
  normalised address against the thread's declarations `ds` (`EvTree.access`). Every other
  node is unchanged. `EvTree.alias` is the same with no `noAlias` test (`aliasG_nil`).
- `ISA.aliasedG I cfg dsOf`: the ISA whose instruction tree is `I`'s, aliased.

Because the aliased tree is a function of the existing one, an existing exact-tree lemma
`I.exec s = some t` lifts by one rewrite (`ISA.aliasedG_exec_of`). Mask 0 is the identity
(`aliasG_of_mask_zero`, `ISA.aliasedG_of_mask_zero`). Every event of an aliased tree is at an
uncoloured address (`normal_aliasG`), and at every reachable configuration every CPU-written
message is (`untagged_uncoloured_reachableK`, `AliasMachine.lean`).

## Placement and conditions

The intended placement: the lower half is mirrored and holds shared memory
only; thread-private memory (stacks) and device windows are in the upper half, which is never
coloured or normalised. Then `noAlias = []` and the transformation never faults. Conditions,
all vacuous at mask 0:

- (W1) every device window in the upper half (`AliasCfg.WinUpper`): a coloured address is in
  no window (`not_contains_of_coloured`), so the adapters' raw-address device routing is exact.
- (W2) every byte of a thread's private memory in the upper half (`AliasCfg.PrivUpper`, a state
  invariant): a coloured address is never private (`loadBytes_none_of_coloured`), so the ISA
  semantics' raw-address private lookup is exact.
- Shared regions below `2^44 - 4096` (x86-64) / `2^55 - 4096` (AArch64), so that no shared
  access crosses a multiple of the period: then `norm (a + d) = norm a + d` (`norm_add`), and
  per-piece normalisation of vector pieces and pair halves agrees with the hardware's per-page
  translation.
- Declarations at normal addresses, not reaching a raw coloured footprint (`AliasGood`); scc's
  threads have none.

A layout that keeps stacks or windows in the lower half uses `noAlias` ranges instead, and a
coloured access to them faults: a coloured alias of private memory or of a device register is
rejected rather than silently given a meaning.

## The kernel boundary

Kernel models that read memory outside the event tree (scc's `Kernel.readByte` for `write`
buffers) use the raw address. Addresses passed to the kernel must be colour-free: an scc
obligation, not proved here.

## 16-byte accesses

- x86-64: `lock cmpxchg16b` and aligned `movdqa` are single 16-byte nodes, so a coloured access
  is one 16-byte event at the normal location (`aexec_cmpxchg16b_at`, `aexec_movdqa_load_at`,
  `aexec_movdqa_store_at`). `movups` is two 8-byte pieces (not single-copy atomic).
- AArch64 (`isaLSE2`): the adapter decides "one 16-byte access" (`pairIsOneLoc`,
  `caspIsOneLoc`) on the raw address. The supported configuration is
  **`Decls.pairUndeclOne` with empty declarations**: the test then reads only the flag, strict
  mode and 16-alignment, which normalising keeps (`pairUndeclOneAt_norm`), so a coloured
  16-aligned `LDP`/`STP`/`CASP` is one 16-byte access at the normal address
  (`aexec_ldp_lse2_strict`, `aexec_stp_lse2_strict`, `aexec_casp16_strict`). With declarations
  the raw test can disagree with the normal one (a coloured pair onto a declared 16-byte
  location is split and faults; onto two declared 8-byte cells it becomes one access and
  faults: `AliasPairTest.lean`). For a client with declarations, an effect-level normalisation
  (normalising every address of the instruction's `Effects` before the unchanged adapter) was
  prototyped and is not included.
- **Footprint stability (scc obligation, not proved here)**: every access to a 16-byte granule
  is a 16-byte access, on both architectures. With no declarations Kraken does not detect a
  mixed-size access: an 8-byte access to half a granule is another location (only the
  explorer's `Machine.overlapFault` sees it). This holds on x86-64 with no flag as well; on
  AArch64 it is also the documented precondition of `pairUndeclOne`.

## What is trusted

When a target statement uses the aliased ISA, its meaning depends on `AliasCfg`, `coloured`,
`norm`, `EvTree.aliasAtG`/`aliasG` and `ISA.aliasedG` (about 60 lines of definitions in
`Alias.lean`), on the hardware facts they model (the periodic page table with its TLB
maintenance; TBI), and on W1/W2 and the layout conditions above holding for the target. The
lemmas are not trusted.

## Files

| file | content |
|---|---|
| `Alias.lean` | configuration, `norm`, offset rule, W1/W2, `alias`/`aliasG`, the aliased ISA, tree lemmas |
| `AliasMachine.lean` | `RmwLive`, `DevPlaced`, `Total` preservation; events at normal addresses at every reachable configuration |
| `AliasStrict.lean` | agreement with normalise-before-resolve under strict sized declarations |
| `AliasX64.lean` | x86-64: totality, lifted exact-tree lemmas incl. the 16-byte forms |
| `AliasA64.lean` | AArch64: totality (incl. `CASP`), lifted exact-tree lemmas incl. `LDP`/`STP`/`CASP` |
| `AliasTest.lean`, `AliasPairTest.lean`, `AliasPairTestX64.lean` | `#guard` tests |
