# Release tools

Scripts and data that the release gate uses. None of them is called by
`Scc/Test/certify.sh`, and none is part of what a certificate trusts. They decide
what gets checked and reviewed, so changes to them still need review.
`trusted_check.sh` and `trusted_imports.txt` are in the trusted filter themselves.
`trusted_paths.md5` is not, because it cannot pin its own md5; it is reviewed as
the regeneration commit.

| File | What it is | How the release gate uses it |
|------|------------|------------------------------|
| `quick_gate.sh` | Runs an incremental build under memory caps, then the cheap check groups in parallel. These are `run.sh` on both ISAs, sorry set, trusted files, regen `--check`, drift, `blocks.sh --check`, `textalign.sh`, `elf.sh` (relink and raw checks), the assembler tests, and `diff_place.sh` per ISA. Optional external hooks cover audit, segment reach, freeze and guard. | It is the first gate pass on a candidate, and is rerun after each fix. The full release gate adds cold timed builds and `certify.sh`/`certify_test.sh`. |
| `diff_place.sh` | Pins the PlaceOK outcomes of the differential test (wide and narrow samples) for each ISA. | `quick_gate.sh` runs one group per ISA, each under `timeout $DPLACE_TIMEOUT` (default 7200 s). It runs after `diff.sh` for the same ISA, because both use `.lake/scc-diff/<ISA>/`. |
| `memory_caps.tsv` | The measured peak RssAnon of each module above 2.5 GiB, with its cap and build mode (`parallel`, `solo`, `cert`). | `memwatch.py` enforces the caps. `quick_gate.sh` builds the `solo` and `cert` rows alone before the main build. Update a row when a module outgrows its cap; the gate stops when a module is killed twice. |
| `memwatch.py` | The per-process RssAnon watch for one checkout's `lean` processes. It can kill a process above its cap, and records peaks and concurrency. | Kills over-cap processes during the builds; during the checks it only records. |
| `trusted_paths.md5` | The md5 of every file matched by the trusted filter at the last release. | It is the reference for `trusted_check.sh`. Regenerate it with `trusted_check.sh --write <release>` when a release is cut, and commit it with that release. |
| `trusted_check.sh` | Lists the trusted files at a revision that are added, removed or changed relative to `trusted_paths.md5`, with a per-directory summary. It also lists the import edges from a trusted `.lean` file to an untrusted module that are new, gone, or not yet reviewed relative to `trusted_imports.txt`. | `quick_gate.sh` runs it on `HEAD` in the static group. Every file and edge it lists needs review before the release. |
| `trusted_imports.txt` | Every import edge from a trusted `.lean` file to an untrusted module, each with a class and a one-line reason (the classes are listed in its header). It is itself trusted. | It is the reference for the edge check in `trusted_check.sh`. Regenerate it with `trusted_check.sh --write-imports <rev>`, which keeps the reasons already given and marks new edges `?`; give each new edge a class and reason before the release. S edges (the spec names the compiler function its theorems are about, such as `lowerProgram` or `emitItemsMaps`) are intended; C edges are open gaps. A wrong value of an S-edge parameter such as `maxBlockLen` changes which programs a theorem covers, not its soundness. Every module a C edge imports is content-pinned by an `@pin` line; a change prints `MODULE_CHANGED` and is reviewed like a trusted change until the gap is closed. A pin covers the module's own file only, not its imports; the real fix is closing the C edges. A class outside P, T, G, L, D, S, C, W, `?` or a duplicate edge line is refused (exit 2). The `@weakcore` line pins the WeakCore release (the tree of `WeakCore/` and the md5 of `WeakCore.lean`); a change prints `WEAKCORE_CHANGED` and is reviewed as a WeakCore adoption. |
| `refrep_gate.py` | Checks that no `.lean` file outside `Scc/Sem/Correct.lean` looks inside the sealed reference representation (`RefRep`, `RefBase`). It refuses `unfold`/`delta`, simp/rw lists that name them or their equation lemmas, reducibility overrides, and `with_unfolding_all` in files that use the value representation. Proofs use the interface lemmas (`RefRep.intro`, `RefRep.exact_iff`, ...) instead. | `quick_gate.sh` runs it in the static group; any violation fails the group. It keeps the uses of the exact address (`RefRep.exact_iff`) visible for when a collector's tint is switched on. |
| `z5_lint.py`, `z5_mustuse.txt`, `z5_test/` | The unchecked-status lint: the status of a checked writer listed in `z5_mustuse.txt` must reach a branch condition, a `ret`, a `tail` argument or a call argument, through let-copies, tuples and `+`, on the core text `scc --emit-w` writes; else `FILE:LINE: status of F dropped`, exit 1. Untrusted: it only refuses. `z5_test/test.sh` checks its findings on a fixture, and that the aborting writes of `wifi/crypto/Bytes.u` abort on a misfit (exit 101) and not otherwise, on both ISAs. | `wifi/run_tests.sh` runs both as its first step (`LINT=0` skips it). |
| `closure.py` | Computes the import closure of Lean modules at a revision from their header `import`s only. `--changed A B` lists the closure files that differ between two revisions, and `--certify` uses the modules `certify.sh` builds as roots. | Supports carrying certify results from one candidate to the next. If `closure.py --certify --changed A B` lists nothing and the `scc` binaries are identical, the certify/certify_test results of A still hold for B. |

## Typical runs

```sh
tools/quick_gate.sh                                   # everything, defaults
SETUP_ONLY=1 tools/quick_gate.sh                      # print the plan and caps
BASE=<previous release> QG_GROUPS="static quick" tools/quick_gate.sh
tools/trusted_check.sh HEAD                           # trusted-file review list
python3 tools/refrep_gate.py                          # RefRep/RefBase seal check
tools/closure.py --certify --changed <old> <new>      # certify carry-over check
```

`rtldev/` (untrusted, not used by the gate): QEMU model of the board's RTL8168h NIC for vfio-user; see `rtldev/README.md`.

`binman_joint.sh` (untrusted, not used by the gate): regenerates `Binman/Joint.lean`, which imports every module of the binman model so that a duplicate declaration is a build error; the usage is in its header.
