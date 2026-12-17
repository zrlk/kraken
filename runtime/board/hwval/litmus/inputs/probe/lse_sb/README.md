# Kit-local probes: store buffering across an LSE RMW

Each test is an SB shape (two threads, two locations; exists: both loads read 0).

| test | shape | expected |
|---|---|---|
| `SB+ldsetals` | each thread: `LDSETAL` 1 to its own location, `LDR` of the other | forbidden |
| `SB+swpals` | each thread: `SWPAL` 1 to its own location, `LDR` of the other | forbidden |
| `SB+ldsetal-fences` | each thread: `STR` 1 to its own location, `LDSETAL` on a private third location, `LDR` of the other | forbidden |
| `SB+swpal-fences` | the same with `SWPAL` | forbidden |
| `SB+ldsets`, `SB+swps`, `SB+ldset-fences`, `SB+swp-fences` | the four above with `LDSET`/`SWP` (no acquire/release): controls | allowed |

The question: does an LSE `*AL` RMW order a po-earlier store before a po-later
load without a DMB, as a full barrier would? "Forbidden" is what herd7 7.58+1
(aarch64-pair) and krakenlitmus_aarch64 both give (Never; the controls give
Sometimes). It is an inference, not yet hardware evidence or a cited Arm ARM
rule, until the kit has run on a board. A control never showing (0,0) on a part
means the shape did not exercise store buffering there, so a forbidden test's
zero count on that part says little.

States: `../../../home/kraken_states.json` (gen/probe_states.py) and
`../../../home/catcheck/cat_states.json` (herd_states.py --only probe/lse_sb).
