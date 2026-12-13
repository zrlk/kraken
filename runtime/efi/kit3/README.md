# Board kit: the 2 MiB frame allocator on an x64 board without a serial port

`MY_IP=<board address> PEER_IP=<peer address> bash runtime/efi/kit3/build.sh` at the repository root builds both images into `.lake/kit3/`
from this checkout alone (the font `runtime/efi/stub/unifont_all-17.0.05.hex.gz` must be present,
as for every image). Both addresses are required; they go into the rtl_pi unit. It prints the
sha256 prefixes.

| file | what | provenance |
|---|---|---|
| hello1raw24_x64.s | scc's raw x64 text of Scc/Test/hello1.w (24 routine slots) | scc's output with 24 routine slots (blob dd2f84a5); hello1.w blob 2b4d80e4 is this tree's |
| rtl_pi_x64.s | scc's text of zc/rtl_pi.w, default addresses | rt-b3gap f5145f50, Scc/Test/rtl/board/rtl_pi_x64.s (blob e2be9ec5) |
| zc/rtl_pi.w | the rtl_pi unit's source | rt-b3gap f5145f50, Scc/Test/rtl/zc/rtl_pi.w (blob 803292b0) |
| setaddr.py | sets MY_IP/PEER_IP in the committed text without a compiler | rt-b3gap f5145f50, Scc/Test/rtl/setaddr.py (blob c7d38d21) |
| raw.ld | raw-unit link script (with `.scc_kabi`) | rt-b3gap f5145f50, Scc/Test/rtl/board/raw.ld (blob 924661d6) |

The units are byte-identical to earlier prebuilt ones: f24 is the unit the frame allocator's QEMU
tests use, and rtl_pi with a given address pair is the same unit an earlier board run used. To regenerate a text
with a compiler: `scc --host raw --arch x64 -o hello1.s Scc/Test/hello1.w` and
`scc --host raw --start rtl8168 --arch x64 -o rtl_pi.s zc/rtl_pi.w` (as Scc/Test/rtl/Makefile on
rt-b3gap does); the kit uses the committed texts so that no compiler is needed.

3a's screen and the pass rule: frame_alloc_x64.cc FrameScreen (FRAME_SCREEN=1, build.sh).
