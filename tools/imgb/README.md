# IMG-B host side: tools/imgb

IMG-B ships hash-checked blobs (GPU kernels, the GuC firmware) on the boot
storage, under `/EFI/KRAKEN`. The runtime's stub captures those files before
ExitBootServices, hashes each once, and later serves a file only through
`ImgbBlob(NAME, H, n)` with all three supplied by the caller
(runtime/efi/stub/imgb_x64.h). It holds no table, no name list and no
expected hashes. Everything in this directory is host-side and untrusted: a
wrong file is refused at `blob()`, never loaded.

- `mkimgb.py`: reproduces each file to ship and checks it against the
  (NAME, H, n) its unit states, through `imgb.tsv`. Any mismatch fails the
  build. It writes the files and `mkesp.args` for `runtime/efi/mkesp.py
  --add`. See its docstring for the manifest's columns.
- `imgb.tsv`: the manifest. Every row cites the unit source that states the
  constant; mkimgb.py checks that the file states the same digest and size.
- `mkimgb_test.sh`: the host test (good rows, digest, size, cite drift, a
  borrowed size, a size outside the definition, a double definition,
  in-repository external paths, empty board pin, the board/test split, order).

## Board and test images

`runtime/efi/build.sh` with IMGB=1 ships the manifest's test rows. With
IMGB_BOARD=1 it ships the board rows instead (`mkimgb.py --board`), and a board
row whose pin is still empty fails the build. External files are given as
IMGB_USER="GUC=/path/to/blob". The GuC packet adds its row (CLASS board, CITE
its driver unit's constants) and nothing else.

## The GuC blob: never committed

The GuC blob is an external file, given as `--user GUC=PATH`. mkimgb.py
refuses a path inside the repository. The source is the board's own
`i915/tgl_guc_70.bin` (CSS 70.49.4, licence binary-redist-Intel). Its expected
sha256 is the board pin, one sha256 recorded from the board's own file. Until that is
recorded, the board row's pin is empty and a board build (`--board`) refuses
it. QEMU and test images may use a development copy, sha256
`2f1f57a1b23d186f2592318d1e07a1365968932841ccb3e7177c516ba006e2f6`, 335360
bytes (decompressed). That value is test-only, and board builds never read it.

## GPU kernels

`euasm:<file.eus>` rows are assembled with the gfxdev assembler, given as
`--euasm PATH`. The assembler stays in the gfxdev tree, and a shared copy
here is that tree's step.
