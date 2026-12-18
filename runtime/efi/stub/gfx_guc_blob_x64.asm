; Kraken EFI stub, x86-64: the GuC test image's firmware blob
; (BOARD_GFX_GUC=1, build.sh). Not Kraken's bytes and never committed:
; build.sh checks the file named by BOARD_GFX_GUC_FILE against
; BOARD_GFX_GUC_BYTES and BOARD_GFX_GUC_SHA256, writes the checked bytes,
; unmodified and zero-padded to a multiple of 8 past the end only, to
; guc_blob.bin in the image's own output directory, and assembles this file
; with -i that directory. gfx_guc_x64.inc hashes the first
; KRAKEN_GUC_BYTES bytes again before any GT write. TEST IMAGE ONLY: the
; product path to a GuC blob is IMG-B.

        bits    64
        section .rdata rdata align=64

        global kGucBlob
        global kGucBlobEnd

kGucBlob:
        incbin  "guc_blob.bin"
kGucBlobEnd:
