#!/bin/sh
# Host test of the page-flip image's routines: gfx_ord_x64.asm assembled as
# ELF64 and called from gfx_ord_test.cc.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
CXX=${HOSTCXX:-clang++}
NASM=${NASM:-nasm}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
"$NASM" -f elf64 -dKRAKEN_GFX_GUC -o "$T/gfx_ord.o" "$HERE/../stub/gfx_ord_x64.asm"
"$CXX" -std=c++17 -Wall -Wextra -Werror -O1 -o "$T/t" "$HERE/gfx_ord_test.cc" "$T/gfx_ord.o"
"$T/t"
