# Third-party code in tools/gfxdev/third_party

## libvfio-user

| Item | Value |
|---|---|
| Path | `third_party/libvfio-user/` |
| Origin | https://gitlab.com/qemu-project/libvfio-user.git (public mirror used by QEMU's `subprojects/libvfio-user.wrap`) |
| Commit | 0b28d205572c80b568a1003db2c8f37ca333e4d7 |
| Licence | BSD-3-Clause, Copyright (c) 2020 Nutanix (`libvfio-user/LICENSE`) |
| Obtained by | `git archive 0b28d205` of the public repository above |
| Copied | `lib/`, `include/`, `LICENSE`, `README.md`, `meson.build`, `meson_options.txt` |
| Not copied | `docs/`, `samples/`, `test/`, `scripts/`, `Makefile` |
| Modifications | none |

Built by `tools/gfxdev/Makefile` with plain gcc instead of meson: the 8
sources of `lib/meson.build` except `tran_pipe.c`, with `-D_GNU_SOURCE
-DDEBUG` (the upstream `meson.build` common flags of a debug build).

## json-mini (ours, not third-party)

`json-mini/` replaces json-c, which libvfio-user 0b28d205 uses only in
`lib/tran.c` `tran_parse_version_json` (the server reply is built with
snprintf). It implements exactly the 5 json-c functions that function calls
(`json_tokener_parse`, `json_object_object_get_ex`, `json_object_get_type`,
`json_object_get_int64`, `json_object_put`); the json-c API names are public.
`test/unit.c` checks it on the client message of public QEMU v11.0.5
(`hw/vfio-user/proxy.c:1267-1284`) and on the libvfio-user server reply.
