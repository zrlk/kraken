#!/usr/bin/env python3
"""Generates the bare-metal kit's tests (C) from litmus files.

Usage: gen_bm.py LIST OUTDIR

LIST has one test per line: a litmus path, the memory types it runs on (wb wt
uc wc), and options:
  off:x=60,y=-120   byte offsets of locations within their 128-byte slots
  page              the page layout (8192 bytes per location, 4096-aligned)
  loctype:x=uc      a location in another memory type than the base type (the
                    test then has one base type, and a label for the logs)
  label:NAME        the logs name the test bm-NAME-<type>/<path>
  m1                in the M1 set (the image's menu 1 and 2)
Paths: corpus/... and generated/... are ../../litmus/inputs/ (Kraken/Litmus at
0cdb45a9); split/... are ../../litmus-extra/inputs/split/ (with litmus-extra's
offsets and caps); bm/... are ../inputs/.

Each test's code and tables are those litmus-extra/gen/gen_extra.py's gen_test
writes for the Linux extra kit (each thread's instructions verbatim in one asm
block); src/xshim.h stands in for that kit's harness.h and src/xdesc.h wraps
the test. Kraken's allowed states (../../litmus/home/kraken_states.json,
kraken_states_split.json, ../home/kraken_states_bm.json) are embedded, so the
image counts the states Kraken forbids. A test the generator cannot translate
is listed in OUTDIR/skipped.txt with the reason, and the image says so.
Each states file must pass compare.py's check_ruleh_provenance (a refusal
stops the build); the files' md5s and the Kraken revisions and binaries their
meta names go into table.c as bm_states_source, which the image prints.
Needs python3 only (no Kraken build); `make` runs it on the target.
"""
import hashlib
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
BM = HERE.parent
HWVAL = BM.parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HWVAL / "litmus-extra" / "gen"))
sys.path.insert(0, str(HWVAL / "litmus" / "gen"))
import gen_extra  # noqa: E402

TYPES = ["wb", "wt", "uc", "wc"]
TYPE_BYTES = 128 * 4096


STATES_FILES = (HWVAL / "litmus" / "home" / "kraken_states.json", HWVAL / "litmus" / "home" / "kraken_states_split.json",
                BM / "home" / "kraken_states_bm.json")


def load_states():
    """-> (the merged states, the source line the image prints). Each file goes through
    compare.check_ruleh_provenance first, as bm_compare.py and compare.py read them: a
    refusal stops the build (exit status 1), so a states file from another Kraken
    cannot be embedded."""
    sys.path.insert(0, str(HWVAL / "litmus" / "home"))
    import compare  # noqa: E402
    st = {}
    src = []
    for f in STATES_FILES:
        if not f.exists():
            continue
        raw = f.read_bytes()
        d = json.loads(raw)
        bad = compare.check_ruleh_provenance(d)
        if bad:
            sys.exit(f"gen_bm.py: refused {f}: " + "; ".join(bad[:5]) + (f" (+{len(bad) - 5})" if len(bad) > 5 else ""))
        st.update(d["tests"])
        meta = d.get("meta", {})
        part = f"{f.name} md5 {hashlib.md5(raw).hexdigest()}"
        if meta.get("kraken_rev"):
            part += f" kraken_rev {meta['kraken_rev']}"
        if meta.get("binary_md5"):
            part += f" binary_md5 {meta['binary_md5']}"
        for x in meta.get("states_from", []):
            part += f" states_from {x.get('kraken_rev')} binary_md5 {x.get('binary_md5')}"
        src.append(part)
    return st, "; ".join(src)


def src_path(p):
    if p.startswith("bm/"):
        return BM / "inputs" / p[3:]
    if p.startswith("split/"):
        return HWVAL / "litmus-extra" / "inputs" / p
    return HWVAL / "litmus" / "inputs" / p


def c128(v):
    v &= (1 << 128) - 1
    return f"(((u128)0x{v >> 64:x}ull << 64) | (u128)0x{v & ((1 << 64) - 1):x}ull)"


def parse_opts(opts):
    o = {"off": {}, "page": False, "loctype": {}, "label": "", "m1": False}
    for x in opts:
        if x == "m1":
            o["m1"] = True
        elif x == "page":
            o["page"] = True
        elif x.startswith("off:"):
            for kv in x[4:].split(","):
                k, v = kv.split("=")
                o["off"][k] = int(v)
        elif x.startswith("loctype:"):
            for kv in x[8:].split(","):
                k, v = kv.split("=")
                if v not in TYPES:
                    raise ValueError(f"unknown type {v}")
                o["loctype"][k] = v
        elif x.startswith("label:"):
            o["label"] = x[6:]
        else:
            raise ValueError(f"unknown option {x}")
    return o


def gen_one(idx, path, types, o, states):
    t = gen_extra.parse_litmus(src_path(path))
    t["path"] = path
    stem = pathlib.Path(path).stem
    offs = dict(o["off"])
    cap = None
    layout = None
    if path.startswith("split/"):
        soffs, cap, layout = gen_extra.SPLIT[stem]
        offs.update(soffs)
    if o["page"]:
        layout = gen_extra.PAGE
    flags = []
    code = " ".join(" ".join(th) for th in t["code"]).lower()
    locked = bool(re.search(r"\block\b|\bxchg", code))
    if locked:
        flags.append("XF_LOCKED")
    if locked and any((v % 64) + 8 > 64 for v in offs.values()):
        flags.append("XF_SPLITLOCK")
    if "movnt" in code:
        flags.append("XF_NT")
    if o["m1"]:
        flags.append("XF_M1")
    label = o["label"]
    if o["loctype"]:
        if len(types) != 1:
            raise ValueError("loctype: needs exactly one base type")
        base = TYPES.index(types[0])
        for k, v in o["loctype"].items():
            offs[k] = offs.get(k, 0) + (TYPES.index(v) - base) * TYPE_BYTES
        flags.append("XF_MIXED")
        if not label:
            label = "mixed-" + "-".join(f"{k}{v}" for k, v in sorted(o["loctype"].items()))
    t["offsets"] = offs
    if cap:
        t["cap"] = cap
    if layout:
        t["layout"] = layout
    src, obs = gen_extra.gen_test(t)
    # location names, for location-valued states
    locs, _ = gen_extra.parse_init(t["init"])
    lnames = re.search(r'static const char \*loc_name\[NLOCS\] = \{([^}]*)\}', src).group(1)
    lnames = [x.strip().strip('"') for x in lnames.split(",")]
    obytes = [int(x) for x in re.search(r'static const int obs_bytes\[NOBS\] = \{([^}]*)\}', src).group(1).split(",")]
    k = states.get(path)
    allowed = []
    if k and k.get("states"):
        for s in k["states"]:
            d = {}
            for e in s:
                a, v = e.split("=", 1)
                a = a.strip()
                if ":" not in a:
                    a = f"[{a.strip('[]')}]"
                v = v.strip()
                if re.match(r"^-?(0x[0-9a-fA-F]+|\d+)$", v):
                    d[a] = int(v, 0)
                elif v in lnames:
                    d[a] = f"BM_SYM({lnames.index(v)})"
                else:
                    raise ValueError(f"Kraken state value {v} not understood")
            if set(d) != set(obs):
                raise ValueError(f"Kraken state {s} does not match the observables {obs}")
            for i, ob in enumerate(obs):
                if isinstance(d[ob], int):
                    # as the image holds it: a register is 8 bytes (16 for xmm), a location its size
                    d[ob] = c128(d[ob] & ((1 << (8 * min(obytes[i], 16))) - 1))
            allowed.append([d[ob] for ob in obs])
    tmask = sum(1 << TYPES.index(x) for x in types)
    w = [src,
         f"#define XID bm_xt_{idx}",
         f'#define XPATH "{path}"',
         f'#define XLABEL "{label}"',
         f"#define XTYPES {tmask}",
         f"#define XFLAGS ({' | '.join(flags) or '0'})",
         f"#define XHAVEK {1 if allowed else 0}",
         f"#define XNALLOWED {len(allowed)}",
         "static const u128 x_allowed[] = {" + (", ".join(v for st in allowed for v in st) or "0") + "};",
         '#include "xdesc.h"', ""]
    return "\n".join(w)


def main():
    lst, out = sys.argv[1], pathlib.Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    for f in out.glob("t*.c"):
        f.unlink()
    states, source = load_states()
    n = 0
    skipped = []
    for line in pathlib.Path(lst).read_text().splitlines():
        line = line.split("#", 1)[0].split()
        if not line:
            continue
        path, rest = line[0], line[1:]
        types = [x for x in rest if x in TYPES]
        opts = [x for x in rest if x not in TYPES]
        try:
            text = gen_one(n, path, types, parse_opts(opts), states)
        except (ValueError, KeyError, IndexError, AttributeError) as e:
            skipped.append(f"{path}\t{' '.join(rest)}\t{e}")
            continue
        (out / f"t{n:04d}.c").write_text(text)
        n += 1
    tab = ['#include "xtest.h"'] + [f"extern const struct bm_xtest bm_xt_{i};" for i in range(n)]
    tab += ["const struct bm_xtest *const bm_xtests[] = {"] + [f"    &bm_xt_{i}," for i in range(n)] + ["    0,", "};",
            f"const int bm_nxtests = {n};",
            f'const char bm_states_source[] = "{source}";',
            "const char bm_skipped[] = " + ("".join(f'\n    "{s.replace(chr(92), chr(92) * 2).replace(chr(34), chr(39))}\\n"' for s in skipped) or '""') + ";", ""]
    (out / "table.c").write_text("\n".join(tab))
    (out / "skipped.txt").write_text("".join(s + "\n" for s in skipped))
    print(f"gen_bm: {n} tests, {len(skipped)} skipped -> {out}")


if __name__ == "__main__":
    main()
