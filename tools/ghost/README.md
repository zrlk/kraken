# Ghost dump and compare (untrusted)

A refactor that should leave statements alone (for example, a split of the node
edges) is checked by dumping the statements of the touched modules before and after, then
comparing them by name.

- `ghost_dump.sh module M OUT.tsv` dumps the constants that the built module `M` defines.
- `ghost_dump.sh file REV:PATH OUT.tsv` (or a local file) elaborates that file's old text on its own,
  against the current build, and dumps the constants it defines. This gives the "before" side
  without rebuilding the old tree. The proofs may fail against today's dependencies (reported as
  errors), but Lean still adds each declaration with its statement, and statements are what is
  compared.
- `ghost_cmp.py BASE.tsv NEW.tsv [--names REGEX]` exits 0 when no constant of BASE is removed, and
  none has a changed kind, statement (`Expr.hash` and normalised text) or definition body.
  Constants that are only in NEW are listed but are not failures.

Both scripts run `lean` directly when `LEAN_PATH` is set (for example, pointing read-only at
another tree's `.lake/build/lib/lean`), and run `lake env lean` otherwise. Each line of a dump is
`name<TAB>kind<TAB>typeHash<TAB>valueHash<TAB>typeText`.

Example (x86-64):

    tools/ghost/ghost_dump.sh module Spike.Lib.LowerX64.Node2Edges new.tsv
    tools/ghost/ghost_dump.sh file HEAD~1:Spike/Lib/LowerX64/Node2Edges.lean old.tsv
    tools/ghost/ghost_cmp.py old.tsv new.tsv
