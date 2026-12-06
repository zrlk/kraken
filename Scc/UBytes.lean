import WeakCore.SceFront

/-!
# Byte-string and constant-array literals in `.u` sources

A text pass in front of sce's parser: it rewrites three literal forms into
ordinary `.u` text that sce elaborates and WeakCore's checker judges as if the
programmer had written it. The pass has no meaning of its own beyond that text,
and nothing here is trusted.

## Surface syntax

A literal is the whole right-hand side of a `let`:

    let b = bytes "Pairwise key expansion"
    let s = bytes [0x63, 0x7c, 119, 0x7B]
    let k = u32s [0x67452301, 0xEFCDAB89]
    let (b, n) = bytes "abc"

* `bytes "…"`: the UTF-8 bytes of the string. Escapes: `\\`, `\"`, `\n`, `\t`,
  `\r`, `\0` and `\xHH` (two hexadecimal digits, any byte). The string ends on
  its line.
* `bytes [e, …]`: each `e` a decimal literal or a `0x`/`0X` hexadecimal
  literal, from 0 to 255. Hexadecimal literals are read only here.
* `u32s [e, …]`: the same with values from 0 to 2^32 - 1.
* A bracketed list may span lines and may end with a comma.
* A literal has from 1 to 4096 entries.
* `let b = …` binds `b : {Loc own Array[n] τ | ini >= n}` (τ is `U8` or `U32`)
  for a fresh index name `n`; `let (b, n) = …` also binds that index name as
  `n`, usable where a length is needed (`n` is `nameI` of the length).
* `bytes` and `u32s` followed by a literal are read as literals in this
  position, so a buffer named `bytes` or `u32s` cannot be indexed as the
  right-hand side of a `let`. Elsewhere the two words are ordinary names.

## What it becomes

`let b = bytes "abc"` in block `main`, with the keyword `bytes` at line 7,
column 11, becomes, on line 7,

    let lit_7_11_n = nameI 3  let lit_7_11_0 = newBuf[U8] lit_7_11_n  let b = lit_7_11_0_main(lit_7_11_0)

and, appended to the file, one block per 64 entries that stores them in order:

    def lit_7_11_0_main(buf : {Loc own Array[3] U8 | ini >= 3}) : {Loc own Array[3] U8 | ini >= 3} =
      let lit_x0 = xchg buf[0] (cvt U8 97)  let lit_x1 = xchg buf[1] (cvt U8 98)  let lit_x2 = xchg buf[2] (cvt U8 99)
      ret buf

The generated names consist of identifier characters only (a unit refuses a
`«…»` block name that does not, and a binder `«…»` containing `.`), so a
literal is accepted in a unit too. Each begins with the program's prefix:
`lit` and one `_` more than the most `_` following `lit` at the start of any
word of any file the elaborator reads (a word is a run of identifier
characters, so this counts names, `«…»` names and comments alike); no name
written in the program begins with the prefix. Then come the keyword's line and column (`7_11_`), which tell the
file's literals apart, and `n` (the length name, when the binder has none),
`j` (the buffer before the `j`-th block's stores) or `j_blk` (the `j`-th
block, `blk` the name of the block the literal is in, which tells apart the
blocks of different files). Every component but the prefix and `blk` is a
number or a letter, so a generated name determines its components and two
generated names differ (the block names of different files too: two blocks
of one name are refused by sce, outside a unit and inside a module, and a
unit's modules qualify their own blocks). Inside a generated block, the stores' binders are
the prefix, `x` and the index. A name depends only on the file's text and
the literal's position and the program's files, so it is the same in every
run. When `blk` is not
made of identifier characters (a `«…»` block name, accepted outside a unit),
the block name is written `«…»`.

The stores are in generated blocks, not in the user's block, so that every
block's stack frame stays small: on AArch64 a frame over 4 KiB is not supported
yet, and a block of 64 such stores has a frame of about 2.6 KiB (about 40 bytes
per store, measured), so 64 entries per block leaves room. The user's block
gains three words per literal plus one call per 64 entries.

Lines keep their numbers: a literal spanning several lines is followed by as
many newlines, and then by spaces up to the column the rest of its last line
started at, and the generated blocks come after the last line of the file.
`Out.place` maps a position in the rewritten text back to the source: a
position inside generated text goes to the literal's keyword (`bytes` or
`u32s`).

The pass reads `--` comments and `«…»` names as sce's lexer does, so text in
them is never rewritten. When sce gains these literals, this module and its
two uses in `Scc.UFront` are deleted.
-/

namespace Scc.UBytes

/-- A position in a text: line and column from 1, columns in characters (as sce's lexer counts them). -/
structure Pos where
  line : Nat
  col  : Nat
  deriving Repr, BEq, Inhabited

/-- A literal the pass refuses: where, and why. -/
structure PErr where
  pos : Pos
  msg : String
  deriving Repr, BEq, Inhabited

/-- An expanded literal on line `line` of the rewritten text: columns `newStart` to `newEnd` (exclusive) are
generated, reported at the literal's keyword `kw` to `kwEnd`; a later column `c` of the line is the source's
column `c - shift`. -/
structure Seg where
  line     : Nat
  newStart : Nat
  newEnd   : Nat
  kw       : Pos
  kwEnd    : Pos
  shift    : Int
  deriving Repr, BEq, Inhabited

/-- The rewritten text and how to map its positions back. -/
structure Out where
  text  : String
  /-- in order of position -/
  segs  : List Seg := []
  /-- generated blocks: lines `lo` to `hi` of the rewritten text, reported at the keyword range `kw`, `kwEnd` -/
  tails : List (Nat × Nat × Pos × Pos) := []
  deriving Repr, Inhabited

/-- The source position of a position `p` of the rewritten text, and the end of the source range to report
when `p` is in generated text (`none` otherwise). -/
def Out.place' (o : Out) (p : Pos) : Pos × Option Pos :=
  match o.tails.find? (fun (lo, hi, _, _) => lo ≤ p.line && p.line ≤ hi) with
  | some (_, _, k, e) => (k, some e)
  | none =>
    let rec go : List Seg → Int → Pos × Option Pos
      | [], sh => ({ p with col := ((p.col : Int) - sh).toNat }, none)
      | s :: rest, sh =>
        if p.col < s.newStart then ({ p with col := ((p.col : Int) - sh).toNat }, none)
        else if p.col < s.newEnd then (s.kw, some s.kwEnd)
        else go rest s.shift
    go (o.segs.filter (·.line == p.line)) 0

/-- The source position of a position of the rewritten text (`place'`). -/
def Out.place (o : Out) (p : Pos) : Pos := (o.place' p).1

/-- A range of the rewritten text as a source range: a range starting in generated text becomes the literal's
keyword. -/
def Out.placeRng (o : Out) (r : UDiag.Rng) : UDiag.Rng :=
  match o.place' ⟨r.line, r.col⟩ with
  | (s, some e) => { r with line := s.line, col := s.col, eline := e.line, ecol := e.col }
  | (s, none) =>
    let e := o.place ⟨r.eline, r.ecol⟩
    { r with line := s.line, col := s.col, eline := e.line, ecol := e.col }

/-- Whether a range of the rewritten text starts in generated text. -/
def Out.inGenerated (o : Out) (r : UDiag.Rng) : Bool := (o.place' ⟨r.line, r.col⟩).2.isSome

/-! ## Scanning -/

/-- The most entries a literal may have. -/
def maxEntries : Nat := 4096

/-- Entries stored per generated block (see the module docstring for the frame size). -/
def chunk : Nat := 64

/-- A cursor in the source: index, line, column. -/
structure Cur where
  i    : Nat
  line : Nat
  col  : Nat
  deriving Repr, Inhabited

def Cur.pos (c : Cur) : Pos := ⟨c.line, c.col⟩

def Cur.next (cs : Array Char) (c : Cur) : Cur :=
  if cs[c.i]? == some '\n' then ⟨c.i + 1, c.line + 1, 1⟩ else ⟨c.i + 1, c.line, c.col + 1⟩

/-- Skips spaces, tabs, carriage returns, newlines and `--` comments. -/
partial def skipWs (cs : Array Char) (c : Cur) : Cur :=
  match cs[c.i]? with
  | some ' ' | some '\t' | some '\r' | some '\n' => skipWs cs (c.next cs)
  | some '-' =>
    if cs[c.i + 1]? == some '-' then
      let rec eol (d : Cur) : Cur := if d.i < cs.size && cs[d.i]! != '\n' then eol (d.next cs) else d
      skipWs cs (eol c)
    else c
  | _ => c

/-- The identifier starting at `c` (sce's `isIdStart`, `isIdChar`), and the cursor after it. -/
partial def word (cs : Array Char) (c : Cur) : String × Cur :=
  let rec go (d : Cur) : Cur := if d.i < cs.size && Syntax.isIdChar cs[d.i]! then go (d.next cs) else d
  if c.i < cs.size && Syntax.isIdStart cs[c.i]! then
    let d := go (c.next cs)
    (String.ofList (cs.extract c.i d.i).toList, d)
  else ("", c)

/-- A binder name: an identifier or a `«…»` name. `raw` is the name without quotes, `text` as written. -/
structure Name where
  raw  : String
  text : String
  deriving Repr, Inhabited

/-- A name at `c`, if there is one. -/
partial def name? (cs : Array Char) (c : Cur) : Option (Name × Cur) :=
  if cs[c.i]? == some '«' then
    let rec close (d : Cur) : Cur := if d.i < cs.size && cs[d.i]! != '»' then close (d.next cs) else d
    let d := close (c.next cs)
    if d.i ≥ cs.size then none else
    let s := String.ofList (cs.extract (c.i + 1) d.i).toList
    some (⟨s, "«" ++ s ++ "»"⟩, d.next cs)
  else
    let (w, d) := word cs c
    if w.isEmpty then none else some (⟨w, w⟩, d)

/-- The element type of a literal. -/
inductive Kind where
  | u8
  | u32
  deriving Repr, BEq, Inhabited

def Kind.ty : Kind → String
  | .u8 => "U8"
  | .u32 => "U32"

def Kind.max : Kind → Nat
  | .u8 => 255
  | .u32 => 4294967295

/-- The head of a literal `let`: the buffer name, the optional length name, the kind, the keyword's range, and
the cursor at the literal's opening `"` or `[`. -/
structure Head where
  buf   : Name
  len   : Option Name
  kind  : Kind
  kw    : Pos
  kwEnd : Pos
  open_ : Cur
  deriving Repr, Inhabited

/-- Reads `x = bytes "`, `x = bytes [`, `x = u32s [` (or the pair binder `(x, n)`) after a `let` keyword that
ends at `c`; `none` when this `let` is not a literal one. -/
def head? (cs : Array Char) (c : Cur) : Option Head := do
  let c := skipWs cs c
  let (buf, len, c) ←
    if cs[c.i]? == some '(' then do
      let (a, c) ← name? cs (skipWs cs (c.next cs))
      let c := skipWs cs c
      if cs[c.i]? != some ',' then none
      let (n, c) ← name? cs (skipWs cs (c.next cs))
      let c := skipWs cs c
      if cs[c.i]? != some ')' then none
      pure (a, some n, c.next cs)
    else do
      let (a, c) ← name? cs c
      pure (a, none, c)
  let c := skipWs cs c
  if cs[c.i]? != some '=' || cs[c.i + 1]? == some '=' then none
  let c := skipWs cs (c.next cs)
  let (w, d) := word cs c
  let kind ← match w with
    | "bytes" => some Kind.u8
    | "u32s" => some Kind.u32
    | _ => none
  let o := skipWs cs d
  match cs[o.i]? with
  | some '[' => pure { buf, len, kind, kw := c.pos, kwEnd := d.pos, open_ := o }
  | some '"' => if kind == .u8 then pure { buf, len, kind, kw := c.pos, kwEnd := d.pos, open_ := o } else none
  | _ => none

def hexVal? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The bytes of a `"…"` literal whose opening quote is at `c`, and the cursor after the closing quote. -/
partial def str (cs : Array Char) (c : Cur) : Except PErr (List Nat × Cur) :=
  let rec go (d : Cur) (acc : Array Nat) : Except PErr (List Nat × Cur) :=
    match cs[d.i]? with
    | none | some '\n' => .error ⟨c.pos, "unterminated byte string (a byte string ends on its line)"⟩
    | some '"' => .ok (acc.toList, d.next cs)
    | some '\\' =>
      let e := d.next cs
      match cs[e.i]? with
      | some '\\' => go (e.next cs) (acc.push 92)
      | some '"' => go (e.next cs) (acc.push 34)
      | some 'n' => go (e.next cs) (acc.push 10)
      | some 't' => go (e.next cs) (acc.push 9)
      | some 'r' => go (e.next cs) (acc.push 13)
      | some '0' => go (e.next cs) (acc.push 0)
      | some 'x' =>
        match (cs[e.i + 1]?.bind hexVal?), (cs[e.i + 2]?.bind hexVal?) with
        | some h, some l => go ((e.next cs).next cs |>.next cs) (acc.push (16 * h + l))
        | _, _ => .error ⟨d.pos, "\\x takes two hexadecimal digits"⟩
      | some x => .error ⟨d.pos, s!"unknown escape '\\{x}' in a byte string (known: \\\\ \\\" \\n \\t \\r \\0 \\xHH)"⟩
      | none => .error ⟨c.pos, "unterminated byte string (a byte string ends on its line)"⟩
    | some x => go (d.next cs) (acc ++ x.toString.toUTF8.toList.toArray.map (·.toNat))
  go (c.next cs) #[]

/-- A decimal or `0x` literal at `c`, and the cursor after it. -/
partial def num (cs : Array Char) (k : Kind) (c : Cur) : Except PErr (Nat × Cur) :=
  let bad := s!"expected a decimal or 0x literal (an entry of a {if k == .u8 then "bytes" else "u32s"} [...] literal)"
  let rec digits (base : Nat) (d : Cur) (v n : Nat) : Nat × Nat × Cur :=
    match cs[d.i]? with
    | some x => match hexVal? x with
      | some h => if h < base then digits base (d.next cs) (v * base + h) (n + 1) else (v, n, d)
      | none => (v, n, d)
    | none => (v, n, d)
  let isHex := cs[c.i]? == some '0' && (cs[c.i + 1]? == some 'x' || cs[c.i + 1]? == some 'X')
  if !isHex && !(cs[c.i]?.map Char.isDigit).getD false then .error ⟨c.pos, bad⟩ else
  let (v, n, d) := if isHex then digits 16 ((c.next cs).next cs) 0 0 else digits 10 c 0 0
  if n == 0 then .error ⟨c.pos, bad⟩
  else if (cs[d.i]?.map Syntax.isIdChar).getD false then .error ⟨c.pos, bad⟩
  else if v > k.max then .error ⟨c.pos, s!"{k.ty} value {v} is out of range (0 to {k.max})"⟩
  else .ok (v, d)

/-- The entries of a `[…]` literal whose `[` is at `c`, and the cursor after the `]`. -/
partial def list (cs : Array Char) (k : Kind) (c : Cur) : Except PErr (List Nat × Cur) :=
  let rec go (d : Cur) (acc : Array Nat) : Except PErr (List Nat × Cur) := do
    let d := skipWs cs d
    match cs[d.i]? with
    | none => .error ⟨c.pos, "unterminated literal: no closing ']'"⟩
    | some ']' => pure (acc.toList, d.next cs)
    | _ =>
      let (v, e) ← num cs k d
      let e := skipWs cs e
      match cs[e.i]? with
      | some ',' => go (e.next cs) (acc.push v)
      | some ']' => pure ((acc.push v).toList, e.next cs)
      | none => .error ⟨c.pos, "unterminated literal: no closing ']'"⟩
      | _ => .error ⟨e.pos, "expected ',' or ']'"⟩
  go (c.next cs) #[]

/-! ## Expansion -/

/-- The block a line of the source belongs to: the name after the first `def ` of the last line at or before it
that starts in column 1 (not a comment). -/
def blockOf (lines : Array String) (l : Nat) : String :=
  let rec back : Nat → String
    | 0 => "top"
    | n + 1 =>
      let s := lines[n]?.getD ""
      if s.isEmpty || s.front.isWhitespace || s.startsWith "--" then back n else
      match s.splitOn "def " with
      | _ :: rest :: _ =>
        let w := String.ofList (rest.toList.takeWhile fun c =>
          !(c == '(' || c == '{' || c == '[' || c.isWhitespace))
        let w := if w.startsWith "«" && w.endsWith "»" then String.ofList ((w.toList.drop 1).dropLast) else w
        if w.isEmpty then back n else w
      | _ => back n
  back (min l lines.size)

/-- The most `_` that follow `lit` at the start of a word of `cs` (0 when there is no such word). -/
def litUnderscores (cs : Array Char) : Nat :=
  let rec go (i : Nat) (inWord : Bool) (most : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => most
    | fuel + 1 =>
      match cs[i]? with
      | none => most
      | some c =>
        if !Syntax.isIdChar c then go (i + 1) false most fuel
        else if inWord then go (i + 1) true most fuel
        else
          let us := ((cs.extract (i + 3) cs.size).toList.takeWhile (· == '_')).length
          let most := if cs[i]? == some 'l' && cs[i + 1]? == some 'i' && cs[i + 2]? == some 't' then max most us
            else most
          go (i + 1) true most fuel
  go 0 false 0 cs.size

/-- The prefix of the names the pass generates in the texts `srcs` (see the module docstring): `lit` and one `_`
more than the most `_` that follow `lit` at the start of a word of any of them. -/
def prefixOf (srcs : List String) : String :=
  let most := srcs.foldl (fun m s => max m (litUnderscores s.toList.toArray)) 0
  "lit" ++ String.ofList (List.replicate (most + 1) '_')

/-- The generated text of a literal whose keyword is at line `line`, column `col` of the source, in block `blk`,
with `pfx` the file's prefix (`prefixOf`): the line that replaces the `let` and the generated blocks. -/
def expansion (pfx : String) (h : Head) (vals : List Nat) (blk : String) (line col : Nat) :
    String × List String :=
  let lit := pfx ++ toString line ++ "_" ++ toString col ++ "_"
  let g (s : String) : String := lit ++ s
  let n := vals.length
  let lenT := match h.len with | some l => l.text | none => g "n"
  let ty := h.kind.ty
  let bufT := s!"\{Loc own Array[{n}] {ty} | ini >= {n}}"
  let chunks := (List.range ((n + chunk - 1) / chunk)).map fun j =>
    ((vals.zip (List.range n)).drop (j * chunk)).take chunk
  let k := chunks.length
  let hname (j : Nat) : String :=
    let x := lit ++ toString j ++ "_" ++ blk
    if x.all Syntax.isIdChar then x else "«" ++ x ++ "»"
  let calls := (List.range k).map fun j =>
    let dst := if j + 1 == k then h.buf.text else g (toString (j + 1))
    s!"let {dst} = {hname j}({g (toString j)})"
  let main := String.intercalate "  "
    ([s!"let {lenT} = nameI {n}", s!"let {g "0"} = newBuf[{ty}] {lenT}"] ++ calls)
  let blocks := (chunks.zip (List.range k)).map fun (ch, j) =>
    let stores := ch.map fun (v, i) => s!"let {pfx}x{i} = xchg buf[{i}] (cvt {ty} {v})"
    s!"def {hname j}(buf : {bufT}) : {bufT} =\n  " ++ String.intercalate "  " stores ++ "\n  ret buf\n"
  (main, blocks)

/-- The scanner's output so far. -/
structure St where
  out    : Array Char := #[]
  oline  : Nat := 1
  ocol   : Nat := 1
  segs   : Array Seg := #[]
  blocks : Array (String × Pos × Pos) := #[]
  deriving Inhabited

def St.emit (st : St) (s : String) : St :=
  s.foldl (fun st c =>
    if c == '\n' then { st with out := st.out.push c, oline := st.oline + 1, ocol := 1 }
    else { st with out := st.out.push c, ocol := st.ocol + 1 }) st

def St.emitC (st : St) (c : Char) : St := st.emit c.toString

/-- The literal pass over a whole source text, with the names it generates beginning `pfx` (by default the
text's own prefix, `prefixOf [src]`; for a program, the prefix of all its files). -/
partial def expand (src : String) (pfx : String := prefixOf [src]) : Except PErr Out := do
  let cs := src.toList.toArray
  let lines := (src.splitOn "\n").toArray
  let copy (st : St) (a b : Nat) : St := st.emit (String.ofList (cs.extract a b).toList)
  let rec go (c : Cur) (st : St) : Except PErr St := do
    match cs[c.i]? with
    | none => pure st
    | some '-' =>
      if cs[c.i + 1]? == some '-' then
        let rec eol (d : Cur) : Cur := if d.i < cs.size && cs[d.i]! != '\n' then eol (d.next cs) else d
        let d := eol c
        go d (copy st c.i d.i)
      else go (c.next cs) (st.emitC '-')
    | some '«' =>
      match name? cs c with
      | some (_, d) => go d (copy st c.i d.i)
      | none => pure (copy st c.i cs.size)
    | some x =>
      if Syntax.isIdStart x then
        let (w, d) := word cs c
        if w == "let" then
          match head? cs d with
          | some h =>
            let (vals, e) ← if cs[h.open_.i]? == some '"' then str cs h.open_ else list cs h.kind h.open_
            if vals.isEmpty then throw ⟨h.kw, "an empty literal: a buffer needs at least one entry"⟩
            if vals.length > maxEntries then
              throw ⟨h.kw, s!"a literal has at most {maxEntries} entries (this one has {vals.length})"⟩
            let (main, blocks) := expansion pfx h vals (blockOf lines c.line) h.kw.line h.kw.col
            let start := st.ocol
            let line := st.oline
            let st := st.emit main
            let multi := e.line > c.line
            let seg : Seg := { line, newStart := start, newEnd := st.ocol, kw := h.kw, kwEnd := h.kwEnd,
                               shift := if multi then 0 else (st.ocol : Int) - e.col }
            let st := { st with segs := st.segs.push seg,
                                blocks := st.blocks ++ blocks.toArray.map (·, h.kw, h.kwEnd) }
            let st := if multi then
                st.emit (String.ofList (List.replicate (e.line - c.line) '\n' ++ List.replicate (e.col - 1) ' '))
              else st
            go e st
          | none => go d (st.emit w)
        else if w == "u32s" && cs[(skipWs cs d).i]? == some '"' then
          throw ⟨c.pos, "u32s takes a bracketed list: let k = u32s [0x67452301, …]"⟩
        else if w == "bytes" && cs[(skipWs cs d).i]? == some '"' then
          throw ⟨c.pos, s!"a byte string is only allowed as the whole right-hand side of a let: let b = bytes \"…\""⟩
        else go d (st.emit w)
      else go (c.next cs) (st.emitC x)
  let st ← go ⟨0, 1, 1⟩ {}
  -- the generated blocks, after the last line
  let st := if st.blocks.isEmpty || st.out.back? == some '\n' then st else st.emit "\n"
  let (st, tails) := st.blocks.foldl (fun (st, ts) (b, k, e) =>
    let st := st.emit "\n"
    let lo := st.oline
    let st := st.emit b
    (st, ts.push (lo, st.oline, k, e))) (st, (#[] : Array (Nat × Nat × Pos × Pos)))
  pure { text := String.ofList st.out.toList, segs := st.segs.toList, tails := tails.toList }

/-! ## Use with sce -/

/-- The prefix of a program whose files are `files` (`prefixOf` of the readable ones). -/
def prefixIn (fs : SceRun.FS) (files : List String) : String :=
  prefixOf (files.filterMap fun f => (fs f).toOption)

/-- sce's file system with every readable file passed through `expand` with the prefix `pfx` (a file the pass
refuses is left as it is; `errors` reports it). -/
def fsOf (fs : SceRun.FS) (pfx : String) : SceRun.FS := fun f =>
  match fs f with
  | .ok s => match expand s pfx with
    | .ok o => .ok o.text
    | .error _ => .ok s
  | .error e => .error e

/-- The pass's refusals among the files `files`, as sce's diagnostics (parse class), rendered against the
source by sce's renderer. -/
def errors (fs : SceRun.FS) (files : List String) : List String :=
  files.eraseDups.filterMap fun f =>
    match fs f with
    | .ok s => match expand s with
      | .error e =>
        some (SceRun.renderS fs (SceRun.mkD 1 f e.msg
          { line := e.pos.line, col := e.pos.col, eline := e.pos.line, ecol := e.pos.col + 1 }))
      | .ok _ => none
    | .error _ => none

/-- `Front`'s positions (diagnostics and block sites), which are in the rewritten texts, as source positions;
a diagnostic that starts in generated text says so. `pfx` is the prefix `fsOf` was given. -/
def placeFront (fs : SceRun.FS) (pfx : String) (f : SceFront.Front) : SceFront.Front :=
  let outOf (file : String) : Option Out := match fs file with
    | .ok s => (expand s pfx).toOption
    | .error _ => none
  let rng (file : String) (r : UDiag.Rng) : UDiag.Rng := match outOf file with
    | some o => o.placeRng r
    | none => r
  let gen (file : String) (r : UDiag.Rng) : Bool := match outOf file with
    | some o => o.inGenerated r
    | none => false
  let note (n : SceRun.Note) : SceRun.Note := { n with rng := rng n.file n.rng }
  let diag (s : SceRun.SDiag) : SceRun.SDiag :=
    let msg := if gen s.d.file s.d.at_ then s.d.msg ++ " (in the code generated for this literal)" else s.d.msg
    { s with d := { s.d with msg, at_ := rng s.d.file s.d.at_, notes := s.d.notes.map (rng s.d.file) },
             xnotes := s.xnotes.map note }
  { f with diags := f.diags.map diag, sites := f.sites.map fun (b, n) => (b, note n) }

end Scc.UBytes
