import Scc.Test.UFrontTest

/-!
# Tests of the `.u` literal pass (`Scc.UBytes`)

The rewritten text of each literal form; escapes and hexadecimal entries; line
numbers kept across a literal that spans lines; comments and `«…»` names left
alone; the pass's refusals, rendered as sce's diagnostics; positions of sce's
diagnostics mapped back to the source (after a literal, after a literal that
spans lines, and inside generated text); and whole programs with literals (in
the root and in an import) through sce and scc's frontend. The end-to-end
checks (`scc`, both ISAs) are `Scc/Test/utwins.sh`.
-/

namespace Scc.Test.UBytes
open Scc.UBytes Scc.UFront Scc.Test.UFront

def textOf (s : String) : String := match expand s with
  | .ok o => o.text
  | .error e => s!"error {e.pos.line}:{e.pos.col}: {e.msg}"

def wrap (body : String) : String := "def main(u : Unit) : Int =\n" ++ body ++ "\n  ret 0\n"

/-- The generated block for a literal of `n` entries of type `ty` whose keyword is at line 2, column `col` of
`main`. -/
def blockHead (col : Nat) (ty : String) (n : Nat) : String :=
  s!"def lit_2_{col}_0_main(buf : \{Loc own Array[{n}] {ty} | ini >= {n}}) : \{Loc own Array[{n}] {ty} | ini >= {n}} =\n  "

-- A byte string: the user's line gets the allocation and the call; the stores are in a block
-- after the last line.
#guard textOf (wrap "  let b = bytes \"ab\"") ==
  "def main(u : Unit) : Int =\n  let lit_2_11_n = nameI 2  let lit_2_11_0 = newBuf[U8] lit_2_11_n  let b = lit_2_11_0_main(lit_2_11_0)\n  ret 0\n\n" ++
  blockHead 11 "U8" 2 ++ "let lit_x0 = xchg buf[0] (cvt U8 97)  let lit_x1 = xchg buf[1] (cvt U8 98)\n  ret buf\n"

-- `u32s`, hexadecimal entries, the pair binder, a trailing comma, and a list over two lines:
-- the newline and the columns of the rest of the last line are kept.
#guard textOf "def main(u : Unit) : Int =\n  let (b, n) = u32s [0x67452301, 0XEFCDAB89,\n    7,]  let x = 1\n  ret x\n" ==
  "def main(u : Unit) : Int =\n  let n = nameI 3  let lit_2_16_0 = newBuf[U32] n  let b = lit_2_16_0_main(lit_2_16_0)\n         let x = 1\n  ret x\n\n" ++
  blockHead 16 "U32" 3 ++
  "let lit_x0 = xchg buf[0] (cvt U32 1732584193)  let lit_x1 = xchg buf[1] (cvt U32 4023233417)  let lit_x2 = xchg buf[2] (cvt U32 7)\n  ret buf\n"

-- Escapes, and a character outside ASCII as its UTF-8 bytes.
#guard (textOf (wrap "  let b = bytes \"\\\\\\\"\\n\\t\\r\\0\\xfF\"")).endsWith
  "(cvt U8 92)  let lit_x1 = xchg buf[1] (cvt U8 34)  let lit_x2 = xchg buf[2] (cvt U8 10)  let lit_x3 = xchg buf[3] (cvt U8 9)  let lit_x4 = xchg buf[4] (cvt U8 13)  let lit_x5 = xchg buf[5] (cvt U8 0)  let lit_x6 = xchg buf[6] (cvt U8 255)\n  ret buf\n"
#guard (textOf (wrap "  let b = bytes \"é\"")).endsWith "(cvt U8 195)  let lit_x1 = xchg buf[1] (cvt U8 169)\n  ret buf\n"

-- Comments and `«…»` names are not rewritten; a text without literals is unchanged.
def plain : String := wrap "  -- let b = bytes \"no\"\n  let «let b = bytes \"x\"» = 1"
#guard textOf plain == plain

-- `bytes [` as a `let`'s right-hand side is a literal, even where an index was meant (documented).
#guard (textOf (wrap "  let x = bytes[3]")).startsWith "def main(u : Unit) : Int =\n  let lit_2_11_n = nameI 1"

-- 65 entries: two generated blocks of at most 64 stores, chained.
#guard (textOf (wrap ("  let b = bytes [" ++ ", ".intercalate ((List.range 65).map toString) ++ "]"))).startsWith
  "def main(u : Unit) : Int =\n  let lit_2_11_n = nameI 65  let lit_2_11_0 = newBuf[U8] lit_2_11_n  let lit_2_11_1 = lit_2_11_0_main(lit_2_11_0)  let b = lit_2_11_1_main(lit_2_11_1)\n"

-- The prefix: one `_` more than any word of the file beginning `lit` and `_`s has (names, `«…»` names and
-- comments alike), so the generated names are not the file's.
#guard textOf (wrap "  let lit_x = 1  let «a.lit__7» = 2  -- lit__\n  let b = bytes \"a\"") ==
  "def main(u : Unit) : Int =\n  let lit_x = 1  let «a.lit__7» = 2  -- lit__\n  let lit___3_11_n = nameI 1  let lit___3_11_0 = newBuf[U8] lit___3_11_n  let b = lit___3_11_0_main(lit___3_11_0)\n  ret 0\n\n" ++
  "def lit___3_11_0_main(buf : {Loc own Array[1] U8 | ini >= 1}) : {Loc own Array[1] U8 | ini >= 1} =\n  let lit___x0 = xchg buf[0] (cvt U8 97)\n  ret buf\n"
-- `literal` and `lit` alone do not count (no `_` follows `lit`).
#guard (textOf (wrap "  let literal = 1  let lit = 2\n  let b = bytes \"a\"")).endsWith "let lit_x0 = xchg buf[0] (cvt U8 97)\n  ret buf\n"

-- In a block whose `«…»` name has other characters (accepted outside a unit), the generated block's name is a
-- `«…»` name too.
#guard textOf "def «a.b»(u : Unit) : Int =\n  let b = bytes \"a\"\n  ret 0\n" ==
  "def «a.b»(u : Unit) : Int =\n  let lit_2_11_n = nameI 1  let lit_2_11_0 = newBuf[U8] lit_2_11_n  let b = «lit_2_11_0_a.b»(lit_2_11_0)\n  ret 0\n\n" ++
  "def «lit_2_11_0_a.b»(buf : {Loc own Array[1] U8 | ini >= 1}) : {Loc own Array[1] U8 | ini >= 1} =\n  let lit_x0 = xchg buf[0] (cvt U8 97)\n  ret buf\n"

-- The pass's refusals, at the literal's position.
#guard textOf (wrap "  let b = bytes \"ab") == "error 2:17: unterminated byte string (a byte string ends on its line)"
#guard textOf (wrap "  let b = bytes [256]") == "error 2:18: U8 value 256 is out of range (0 to 255)"
#guard textOf (wrap "  let b = u32s [0x100000000]") == "error 2:17: U32 value 4294967296 is out of range (0 to 4294967295)"
#guard textOf (wrap "  let b = bytes [1 2]") == "error 2:20: expected ',' or ']'"
#guard textOf "def main(u : Unit) : Int =\n  let b = bytes [1, 2" == "error 2:17: unterminated literal: no closing ']'"
#guard textOf (wrap "  let b = bytes [1, 2") == "error 3:3: expected ',' or ']'"
#guard textOf (wrap "  let b = bytes []") == "error 2:11: an empty literal: a buffer needs at least one entry"
#guard textOf (wrap "  let b = bytes \"\\q\"") ==
  "error 2:18: unknown escape '\\q' in a byte string (known: \\\\ \\\" \\n \\t \\r \\0 \\xHH)"
#guard textOf (wrap "  let b = bytes \"\\x4\"") == "error 2:18: \\x takes two hexadecimal digits"
#guard textOf (wrap "  let b = (bytes \"x\")") ==
  "error 2:12: a byte string is only allowed as the whole right-hand side of a let: let b = bytes \"…\""
#guard textOf (wrap "  let b = bytes [0x]") == "error 2:18: expected a decimal or 0x literal (an entry of a bytes [...] literal)"
#guard textOf (wrap "  let b = bytes [12ab]") == "error 2:18: expected a decimal or 0x literal (an entry of a bytes [...] literal)"
#guard textOf (wrap "  let b = u32s \"x\"") == "error 2:11: u32s takes a bracketed list: let k = u32s [0x67452301, …]"
#guard textOf (wrap ("  let b = bytes [" ++ ", ".intercalate ((List.range 4097).map fun _ => "0") ++ "]")) ==
  "error 2:11: a literal has at most 4096 entries (this one has 4097)"

/-! ## Whole programs -/

def progA : String :=
  "def main(u : Unit) : Int =\n  let b = bytes \"abc\"\n  let x = load b[1]\n  ret (toInt x)\n"

-- Elaborated, checked, and accepted by scc's frontend.
#guard verdict [("a.u", progA)] "a.u" == "ok [main, lit_2_11_0_main]"

-- The core text is what sce makes of the rewritten text.
#guard (match elaborate "a.u" [] (fsOf [("a.u", progA)]) with | .ok e => e.text | .error _ => "") ==
  "-- sce: from a.u\ndef main(u : Unit) : Int =\n  let lit_2_11_n = nameI 3\n  let lit_2_11_0 = newBuf[U8] lit_2_11_n\n  let b = lit_2_11_0_main(lit_2_11_0)\n  let x = load b[1]\n  let «%0» = toInt x\n  ret «%0»\n\n" ++
  "def lit_2_11_0_main(buf : {Loc own Array[3] U8 | ini >= 3}) : {Loc own Array[3] U8 | ini >= 3} =\n  let «%0» = cvt U8 97\n  let lit_x0 = xchg buf[0] «%0»\n  let «%1» = cvt U8 98\n  let lit_x1 = xchg buf[1] «%1»\n  let «%2» = cvt U8 99\n  let lit_x2 = xchg buf[2] «%2»\n  ret buf\n"

-- A checker error after a literal on the same line: its source column, and the source line in the excerpt.
#guard verdict [("a.u", "def main(u : Unit) : Int =\n  let b = bytes [1, 2]  let x = load b[5]\n  ret (toInt x)\n")] "a.u" ==
  "elab: a.u:2:33: in main: loadAt: the index is not provably below the capacity\n2 |   let b = bytes [1, 2]  let x = load b[5]\n  |                                 ^~~~~~~~~"

-- An error inside generated text (the length name, bound by `nameI` in the generated code, is already bound;
-- an index name cannot be rebound): placed at the keyword, and said so.
#guard verdict [("a.u", "def main(u : Unit) : Int =\n  let (b, u) = bytes [1, 2]\n  ret 0\n")] "a.u" ==
  "elab: a.u:2:16: 'u' is already bound here, and a binding of it names an index (nameI, mod, &, iflt … as): an index name cannot be rebound; choose a new name (in the code generated for this literal)\n2 |   let (b, u) = bytes [1, 2]\n  |                ^~~~~"

-- An error after a literal that spans lines keeps its line and column.
#guard verdict [("a.u", "def main(u : Unit) : Int =\n  let b = bytes [1,\n     2]  let x = load q[0]\n  ret (toInt x)\n")] "a.u" ==
  "elab: a.u:3:18: in main: unbound variable q\n3 |      2]  let x = load q[0]\n  |                  ^~~~~~~~~"

-- A literal in an import; a refusal in an import is reported in that file.
def libL : String := "def k(u : Unit) : Int =\n  let (b, n) = bytes [0x10, 0x20]\n  let x = load b[0]\n  ret (toInt x)\n"
def rootL : String := "import L\ndef main(u : Unit) : Int =\n  tail k(())\n"
#guard verdict [("a.u", rootL), ("L.u", libL)] "a.u" == "ok [k, lit_2_16_0_k, main]"
#guard verdict [("a.u", rootL), ("L.u", "def k(u : Unit) : Int =\n  let b = bytes [300]\n  ret 0\n")] "a.u" ==
  "elab: L.u:2:18: U8 value 300 is out of range (0 to 255)\n2 |   let b = bytes [300]\n  |                  ^"

-- The prefix is the program's: a name of an import that would be a generated name of the root is avoided.
#guard verdict [("a.u", "import L\ndef main(u : Unit) : Int =\n  let b = bytes \"a\"\n  tail k(())\n"),
    ("L.u", "def lit_3_11_0_main(u : Unit) : Int =\n  ret 0\ndef k(u : Unit) : Int =\n  ret 0\n")] "a.u" ==
  "ok [lit_3_11_0_main, k, main, lit__3_11_0_main]"

-- 256 entries (an S-box): four generated blocks, accepted.
#guard verdict [("a.u", "def main(u : Unit) : Int =\n  let b = bytes [" ++
    ", ".intercalate ((List.range 256).map toString) ++ "]\n  let x = load b[255]\n  ret (toInt x)\n")] "a.u" ==
  "ok [main, lit_2_11_0_main, lit_2_11_1_main, lit_2_11_2_main, lit_2_11_3_main]"

-- Literals in a unit (the generated names are identifiers, so unit mode accepts them): in the root and in
-- an implementation module, their blocks named as the module's own.
def mainL : String :=
  "module Main\nimport Ring\ndef main(u : Unit) : Int =\n  let (b, n) = bytes [1, 2]\n  let x = load b[1]\n  let y = Ring.inc(toInt x)\n  ret y\n"
def ringL : String := ringU ++ "def tab(u : Unit) : Int =\n  let b = bytes \"ab\"\n  let x = load b[0]\n  ret (toInt x)\n"
#guard shape (elaborateUnit "n.unit" (unitFs whole [("Main.u", mainL)])) ==
  "whole [_8RingImpl_step, _4Ring_inc, main, _4Main_lit_4_16_0_main]"
#guard shape (elaborateUnit "n.unit" (unitFs whole [("RingImpl.u", ringL), ("Main.u", mainL)])) ==
  "whole [_8RingImpl_step, _4Ring_inc, _8RingImpl_tab, _8RingImpl_lit_7_11_0_tab, main, _4Main_lit_4_16_0_main]"

-- The core text with literals is exactly the text sce itself writes (`SceFront.elaborate`, with no literal
-- pass, then sce's printer) for the source with the literals expanded: the generated names are plain
-- identifiers, printed as written. So they are part of the core text a certificate embeds as its `source`.
def sceText (input : String) (f : SceFront.Front) : String :=
  match f.checked? with
  | some c => coreText input c.prog
  | none => "not checked"
#guard (match elaborate "a.u" [] (fsOf [("a.u", progA)]) with | .ok e => e.text | .error _ => "") ==
  sceText "a.u" (SceFront.elaborate "a.u" [] (fsOf [("a.u", textOf progA)]))
#guard (match elaborateUnit "n.unit" (unitFs whole [("RingImpl.u", ringL), ("Main.u", mainL)]) with
    | .ok (.whole e) => e.text | _ => "") ==
  sceText "n.unit" (SceFront.elaborateUnit "n.unit"
    (unitFs whole [("RingImpl.u", textOf ringL), ("Main.u", textOf mainL)])).front

-- Positions in a generated block (after the last line) map to the literal's keyword.
#guard (match expand (wrap "  let b = bytes \"ab\"") with
  | .ok o => o.place ⟨6, 5⟩ == ⟨2, 11⟩ && o.place ⟨3, 3⟩ == ⟨3, 3⟩ && o.place ⟨2, 40⟩ == ⟨2, 11⟩
  | .error _ => false)

end Scc.Test.UBytes
