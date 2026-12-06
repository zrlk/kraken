import WeakCore.Syntax
/-! BindDecls: the six routine texts of "our message with the routine texts for handler
binding" section 3 (`nop`, `mkDefault`, `mkSlot`, `rebind`, `lineRun`, `lineForever`), with `Line[l]` and the indices kept and
the abbreviations `H`, `Mx`, `Sl{r, l}` spelled out. Budgets are generated: `bindSrc F S` declares lineRun at `11 + F` fuel and
`4 + S` cells. -/
namespace BindDecls
open CoreLang CoreTerm

/-- The texts at handler budgets `F S`, with lineRun declared at `fl` fuel and `sl` cells (`bindSrc` passes `11 + F`, `4 + S`). -/
def bindSrcWith (F S fl sl : Nat) : String :=
  "restricted[fuel 2, stack 2] def nop(e : Ptr pub Unit) : Unit =\n  ret ()\n\ndef mkDefault(u : Unit) : exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E =\n  let z = new[Unit] u\n  let e = publish z\n  let f = fnptr nop\n  let c = (f, e)\n  let h = pack c at [Unit] : exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E\n  ret h\n\ndef mkSlot{l}(a : Ptr pub ThreadId * Line[l]) : exists r. Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E) * (Ptr pub ThreadId * Line[l]))) =\n  let (tc, g) = a\n  let u = ()\n  let h = mkDefault(u)\n  let p = new[exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E] h\n  let <r, d, t> = region p\n  let w = mkWord r <0!, 1 ; 0->1, 1->0> 0 t\n  let k = (tc, g)\n  let q = (d, k)\n  let pr = (w, q)\n  let s = new[Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E) * (Ptr pub ThreadId * Line[l]))] pr\n  let s2 = publish s\n  let b = pack s2 at r : exists r. Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E) * (Ptr pub ThreadId * Line[l])))\n  ret b\n\ndef rebind{r, l}(a : (Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E) * (Ptr pub ThreadId * Line[l]))) * Line[l]) * (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E)) : Line[l] * (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E) =\n  let (mg, h) = a\n  let (m, g) = mg\n  let w = fld 0 m\n  cas acq w 0 -> 1 as t then\n    let q = fld 1 m\n    let d0 = fld 0 q\n    let d = load d0\n    let old = xchg d h\n    let v = store rel w 0 with t\n    let k = fld 1 q\n    let tc = fld 0 k\n    let t0 = load tc\n    let t1 = load t0\n    let u = unpark t1\n    let r2 = (g, old)\n    ret r2\n  else\n    let mg2 = (m, g)\n    let a2 = (mg2, h)\n    tail rebind{r, l}(a2)\n\nrestricted[fuel " ++ toString fl ++ ", stack " ++ toString sl ++ "] def lineRun{r, l}(m : Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E) * (Ptr pub ThreadId * Line[l])))) : Unit =\n  let w = fld 0 m\n  cas acq w 0 -> 1 as t then\n    let q = fld 1 m\n    let d0 = fld 0 q\n    let d = load d0\n    let h = load d\n    let <[A], c> = unpack h\n    let (f, e) = c\n    let u = callc f e\n    let v = store rel w 0 with t\n    ret ()\n  else\n    ret ()\n\ndef lineForever{r, l}(m : Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted " ++ toString F ++ " " ++ toString S ++ ") * Ptr pub E) * (Ptr pub ThreadId * Line[l])))) : Unit =\n  let p = park ()\n  let u = lineRun{r, l}(m)\n  tail lineForever{r, l}(m)\n"

def bindSrc (F S : Nat) : String := bindSrcWith F S (11 + F) (4 + S)

def bindDecls (F S : Nat) : Prog :=
  match Syntax.parseProg (bindSrc F S) with
  | .ok p => p
  | .error _ => []

end BindDecls

#guard (BindDecls.bindDecls 8 4).map (·.name) == ["nop", "mkDefault", "mkSlot", "rebind", "lineRun", "lineForever"]
