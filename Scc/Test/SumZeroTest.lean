import Scc.Frontend
import Scc.Lower.Sum
import WeakCore.TermRun

/-!
# Zero values of sums: the front end's and the lowering's checks against WeakCore

scc writes a zero value (`zero`, `newBuf`) as all-zero words.  The front end refuses a zero value
whose WeakCore words (`TermRun.zeroWords`) are not all `num 0` or `null` (`Frontend.zeroBad`),
and the lowering checks the same as a defence (`Lower.Sum.zeroIsZero`).  Here, on a table of
types (niche sums with and without a pointer-like first arm, nested sums whose arms WeakCore
flattens, wide sums whose zero arm holds a sum, products and an enumeration): each check accepts
exactly the types whose WeakCore zero is all zero.  A type with no WeakCore zero (`zeroWords =
none`: not `Zeroable`, refused by WeakCore's checker) is listed with the checks' answers fixed.
-/

open CoreLang

namespace Scc.Test.SumZero

def P : Ty := .ptr .pub .int
def PO : Ty := .ptrOpt .pub .int
/-- A `Loc` to an array (a `Loc`'s zero is `null` only for an array pointee). -/
def LA : Ty := .loc .pub (.array (.lit 1) .int)
def L : Ty := .loc .pub .int

/-- Is a WeakCore zero word the all-zero word? -/
def zeroWord : WeakMem.Val → Bool
  | .num 0 => true
  | .null => true
  | _ => false

/-- The table: name, type, and whether WeakCore's zero is all zero (`none`: no zero). -/
def table : List (String × Ty × Option Bool) :=
  [ ("Ptr + Unit", .sum P .unit, some false),
    ("Unit + Ptr", .sum .unit P, some true),
    ("Ptr? + Unit", .sum PO .unit, some true),
    ("Ptr + Ptr?", .sum P PO, some false),
    ("Unit + (Ptr + Unit)", .sum .unit (.sum P .unit), some true),
    ("Int + (Ptr + Unit)", .sum .int (.sum P .unit), some true),
    ("(Ptr + Unit) + Int", .sum (.sum P .unit) .int, none),
    ("(Unit + Ptr) + Int", .sum (.sum .unit P) .int, some true),
    ("Int * (Ptr + Unit)", .prod .int (.sum P .unit), some false),
    ("Unit * (Ptr + Unit) + Unit", .sum (.prod .unit (.sum P .unit)) .unit, some false),
    ("Unit * (Unit + Ptr) + Unit", .sum (.prod .unit (.sum .unit P)) .unit, some true),
    ("Unit + Unit + Unit", .sum .unit (.sum .unit .unit), some true),
    ("Loc (Array) + Unit", .sum LA .unit, some true),
    ("Unit + Loc (Array)", .sum .unit LA, some true),
    ("Loc + Unit", .sum L .unit, none),
    ("Unit + Loc", .sum .unit L, some true),
    ("Ptr + (Unit + Ptr?)", .sum P (.sum .unit PO), some false),
    ("Int + Unit", .sum .int .unit, some true) ]

/-- WeakCore's answer: are the zero words all zero? -/
def wcZero (t : Ty) : Option Bool := (TermRun.zeroWords t).map (·.all zeroWord)

-- The table's third column is WeakCore's answer.
#guard table.all fun (_, t, z) => wcZero t == z

-- Where WeakCore has a zero, each check accepts exactly the all-zero ones.
#guard table.all fun (_, t, z) => match z with
  | some b => (Frontend.zeroBad t).isNone == b && Lower.Sum.zeroIsZero t == b
  | none => true

-- Where WeakCore has none (its checker refuses the zero), neither check refuses on its own
-- account: the refusal is WeakCore's.
#guard table.all fun (_, t, z) => match z with
  | none => (Frontend.zeroBad t).isNone && Lower.Sum.zeroIsZero t
  | some _ => true

-- The two false refusals of the earlier check (an inner sum judged on its own) are accepted.
#guard (Frontend.zeroBad (.sum .unit (.sum P .unit))).isNone &&
  (Frontend.zeroBad (.sum .int (.sum P .unit))).isNone

-- An inline array: `TermRun.zeroWords` has no array case (WeakCore's checker refuses an array
-- held by value in a zero value or a buffer slot), so both checks judge its elements, as a
-- defence: refused for `Ptr + Unit` elements, accepted for `Unit + Ptr`.
#guard wcZero (.array (.lit 2) (.sum P .unit)) == none &&
  (Frontend.zeroBad (.array (.lit 2) (.sum P .unit))).isSome &&
  !Lower.Sum.zeroIsZero (.array (.lit 2) (.sum P .unit)) &&
  (Frontend.zeroBad (.array (.lit 2) (.sum .unit P))).isNone &&
  Lower.Sum.zeroIsZero (.array (.lit 2) (.sum .unit P))

end Scc.Test.SumZero
