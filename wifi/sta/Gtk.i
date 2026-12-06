-- Interface of Gtk.u: the group keys from message 3 or group message 1.
-- Importers see the 2 blocks below; the other 9 blocks of Gtk.u are private.

def gtkParse{p, g}(a : {Loc own Array[p] U8 | ini >= p} * Int[p] * Int * {Loc own Array[g] U8 | ini >= g} * Int[g]) : {Loc own Array[p] U8 | ini >= p} * {Loc own Array[g] U8 | ini >= g} * Int
def gtkFrom{q, r, g}(a : {Loc own Array[q] U8 | ini >= q} * Int[q] * {Loc pub Array[r] U8 | ini >= r} * Int[r] * {Loc own Array[g] U8 | ini >= g} * Int[g]) : {Loc own Array[q] U8 | ini >= q} * {Loc own Array[g] U8 | ini >= g} * Int
