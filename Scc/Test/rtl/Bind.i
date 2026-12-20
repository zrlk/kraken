-- Interface Bind: the binding start's routine rebind at handler budgets 8 4, as the binding start
-- declares it (WeakCore/BindDecls.lean). No .u implements it: scc's frontend supplies the binding
-- start's routines to a root whose main is a binding start (Scc/UFront.lean, `bindRoot?`).

def rebind{r, l}(a : (Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E) * (Ptr pub ThreadId * Line[l]))) * Line[l]) * (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E)) : Line[l] * (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E)
