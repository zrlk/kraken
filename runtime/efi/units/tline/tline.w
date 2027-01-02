-- tline: a restricted handler bound to the timer line, counting into a heap-cell env, across
-- collections (untrusted unit; `scc --host raw --gc lvb --start rtl8168`, a product unit). The image
-- has the RTL8168's line and the timer line (RAW_UNIT_LINES=1, TIMER_LINE_US): `main` gets two line
-- packages and binds only the second, the timer line's (the last (slot, line) pair).
-- The handler's env is a published cell holding a reference to the counter cell, so the handler's
-- first load is a traced load (its barrier reads the CPU's mask), and its store counts one run.
-- Phase 1: one bind, then no rebind while `main` allocates until the counter has moved by p1()
-- runs of the timer line. Phase 2: r2() rebinds, each with a new env cell naming the same counter;
-- the old package each rebind returns is kept in a heap cell, and `main` allocates until the counter
-- has moved by p2() runs before the next. `main` keeps the slot word until the last rebind.
-- Lines: "tline: bound" after the bind, "tline: phase 2" before the first rebind, "tline: rebind"
-- after each, then "tline: done". A timer line that never runs leaves main allocating in phase 1
-- (no "tline: phase 2"). Result (the exit status): 0 after "tline: done".

-- The runtime's output extern (as hello1.w): the body is WeakCore's model, not compiled.
def print{m}(a : ({Loc own Array[m] LanesU8 | ini >= m} * Int[m]) * Int) : Unit =
  ret ()

device def nic(x : Int * (ThreadId * ThreadId)) : Unit =
  ret ()

-- The phase lengths, in timer-line runs (TIMER_LINE_US apart), and the rebind count.
def p1(u : Unit) : Int =
  ret 4000

def p2(u : Unit) : Int =
  ret 2000

def r2(u : Unit) : Int =
  ret 2

-- One line of n bytes (n <= 16) from two words of text.
def say(a : Int * Int * Int) : Unit =
  let (w0, q) = a
  let (w1, n) = q
  let two = 2
  let m = nameI two
  let b = newBuf[LanesU8] m
  let l0 = asLanes U8 w0
  let o0 = xchg b[0] l0
  let l1 = asLanes U8 w1
  let o1 = xchg b[1] l1
  let sm = (b, m)
  let sl0 = (sm, n)
  let sl = pack sl0 at m : exists a. ({Loc own Array[a] LanesU8 | ini >= a} * Int[a]) * Int
  let <k, s> = unpack sl
  let u = print{k}(s)
  ret u

def setup(a : exists d. Dev[d] * Blk[d, 6, 32, rw] * Blk[d, 2, 32, rw] * Blk[d, 2, 8, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 32, rw] * Reg[d, 8, rw] * Reg[d, 8, ro] * Blk[d, 2, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 32, rw] * Reg[d, 16, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 32, rw] * Reg[d, 8, rw] * Reg[d, 32, rw] * Int) : (exists e. Dev[e] * Blk[e, 2, 8, rw] * Blk[e, 2, 16, rw] * Reg[e, 8, ro] * Int) * Int =
  let <d, p> = unpack a
  let (dv, p1) = p
  let (macmar, p2) = p1
  let (txd, p3) = p2
  let (cc, p4) = p3
  let (intr, p5) = p4
  let (txrx, p6) = p5
  let (c9346, p7) = p6
  let (phy, p8) = p7
  let (eri, p9) = p8
  let (ephy, p10) = p9
  let (ocp, p11) = p10
  let (gphy, p12) = p11
  let (rxmax, p13) = p12
  let (cplus, p14) = p13
  let (rxd, p15) = p14
  let (maxtx, p16) = p15
  let (misc, tps) = p16
  let t3 = (phy, tps)
  let t2 = (intr, t3)
  let t1 = (cc, t2)
  let ca0 = (dv, t1)
  let ca = pack ca0 at d : exists e. Dev[e] * Blk[e, 2, 8, rw] * Blk[e, 2, 16, rw] * Reg[e, 8, ro] * Int
  let z = 0
  let r = (ca, z)
  ret r

-- The handler: one run of the timer line adds one to the counter its env names.
restricted[fuel 8, stack 4] def h(e : Ptr pub (Ptr pub Int)) : Unit =
  let c = load acq e
  let x = load acq c
  let one = 1
  let y = x + one
  let s = store rel c y
  ret ()

-- Allocate (cells dropped at once) until the counter reads at least t.
def churn(a : Ptr pub Int * Int) : Int =
  let (c, t) = a
  let x = load acq c
  let d = bits wsub x t
  let sg = bits shr d 63
  if sg = 1 then
    let z = zero[Int]
    let g0 = new[Int] z
    let g1 = new[Int] z
    let g2 = new[Int] z
    let g3 = new[Int] z
    tail churn(a)
  else
    ret x

def main(m : (exists e. Dev[e] * Blk[e, 2, 8, rw] * Blk[e, 2, 16, rw] * Reg[e, 8, ro] * Int) * (ThreadId * ((exists l. (exists r. Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E) * (Ptr pub ThreadId * Line[l])))) * Line[l]) * (exists l. (exists r. Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E) * (Ptr pub ThreadId * Line[l])))) * Line[l])))) : Int =
  let (ca, dl) = m
  let (d, lps) = dl
  let (nicl, tl) = lps
  let <l, g> = unpack tl
  let (sp, ln) = g
  let <r, s> = unpack sp
  let z = zero[Int]
  let c0 = new[Int] z
  let c = publish c0
  let e0 = new[Ptr pub Int] c
  let e = publish e0
  let f = fnptr h
  let hc = (f, e)
  let hp = pack hc at [Ptr pub Int] : exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E
  let sg = (s, ln)
  let a1 = (sg, hp)
  let res = rebind{r, l}(a1)
  let (ln1, old1) = res
  let m1 = (44634633583, 13)
  let m1a = (7070715622290189428, m1)
  let u1 = say(m1a)
  let x0 = load acq c
  let t1 = p1(())
  let t1a = bits wadd x0 t1
  let ch1 = (c, t1a)
  let x1 = churn(ch1)
  let m2 = (2869864489509224, 15)
  let m2a = (8079521938821180532, m2)
  let u2 = say(m2a)
  let <[E1], o1> = unpack old1
  let (oc1, oe1) = o1
  let ok1 = pack oe1 at [E1] : exists (E : {share, noOwn}). Ptr pub E
  let k0 = new[exists (E : {share, noOwn}). Ptr pub E] ok1
  let k = publish k0
  let n = r2(())
  let q3 = (k, n)
  let q2 = (c, q3)
  let q1 = (ln1, q2)
  let q0 = (s, q1)
  let rr = phase2{r, l}(q0)
  let m3 = (174419567, 12)
  let m3a = (7214830810366045300, m3)
  let u3 = say(m3a)
  ret rr

-- Phase 2: n rebinds of the line, each with a new env cell naming the counter c; the package each
-- returns goes into the cell k; between rebinds, allocate until c has moved by p2() runs.
def phase2{r, l}(a : Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E) * (Ptr pub ThreadId * Line[l]))) * (Line[l] * (Ptr pub Int * (Ptr pub (exists (E : {share, noOwn}). Ptr pub E) * Int)))) : Int =
  let (s, q1) = a
  let (ln, q2) = q1
  let (c, q3) = q2
  let (k, n) = q3
  if n = 0 then
    ret 0
  else
    let e0 = new[Ptr pub Int] c
    let e = publish e0
    let f = fnptr h
    let hc = (f, e)
    let hp = pack hc at [Ptr pub Int] : exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E
    let sg = (s, ln)
    let a1 = (sg, hp)
    let res = rebind{r, l}(a1)
    let (ln1, old) = res
    let <[E2], o2> = unpack old
    let (oc2, oe2) = o2
    let ok2 = pack oe2 at [E2] : exists (E : {share, noOwn}). Ptr pub E
    let w = store rel k ok2
    let m = (11426465407589, 14)
    let ma = (8223637126897036404, m)
    let u = say(ma)
    let x0 = load acq c
    let t = p2(())
    let ta = bits wadd x0 t
    let ch = (c, ta)
    let x1 = churn(ch)
    let n1 = bits wsub n 1
    let b3 = (k, n1)
    let b2 = (c, b3)
    let b1 = (ln1, b2)
    let b0 = (s, b1)
    tail phase2{r, l}(b0)
