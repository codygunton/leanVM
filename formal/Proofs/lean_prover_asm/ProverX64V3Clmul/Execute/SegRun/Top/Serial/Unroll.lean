module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LoopBStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Copy
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# `segments::run`'s serial part (x86-64): the unrolled copy of the streams' cursors

The compiler wrote `(0..n).map(|s| streams[s].cursor).collect()` twice with the same shape, on other registers and
directives: sixteen at a time (`V`), four at a time (`QE`, `Q`), then the last ones by one (`T`, `O`) and by four
(`E`, `U`), to `J`. `Cps` names the ghosts, the templates and the leaves of one of them; `Cps.Ok` is what its walks say.

`Cps.copy_walk`: from `malloc`'s return to `J`, the block holds the `N` cursors; the run stops without a block.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (FrLim)
open ProverX64V3Clmul.Trace (add_apply add_ofNat_apply mul_apply)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (eq64)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (rest rest16_spec rest4_spec rest16_eval rest4_eval cond_nz cond_ge
  sub_apply64 sub_ofNat_toNat eq32_apply)
open ProverX64V3Clmul.Execute.SegmentsRun (code)

@[expose] public section

/-! ## One copy's ghosts, templates and leaves -/

/-- The ghosts of a template with a source and a block window: the windows, the source's address, the index. -/
structure Gh where
  gs : Nat
  gd : Nat
  x : Nat
  y : Nat

/-- Their values: the source's address `a`, `o` above its window, the index `i`, the block at `b`. -/
def Gh.At (k : Gh) (g : Nat → BitVec 64) (b : BitVec 64) (o : Nat) (a i : BitVec 64) : Prop :=
  g k.x = a ∧ g k.y = i ∧ g k.gs = BinOp.apply .sub .W64 a (BitVec.ofNat 64 o) ∧
    g k.gd = BinOp.apply .add .W64 b (BinOp.apply .mul .W64 i (BitVec.ofNat 64 8))

/-- **A leaf's edge** to a template: some ghosts for which its checks hold, with the values `Φ`; it writes the frame's
ranges `limF` and the windows' `lim`. -/
def EdgeTo (fx : Nat → Bool) (A B : Cut2) (S : SState) (limF lim : List (Nat × Nat × Nat))
    (Φ : ∀ [Kraken.Labels], Env → (Nat → BitVec 64) → Prop) : Prop :=
  FrLim limF ∧ ∃ σs, σFree fx σs = true ∧ edgeOk2 σs A B 13 S (limF ++ lim) = true ∧
    (A.dirty ++ limF).all (covered σs [] A B) = true ∧
    ∀ [Kraken.Labels] (E : Env), Φ E (gOf σs E)

/-- The leaf stores `m` cursors. -/
def Sto (S : SState) (m : Nat) : Prop :=
  ∀ j < m, ∀ x < 8, findWrite 14 (8 * j + x) S.mem = some (.load 13 (40 * j) 8, x)

instance (S : SState) (m : Nat) : Decidable (Sto S m) := by unfold Sto; infer_instance

/-- A template without windows. -/
def Plain (B : Cut2) : Prop :=
  B.rs = baseRs ∧ B.ro = baseRo ∧ B.aliases = [] ∧ B.bounds = spillAligned ++ []

/-- **One copy**: the ghosts of the streams' pointer and count and of the block; each loop's ghosts; the templates; the
leaves. -/
structure Cps where
  src : Nat
  cnt : Nat
  b : Nat
  v : Gh
  ve : Nat
  vr : Nat
  q : Gh
  qe : Nat
  ti : Nat
  o : Gh
  oj : Nat
  oe : Nat
  oi : Nat
  u : Gh
  M : Cut2
  mret : Nat
  mw : List (Nat × Nat × Nat)
  V : Cut2
  QE : Cut2
  Q : Cut2
  T : Cut2
  O : Cut2
  E : Cut2
  U : Cut2
  J : Cut2
  /-- The leaves at `malloc`'s return, in the walk's order. -/
  lm : List Leaf
  Sv0 : SState
  Sv1 : SState
  Sqe : SState
  Sq : SState
  St0 : SState
  St1 : SState
  So : SState
  Se0 : SState
  Se1 : SState
  Su : SState
  Su1 : SState
  /-- The count as `T`'s test reads it. -/
  cs : Sym
  /-- The order of the sums in a stream's address. -/
  far : Bool
  stops : List Nat

namespace Cps

variable (K : Cps)

/-- The rest of the count after `k` at a time, `k` itself for none. -/
abbrev restS (k m : Nat) : Sym :=
  .ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var K.cnt)) (.lit m)) (.lit 0)) (.lit k)
    (.bin .and .W32 (.un .trunc .W32 (.var K.cnt)) (.lit m))

/-- How many cursors are left to a multiple of four. -/
abbrev remS : Sym := .bin .and .W32 (.bin .sub .W32 K.cs (.var K.ti)) (.lit 3)

/-- A loop's test: its end is not the next index. -/
abbrev more (e n y : Nat) : SBool := .not (.cmp .eq .W64 (.var e) (.bin .add .W64 (.lit n) (.var y)))

/-- `E`'s value: the first of the loop by one, minus the count. -/
abbrev back : Sym := .bin .sub .W64 (.var K.oi) (.var K.cnt)

/-- The ghosts of a template with two windows at an edge: the source's address `a`, the index `i`. -/
abbrev gh (k : Gh) (o : Nat) (a i : Sym) : List (Nat × Sym) :=
  [(k.x, a), (k.y, i), (k.gs, .bin .sub .W64 a (.lit o)),
    (k.gd, .bin .add .W64 (.var K.b) (.bin .mul .W64 i (.lit 8)))]

/-- Stream `i`, `a` further. -/
def strS (a i : Nat) : Sym :=
  match K.far with
  | false => .bin .add .W64 (.lit a) (.bin .add .W64 (.var K.src)
      (.bin .mul .W64 (.bin .add .W64 (.var i) (.bin .mul .W64 (.var i) (.lit 4))) (.lit 8)))
  | true => .bin .add .W64 (.var K.src) (.bin .add .W64
      (.bin .mul .W64 (.bin .add .W64 (.var i) (.bin .mul .W64 (.var i) (.lit 4))) (.lit 8)) (.lit a))

/-- The ghosts of the loop by one: its base, its step, its index. -/
abbrev go (a s i : Sym) : List (Nat × Sym) :=
  [(K.o.x, a), (K.oj, s), (K.o.y, i), (K.o.gs, .bin .add .W64 a (.bin .mul .W64 s (.lit 8))),
    (K.o.gd, .bin .add .W64 (.var K.b) (.bin .mul .W64 i (.lit 8)))]

/-- The ghosts of the edges. -/
def σmv : List (Nat × Sym) := K.gh K.v 600 (.bin .add .W64 (.var K.src) (.lit 632)) (.lit 0) ++
  [(K.ve, .bin .sub .W64 (.var K.cnt) (K.restS 16 15)), (K.vr, K.restS 16 15)]
def σmt : List (Nat × Sym) := [(K.ti, .lit 0)]
def σvv : List (Nat × Sym) :=
  K.gh K.v 600 (.bin .add .W64 (.lit 640) (.var K.v.x)) (.bin .add .W64 (.lit 16) (.var K.v.y))
def σvt : List (Nat × Sym) := [(K.ti, .var K.ve)]
def σqe : List (Nat × Sym) :=
  K.gh K.q 120 (K.strS 152 K.ti) (.var K.ti) ++ [(K.qe, .bin .sub .W64 (.var K.cnt) (K.restS 4 3))]
def σqq : List (Nat × Sym) :=
  K.gh K.q 120 (.bin .add .W64 (.lit 160) (.var K.q.x)) (.bin .add .W64 (.lit 4) (.var K.q.y))
def σqt : List (Nat × Sym) := [(K.ti, .var K.qe)]
def σte : List (Nat × Sym) := [(K.oi, .var K.ti), (K.o.y, .var K.ti)]
def σto : List (Nat × Sym) := K.go (K.strS 32 K.ti) (.lit 0) (.var K.ti) ++
  [(K.oi, .var K.ti), (K.oe, .bin .add .W64 K.remS (.bin .mul .W64 K.remS (.lit 4)))]
def σoo : List (Nat × Sym) :=
  K.go (.var K.o.x) (.bin .add .W64 (.lit 5) (.var K.oj)) (.bin .add .W64 (.var K.o.y) (.lit 1))
def σoe : List (Nat × Sym) := [(K.o.y, .bin .add .W64 (.var K.o.y) (.lit 1))]
def σeu : List (Nat × Sym) := K.gh K.u 120 (K.strS 152 K.o.y) (.var K.o.y)
def σuu : List (Nat × Sym) :=
  K.gh K.u 120 (.bin .add .W64 (.lit 160) (.var K.u.x)) (.bin .add .W64 (.lit 4) (.var K.u.y))

/-- **A leaf at `malloc`'s return**: the call that ends the run without a block; the loop of sixteen, for 17 cursors or
more; the loop of four, for five or more; the last ones, for any count. -/
inductive MLeaf (fx : Nat → Bool) : Leaf → Prop
  | stop {cs : List (SBool × Bool)} {S : SState} (rdi : S.reg .rdi = some (.lit 8))
    (z : (.cmp .eq .W64 (.bin .and .W64 (.var K.b) (.var K.b)) (.lit 0), true) ∈ cs) :
    MLeaf fx ⟨cs, S, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" K.mret⟩
  | v {cs : List (SBool × Bool)} {S : SState}
    (nz : (.cmp .eq .W64 (.bin .and .W64 (.var K.b) (.var K.b)) (.lit 0), false) ∈ cs)
    (h17 : (.not (.cmp .ult .W64 (.var K.cnt) (.lit 17)), true) ∈ cs)
    (e : EdgeTo fx (K.M.withRet K.mret) K.V S K.mw [] fun E g ↦
      K.v.At g (E.vars K.b) 600 (BinOp.apply .add .W64 (E.vars K.src) (BitVec.ofNat 64 632)) (BitVec.ofNat 64 0) ∧
        g K.ve = BinOp.apply .sub .W64 (E.vars K.cnt) ((K.restS 16 15).eval E) ∧ g K.vr = (K.restS 16 15).eval E) :
    MLeaf fx ⟨cs, S, .at K.V.i⟩
  | qe {cs : List (SBool × Bool)} {S : SState}
    (nz : (.cmp .eq .W64 (.bin .and .W64 (.var K.b) (.var K.b)) (.lit 0), false) ∈ cs)
    (h5 : (.not (.cmp .ult .W64 (.var K.cnt) (.lit 5)), true) ∈ cs ∨ (.cmp .ult .W64 (.var K.cnt) (.lit 5), false) ∈ cs)
    (e : EdgeTo fx (K.M.withRet K.mret) K.QE S K.mw [] fun _ g ↦ g K.ti = BitVec.ofNat 64 0) :
    MLeaf fx ⟨cs, S, .at K.QE.i⟩
  | t {cs : List (SBool × Bool)} {S : SState}
    (nz : (.cmp .eq .W64 (.bin .and .W64 (.var K.b) (.var K.b)) (.lit 0), false) ∈ cs)
    (e : EdgeTo fx (K.M.withRet K.mret) K.T S K.mw [] fun _ g ↦ g K.ti = BitVec.ofNat 64 0) :
    MLeaf fx ⟨cs, S, .at K.T.i⟩

/-- **What the walks of the copy say.** -/
structure Ok (fx : Nat → Bool) : Prop where
  fsrc : fx K.src = true
  fcnt : fx K.cnt = true
  fb : fx K.b = true
  m0 : K.M.rs = baseRs
  mf : stFree none K.M.S = true
  /-- No walk starts where a path to the launch (2006) begins. -/
  off : ∀ A ∈ [K.E, K.M, K.O, K.Q, K.QE, K.T, K.U, K.V], A.i ∉ near2006
  v2 : W2 K.V K.v.gs 608 K.v.gd 128 600 K.v.x K.v.y K.b
  q2 : W2 K.Q K.q.gs 128 K.q.gd 32 120 K.q.x K.q.y K.b
  o2 : W2x K.O K.o.gs 8 K.o.gd 8 0 (.bin .add .W64 (.var K.o.x) (.bin .mul .W64 (.var K.oj) (.lit 8))) K.o.y K.b
  u2 : W2 K.U K.u.gs 128 K.u.gd 32 120 K.u.x K.u.y K.b
  qe0 : Plain K.QE
  t0 : Plain K.T
  e0 : Plain K.E
  j0 : Plain K.J
  hcs : K.cs = .un .trunc .W32 (.var K.cnt) ∨ K.cs = .var K.cnt
  wm : run code jt K.stops K.M.i K.M.S = some K.lm
  lm : ∀ l ∈ K.lm, K.MLeaf fx l
  wv : run code jt K.stops K.V.i K.V.S = some
    [⟨[(more K.ve 16 K.v.y, true)], K.Sv0, .at K.V.i⟩,
      ⟨[(.cmp .ult .W32 (.var K.vr) (.lit 5), true), (more K.ve 16 K.v.y, false)], K.Sv1, .at K.T.i⟩,
      ⟨[(.cmp .ult .W32 (.var K.vr) (.lit 5), false), (more K.ve 16 K.v.y, false)], K.Sv1, .at K.QE.i⟩]
  wqe : run code jt K.stops K.QE.i K.QE.S = some [⟨[], K.Sqe, .at K.Q.i⟩]
  wq : run code jt K.stops K.Q.i K.Q.S = some
    [⟨[(more K.qe 4 K.q.y, true)], K.Sq, .at K.Q.i⟩, ⟨[(more K.qe 4 K.q.y, false)], K.Sq, .at K.T.i⟩]
  wt : run code jt K.stops K.T.i K.T.S = some
    [⟨[(.cmp .eq .W32 K.remS (.lit 0), true)], K.St0, .at K.E.i⟩,
      ⟨[(.cmp .eq .W32 K.remS (.lit 0), false)], K.St1, .at K.O.i⟩]
  wo : run code jt K.stops K.O.i K.O.S = some
    [⟨[(more K.oe 5 K.oj, true)], K.So, .at K.O.i⟩, ⟨[(more K.oe 5 K.oj, false)], K.So, .at K.E.i⟩]
  we : run code jt K.stops K.E.i K.E.S = some
    [⟨[(.and (.not (.cmp .ult .W64 K.back (.lit 18446744073709551612)))
        (.not (.cmp .eq .W64 K.back (.lit 18446744073709551612))), true)], K.Se0, .at K.J.i⟩,
      ⟨[(.and (.not (.cmp .ult .W64 K.back (.lit 18446744073709551612)))
        (.not (.cmp .eq .W64 K.back (.lit 18446744073709551612))), false)], K.Se1, .at K.U.i⟩]
  wu : run code jt K.stops K.U.i K.U.S = some
    [⟨[(more K.cnt 4 K.u.y, true)], K.Su, .at K.U.i⟩, ⟨[(more K.cnt 4 K.u.y, false)], K.Su1, .at K.J.i⟩]
  sv0 : Sto K.Sv0 16
  sv1 : Sto K.Sv1 16
  sq : Sto K.Sq 4
  so : Sto K.So 1
  su : Sto K.Su 4
  su1 : Sto K.Su1 4
  evv : EdgeTo fx K.V K.V K.Sv0 [] [(14, 0, 8 * 16)] fun E g ↦
    K.v.At g (E.vars K.b) 600 (BinOp.apply .add .W64 (BitVec.ofNat 64 640) (E.vars K.v.x))
        (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.vars K.v.y)) ∧ g K.ve = E.vars K.ve ∧ g K.vr = E.vars K.vr
  evt : EdgeTo fx K.V K.T K.Sv1 [] [(14, 0, 8 * 16)] fun E g ↦ g K.ti = E.vars K.ve
  evq : EdgeTo fx K.V K.QE K.Sv1 [] [(14, 0, 8 * 16)] fun E g ↦ g K.ti = E.vars K.ve
  eqe : EdgeTo fx K.QE K.Q K.Sqe [] [] fun E g ↦
    K.q.At g (E.vars K.b) 120 ((K.strS 152 K.ti).eval E) (E.vars K.ti) ∧ g K.qe = BinOp.apply .sub .W64 (E.vars K.cnt) ((K.restS 4 3).eval E)
  eqq : EdgeTo fx K.Q K.Q K.Sq [] [(14, 0, 8 * 4)] fun E g ↦
    K.q.At g (E.vars K.b) 120 (BinOp.apply .add .W64 (BitVec.ofNat 64 160) (E.vars K.q.x))
        (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (E.vars K.q.y)) ∧ g K.qe = E.vars K.qe
  eqt : EdgeTo fx K.Q K.T K.Sq [] [(14, 0, 8 * 4)] fun E g ↦ g K.ti = E.vars K.qe
  ete : EdgeTo fx K.T K.E K.St0 [] [] fun E g ↦ g K.oi = E.vars K.ti ∧ g K.o.y = E.vars K.ti
  eto : EdgeTo fx K.T K.O K.St1 [] [] fun E g ↦
    (g K.o.x = (K.strS 32 K.ti).eval E ∧
      g K.o.y = E.vars K.ti ∧ g K.oj = BitVec.ofNat 64 0 ∧ g K.oi = E.vars K.ti ∧
      g K.oe = BinOp.apply .add .W64 (K.remS.eval E) (BinOp.apply .mul .W64 (K.remS.eval E) (BitVec.ofNat 64 4))) ∧
    g K.o.gs = BinOp.apply .add .W64 (g K.o.x) (BinOp.apply .mul .W64 (g K.oj) (BitVec.ofNat 64 8)) ∧
      g K.o.gd = BinOp.apply .add .W64 (E.vars K.b) (BinOp.apply .mul .W64 (g K.o.y) (BitVec.ofNat 64 8))
  eoo : EdgeTo fx K.O K.O K.So [] [(14, 0, 8 * 1)] fun E g ↦
    (g K.o.x = E.vars K.o.x ∧ g K.o.y = BinOp.apply .add .W64 (E.vars K.o.y) (BitVec.ofNat 64 1) ∧
      g K.oj = BinOp.apply .add .W64 (BitVec.ofNat 64 5) (E.vars K.oj) ∧ g K.oi = E.vars K.oi ∧ g K.oe = E.vars K.oe) ∧
    g K.o.gs = BinOp.apply .add .W64 (g K.o.x) (BinOp.apply .mul .W64 (g K.oj) (BitVec.ofNat 64 8)) ∧
      g K.o.gd = BinOp.apply .add .W64 (E.vars K.b) (BinOp.apply .mul .W64 (g K.o.y) (BitVec.ofNat 64 8))
  eoe : EdgeTo fx K.O K.E K.So [] [(14, 0, 8 * 1)] fun E g ↦
    g K.oi = E.vars K.oi ∧ g K.o.y = BinOp.apply .add .W64 (E.vars K.o.y) (BitVec.ofNat 64 1)
  eej : EdgeTo fx K.E K.J K.Se0 [] [] fun _ _ ↦ True
  eeu : EdgeTo fx K.E K.U K.Se1 [] [] fun E g ↦
    K.u.At g (E.vars K.b) 120 ((K.strS 152 K.o.y).eval E) (E.vars K.o.y)
  euu : EdgeTo fx K.U K.U K.Su [] [(14, 0, 8 * 4)] fun E g ↦
    K.u.At g (E.vars K.b) 120 (BinOp.apply .add .W64 (BitVec.ofNat 64 160) (E.vars K.u.x))
      (BinOp.apply .add .W64 (BitVec.ofNat 64 4) (E.vars K.u.y))
  euj : EdgeTo fx K.U K.J K.Su1 [] [(14, 0, 8 * 4)] fun _ _ ↦ True

/-! ## The facts at the templates, `i` cursors copied -/

abbrev PV (b sp : BitVec 64) (N i : Nat) (g : Nat → BitVec 64) : Prop :=
  (g K.ve = BitVec.ofNat 64 (N - rest 16 N) ∧ g K.vr = BitVec.ofNat 64 (rest 16 N)) ∧
    Lp K.v.gs K.v.gd 600 K.v.x K.v.y K.b b sp i g
abbrev PQ (b sp : BitVec 64) (N i : Nat) (g : Nat → BitVec 64) : Prop :=
  g K.qe = BitVec.ofNat 64 (N - rest 4 N) ∧ Lp K.q.gs K.q.gd 120 K.q.x K.q.y K.b b sp i g
/-- The loop by one, from cursor `f`, at its turn `j`. -/
abbrev PO (b sp : BitVec 64) (N f j : Nat) (g : Nat → BitVec 64) : Prop :=
  (g K.o.x = sp + BitVec.ofNat 64 (40 * f + 32) ∧ g K.o.y = BitVec.ofNat 64 (f + j) ∧ g K.oj = BitVec.ofNat 64 (5 * j) ∧
    g K.oi = BitVec.ofNat 64 f ∧ g K.oe = BitVec.ofNat 64 (5 * ((N - f) % 4))) ∧
    g K.o.gs = sp + BitVec.ofNat 64 (40 * (f + j) + 32) ∧ g K.o.gd = b + BitVec.ofNat 64 (8 * (f + j))
abbrev PE (f : Nat) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  g K.oi = BitVec.ofNat 64 f ∧ g K.o.y = BitVec.ofNat 64 i
abbrev PU (b sp : BitVec 64) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  Lp K.u.gs K.u.gd 120 K.u.x K.u.y K.b b sp i g

/-- **The start has the streams**, `N` at `sp`, and the block at `b`. -/
structure Str [Host] {fx : Nat → Bool} (X : Px fx) (b sp : BitVec 64) (N : Nat) : Prop where
  ptr : X.g0 K.src = sp
  cnt : X.g0 K.cnt = BitVec.ofNat 64 N
  blk : X.g0 K.b = b

end Cps

end

public section

/-! ## Values -/

section
variable [Host] {E : Env} {b sp : BitVec 64} {N i : Nat}

omit [Host] in
/-- The end of a loop of some at a time. -/
theorem sub_val {x y : BitVec 64} {n r : Nat} (hx : x = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (hr : r ≤ n)
    (hy : y = BitVec.ofNat 64 r) : BinOp.apply .sub .W64 x y = BitVec.ofNat 64 (n - r) := by
  have h1 : x.toNat = n := by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  apply BitVec.eq_of_toNat_eq
  rw [hy, sub_ofNat_toNat (h1.symm ▸ hr), h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem Cps.rest4_val {K : Cps} (h : E.vars K.cnt = BitVec.ofNat 64 N) (hN : N < 2 ^ 64) :
    (K.restS 4 3).eval E = BitVec.ofNat 64 (rest 4 N) := by
  have e : (E.vars K.cnt).toNat = N := by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  rw [← e]
  exact rest4_eval { E with vars := fun _ ↦ E.vars K.cnt }

theorem Cps.rest16_val {K : Cps} (h : E.vars K.cnt = BitVec.ofNat 64 N) (hN : N < 2 ^ 64) :
    (K.restS 16 15).eval E = BitVec.ofNat 64 (rest 16 N) := by
  have e : (E.vars K.cnt).toNat = N := by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  rw [← e]
  exact rest16_eval { E with vars := fun _ ↦ E.vars K.cnt }

/-- The cursors left to a multiple of four. -/
theorem Cps.rem_val {K : Cps} (hcs : K.cs = .un .trunc .W32 (.var K.cnt) ∨ K.cs = .var K.cnt)
    (h : E.vars K.cnt = BitVec.ofNat 64 N) (hi : E.vars K.ti = BitVec.ofNat 64 i) (hiN : i ≤ N) :
    K.remS.eval E = BitVec.ofNat 64 ((N - i) % 4) := by
  have hc : (K.cs.eval E).toNat % 2 ^ 32 = N % 2 ^ 32 := by
    rcases hcs with e | e <;> rw [e]
    · show (UnOp.apply .trunc .W32 (E.vars K.cnt)).toNat % 2 ^ 32 = _
      rw [h]
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
      omega
    · show (E.vars K.cnt).toNat % 2 ^ 32 = _
      rw [h, BitVec.toNat_ofNat]
      omega
  show BinOp.apply .and .W32 (BinOp.apply .sub .W32 (K.cs.eval E) (E.vars K.ti)) (BitVec.ofNat 64 3) = _
  rw [hi]
  generalize K.cs.eval E = x at hc ⊢
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Width.bits]
  rw [show 3 % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- A loop's test. -/
theorem more_cond {c : Bool} {e n y a k : Nat} (he : E.vars e = BitVec.ofNat 64 a) (hy : E.vars y = BitVec.ofNat 64 k)
    (ha : a < 2 ^ 64) (hk : k + n ≤ a) (h : (Cps.more e n y).eval E = c) : k + n = a ↔ c = false := by
  have e' : (Cps.more e n y).eval E = !decide (a = n + k) := by
    show (!CmpOp.apply .eq .W64 (E.vars e) (BinOp.apply .add .W64 (BitVec.ofNat 64 n) (E.vars y))) = _
    rw [he, hy, add_ofNat_apply, eq64 ha (by omega)]
  rw [← h, e', Bool.not_eq_false', decide_eq_true_eq, Nat.add_comm n, eq_comm]

/-- `E`'s test: fewer than four were left before the loop by one. -/
theorem Cps.back_cond {K : Cps} {c : Bool} {f : Nat} (h : E.vars K.cnt = BitVec.ofNat 64 N)
    (hf : E.vars K.oi = BitVec.ofNat 64 f)
    (hN : N < 2 ^ 64) (hfN : f < N) (hc : (SBool.and (.not (.cmp .ult .W64 K.back (.lit 18446744073709551612)))
      (.not (.cmp .eq .W64 K.back (.lit 18446744073709551612)))).eval E = c) : N - f < 4 ↔ c = true := by
  have e : (K.back.eval E).toNat = 2 ^ 64 - (N - f) := by
    show (BinOp.apply .sub .W64 (E.vars K.oi) (E.vars K.cnt)).toNat = _
    rw [h, hf, sub_apply64, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN,
      Nat.mod_eq_of_lt (Nat.lt_trans hfN hN)]
    omega
  subst hc
  simp only [SBool.eval, CmpOp.apply, low_W64, Bool.and_eq_true, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not,
    beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, e, Width.bits, show (Sym.lit 18446744073709551612).eval E =
      BitVec.ofNat 64 18446744073709551612 from rfl, BitVec.toNat_ofNat]
  omega

/-- Stream `i`'s address, as the code computes it. -/
theorem Cps.strS_val {K : Cps} (a : Nat) {y : Nat} (hp : E.vars K.src = sp) (he : E.vars y = BitVec.ofNat 64 i) :
    (K.strS a y).eval E = sp + BitVec.ofNat 64 (40 * i + a) := by
  unfold Cps.strS
  cases K.far
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BinOp.apply .add .W64 (E.vars K.src) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (E.vars y) (BinOp.apply .mul .W64 (E.vars y) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8))) = _
    rw [hp, he]
    exact off_stream _ _ _
  · show BinOp.apply .add .W64 (E.vars K.src) (BinOp.apply .add .W64 (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (E.vars y) (BinOp.apply .mul .W64 (E.vars y) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 a)) = _
    rw [hp, he, ← off_stream]
    simp only [add_apply]
    ac_rfl

omit [Host] in
/-- The block by its name. -/
theorem Gh.At.to {k : Gh} {g : Nat → BitVec 64} {o : Nat} {a i' b' : BitVec 64} (h : k.At g b' o a i') (e : b' = b) :
    k.At g b o a i' := e ▸ h

omit [Host] in
/-- The next streams' address. -/
theorem src_step {x : BitVec 64} {a n m : Nat} (h : x = sp + BitVec.ofNat 64 n) (e : n + a = m) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) x = sp + BitVec.ofNat 64 m := by
  rw [h, off_add, e]

omit [Host] in
/-- The next cursors' index. -/
theorem idx_step {x : BitVec 64} {a : Nat} (h : x = BitVec.ofNat 64 i) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) x = BitVec.ofNat 64 (i + a) := by
  rw [h, add_ofNat_apply, Nat.add_comm]

omit [Host] in
/-- The windows' ghosts from their values. -/
theorem Gh.At.lp {k : Gh} {g : Nat → BitVec 64} {o z : Nat} {a i' : BitVec 64} (h : k.At g b o a i') (hz : g z = b)
    (ha : a = sp + BitVec.ofNat 64 (40 * i + 32 + o)) (hi : i' = BitVec.ofNat 64 i) :
    Lp k.gs k.gd o k.x k.y z b sp i g := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  subst ha hi
  exact ⟨hz, h2, h1, h3.trans (off_sub _ _ _), h4.trans (off_word _ _)⟩

end

variable [Host] {fx : Nat → Bool} {X : Px fx} {K : Cps} {xb : List Region} {Q : (Nat → BitVec 64) → DataMem → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {A B : Cut2} {b sp : BitVec 64} {N i f j : Nat} {v : Nat → Nat}
  {P : (Nat → BitVec 64) → Prop} {gs ks gd kd o y z : Nat} {x : Sym} {S : SState} {limF lim : List (Nat × Nat × Nat)}
  {Φ : ∀ [Kraken.Labels], Env → (Nat → BitVec 64) → Prop} {R : MachineState → Prop}

/-! ## An edge's step -/

/-- **An edge into a template with two windows.** -/
theorem EdgeTo.next2 (he : EdgeTo fx A B S limF lim Φ) (hX : X.Ok) (C : Cp X b sp N v xb) (hA : X.At A xb Q g st)
    {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0) (hB : W2x B gs ks gd kd o x y z)
    (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (X.c.k + B.i))
    (hlim : ∀ q ∈ lim, ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions xb p) (hzf : fx z = true)
    (hzb : X.g0 z = b) (hF : Fill b v i st'.data.dmem) (p1 : 0 < ks) (p2 : 0 < kd) (hks : 40 * i + 32 + ks ≤ 40 * N)
    (hkd : 8 * i + kd ≤ 8 * N)
    (hG : ∀ g', Φ (A.envAt X.c.k g st.data) g' → g' z = b →
      (x.eval (B.envAt X.c.k g' st'.data) = sp + BitVec.ofNat 64 (40 * i + 32 + o) ∧ g' y = BitVec.ofNat 64 i ∧
        g' gs = sp + BitVec.ofNat 64 (40 * i + 32) ∧ g' gd = b + BitVec.ofNat 64 (8 * i)) ∧ P g') :
    ∃ g', X.At B xb (CpQ b v i P) g' st' := by
  obtain ⟨h0, σs, h1, h2, h3, h4⟩ := he
  have hz : gOf σs (A.envAt X.c.k g st.data) z = b :=
    (gSame_gOf (E := A.envAt X.c.k g st.data) hA.p.1 h1 (fun _ ↦ rfl) z hzf).trans hzb
  obtain ⟨⟨e1, e2, e3, e4⟩, hP⟩ := hG _ (h4 _) hz
  exact ⟨_, C.nextx hX hA hA0 hB hm hpc h1 h2 h3 h0 (fun q hq ↦ (List.mem_append.mp hq).imp_right (hlim q)) e1 hz
    e2 e3 e4 hF hP p1 p2 hks hkd⟩

/-- **An edge into a template without windows.** -/
theorem EdgeTo.next0 (he : EdgeTo fx A B S limF lim Φ) (hX : X.Ok) (hA : X.At A xb Q g st)
    {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0) (hB : Plain B)
    (hm : Match (A.envAt X.c.k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (X.c.k + B.i))
    (hlim : ∀ q ∈ lim, ∀ p, InLim (A.envAt X.c.k g st.data) [q] p → InRegions xb p)
    (hF : Fill b v i st'.data.dmem) (hG : ∀ g', Φ (A.envAt X.c.k g st.data) g' → P g') :
    ∃ g', X.At B xb (CpQ b v i P) g' st' := by
  obtain ⟨h0, σs, h1, h2, h3, h4⟩ := he
  obtain ⟨b1, b2, b3, b4⟩ := hB
  exact ⟨_, Px.next0 hX hA hA0 b1 b2 b3 b4 (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc h1 h2 h3
    h0 (fun q hq ↦ (List.mem_append.mp hq).imp_right (hlim q)) fun _ _ _ _ ↦ ⟨hF, hG _ (h4 _)⟩⟩

omit [Host] in
theorem EdgeTo.writes (he : EdgeTo fx A B S limF lim Φ) : writesWithin S (limF ++ lim) = true := by
  obtain ⟨-, σs, -, h2, -⟩ := he
  exact edgeOk2_writes h2

omit [Host] in
/-- An edge from its checks and values. -/
theorem EdgeTo.of (σs : List (Nat × Sym)) (h : FrLim limF ∧ σFree fx σs = true ∧
    edgeOk2 σs A B 13 S (limF ++ lim) = true ∧ (A.dirty ++ limF).all (covered σs [] A B) = true)
    (hv : ∀ [Kraken.Labels] (E : Env), Φ E (gOf σs E)) : EdgeTo fx A B S limF lim Φ :=
  ⟨h.1, σs, h.2.1, h.2.2.1, h.2.2.2, hv⟩

namespace Cps

variable (hK : K.Ok fx) (hX : X.Ok) (C : Cp X b sp N v xb) (hs : K.Str X b sp N)
include hK hX C hs

/-! ## The last ones, by four and by one -/

theorem u_step (hi : i + 4 ≤ N) (hA : X.At K.U xb (CpQ b v i (K.PU b sp i)) g st)
    (kN : i + 4 ≠ N → ∀ g' st', X.At K.U xb (CpQ b v (i + 4) (K.PU b sp (i + 4))) g' st' →
      Eventually (step1 Host.exe) R st') (hnx : i + 4 ≠ N → i + 8 ≤ N)
    (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, -, -, G⟩ := hA.p
  have hN : g K.cnt = BitVec.ofNat 64 N := (hgs _ hK.fcnt).trans hs.cnt
  have h64 := C.n64 hX
  have hcopy := fun {T : SState} {st' : MachineState} (hT : Sto T 4) (hw : writesWithin T [(14, 0, 8 * 4)] = true)
      (hm : Match (K.U.envAt X.c.k g st.data) T st'.data) ↦
    C.copy (m := 4) hX hK.u2 hA G hi (Nat.le_refl _) hm hw hT
  refine At2.walkB (hi := hK.off _ (by simp)) hX.placed hA hK.wu ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := mt (more_cond (E := K.U.envAt X.c.k g st.data) hN G.idx h64 hi hc.1).1 nofun
    have h8 := hnx hne
    obtain ⟨hF, hl⟩ := hcopy hK.su hK.euu.writes hm
    obtain ⟨g', h'⟩ := hK.euu.next2 hX C hA hK.u2.rs hK.u2 (P := K.PU b sp (i + 4)) hm hpc hl hK.fb hs.blk hF (by decide)
      (by decide) (by omega) (by omega) fun g' h hz ↦ by
        have L := (h.to G.blk).lp (sp := sp) (i := i + 4) hz (src_step G.src (by omega)) (idx_step G.idx)
        exact ⟨⟨L.src, L.idx, L.w13, L.w14⟩, L⟩
    exact kN hne g' st' h'
  · have he := (more_cond (E := K.U.envAt X.c.k g st.data) hN G.idx h64 hi hc.1).2 rfl
    obtain ⟨hF, hl⟩ := hcopy hK.su1 hK.euj.writes hm
    obtain ⟨g', h'⟩ := hK.euj.next0 hX hA hK.u2.rs hK.j0 (P := fun _ ↦ True) hm hpc hl (he ▸ hF) fun _ _ ↦ trivial
    exact kJ g' st' h'

theorem u_walk (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (m i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + 4 * (m + 1) = N →
      X.At K.U xb (CpQ b v i (K.PU b sp i)) g st → Eventually (step1 Host.exe) R st := by
  intro m
  induction m with
  | zero => exact fun i g st hi hA ↦ u_step hK hX C hs (by omega) hA (fun h ↦ absurd (by omega) h) (by omega) kJ
  | succ m ih =>
    exact fun i g st hi hA ↦ u_step hK hX C hs (by omega) hA (fun _ g' st' ↦ ih (i + 4) g' st' (by omega)) (by omega) kJ

/-- **After the loop by one**: the end, or the loop by four. -/
theorem e_walk (hf : f < N) (hA : X.At K.E xb (CpQ b v (f + (N - f) % 4) (K.PE f (f + (N - f) % 4))) g st)
    (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, -, hF, h1, h2⟩ := hA.p
  have hN : g K.cnt = BitVec.ofNat 64 N := (hgs _ hK.fcnt).trans hs.cnt
  have hE0 : K.E.rs = baseRs ++ [] := by rw [hK.e0.1, List.append_nil]
  have hdm : ∀ {T : SState} {st' : MachineState}, writesWithin T [] = true →
      Match (K.E.envAt X.c.k g st.data) T st'.data → ∀ i, Fill b v i st.data.dmem → Fill b v i st'.data.dmem :=
    fun hw hm i hF j hj ↦ (hF j hj).of_agree fun x _ ↦
      hm.sameOutside_within hA.wf hw _ fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
  refine At2.walkB (hi := hK.off _ (by simp)) hX.placed hA hK.we ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hlt := (back_cond (E := K.E.envAt X.c.k g st.data) hN h1 (C.n64 hX) hf hc.1).2 rfl
    obtain ⟨g', h'⟩ := hK.eej.next0 hX hA hE0 hK.j0 (P := fun _ ↦ True) hm hpc (fun q hq ↦ absurd hq List.not_mem_nil)
      (hdm hK.eej.writes hm N ((show f + (N - f) % 4 = N by omega) ▸ hF)) fun _ _ ↦ trivial
    exact kJ g' st' h'
  · have hge := mt (back_cond (E := K.E.envAt X.c.k g st.data) hN h1 (C.n64 hX) hf hc.1).1 nofun
    obtain ⟨g', h'⟩ := hK.eeu.next2 hX C hA hE0 hK.u2 (P := K.PU b sp (f + (N - f) % 4)) hm hpc
      (fun q hq ↦ absurd hq List.not_mem_nil) hK.fb hs.blk (hdm hK.eeu.writes hm _ hF) (by decide) (by decide)
      (by omega) (by omega) fun g' h hz ↦ by
        have L := (h.to ((hgs _ hK.fb).trans hs.blk)).lp (sp := sp) (i := f + (N - f) % 4) hz
          (strS_val (E := K.E.envAt X.c.k g st.data) 152 ((hgs _ hK.fsrc).trans hs.ptr) h2) h2
        exact ⟨⟨L.src, L.idx, L.w13, L.w14⟩, L⟩
    exact u_walk hK hX C hs kJ ((N - (f + (N - f) % 4)) / 4 - 1) _ g' st' (by omega) h'

theorem o_step (hf : f < N) (hj : j < (N - f) % 4) (hA : X.At K.O xb (CpQ b v (f + j) (K.PO b sp N f j)) g st)
    (kN : j + 1 < (N - f) % 4 → ∀ g' st', X.At K.O xb (CpQ b v (f + (j + 1)) (K.PO b sp N f (j + 1))) g' st' →
      Eventually (step1 Host.exe) R st')
    (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, -, -, ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩ := hA.p
  have hb : g K.b = b := (hgs _ hK.fb).trans hs.blk
  have hcopy := fun {st' : MachineState} (hm : Match (K.O.envAt X.c.k g st.data) K.So st'.data) ↦
    C.copyx (m := 1) hX hK.o2.rs hA h6 h7 (by omega) (Nat.le_refl _) hm hK.eoo.writes hK.so
  have e2 : BinOp.apply .add .W64 (g K.o.y) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (f + (j + 1)) := by
    rw [h2, add_ofNat_apply, Nat.add_assoc]
  have e3 : BinOp.apply .add .W64 (BitVec.ofNat 64 5) (g K.oj) = BitVec.ofNat 64 (5 * (j + 1)) := by
    rw [h3, add_ofNat_apply]
    exact congrArg _ (by omega)
  have key := fun {c : Bool} (hc : (more K.oe 5 K.oj).eval (K.O.envAt X.c.k g st.data) = c) ↦
    more_cond (E := K.O.envAt X.c.k g st.data) h5 h3 (by omega) (by omega) hc
  refine At2.walkB (hi := hK.off _ (by simp)) hX.placed hA hK.wo ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := mt (key hc.1).1 nofun
    obtain ⟨hF, hl⟩ := hcopy hm
    obtain ⟨g', h'⟩ := hK.eoo.next2 hX C hA hK.o2.rs hK.o2 (i := f + (j + 1)) (P := K.PO b sp N f (j + 1)) hm hpc hl hK.fb
      hs.blk hF (by decide) (by decide) (by omega) (by omega) fun g' ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ _ ↦ by
        have b1 := a1.trans h1
        have b2 := a2.trans e2
        have b3 := a3.trans e3
        have b6 : BinOp.apply .add .W64 (g' K.o.x) (BinOp.apply .mul .W64 (g' K.oj) (BitVec.ofNat 64 8)) =
            sp + BitVec.ofNat 64 (40 * (f + (j + 1)) + 32) := by
          rw [b1, b3, off_word, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
        have b7 : g' K.o.gd = b + BitVec.ofNat 64 (8 * (f + (j + 1))) := by
          rw [a7, b2, off_word]
          exact congrArg (· + _) hb
        exact ⟨⟨b6, b2, a6.trans b6, b7⟩, ⟨b1, b2, b3, a4.trans h4, a5.trans h5⟩, a6.trans b6, b7⟩
    exact kN (by omega) g' st' h'
  · have he := (key hc.1).2 rfl
    have hj' : j + 1 = (N - f) % 4 := by omega
    obtain ⟨hF, hl⟩ := hcopy hm
    obtain ⟨g', h'⟩ := hK.eoe.next0 hX hA hK.o2.rs hK.e0 (i := f + (N - f) % 4) (P := K.PE f (f + (N - f) % 4)) hm
      hpc hl (by rw [← hj', ← Nat.add_assoc]; exact hF)
      fun g' ⟨a1, a2⟩ ↦ ⟨a1.trans h4, a2.trans (e2.trans (congrArg (fun k ↦ BitVec.ofNat 64 (f + k)) hj'))⟩
    exact e_walk hK hX C hs hf h' kJ

theorem o_walk (hf : f < N)
    (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (m j : Nat) (g : Nat → BitVec 64) (st : MachineState), j + (m + 1) = (N - f) % 4 →
      X.At K.O xb (CpQ b v (f + j) (K.PO b sp N f j)) g st → Eventually (step1 Host.exe) R st := by
  intro m
  induction m with
  | zero => exact fun j g st hj hA ↦ o_step hK hX C hs hf (by omega) hA (fun h ↦ absurd h (by omega)) kJ
  | succ m ih =>
    exact fun j g st hj hA ↦ o_step hK hX C hs hf (by omega) hA (fun _ g' st' ↦ ih (j + 1) g' st' (by omega)) kJ

/-- **The last cursors**, from cursor `f`. -/
theorem t_walk (hf : f < N) (hA : X.At K.T xb (CpQ b v f fun g ↦ g K.ti = BitVec.ofNat 64 f) g st)
    (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, -, hF, h1⟩ := hA.p
  have hN : g K.cnt = BitVec.ofNat 64 N := (hgs _ hK.fcnt).trans hs.cnt
  have hb : g K.b = b := (hgs _ hK.fb).trans hs.blk
  have hr := rem_val (E := K.T.envAt X.c.k g st.data) hK.hcs hN h1 (Nat.le_of_lt hf)
  have hT0 : K.T.rs = baseRs ++ [] := by rw [hK.t0.1, List.append_nil]
  have hdm : ∀ {T : SState} {st' : MachineState}, writesWithin T [] = true →
      Match (K.T.envAt X.c.k g st.data) T st'.data → Fill b v f st'.data.dmem :=
    fun hw hm j hj ↦ (hF j hj).of_agree fun x _ ↦
      hm.sameOutside_within hA.wf hw _ fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
  have key : ∀ {c : Bool}, (SBool.cmp .eq .W32 K.remS (.lit 0)).eval (K.T.envAt X.c.k g st.data) = c →
      ((N - f) % 4 = 0 ↔ c = true) := fun {c} hc ↦ by
    have e : (SBool.cmp .eq .W32 K.remS (.lit 0)).eval (K.T.envAt X.c.k g st.data) = decide ((N - f) % 4 = 0) := by
      show CmpOp.apply .eq .W32 (K.remS.eval (K.T.envAt X.c.k g st.data)) (BitVec.ofNat 64 0) = _
      rw [hr, eq32_apply (by omega) (by decide)]
    rw [← hc, e, decide_eq_true_eq]
  refine At2.walkB (hi := hK.off _ (by simp)) hX.placed hA hK.wt ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := (key hc.1).2 rfl
    have hf0 : f + (N - f) % 4 = f := by rw [h0, Nat.add_zero]
    obtain ⟨g', h'⟩ := hK.ete.next0 hX hA hT0 hK.e0 (i := f + (N - f) % 4) (P := K.PE f (f + (N - f) % 4)) hm hpc
      (fun q hq ↦ absurd hq List.not_mem_nil) (hf0.symm ▸ hdm hK.ete.writes hm)
      fun g' ⟨a1, a2⟩ ↦ ⟨a1.trans h1, hf0.symm ▸ a2.trans h1⟩
    exact e_walk hK hX C hs hf h' kJ
  · have h0 : (N - f) % 4 ≠ 0 := mt (key hc.1).1 nofun
    obtain ⟨g', h'⟩ := hK.eto.next2 hX C hA hT0 hK.o2 (i := f + 0) (P := K.PO b sp N f 0) hm hpc
      (fun q hq ↦ absurd hq List.not_mem_nil) hK.fb hs.blk (hdm hK.eto.writes hm) (by decide) (by decide)
      (by omega) (by omega) fun g' ⟨⟨a1, a2, a3, a4, a5⟩, a6, a7⟩ _ ↦ by
        have b1 := a1.trans (strS_val (E := K.T.envAt X.c.k g st.data) 32 ((hgs _ hK.fsrc).trans hs.ptr) h1)
        have b2 := a2.trans h1
        have b6 : BinOp.apply .add .W64 (g' K.o.x) (BinOp.apply .mul .W64 (g' K.oj) (BitVec.ofNat 64 8)) =
            sp + BitVec.ofNat 64 (40 * (f + 0) + 32) := by
          rw [b1, a3, off_word, BitVec.add_assoc, ← BitVec.ofNat_add]
          exact congrArg (sp + BitVec.ofNat 64 ·) (by omega)
        have b7 : g' K.o.gd = b + BitVec.ofNat 64 (8 * (f + 0)) := by
          rw [a7, b2, off_word]
          exact congrArg (· + _) hb
        have b5 : g' K.oe = BitVec.ofNat 64 (5 * ((N - f) % 4)) := by
          rw [a5, hr, mul_apply, add_ofNat_apply]
          exact congrArg _ (by omega)
        exact ⟨⟨b6, b2, a6.trans b6, b7⟩, ⟨b1, b2, a3, a4.trans h1, b5⟩, a6.trans b6, b7⟩
    exact o_walk hK hX C hs hf kJ ((N - f) % 4 - 1) 0 g' st' (by omega) h'

/-! ## Four at a time -/

theorem q_step (hi : i + 4 ≤ N - rest 4 N) (hr : 1 ≤ rest 4 N ∧ rest 4 N ≤ N)
    (hnx : i + 4 ≠ N - rest 4 N → i + 8 ≤ N) (hA : X.At K.Q xb (CpQ b v i (K.PQ b sp N i)) g st)
    (kN : i + 4 ≠ N - rest 4 N → ∀ g' st', X.At K.Q xb (CpQ b v (i + 4) (K.PQ b sp N (i + 4))) g' st' →
      Eventually (step1 Host.exe) R st')
    (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, -, -, h1, G⟩ := hA.p
  have h64 : N - rest 4 N < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (C.n64 hX)
  have hcopy := fun {st' : MachineState} (hm : Match (K.Q.envAt X.c.k g st.data) K.Sq st'.data) ↦
    C.copy (m := 4) hX hK.q2 hA G (by omega) (Nat.le_refl _) hm hK.eqq.writes hK.sq
  refine At2.walkB (hi := hK.off _ (by simp)) hX.placed hA hK.wq ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := mt (more_cond (E := K.Q.envAt X.c.k g st.data) h1 G.idx h64 hi hc.1).1 nofun
    have h8 := hnx hne
    obtain ⟨hF, hl⟩ := hcopy hm
    obtain ⟨g', h'⟩ := hK.eqq.next2 hX C hA hK.q2.rs hK.q2 (P := K.PQ b sp N (i + 4)) hm hpc hl hK.fb hs.blk hF
      (by decide) (by decide) (by omega) (by omega) fun g' ⟨h, he⟩ hz ↦ by
        have L := (h.to G.blk).lp (sp := sp) (i := i + 4) hz (src_step G.src (by omega)) (idx_step G.idx)
        exact ⟨⟨L.src, L.idx, L.w13, L.w14⟩, he.trans h1, L⟩
    exact kN hne g' st' h'
  · have he := (more_cond (E := K.Q.envAt X.c.k g st.data) h1 G.idx h64 hi hc.1).2 rfl
    obtain ⟨hF, hl⟩ := hcopy hm
    obtain ⟨g', h'⟩ := hK.eqt.next0 hX hA hK.q2.rs hK.t0 (P := fun g ↦ g K.ti = BitVec.ofNat 64 (i + 4)) hm hpc hl hF
      fun g' h ↦ h.trans (he ▸ h1)
    exact t_walk hK hX C hs (by omega) h' kJ

theorem q_walk (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (m i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + 4 * (m + 1) = N - rest 4 N →
      X.At K.Q xb (CpQ b v i (K.PQ b sp N i)) g st → Eventually (step1 Host.exe) R st := by
  have hr := rest4_spec C.pos
  intro m
  induction m with
  | zero =>
    exact fun i g st hi hA ↦ q_step hK hX C hs (by omega) ⟨hr.1, hr.2.2.1⟩ (by omega) hA (fun h ↦ absurd (by omega) h) kJ
  | succ m ih =>
    exact fun i g st hi hA ↦ q_step hK hX C hs (by omega) ⟨hr.1, hr.2.2.1⟩ (by omega) hA
      (fun _ g' st' ↦ ih (i + 4) g' st' (by omega)) kJ

/-- **The fours from cursor `i`**, more than four being left. -/
theorem qe_walk (hi : i + 5 ≤ N) (h4 : (N - rest 4 N - i) % 4 = 0)
    (hA : X.At K.QE xb (CpQ b v i fun g ↦ g K.ti = BitVec.ofNat 64 i) g st)
    (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hgs, -, -, hF, h1⟩ := hA.p
  have hN : g K.cnt = BitVec.ofNat 64 N := (hgs _ hK.fcnt).trans hs.cnt
  have h64 := C.n64 hX
  have hr := rest4_spec C.pos
  refine At2.walkB (hi := hK.off _ (by simp)) hX.placed hA hK.wqe ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨g', h'⟩ := hK.eqe.next2 hX C hA (ws0 := []) (by rw [hK.qe0.1, List.append_nil]) hK.q2 (P := K.PQ b sp N i) hm hpc
    (fun q hq ↦ absurd hq List.not_mem_nil) hK.fb hs.blk
    (fun j hj ↦ (hF j hj).of_agree fun x _ ↦ hm.sameOutside_within hA.wf hK.eqe.writes _
      fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) (by decide) (by decide) (by omega) (by omega) fun g' ⟨h, he⟩ hz ↦ by
      have L := (h.to ((hgs _ hK.fb).trans hs.blk)).lp (sp := sp) (i := i) hz
        (strS_val (E := K.QE.envAt X.c.k g st.data) 152 ((hgs _ hK.fsrc).trans hs.ptr) h1) h1
      exact ⟨⟨L.src, L.idx, L.w13, L.w14⟩,
        he.trans (sub_val hN h64 hr.2.2.1 (rest4_val (E := K.QE.envAt X.c.k g st.data) hN h64)), L⟩
  exact q_walk hK hX C hs kJ ((N - rest 4 N - i) / 4 - 1) i g' st' (by omega) h'

/-! ## Sixteen at a time -/

theorem v_step (hi : i + 16 ≤ N - rest 16 N) (hr : 1 ≤ rest 16 N ∧ rest 16 N ≤ 16 ∧ rest 16 N ≤ N)
    (hnx : i + 16 ≠ N - rest 16 N → i + 32 ≤ N) (hA : X.At K.V xb (CpQ b v i (K.PV b sp N i)) g st)
    (kN : i + 16 ≠ N - rest 16 N → ∀ g' st', X.At K.V xb (CpQ b v (i + 16) (K.PV b sp N (i + 16))) g' st' →
      Eventually (step1 Host.exe) R st')
    (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, -, -, ⟨h1, h2⟩, G⟩ := hA.p
  have h64 : N - rest 16 N < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (C.n64 hX)
  have hcopy := fun {T : SState} {st' : MachineState} (hT : Sto T 16) (hw : writesWithin T [(14, 0, 8 * 16)] = true)
      (hm : Match (K.V.envAt X.c.k g st.data) T st'.data) ↦
    C.copy (m := 16) hX hK.v2 hA G (by omega) (Nat.le_refl _) hm hw hT
  refine At2.walkB (hi := hK.off _ (by simp)) hX.placed hA hK.wv ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have hne := mt (more_cond (E := K.V.envAt X.c.k g st.data) h1 G.idx h64 hi hc.1).1 nofun
    have h8 := hnx hne
    obtain ⟨hF, hl⟩ := hcopy hK.sv0 hK.evv.writes hm
    obtain ⟨g', h'⟩ := hK.evv.next2 hX C hA hK.v2.rs hK.v2 (P := K.PV b sp N (i + 16)) hm hpc hl hK.fb hs.blk hF
      (by decide) (by decide) (by omega) (by omega) fun g' ⟨h, he1, he2⟩ hz ↦ by
        have L := (h.to G.blk).lp (sp := sp) (i := i + 16) hz (src_step G.src (by omega)) (idx_step G.idx)
        exact ⟨⟨L.src, L.idx, L.w13, L.w14⟩, ⟨he1.trans h1, he2.trans h2⟩, L⟩
    exact kN hne g' st' h'
  · have he := (more_cond (E := K.V.envAt X.c.k g st.data) h1 G.idx h64 hi hc.2.1).2 rfl
    obtain ⟨hF, hl⟩ := hcopy hK.sv1 hK.evt.writes hm
    obtain ⟨g', h'⟩ := hK.evt.next0 hX hA hK.v2.rs hK.t0 (P := fun g ↦ g K.ti = BitVec.ofNat 64 (i + 16)) hm hpc hl hF
      fun g' h ↦ h.trans (he ▸ h1)
    exact t_walk hK hX C hs (by omega) h' kJ
  · have he := (more_cond (E := K.V.envAt X.c.k g st.data) h1 G.idx h64 hi hc.2.1).2 rfl
    have h5 : 5 ≤ rest 16 N := by
      have h : (CmpOp.apply .ult .W32 (g K.vr) (BitVec.ofNat 64 5)) = false := hc.1
      rw [h2] at h
      simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        decide_eq_false_iff_not] at h
      omega
    have hr4 := rest4_spec C.pos
    have hr16 := rest16_spec C.pos
    obtain ⟨hF, hl⟩ := hcopy hK.sv1 hK.evq.writes hm
    obtain ⟨g', h'⟩ := hK.evq.next0 hX hA hK.v2.rs hK.qe0 (P := fun g ↦ g K.ti = BitVec.ofNat 64 (i + 16)) hm hpc hl hF
      fun g' h ↦ h.trans (he ▸ h1)
    exact qe_walk hK hX C hs (by omega) (by omega) h' kJ

theorem v_walk (kJ : ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    ∀ (m i : Nat) (g : Nat → BitVec 64) (st : MachineState), i + 16 * (m + 1) = N - rest 16 N →
      X.At K.V xb (CpQ b v i (K.PV b sp N i)) g st → Eventually (step1 Host.exe) R st := by
  have hr := rest16_spec C.pos
  have hr' : 1 ≤ rest 16 N ∧ rest 16 N ≤ 16 ∧ rest 16 N ≤ N := ⟨hr.1, hr.2.1, hr.2.2.1⟩
  intro m
  induction m with
  | zero => exact fun i g st hi hA ↦ v_step hK hX C hs (by omega) hr' (by omega) hA (fun h ↦ absurd (by omega) h) kJ
  | succ m ih =>
    exact fun i g st hi hA ↦ v_step hK hX C hs (by omega) hr' (by omega) hA
      (fun _ g' st' ↦ ih (i + 16) g' st' (by omega)) kJ

omit C

/-- **The copy**: from `malloc`'s return to `J`; the run stops without a block. -/
theorem copy_walk (hR : ∀ st', AllocAbort st' → R st') (hcause : b = 0#64 → Host.refuses) (C : b ≠ 0#64 → Cp X b sp N v xb) (hA : X.At K.M xb Q g st)
    (kJ : b ≠ 0#64 → ∀ g' st', X.At K.J xb (CpQ b v N fun _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hA' := At2.withRet hA hK.mf K.mret
  have hgs := hA.p.1
  have hM0 : (K.M.withRet K.mret).rs = baseRs ++ [] := by rw [List.append_nil]; exact hK.m0
  have hsp : g K.src = sp := (hgs _ hK.fsrc).trans hs.ptr
  have hN : g K.cnt = BitVec.ofNat 64 N := (hgs _ hK.fcnt).trans hs.cnt
  have hb : g K.b = b := (hgs _ hK.fb).trans hs.blk
  have hnz : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var K.b) (.var K.b)) (.lit 0)).eval
      ((K.M.withRet K.mret).envAt X.c.k g st.data) = c → c = false → b ≠ 0#64 := fun hc hf h0 ↦
    absurd ((cond_nz hc).1 (hb.trans h0)) (by rw [hf]; decide)
  have hge : ∀ {k : Nat} {c : Bool}, N < 2 ^ 64 → k < 2 ^ 64 → (SBool.not (.cmp .ult .W64 (.var K.cnt) (.lit k))).eval
      ((K.M.withRet K.mret).envAt X.c.k g st.data) = c → (k ≤ N ↔ c = true) := fun h64 hk hc ↦ by
    have h := cond_ge (E := (K.M.withRet K.mret).envAt X.c.k g st.data) (x := .var K.cnt) hk hc
    have e : ((Sym.var K.cnt).eval ((K.M.withRet K.mret).envAt X.c.k g st.data)).toNat = N := by
      show (g K.cnt).toNat = N
      rw [hN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
    rwa [e] at h
  refine At2.walkRetB (hi := hK.off _ (by simp)) hX.placed hA hK.mf hK.wm K.mret (allOf_of_forall fun l hl _ ↦ ?_)
    (allOf_of_forall fun l hl st' ⟨hm, hc, hpc⟩ ↦ ?_)
  · cases hK.lm l hl with
    | stop _ => rfl
    | _ => trivial
  cases hK.lm l hl with
  | stop rdi z =>
    refine .done _ (hR _ (.of_raw hpc.1 ?_ (hcause (hb.symm.trans ((cond_nz (mem_of_allOf hc z)).2 rfl)))))
    rw [show reg st'.data .rdi = _ from hm.regs .rdi _ rdi]
    exact show (BitVec.ofNat 64 8 : BitVec 64) ≠ 0 by decide
  | v nz h17 e =>
    have h0 := hnz (mem_of_allOf hc nz) rfl
    have C := C h0
    have h64 := C.n64 hX
    have h17 := (hge h64 (by decide) (mem_of_allOf hc h17)).2 rfl
    have hr := rest16_spec C.pos
    have er := rest16_val (K := K) (E := (K.M.withRet K.mret).envAt X.c.k g st.data) hN h64
    obtain ⟨g', h'⟩ := e.next2 hX C hA' hM0 hK.v2 (i := 0) (P := K.PV b sp N 0) hm hpc
      (fun q hq ↦ absurd hq List.not_mem_nil) hK.fb hs.blk Fill.zero (by decide) (by decide) (by omega) (by omega)
      fun g' ⟨h, h1, h2⟩ hz ↦ by
        have L := (h.to hb).lp (sp := sp) (i := 0) hz
          ((congrArg (BinOp.apply .add .W64 · _) hsp).trans (add_apply _ _)) rfl
        exact ⟨⟨L.src, L.idx, L.w13, L.w14⟩, ⟨h1.trans (sub_val hN h64 hr.2.2.1 er), h2.trans er⟩, L⟩
    exact v_walk hK hX C hs (kJ h0) ((N - rest 16 N) / 16 - 1) 0 g' st' (by omega) h'
  | qe nz h5 e =>
    have h0 := hnz (mem_of_allOf hc nz) rfl
    have C := C h0
    have h5 : 5 ≤ N := h5.elim (fun h ↦ (hge (C.n64 hX) (by decide) (mem_of_allOf hc h)).2 rfl) fun h ↦
      (hge (C.n64 hX) (by decide) (congrArg (!·) (mem_of_allOf hc h))).2 rfl
    have hr := rest4_spec C.pos
    obtain ⟨g', h'⟩ := e.next0 hX hA' hM0 hK.qe0 (b := b) (v := v) (i := 0) (P := fun g ↦ g K.ti = BitVec.ofNat 64 0)
      hm hpc (fun q hq ↦ absurd hq List.not_mem_nil) Fill.zero fun _ h ↦ h
    exact qe_walk hK hX C hs (by omega) (by omega) h' (kJ h0)
  | t nz e =>
    have h0 := hnz (mem_of_allOf hc nz) rfl
    have C := C h0
    obtain ⟨g', h'⟩ := e.next0 hX hA' hM0 hK.t0 (b := b) (v := v) (i := 0) (P := fun g ↦ g K.ti = BitVec.ofNat 64 0)
      hm hpc (fun q hq ↦ absurd hq List.not_mem_nil) Fill.zero fun _ h ↦ h
    exact t_walk hK hX C hs C.pos h' (kJ h0)

end Cps

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
