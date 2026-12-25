module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.State

/-!
# The small sort's insertions

A half of `cur`, the `m` entries from entry `o`, is sorted into the scratch's entries from `o`, one entry at a time.
The two halves' code differs only in registers: `HalfC` is what differs (the cuts' directives and registers, the
exit cut, the ghosts of the half's start in the slice and in the scratch and of its length, the walks' states),
`HalfC.Ok` the walks and the checks on their states; `ins_run` is proved once.

- `PI i`, at the outer loop's cut: the scratch holds the half's first `i` positions sorted.
- `PH i j`, at the inner loop's cuts: entry `i` is out, its hole at `j`; the entry before the hole is above it.
- `ins_run`: from `PI i` to the exit cut with the half sorted.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure04
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base Hv)

set_option Elab.async false

@[expose] public section

/-! ## The code of a half's insertion -/

/-- The next entry is the last. -/
def cntC (lj : Nat) : SBool := .cmp .eq .W64 (add64 (.var 42) (.lit 1)) (.var lj)

/-- The hole is at entry 1. -/
def oneC : SBool := .cmp .eq .W64 (.var 46) (.lit 32)

/-- The entry out is below the one two before the hole. -/
def ltT : SBool := ltS (.var 44) (ld 3 24)

/-- What the two halves' insertions differ in. -/
structure HalfC where
  ci : Nat
  ir : List (Reg64 × Sym)
  ch : Nat
  hr : List (Reg64 × Sym)
  X : Cut2
  sj : Nat
  dj : Nat
  lj : Nat
  I0 : SState
  I1 : SState
  K0 : SState
  K1 : SState
  T0 : SState
  T1 : SState
  T2 : SState
  ks : Nat
  ts : Nat

/-- The outer loop's cut, and the inner loop's with the hole at entry 1 and from entry 2 on. -/
abbrev HalfC.I (c : HalfC) : Cut2 := insCut c.ci c.ir c.sj c.dj
abbrev HalfC.H1 (c : HalfC) : Cut2 := hol1Cut c.ch c.hr c.dj
abbrev HalfC.H2 (c : HalfC) : Cut2 := hol2Cut c.ch c.hr c.dj

/-- A half's walks and the checks on their states. -/
structure HalfC.Ok (c : HalfC) : Prop where
  wI : run code (jumpTable code) cutsS c.I.i c.I.S = some
    [⟨[(cntC c.lj, true), (.not ltF, true)], c.I0, .at c.X.i⟩,
      ⟨[(cntC c.lj, false), (.not ltF, true)], c.I0, .at c.ci⟩,
      ⟨[(.not ltF, false)], c.I1, .at c.ch⟩]
  w1 : run code (jumpTable code) cutsS c.H1.i c.H1.S = some
    [⟨[(cntC c.lj, true), (oneC, true)], c.K0, .at c.X.i⟩, ⟨[(cntC c.lj, false), (oneC, true)], c.K0, .at c.ci⟩,
      ⟨[(oneC, false)], c.K1, .stuck c.ks⟩]
  w2 : run code (jumpTable code) cutsS c.H2.i c.H2.S = some
    [⟨[(oneC, true)], c.T0, .stuck c.ts⟩, ⟨[(ltT, true), (oneC, false)], c.T1, .at c.ch⟩,
      ⟨[(cntC c.lj, true), (ltT, false), (oneC, false)], c.T2, .at c.X.i⟩,
      ⟨[(cntC c.lj, false), (ltT, false), (oneC, false)], c.T2, .at c.ci⟩]
  IX : edgeOkF 18 [] c.I c.X 2 c.I0 (writable c.I) = true
  II : edgeOkF 18 σNxt c.I c.I 2 c.I0 (writable c.I) = true
  I1 : edgeOkF 18 (σIb1 (.var c.sj)) c.I c.H1 2 c.I1 (writable c.I) = true
  I2 : edgeOkF 18 (σIb2 (.var c.sj)) c.I c.H2 2 c.I1 (writable c.I) = true
  KX : edgeOkF 18 [] c.H1 c.X 2 c.K0 (writable c.H1) = true
  KI : edgeOkF 18 σNxt c.H1 c.I 2 c.K0 (writable c.H1) = true
  T1 : edgeOkF 18 σHo1 c.H2 c.H1 2 c.T1 (writable c.H2) = true
  T2 : edgeOkF 18 σHo2 c.H2 c.H2 2 c.T1 (writable c.H2) = true
  TX : edgeOkF 18 [] c.H2 c.X 2 c.T2 (writable c.H2) = true
  TI : edgeOkF 18 σNxt c.H2 c.I 2 c.T2 (writable c.H2) = true
  pI : PutOk 3 32 (lds 2 0) c.I0 = true ∧ writesWithin c.I0 [(0, 0, F), (3, 32, 64)] = true ∧
    PutOk 3 32 (lds 2 0) c.I1 = true ∧ writesWithin c.I1 [(0, 0, F), (3, 32, 64)] = true
  pH : PutOk 3 0 tmpS c.K0 = true ∧ PutOk 3 32 (lds 3 0) c.K0 = true ∧
    writesWithin c.K0 [(0, 0, F), (3, 0, 64)] = true ∧ PutOk 3 64 (lds 3 32) c.T1 = true ∧
    writesWithin c.T1 [(0, 0, F), (3, 64, 96)] = true ∧ PutOk 3 32 tmpS c.T2 = true ∧
    PutOk 3 64 (lds 3 32) c.T2 = true ∧ writesWithin c.T2 [(0, 0, F), (3, 32, 96)] = true
  Xf : FrameCut c.X ∧ c.X.rs = rs0 ∧ c.X.ro = [1] ∧ c.X.bounds = [] ∧ c.X.born = [] ∧ c.X.aliases = [] ∧
    (0, 0, F) ∈ c.X.dirty
  js : (c.sj < 42 ∨ 48 < c.sj) ∧ (c.dj < 42 ∨ 48 < c.dj) ∧ (c.lj < 42 ∨ 48 < c.lj)

theorem frameCut_ins (i : Nat) (r : List (Reg64 × Sym)) (a b : Nat) : FrameCut (insCut i r a b) :=
  ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩
theorem frameCut_hol1 (i : Nat) (r : List (Reg64 × Sym)) (b : Nat) : FrameCut (hol1Cut i r b) :=
  ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩
theorem frameCut_hol2 (i : Nat) (r : List (Reg64 × Sym)) (b : Nat) : FrameCut (hol2Cut i r b) :=
  ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩

/-! ## The facts -/

/-- The ghosts an insertion keeps. -/
def GK (g0 g : Nat → BitVec 64) : Prop := ∀ j, (j < 42 ∨ 48 < j) → g j = g0 j

theorem GK.step [Kraken.Labels] {g0 g : Nat → BitVec 64} (h : GK g0 g) {σ : List (Nat × Sym)} {E : Env}
    (hv : E.vars = g) (hσ : σ.all (fun q => decide (42 ≤ q.1 ∧ q.1 ≤ 48)) = true) : GK g0 (gOf σ E) := fun j hj => by
  rw [gOf_out hσ hj, hv]
  exact h j hj

/-- **A half**: the `m` entries of `cur` from entry `o`; ghosts `sj`, `dj` its start in the slice and in the
scratch, `lj` its length; the scratch's other entries to keep, `q` from entry `o'`, apart from it. -/
structure Hf [Kraken.Labels] (m0 : MachineData) (xs A cur B : List Ent) (c : HalfC) (o m o' : Nat) (q : List Nat)
    (g0 : Nat → BitVec 64) : Prop where
  sm : Sm m0 xs A cur B g0
  e17 : g0 17 = rspOf m0 - BitVec.ofNat 64 F
  e18 : g0 18 = gotAddr "memcpy"
  src : g0 c.sj = reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + o))
  dst : g0 c.dj = reg m0 .rdx + BitVec.ofNat 64 (32 * o)
  lim : g0 c.lj = BitVec.ofNat 64 m
  len : o + m ≤ cur.length
  oth : o' + q.length ≤ o ∨ o + m ≤ o'
  room : o' + q.length ≤ cur.length

/-- The outer loop's ghosts at entry `i` of a half from `o`, `a` the slice's entries before `cur`. -/
structure IdxI (m0 : MachineData) (a o i : Nat) (g : Nat → BitVec 64) : Prop where
  e42 : g 42 = BitVec.ofNat 64 i
  e43 : g 43 = BitVec.ofNat 64 (32 * i)
  e45 : g 45 = reg m0 .rdi + BitVec.ofNat 64 (32 * (a + (o + i)))
  e47 : g 47 = reg m0 .rdx + BitVec.ofNat 64 (32 * (o + i - 1))

/-- What an insertion keeps: the ghosts, the slice, the scratch's other entries. -/
def Kp (m0 : MachineData) (A cur B : List Ent) (o' : Nat) (q : List Nat) (g0 g : Nat → BitVec 64)
    (d : DataMem) : Prop :=
  GK g0 g ∧ Slc m0 A cur B d ∧ Pos m0 cur d o' q

/-- **At the outer loop's cut**, `i` entries sorted. -/
def PI (m0 : MachineData) (A cur B : List Ent) (o m o' : Nat) (q : List Nat) (g0 : Nat → BitVec 64) (i : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Kp m0 A cur B o' q g0 g d.dmem ∧ 1 ≤ i ∧ i < m ∧ IdxI m0 A.length o i g ∧
    ∃ ps, Run cur o i ps ∧ Pos m0 cur d.dmem o ps

/-- The scratch's entries with entry `i` out, its hole at `j`. -/
def Hole (m0 : MachineData) (cur : List Ent) (d : DataMem) (o i j : Nat) (ps : List Nat) : Prop :=
  ∀ r ≤ i, r ≠ j → EntAt d (reg m0 .rdx + BitVec.ofNat 64 (32 * (o + r))) (ent cur ((insAt ps j (o + i)).getD r 0))

/-- **At the inner loop's cuts**, entry `i` out, its hole at `j`: the entries from the one before the hole on are
above it. -/
def PH (m0 : MachineData) (A cur B : List Ent) (o m o' : Nat) (q : List Nat) (g0 : Nat → BitVec 64) (i j : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Kp m0 A cur B o' q g0 g d.dmem ∧ 1 ≤ j ∧ j ≤ i ∧ i < m ∧ IdxI m0 A.length o i g ∧
    g 44 = BitVec.ofNat 64 (kv cur (o + i)) ∧ g 46 = BitVec.ofNat 64 (32 * j) ∧
    (2 ≤ j → g 48 = reg m0 .rdx + BitVec.ofNat 64 (32 * (o + j - 2))) ∧
    ∃ ps, Run cur o i ps ∧ Hole m0 cur d.dmem o i j ps ∧
      ∀ r, j - 1 ≤ r → r < i → kv cur (o + i) < kv cur (ps.getD r 0)

/-- **At the exit cut**: the half sorted in the scratch. -/
def PX (m0 : MachineData) (A cur B : List Ent) (o m o' : Nat) (q : List Nat) (g0 : Nat → BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Kp m0 A cur B o' q g0 g d.dmem ∧ ∃ ps, Run cur o m ps ∧ Pos m0 cur d.dmem o ps

/-! ## The conditions -/

section
variable [Kraken.Labels] {E : Env}

/-- A comparison of two values. -/
theorem lt_vals {a b : Sym} {i j : Nat} (ha : a.eval E = BitVec.ofNat 64 i) (hb : b.eval E = BitVec.ofNat 64 j)
    (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) : (ltS a b).eval E = decide (i < j) := by
  show CmpOp.apply .ult .W64 (a.eval E) (b.eval E) = _
  rw [ha, hb, ult_ofNat hi hj]

theorem cnt_val {lj i m : Nat} (h42 : E.vars 42 = BitVec.ofNat 64 i) (hl : E.vars lj = BitVec.ofNat 64 m)
    (hi : i < 2 ^ 32) (hm : m < 2 ^ 32) : (cntC lj).eval E = decide (i + 1 = m) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (E.vars 42) (BitVec.ofNat 64 1)) (E.vars lj) = _
  rw [h42, inc_ofNat, hl, eq_ofNat (by omega) (by omega)]

theorem one_val {j : Nat} (h46 : E.vars 46 = BitVec.ofNat 64 (32 * j)) (hj : j < 2 ^ 32) :
    oneC.eval E = decide (j = 1) := by
  show CmpOp.apply .eq .W64 (E.vars 46) (BitVec.ofNat 64 32) = _
  rw [h46, eq_ofNat (by omega) (by omega)]
  exact decide_eq_decide.mpr (by omega)

end

/-! ## The hole's moves -/

section
variable {m0 : MachineData} {cur : List Ent} {d d' : DataMem} {o i j : Nat} {ps : List Nat}

/-- Entry `i` out of the sorted entries before it. -/
theorem hole_start (hl : ps.length = i) (h : Pos m0 cur d o ps) : Hole m0 cur d o i i ps := fun r hr hne => by
  have := h r (by omega)
  rw [insAt_get (by omega), ite_eq_left (by omega : r < i)]
  exact this

/-- **The entry before the hole moved up**, the others' bytes kept. -/
theorem hole_up (hl : ps.length = i) (hj : 1 ≤ j) (hji : j ≤ i) (h : Hole m0 cur d o i j ps) {n k v1 v2 s1 s2 : Nat}
    (hk : Same m0 n k v1 v2 s1 s2 0 0 d d') (hr : o + i < k) (h1 : 32 * (o + (j - 1)) ≤ s1)
    (h2 : s2 ≤ 32 * (o + j) + 32)
    (hput : EntAt d' (reg m0 .rdx + BitVec.ofNat 64 (32 * (o + j))) (ent cur (ps.getD (j - 1) 0))) :
    Hole m0 cur d' o i (j - 1) ps := fun r hr' hne => by
  by_cases hrj : r = j
  · subst hrj
    rw [insAt_get (by omega), ite_eq_right (by omega : ¬r < r - 1), ite_eq_right (by omega : ¬r = r - 1)]
    exact hput
  · have h3 := h r hr' hrj
    have e : (insAt ps j (o + i)).getD r 0 = (insAt ps (j - 1) (o + i)).getD r 0 := by
      rw [insAt_get (by omega), insAt_get (by omega)]
      split_ifs <;> first | rfl | omega
    rw [← e]
    refine entAt_local _ _ _ _ h3 fun t ht => ?_
    rw [addr_add]
    exact hk.s _ (by omega) (by omega) (.inr (Nat.zero_le _))

/-- **The entry `i` put into the hole.** -/
theorem hole_put (hl : ps.length = i) (hj : j ≤ i) (h : Hole m0 cur d o i j ps)
    (hput : EntAt d (reg m0 .rdx + BitVec.ofNat 64 (32 * (o + j))) (ent cur (o + i))) :
    Pos m0 cur d o (insAt ps j (o + i)) := fun r hr => by
  rw [insAt_length, hl] at hr
  by_cases hrj : r = j
  · subst hrj
    rw [insAt_get (by omega), ite_eq_right (Nat.lt_irrefl r), ite_eq_left rfl]
    exact hput
  · exact h r (by omega) hrj

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {xs A cur B : List Ent} {rm : List (BitVec 64 × Nat)}
  {m0 : MachineData} {k : Nat} {c : HalfC} {o m o' : Nat} {q : List Nat} {g0 : Nat → BitVec 64}

/-! ## Into the cuts -/

/-- **A leaf into the outer loop's cut.** -/
theorem to_I (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hc : c.Ok) (H : Hf m0 xs A cur B c o m o' q g0) {C : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + c.I.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' C c.I 2 Sy (writable C) = true) {i : Nat}
    (hQ : PI m0 A cur B o m o' q g0 i (gOf σ' (C.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) c.I (Pq rt σ S m0 c.I (PI m0 A cur B o m o' q g0 i))
      (gOf σ' (C.envAt k g st.data)) s := by
  obtain ⟨⟨hg, -⟩, h1, him, ⟨e42, -, e45, e47⟩, -⟩ := id hQ
  have hlen := H.sm.len
  have hrm := H.sm.room
  have hl := H.len
  have h32 := H.sm.n32
  set g' := gOf σ' (C.envAt k g st.data)
  refine leafW hb hS hA hcA (frameCut_ins _ _ _ _) rfl rfl (List.mem_singleton_self _)
    (ws := [⟨false, 32 * (A.length + (o + i)), 32⟩, ⟨true, 32 * (o + i - 1), 64⟩]) rfl hm hpc hok ?_ (fun w hw => ?_)
    (List.pairwise_pair.mpr (.inl Bool.false_ne_true)) (fun p hp => ?_) hQ
  · show [(g' 17, 152), (g' 18, 8), (g' 45, 32), (g' 47, 64)] = _
    rw [hg 17 (by omega), hg 18 (by omega), H.e17, H.e18, e45, e47]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + (o + i)) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (o + i - 1) + 64 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
  · have hal : c.I.aliases =
      [(add64 (.var c.sj) (shl5 (.var 42)), 2, 0), (add64 (.var c.dj) (shl5 (.var 42)), 3, 32)] := rfl
    rw [hal] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    have hsh : (shl5 (.var 42)).eval (c.I.envAt k g' s.data) = BitVec.ofNat 64 (32 * i) := by
      show BinOp.apply .shl .W64 (g' 42) (BitVec.ofNat 64 5) = _
      rw [e42]
      exact shl5_ofNat (by omega)
    rcases hp with rfl | rfl
    · refine al0 (j := 45) (n := 32) rfl ?_
      show _ = g' 45
      rw [ev_add64, hsh, e45]
      exact add_c' ((hg c.sj hc.js.1).trans H.src) (by omega)
    · refine alc (j := 47) (n := 64) rfl (c := 32) rfl ?_
      show _ = g' 47 + BitVec.ofNat 64 32
      rw [ev_add64, hsh, e47, addr_add]
      exact add_c' ((hg c.dj hc.js.2.1).trans H.dst) (by omega)

/-- **A leaf into the inner loop's cut, the hole at entry 1.** -/
theorem to_H1 (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hc : c.Ok) (H : Hf m0 xs A cur B c o m o' q g0) {C : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + c.H1.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' C c.H1 2 Sy (writable C) = true) {i : Nat}
    (hQ : PH m0 A cur B o m o' q g0 i 1 (gOf σ' (C.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) c.H1 (Pq rt σ S m0 c.H1 (PH m0 A cur B o m o' q g0 i 1))
      (gOf σ' (C.envAt k g st.data)) s := by
  obtain ⟨⟨hg, -⟩, -, h1, him, ⟨-, -, e45, -⟩, -, e46, -⟩ := id hQ
  have hlen := H.sm.len
  have hrm := H.sm.room
  have hl := H.len
  set g' := gOf σ' (C.envAt k g st.data)
  have hd := (hg c.dj hc.js.2.1).trans H.dst
  refine leafW hb hS hA hcA (frameCut_hol1 _ _ _) rfl rfl (List.mem_singleton_self _)
    (ws := [⟨false, 32 * (A.length + (o + i)), 32⟩, ⟨true, 32 * o, 64⟩]) rfl hm hpc hok ?_ (fun w hw => ?_)
    (List.pairwise_pair.mpr (.inl Bool.false_ne_true)) (fun p hp => ?_) hQ
  · show [(g' 17, 152), (g' 18, 8), (g' 45, 32), (g' c.dj, 64)] = _
    rw [hg 17 (by omega), hg 18 (by omega), H.e17, H.e18, e45, hd]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + (o + i)) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * o + 64 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
  · have hal : c.H1.aliases = [(.var 45, 2, 0), (.var c.dj, 3, 0), (add64 (.var c.dj) (.var 46), 3, 32)] := rfl
    rw [hal] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact al0 (j := 45) (n := 32) rfl rfl
    · exact al0 (j := c.dj) (n := 64) rfl rfl
    · refine alc (j := c.dj) (n := 64) rfl (c := 32) rfl ?_
      rw [ev_add64]
      show g' c.dj + g' 46 = _
      rw [e46]

/-- **A leaf into the inner loop's cut, the hole at entry `j`** from 2 on. -/
theorem to_H2 (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hc : c.Ok) (H : Hf m0 xs A cur B c o m o' q g0) {C : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + c.H2.i)) {σ' : List (Nat × Sym)}
    (hok : edgeOkF 18 σ' C c.H2 2 Sy (writable C) = true) {i j : Nat} (hj : 2 ≤ j)
    (hQ : PH m0 A cur B o m o' q g0 i j (gOf σ' (C.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) c.H2 (Pq rt σ S m0 c.H2 (PH m0 A cur B o m o' q g0 i j))
      (gOf σ' (C.envAt k g st.data)) s := by
  obtain ⟨⟨hg, -⟩, -, h1, him, ⟨-, -, e45, -⟩, -, e46, e48, -⟩ := id hQ
  replace e48 := e48 hj
  have hlen := H.sm.len
  have hrm := H.sm.room
  have hl := H.len
  set g' := gOf σ' (C.envAt k g st.data)
  have hd := (hg c.dj hc.js.2.1).trans H.dst
  refine leafW hb hS hA hcA (frameCut_hol2 _ _ _) rfl rfl (List.mem_singleton_self _)
    (ws := [⟨false, 32 * (A.length + (o + i)), 32⟩, ⟨true, 32 * (o + j - 2), 96⟩]) rfl hm hpc hok ?_ (fun w hw => ?_)
    (List.pairwise_pair.mpr (.inl Bool.false_ne_true)) (fun p hp => ?_) hQ
  · show [(g' 17, 152), (g' 18, 8), (g' 45, 32), (g' 48, 96)] = _
    rw [hg 17 (by omega), hg 18 (by omega), H.e17, H.e18, e45, e48]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨Nat.succ_pos _, by show 32 * (A.length + (o + i)) + 32 ≤ 32 * xs.length; omega⟩
    · exact ⟨Nat.succ_pos _, by show 32 * (o + j - 2) + 96 ≤ 32 * (reg m0 .rcx).toNat; omega⟩
  · have hal : c.H2.aliases = [(.var 45, 2, 0), (add64 (.var c.dj) (.var 46), 3, 64),
      (add64 (.var c.dj) (add64 (.var 46) m32), 3, 32)] := rfl
    rw [hal] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact al0 (j := 45) (n := 32) rfl rfl
    · refine alc (j := 48) (n := 96) rfl (c := 64) rfl ?_
      rw [ev_add64]
      show g' c.dj + g' 46 = g' 48 + BitVec.ofNat 64 64
      rw [e46, e48, addr_add]
      exact add_c' hd (by omega)
    · refine alc (j := 48) (n := 96) rfl (c := 32) rfl ?_
      rw [ev_add64, ev_add64]
      show g' c.dj + (g' 46 + BitVec.ofNat 64 18446744073709551584) = g' 48 + BitVec.ofNat 64 32
      rw [e46, e48, addr_add, ← BitVec.add_assoc, add_c' hd rfl]
      exact m32_add (by omega)

/-- **A leaf into the exit cut.** -/
theorem to_X (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hc : c.Ok) (H : Hf m0 xs A cur B c o m o' q g0) {C : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    (hm : Match (C.envAt k g st.data) Sy s.data) (hpc : s.pc = Host.addrOf (k + c.X.i))
    (hok : edgeOkF 18 [] C c.X 2 Sy (writable C) = true)
    (hQ : PX m0 A cur B o m o' q g0 (gOf [] (C.envAt k g st.data)) s.data) :
    At2 k m0 F (Out σ S m0) (Hv m0) c.X (Pq rt σ S m0 c.X (PX m0 A cur B o m o' q g0))
      (gOf [] (C.envAt k g st.data)) s := by
  obtain ⟨⟨hg, -⟩, -⟩ := id hQ
  obtain ⟨hf, hrs, hro, hbd, hbn, hal, hdt⟩ := hc.Xf
  refine leafW hb hS hA hcA hf hro hbd hdt (ws := []) hbn hm hpc hok ?_ (fun w hw => absurd hw List.not_mem_nil)
    List.Pairwise.nil (fun p hp => by rw [hal] at hp; cases hp) hQ
  show c.X.rs.map (fun p => (gOf [] (C.envAt k g st.data) p.1, p.2)) = _
  rw [hrs]
  show [(gOf [] (C.envAt k g st.data) 17, 152), (gOf [] (C.envAt k g st.data) 18, 8)] = _
  rw [hg 17 (by omega), hg 18 (by omega), H.e17, H.e18]
  rfl

/-! ## The steps -/

/-- **Where a step goes**: the half sorted at the exit cut, or the next entry. -/
def InsPost (rt : Runtime) (S : Nat) (σ : RtState) (m0 : MachineData) (A cur B : List Ent) (k : Nat) (c : HalfC)
    (o m o' : Nat) (q : List Nat) (g0 : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop :=
  (∃ g, At2 k m0 F (Out σ S m0) (Hv m0) c.X (Pq rt σ S m0 c.X (PX m0 A cur B o m o' q g0)) g st) ∨
    ∃ g, At2 k m0 F (Out σ S m0) (Hv m0) c.I (Pq rt σ S m0 c.I (PI m0 A cur B o m o' q g0 (i + 1))) g st

/-- **The next entry's ghosts.** -/
theorem idx_next {E : Env} {i a : Nat} (hi : 1 ≤ i) (h : IdxI m0 a o i E.vars) : IdxI m0 a o (i + 1) (gOf σNxt E) := by
  obtain ⟨e42, e43, e45, e47⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · show BinOp.apply .add .W64 (E.vars 42) (BitVec.ofNat 64 1) = _
    rw [e42, inc_ofNat]
  · show (add64 (.lit 32) (.var 43)).eval E = _
    rw [ev_add64]
    show BitVec.ofNat 64 32 + E.vars 43 = _
    rw [e43, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  · show (add64 (.lit 32) (.var 45)).eval E = _
    rw [ev_add64]
    exact add_c (show (Sym.var 45).eval E = _ from e45) (by omega)
  · show (add64 (.lit 32) (.var 47)).eval E = _
    rw [ev_add64]
    exact add_c (show (Sym.var 47).eval E = _ from e47) (by omega)

/-- **A leaf with entry `i` in place**: at the exit cut when it is the last (`cntC`), else at the next one. -/
theorem ins_go (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hc : c.Ok) (H : Hf m0 xs A cur B c o m o' q g0) {C : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) C (Pq rt σ S m0 C Q) g st) (hcA : FrameCut C)
    (hm : Match (C.envAt k g st.data) Sy s.data) {i : Nat} (hi : 1 ≤ i) (him : i < m) (hidx : IdxI m0 A.length o i g)
    (hkp : Kp m0 A cur B o' q g0 g s.data.dmem) {ps : List Nat} (hr : Run cur o (i + 1) ps)
    (hps : Pos m0 cur s.data.dmem o ps)
    (h : (cntC c.lj).eval (C.envAt k g st.data) = true ∧ s.pc = Host.addrOf (k + c.X.i) ∧
        edgeOkF 18 [] C c.X 2 Sy (writable C) = true ∨
      (cntC c.lj).eval (C.envAt k g st.data) = false ∧ s.pc = Host.addrOf (k + c.I.i) ∧
        edgeOkF 18 σNxt C c.I 2 Sy (writable C) = true) : InsPost rt S σ m0 A cur B k c o m o' q g0 i s := by
  obtain ⟨hg, hsl, hq⟩ := hkp
  have hl := H.len
  have h32 := H.sm.n32
  have hcnt : (cntC c.lj).eval (C.envAt k g st.data) = decide (i + 1 = m) :=
    cnt_val hidx.e42 ((hg c.lj hc.js.2.2).trans H.lim) (by omega) (by omega)
  rcases h with ⟨h1, hpc, hok⟩ | ⟨h1, hpc, hok⟩ <;> rw [hcnt] at h1
  · obtain rfl := of_decide_eq_true h1
    exact .inl ⟨_, to_X hb hS hc H hA hcA hm hpc hok ⟨⟨hg.step rfl rfl, hsl, hq⟩, ps, hr, hps⟩⟩
  · have h2 := of_decide_eq_false h1
    exact .inr ⟨_, to_I hb hS hc H hA hcA hm hpc hok
      ⟨⟨hg.step rfl rfl, hsl, hq⟩, by omega, by omega, idx_next (E := C.envAt k g st.data) hi hidx, ps, hr, hps⟩⟩

/-- **The inner loop's last step**, the hole at entry 1. -/
theorem h1_step (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hc : c.Ok)
    (H : Hf m0 xs A cur B c o m o' q g0) {i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) c.H1 (Pq rt σ S m0 c.H1 (PH m0 A cur B o m o' q g0 i 1)) g st) :
    Eventually (step1 Host.exe) (InsPost rt S σ m0 A cur B k c o m o' q g0 i) st := by
  obtain ⟨-, -, -, -, -, ⟨hg, hsl, hq⟩, -, hi, him, hidx, e44, e46, -, ps, hr, hh, hhi⟩ := hA.p
  have hlen := H.sm.len
  have hrm := H.sm.room
  have hl := H.len
  have hot := H.oth
  have hro := H.room
  have hpl := hr.length
  have hd := (hg c.dj hc.js.2.1).trans H.dst
  set E := c.H1.envAt k g st.data with hE
  have r2 : E.regions[2]? = some (g 45, 32) := rfl
  have r3 : E.regions[3]? = some (g c.dj, 64) := rfl
  obtain ⟨p1, p2, p3, -⟩ := hc.pH
  have hx := hsl.ent (p := o + i) (by omega)
  rw [← hidx.e45] at hx
  have h0 := hh 0 (Nat.zero_le _) (by omega)
  rw [insAt_get (by omega), ite_eq_left (by omega : 0 < 1), Nat.add_zero, ← hd] at h0
  have hone : oneC.eval E = decide (1 = 1) := one_val e46 (by omega)
  -- a leaf with entry `i` in the hole
  have go : ∀ {s : MachineState}, Match E c.K0 s.data →
      ((cntC c.lj).eval E = true ∧ s.pc = Host.addrOf (k + c.X.i) ∧
          edgeOkF 18 [] c.H1 c.X 2 c.K0 (writable c.H1) = true ∨
        (cntC c.lj).eval E = false ∧ s.pc = Host.addrOf (k + c.I.i) ∧
          edgeOkF 18 σNxt c.H1 c.I 2 c.K0 (writable c.H1) = true) →
      InsPost rt S σ m0 A cur B k c o m o' q g0 i s := by
    intro s hm h
    have hk := leaf_same hb hS hA (frameCut_hol1 _ _ _) hm p3 0 0 (32 * o) (32 * o + 64) 0 0 fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      exact lim_s (o := 32 * o) (sz := 64) (by show some (g c.dj, 64) = _; rw [hd]) (by omega) (.inl (by omega))
    have hput1 := ent_put hm r3 (by omega) p2 (lds_eval r3 (at0 h0)) (entW h0)
    rw [add_c' (b := 32 * (o + 1)) hd (by omega)] at hput1
    have hup := hole_up (j := 1) hpl (Nat.le_refl 1) hi hh hk (by omega) (by omega) (by omega) hput1
    have hw := lds_eval r2 (at0 hx)
    have hput0 : EntAt s.data.dmem (g c.dj + BitVec.ofNat 64 0) (ent cur (o + i)) :=
      ent_put hm r3 (by omega) p1 ⟨hw.1, hw.2.1, hw.2.2.1, e44⟩ (entW hx)
    rw [add_c' (b := 32 * (o + 0)) hd (by omega)] at hput0
    exact ins_go hb hS hc H hA (frameCut_hol1 _ _ _) hm hi him hidx
      ⟨hg, hsl.keep H.sm hk, hq.keep hk (by omega) fun j _ _ => by omega⟩
      (ins_at hr (by omega) (Nat.zero_le _) (fun h => absurd h (Nat.lt_irrefl 0)) fun r _ h => hhi r (by omega) h)
      (hole_put hpl (Nat.zero_le _) hup hput0) h
  refine At2.walk hp hA hc.w1 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hcd, hpc⟩ => .done _ (go hm (.inl ⟨hcd.1, hpc, hc.KX⟩)),
      fun s ⟨hm, hcd, hpc⟩ => .done _ (go hm (.inr ⟨hcd.1, hpc, hc.KI⟩)), fun s ⟨_, hcd, _⟩ => ?_, trivial⟩
  have h1 : oneC.eval E = false := hcd.1
  rw [hone] at h1
  exact absurd h1 (by decide)

/-- **The inner loop**, the hole from entry 2 on: by induction on the hole's entry. -/
theorem h2_run (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hc : c.Ok)
    (H : Hf m0 xs A cur B c o m o' q g0) {i : Nat} : ∀ j, 2 ≤ j → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 F (Out σ S m0) (Hv m0) c.H2 (Pq rt σ S m0 c.H2 (PH m0 A cur B o m o' q g0 i j)) g st →
      Eventually (step1 Host.exe) (InsPost rt S σ m0 A cur B k c o m o' q g0 i) st := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro hj2 g st hA
    obtain ⟨-, -, -, -, -, ⟨hg, hsl, hq⟩, -, hji, him, hidx, e44, e46, e48, ps, hr, hh, hhi⟩ := hA.p
    replace e48 := e48 hj2
    have hlen := H.sm.len
    have hrm := H.sm.room
    have hl := H.len
    have hot := H.oth
    have hro := H.room
    have h32 := H.sm.n32
    have hpl := hr.length
    set E := c.H2.envAt k g st.data with hE
    have r2 : E.regions[2]? = some (g 45, 32) := rfl
    have r3 : E.regions[3]? = some (g 48, 96) := rfl
    obtain ⟨-, -, -, p1, p2, p3, p4, p5⟩ := hc.pH
    have hx := hsl.ent (p := o + i) (by omega)
    have hxk := hsl.key_lt (p := o + i) (by omega)
    rw [← hidx.e45] at hx
    -- the entry before the hole, and the one before it
    have h1 := hh j (by omega) (by omega)
    rw [insAt_get (by omega), ite_eq_left (by omega : j < j + 1),
      ← add_c' (b := 32 * (o + j)) (c := 32) e48 (by omega)] at h1
    have h0 := hh (j - 1) (by omega) (by omega)
    rw [insAt_get (by omega), ite_eq_left (by omega : j - 1 < j + 1),
      ← add_c' (b := 32 * (o + (j - 1))) (c := 0) e48 (by omega)] at h0
    have hone : oneC.eval E = decide (j + 1 = 1) := one_val e46 (by omega)
    have hltT : ltT.eval E = decide (kv cur (o + i) < kv cur (ps.getD (j - 1) 0)) :=
      lt_vals e44 (key_eval r3 h0) hxk (entW h0).2.2.2
    -- the entry before the hole moved up
    have up : ∀ {s : MachineState} {Sy : SState} {lo : Nat}, Match E Sy s.data → PutOk 3 64 (lds 3 32) Sy = true →
        writesWithin Sy [(0, 0, F), (3, lo, 96)] = true → 32 ≤ lo → Hole m0 cur s.data.dmem o i j ps ∧
          Kp m0 A cur B o' q g0 g s.data.dmem := by
      intro s Sy lo hm hput hw hlo
      have hk := leaf_same hb hS hA (frameCut_hol2 _ _ _) hm hw 0 0 (32 * (o + j)) (32 * (o + (j + 1)) + 32) 0 0
        fun w hw => by
          obtain rfl := List.mem_singleton.mp hw
          exact lim_s (o := 32 * (o + (j + 1) - 2)) (sz := 96) (by show some (g 48, 96) = _; rw [e48]) (by omega)
            (.inl (by omega))
      have hput1 := ent_put hm r3 (by omega) hput (lds_eval r3 h1) (entW h1)
      rw [add_c' (b := 32 * (o + (j + 1))) e48 (by omega)] at hput1
      exact ⟨hole_up (j := j + 1) hpl (by omega) hji hh hk (by omega) (by omega) (by omega) hput1,
        hg, hsl.keep H.sm hk, hq.keep hk (by omega) fun j _ _ => by omega⟩
    -- a leaf with entry `i` in the hole
    have go : ∀ {s : MachineState}, Match E c.T2 s.data → ltT.eval E = false →
        ((cntC c.lj).eval E = true ∧ s.pc = Host.addrOf (k + c.X.i) ∧
            edgeOkF 18 [] c.H2 c.X 2 c.T2 (writable c.H2) = true ∨
          (cntC c.lj).eval E = false ∧ s.pc = Host.addrOf (k + c.I.i) ∧
            edgeOkF 18 σNxt c.H2 c.I 2 c.T2 (writable c.H2) = true) →
        InsPost rt S σ m0 A cur B k c o m o' q g0 i s := by
      intro s hm hlt h
      obtain ⟨hh', hkp⟩ := up hm p4 p5 (Nat.le_refl _)
      rw [hltT] at hlt
      have hw := lds_eval r2 (at0 hx)
      have hput0 : EntAt s.data.dmem (g 48 + BitVec.ofNat 64 32) (ent cur (o + i)) :=
        ent_put hm r3 (by omega) p3 ⟨hw.1, hw.2.1, hw.2.2.1, e44⟩ (entW hx)
      rw [add_c' (b := 32 * (o + j)) e48 (by omega)] at hput0
      exact ins_go hb hS hc H hA (frameCut_hol2 _ _ _) hm (by omega) him hidx hkp
        (ins_at hr (by omega) (by omega) (fun _ => of_decide_eq_false hlt) fun r h1 h2 => hhi r (by omega) h2)
        (hole_put hpl (by omega) hh' hput0) h
    refine At2.walk hp hA hc.w2 ⟨trivial, trivial, trivial, trivial, trivial⟩
      ⟨fun s ⟨_, hcd, _⟩ => ?_, fun s ⟨hm, hcd, hpc⟩ => ?_,
        fun s ⟨hm, hcd, hpc⟩ => .done _ (go hm hcd.2.1 (.inl ⟨hcd.1, hpc, hc.TX⟩)),
        fun s ⟨hm, hcd, hpc⟩ => .done _ (go hm hcd.2.1 (.inr ⟨hcd.1, hpc, hc.TI⟩)), trivial⟩
    · have h1 : oneC.eval E = true := hcd.1
      rw [hone] at h1
      have := of_decide_eq_true h1
      omega
    · -- the hole one entry down
      obtain ⟨hh', hkp⟩ := up hm p1 p2 (by omega)
      have hlt : ltT.eval E = true := hcd.1
      rw [hltT] at hlt
      have hhi' : ∀ r, j - 1 ≤ r → r < i → kv cur (o + i) < kv cur (ps.getD r 0) := fun r h1 h2 => by
        by_cases hrj : r = j - 1
        · rw [hrj]
          exact of_decide_eq_true hlt
        · exact hhi r (by omega) h2
      have e46' : ∀ {σ' : List (Nat × Sym)}, gOf σ' E 46 = (add64 (.var 46) m32).eval E →
          gOf σ' E 46 = BitVec.ofNat 64 (32 * j) := fun h => by
        rw [h, ev_add64]
        show g 46 + BitVec.ofNat 64 18446744073709551584 = _
        rw [e46]
        have hz := m32_add (b := 0#64) (a := 32 * j) (c := 32 * (j + 1)) (by omega)
        rwa [BitVec.zero_add, BitVec.zero_add] at hz
      by_cases hj1 : j = 1
      · subst hj1
        exact h1_step hp hb hS hc H (to_H1 hb hS hc H hA (frameCut_hol2 _ _ _) hm hpc hc.T1
          ⟨⟨hkp.1.step rfl rfl, hkp.2⟩, Nat.le_refl 1, by omega, him, ⟨hidx.e42, hidx.e43, hidx.e45, hidx.e47⟩, e44,
            e46' rfl, fun h => absurd h (by decide), ps, hr, hh', hhi'⟩)
      · refine ih (by omega) (to_H2 hb hS hc H hA (frameCut_hol2 _ _ _) hm hpc hc.T2 (by omega)
          ⟨⟨hkp.1.step rfl rfl, hkp.2⟩, by omega, by omega, him, ⟨hidx.e42, hidx.e43, hidx.e45, hidx.e47⟩, e44,
            e46' rfl, fun _ => ?_, ps, hr, hh', hhi'⟩)
        show (add64 (.var 48) m32).eval E = _
        rw [ev_add64]
        show g 48 + BitVec.ofNat 64 18446744073709551584 = _
        rw [e48]
        exact m32_add (by omega)

/-- **From the outer loop's cut**: entry `i` inserted. -/
theorem I_step (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hc : c.Ok)
    (H : Hf m0 xs A cur B c o m o' q g0) {i : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) c.I (Pq rt σ S m0 c.I (PI m0 A cur B o m o' q g0 i)) g st) :
    Eventually (step1 Host.exe) (InsPost rt S σ m0 A cur B k c o m o' q g0 i) st := by
  obtain ⟨-, -, -, -, -, ⟨hg, hsl, hq⟩, hi, him, hidx, ps, hr, hps⟩ := hA.p
  have hlen := H.sm.len
  have hrm := H.sm.room
  have hl := H.len
  have hot := H.oth
  have hro := H.room
  have hpl := hr.length
  set E := c.I.envAt k g st.data with hE
  have r2 : E.regions[2]? = some (g 45, 32) := rfl
  have r3 : E.regions[3]? = some (g 47, 64) := rfl
  obtain ⟨p1, p2, p3, p4⟩ := hc.pI
  have hx := hsl.ent (p := o + i) (by omega)
  rw [← hidx.e45] at hx
  have h0 := hps (i - 1) (by omega)
  rw [← add_c' (b := 32 * (o + (i - 1))) (c := 0) hidx.e47 (by omega)] at h0
  have hkx := key_eval r2 (at0 hx)
  have hlt : ltF.eval E = decide (kv cur (o + i) < kv cur (ps.getD (i - 1) 0)) :=
    lt_vals hkx (key_eval r3 h0) (entW hx).2.2.2 (entW h0).2.2.2
  -- entry `i` put after the sorted ones
  have put : ∀ {s : MachineState} {Sy : SState}, Match E Sy s.data → PutOk 3 32 (lds 2 0) Sy = true →
      writesWithin Sy [(0, 0, F), (3, 32, 64)] = true → Kp m0 A cur B o' q g0 g s.data.dmem ∧
        Pos m0 cur s.data.dmem o ps ∧
        EntAt s.data.dmem (reg m0 .rdx + BitVec.ofNat 64 (32 * (o + i))) (ent cur (o + i)) := by
    intro s Sy hm hput hw
    have hk := leaf_same hb hS hA (frameCut_ins _ _ _ _) hm hw 0 0 (32 * (o + i)) (32 * (o + i) + 32) 0 0 fun w hw => by
      obtain rfl := List.mem_singleton.mp hw
      exact lim_s (o := 32 * (o + i - 1)) (sz := 64) (by show some (g 47, 64) = _; rw [hidx.e47]) (by omega)
        (.inl (by omega))
    have hput1 := ent_put hm r3 (by omega) hput (lds_eval r2 (at0 hx)) (entW hx)
    rw [add_c' (b := 32 * (o + i)) hidx.e47 (by omega)] at hput1
    exact ⟨⟨hg, hsl.keep H.sm hk, hq.keep hk (by omega) fun j _ _ => by omega⟩,
      hps.keep hk (by omega) fun j _ _ => by omega, hput1⟩
  -- entry `i` in place
  have go : ∀ {s : MachineState}, Match E c.I0 s.data → (SBool.not ltF).eval E = true →
      ((cntC c.lj).eval E = true ∧ s.pc = Host.addrOf (k + c.X.i) ∧
          edgeOkF 18 [] c.I c.X 2 c.I0 (writable c.I) = true ∨
        (cntC c.lj).eval E = false ∧ s.pc = Host.addrOf (k + c.I.i) ∧
          edgeOkF 18 σNxt c.I c.I 2 c.I0 (writable c.I) = true) →
      InsPost rt S σ m0 A cur B k c o m o' q g0 i s := by
    intro s hm hn h
    obtain ⟨hkp, hps', hput⟩ := put hm p1 p2
    rw [ev_not, hlt, Bool.not_eq_true', decide_eq_false_iff_not] at hn
    exact ins_go hb hS hc H hA (frameCut_ins _ _ _ _) hm hi him hidx hkp (ins_last hr (by omega) fun _ => hn)
      (hps'.snoc (by rw [hpl]; exact hput)) h
  refine At2.walk hp hA hc.wI ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hcd, hpc⟩ => .done _ (go hm hcd.2.1 (.inl ⟨hcd.1, hpc, hc.IX⟩)),
      fun s ⟨hm, hcd, hpc⟩ => .done _ (go hm hcd.2.1 (.inr ⟨hcd.1, hpc, hc.II⟩)), fun s ⟨hm, hcd, hpc⟩ => ?_, trivial⟩
  -- entry `i` out: the inner loop
  obtain ⟨hkp, hps', -⟩ := put hm p3 p4
  have hn : (SBool.not ltF).eval E = false := hcd.1
  rw [ev_not, hlt, Bool.not_eq_false', decide_eq_true_eq] at hn
  have hhi : ∀ r, i - 1 ≤ r → r < i → kv cur (o + i) < kv cur (ps.getD r 0) := fun r h1 h2 => by
    obtain rfl : r = i - 1 := by omega
    exact hn
  have h32 := H.sm.n32
  have e45 : (add64 (.var c.sj) (shl5 (.var 42))).eval E =
      reg m0 .rdi + BitVec.ofNat 64 (32 * (A.length + (o + i))) := by
    rw [ev_add64, show (shl5 (.var 42)).eval E = BitVec.ofNat 64 (32 * i) by
      show BinOp.apply .shl .W64 (g 42) (BitVec.ofNat 64 5) = _
      rw [hidx.e42]
      exact shl5_ofNat (by omega)]
    exact add_c' (show (Sym.var c.sj).eval E = _ from (hg c.sj hc.js.1).trans H.src) (by omega)
  have hho := hole_start hpl hps'
  by_cases hi1 : i = 1
  · subst hi1
    exact h1_step hp hb hS hc H (to_H1 hb hS hc H hA (frameCut_ins _ _ _ _) hm hpc hc.I1
      ⟨⟨hkp.1.step rfl rfl, hkp.2⟩, Nat.le_refl 1, Nat.le_refl 1, him, ⟨hidx.e42, hidx.e43, e45, hidx.e47⟩, hkx,
        hidx.e43, fun h => absurd h (by decide), ps, hr, hho, hhi⟩)
  · refine h2_run hp hb hS hc H i (by omega) (to_H2 hb hS hc H hA (frameCut_ins _ _ _ _) hm hpc hc.I2 (by omega)
      ⟨⟨hkp.1.step rfl rfl, hkp.2⟩, hi, Nat.le_refl i, him, ⟨hidx.e42, hidx.e43, e45, hidx.e47⟩, hkx, hidx.e43,
        fun _ => ?_, ps, hr, hho, hhi⟩)
    show (add64 (.var 47) m32).eval E = _
    rw [ev_add64]
    show g 47 + BitVec.ofNat 64 18446744073709551584 = _
    rw [hidx.e47]
    exact m32_add (by omega)

/-- **The insertion runs**: from entry `i` to the exit cut, the half sorted. -/
theorem ins_run (hp : Placed code k) (hb : Base rt S σ xs rm m0) (hS : F ≤ S) (hc : c.Ok)
    (H : Hf m0 xs A cur B c o m o' q g0) : ∀ n i, m - i = n → ∀ {g : Nat → BitVec 64} {st : MachineState},
      At2 k m0 F (Out σ S m0) (Hv m0) c.I (Pq rt σ S m0 c.I (PI m0 A cur B o m o' q g0 i)) g st →
      Eventually (step1 Host.exe) (fun st' => ∃ g',
        At2 k m0 F (Out σ S m0) (Hv m0) c.X (Pq rt σ S m0 c.X (PX m0 A cur B o m o' q g0)) g' st') st := by
  intro n
  induction n with
  | zero =>
    intro i hn g st hA
    obtain ⟨-, -, -, -, -, -, -, him, -⟩ := hA.p
    omega
  | succ n ih =>
    intro i hn g st hA
    refine Eventually.bind (I_step hp hb hS hc H hA) fun s h => ?_
    rcases h with h | ⟨g', h⟩
    · exact .done _ h
    · exact ih (i + 1) (by omega) h

end

/-! ## The two halves -/

theorem frameCut_ih : FrameCut ih := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩
theorem frameCut_bm : FrameCut bm := ⟨rfl, fun _ hq => List.mem_singleton.mp hq⟩

/-- The first half's insertion. -/
def halfI : HalfC := ⟨453, insR, 464, innR, ih, 20, 3, 22, wIa.S0, wIa.S1, wIb1.S0, wIb1.S1, wIb2.S0, wIb2.S1, wIb2.S2,
  471, 444⟩

/-- The second half's insertion. -/
def halfJ : HalfC := ⟨501, jnsR, 512, jnnR, bm, 50, 51, 41, wJa.S0, wJa.S1, wJb1.S0, wJb1.S1, wJb2.S0, wJb2.S1, wJb2.S2,
  519, 492⟩

theorem halfI_ok : halfI.Ok :=
  ⟨wIa, wIb1, wIb2, okIaIh, okIaIa, okIaIb1, okIaIb2, okIb1Ih, okIb1Ia, okIb2Ib1, okIb2Ib2, okIb2Ih, okIb2Ia, wIa_put,
    wIb_put, ⟨frameCut_ih, rfl, rfl, rfl, rfl, rfl, List.mem_singleton_self _⟩, by decide⟩

theorem halfJ_ok : halfJ.Ok :=
  ⟨wJa, wJb1, wJb2, okJaBm, okJaJa, okJaJb1, okJaJb2, okJb1Bm, okJb1Ja, okJb2Jb1, okJb2Jb2, okJb2Bm, okJb2Ja, wJa_put,
    wJb_put, ⟨frameCut_bm, rfl, rfl, rfl, rfl, rfl, List.mem_singleton_self _⟩, by decide⟩

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
