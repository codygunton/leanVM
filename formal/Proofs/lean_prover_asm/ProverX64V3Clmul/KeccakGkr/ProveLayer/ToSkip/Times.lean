module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Product
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Step
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Arith
import ProverAsm.Heavy

/-!
# One product by `s` that writes no memory (x86-64)

`PM`: the shape of code that multiplies an element `x`, held in any registers, by `s`, held in three vector registers, with cuts before the lookups in the reduction's table. `PM.run`: after it the registers `outR`, `outV` have the
limbs of `x * s`, and the code is where its conditions say.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul)
open ProverX64V3Clmul.KeccakGkr.RowsSums

@[expose] public section

/-- **The shape of a product**: start `i`. `inR`, `inV` hold limbs of `x`; `s0`, `s1`, `s2` are the registers of `s`, `tab` the table. The
code keeps `xr` and `xv`. `outs` are its ends with their conditions, over the registers at the start. -/
structure PM where
  i : Nat
  inR : List (Reg64 × Nat)
  inV : List (RegMm × Nat × Nat)
  s0 : RegMm
  s1 : RegMm
  s2 : RegMm
  tab : RegMm
  xr : List Reg64
  xv : List RegMm
  outs : List (List (SBool × Bool) × Nat)
  outR : List (Reg64 × Nat)
  outV : List (RegMm × Nat × Nat)

def PM.fixV (L : PM) : List (RegMm × List Sym) :=
  (L.s0, [.var 103, .var 104]) :: (L.s1, [.var 105, xV 103 104]) :: (L.s2, [xV 103 105, xV 104 105]) :: (L.tab, tabS) :: L.xv.zipIdx.map fun p ↦ (p.1, [.var (62 + 2 * p.2), .var (63 + 2 * p.2)])

def PM.head (L : PM) : Cut2 where
  i := L.i
  rs := []
  regs := L.inR.map fun p ↦ (p.1, .var (100 + p.2))
  words := []
  vregs := L.inV.map (fun p ↦ (p.1, [.var (100 + p.2.1), .var (100 + p.2.2)])) ++ L.fixV

/-- A cut inside: the registers of the product's words. -/
def PM.cut (L : PM) (j : Nat) (regs : List (Reg64 × Sym)) (vregs : List (RegMm × List Sym)) : Cut2 := { L.head with i := j, regs, vregs := vregs ++ L.fixV }

/-- **From template to template**, the ghosts of each with their terms. -/
inductive RoPath [Kraken.Labels] (code : List Directive) (jt : List (Nat × Nat)) (rs : List Reg64) : Cut2 → Tab → Cut2 → Tab → Prop
  | nil {A e} : RoPath code jt rs A e A e
  | cons {A B C S e e1 e2 gs cuts} : run code jt cuts A.i A.S = some [⟨[], S, .at B.i⟩] → roStage [] gs rs A B S e e1 = true → RoPath code jt rs B e1 C e2 → RoPath code jt rs A e C e2

/-- The limbs of `x` and of `s`. -/
def atM : List (Sym × List Nat) := (List.range 6).map fun j ↦ (.var (100 + j), [j])
/-- The word is limb `q` of the product: by the table of the ghosts, or from the limbs themselves. -/
def limbOk (e : Tab) (q : Nat) (y : Sym) : Bool := isLimb e [0] [1] [] q y || Round.isLimb atM [.m [0] [1]] q y

/-- A leaf: at one of the ends, with the product in its registers. -/
def PM.leafOk (L : PM) (e : Tab) (lf : Leaf) : Bool :=
  lf.S.mem.isEmpty && L.outs.any (fun o ↦ decide (lf.conds = o.1) && decide (lf.stop = .at o.2)) && keepsR L.xr lf.S && L.fixV.all (fun p ↦ decide (lf.S.vreg p.1 = some p.2)) &&
    L.outR.all (fun p ↦ decide (p.2 < 3) && match lf.S.reg p.1 with
      | some y => limbOk e p.2 y
      | none => false) &&
    L.outV.all fun p ↦ decide (p.2.1 < 3) && decide (p.2.2 < 3) && match lf.S.vreg p.1 with
      | some [y, z] => limbOk e p.2.1 y && limbOk e p.2.2 z
      | _ => false

/-- **The checks of the walks.** -/
def PM.Ok [Kraken.Labels] (L : PM) (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) : Prop :=
  L.inR.all (fun p ↦ decide (p.2 < 3)) = true ∧ L.inV.all (fun p ↦ decide (p.2.1 < 3) && decide (p.2.2 < 3)) = true ∧ L.xv.length ≤ 19 ∧
  ∃ C lv e, RoPath code jt L.xr L.head [] C e ∧ run code jt cuts C.i C.S = some lv ∧ lv.all (L.leafOk e) = true

/-- **The registers of `s`** and the table. -/
structure PM.Fixed (L : PM) (d : MachineData) (s : F192) : Prop where
  v0 : XmmAt d L.s0 s.c0 s.c1
  v1 : XmmAt d L.s1 s.c2 (s.c0 ^^^ s.c1)
  v2 : XmmAt d L.s2 (s.c0 ^^^ s.c2) (s.c1 ^^^ s.c2)
  t : XmmAt d L.tab (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0) (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1)

/-- The limbs of `x` in registers. -/
def RegsOf (d : MachineData) (rs : List (Reg64 × Nat)) (vs : List (RegMm × Nat × Nat)) (x : F192) : Prop :=
  (∀ p ∈ rs, reg d p.1 = limb x p.2) ∧ ∀ p ∈ vs, XmmAt d p.1 (limb x p.2.1) (limb x p.2.2)

/-- The words of the vector registers that the code keeps. -/
def PM.keepsV (L : PM) (d : MachineData) (v : Nat → BitVec 64) : Prop := ∀ p ∈ L.xv.zipIdx, XmmAt d p.1 (v (62 + 2 * p.2)) (v (63 + 2 * p.2))

/-- The ghosts at the start. -/
def ghM (x s : F192) (v : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j < 100 then v j else limb (if j < 103 then x else s) ((j - 100) % 3)

end

public section

variable [Host] {k : Nat} {st : MachineState} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {L : PM}

/-- **The run along a path.** -/
theorem RoAt.path (hp : Placed code k) {rs : List Reg64} {b : Nat → BitVec 64} {A C : Cut2} {e e' : Tab} (h : RoPath code jt rs A e C e') : ∀ {g : Nat → BitVec 64} {st : MachineState}, RoAt k A g st → TabOk b e g → ∀ {Q : MachineState → Prop},
    (∀ g' st', RoAt k C g' st' → (∀ j < 200, g' j = g j) → TabOk b e' g' → st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → (∀ r ∈ rs, reg st'.data r = reg st.data r) → Eventually (step1 Host.exe) Q st') →
    Eventually (step1 Host.exe) Q st := by
  induction h with
  | nil => exact fun hA hb _ cont ↦ cont _ _ hA (fun _ _ ↦ rfl) hb rfl rfl fun _ _ ↦ rfl
  | cons w1 s1 _ ih =>
    exact fun hA hb _ cont ↦ hA.next hp w1 s1 hb fun g1 st1 A1 l1 t1 m1 d1 k1 ↦ ih A1 t1 fun g2 st2 A2 l2 t2 m2 d2 k2 ↦
      cont g2 st2 A2 (fun j hj ↦ (l2 j hj).trans (l1 j hj)) t2 (m2.trans m1) (d2.trans d1) fun r hr ↦ (k2 r hr).trans (k1 r hr)

/-- **The product.** -/
theorem PM.run (hp : Placed code k) (hok : L.Ok code jt cuts) {x s : F192} {v : Nat → BitVec 64} (hpc : st.pc = Host.addrOf (k + L.i)) (hx : RegsOf st.data L.inR L.inV x) (hs : L.Fixed st.data s) (hv : L.keepsV st.data v) {Q : MachineState → Prop}
    (cont : ∀ st' o env, o ∈ L.outs → (∀ r ∈ L.xr, env.regs r = reg st.data r) → (∀ p ∈ o.1, SBool.eval env p.1 = p.2) → st'.pc = Host.addrOf (k + o.2) → RegsOf st'.data L.outR L.outV (mul x s) → L.Fixed st'.data s → L.keepsV st'.data v →
      st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → (∀ r ∈ L.xr, reg st'.data r = reg st.data r) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨i1, i2, i3, C, lv, e, w1, w2, e2⟩ := hok
  let g := ghM x s v
  have gv : ∀ n < 38, g (62 + n) = v (62 + n) := fun n hn ↦ ite_eq_left (by omega)
  have gv' : ∀ q < L.xv.length, g (62 + 2 * q) = v (62 + 2 * q) ∧ g (63 + 2 * q) = v (63 + 2 * q) := fun q hq ↦ ⟨gv (2 * q) (by omega), by
    have := gv (1 + 2 * q) (by omega)
    rwa [show 62 + (1 + 2 * q) = 63 + 2 * q by omega] at this⟩
  have gx : ∀ q < 3, g (100 + q) = limb x q := fun q hq ↦ by interval_cases q <;> rfl
  have A0 : RoAt k L.head g st := by
    refine RoAt.mk' hpc rfl rfl rfl (fun r b' n hr ↦ ?_) (fun p hp ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) (fun p hp ↦ absurd hp List.not_mem_nil) fun p hp ↦ ?_
    · rw [Cut.regions_get] at hr
      cases hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact (hx.1 q hq).trans (gx _ (of_decide_eq_true (List.all_eq_true.mp i1 q hq))).symm
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have h := List.all_eq_true.mp i2 q hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact xmm_vecOk (hx.2 q hq) (gx _ h.1) (gx _ h.2)
      · simp only [PM.fixV, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | rfl | rfl | rfl | ⟨q, hq, rfl⟩
        · exact xmm_vecOk hs.v0 rfl rfl
        · exact xmm_vecOk hs.v1 rfl (ev_xV ..)
        · exact xmm_vecOk hs.v2 (ev_xV ..) (ev_xV ..)
        · exact xmm_vecOk hs.t rfl rfl
        · have hl : q.2 < L.xv.length := by have := List.mem_zipIdx hq; omega
          exact xmm_vecOk (hv q hq) (gv' _ hl).1 (gv' _ hl).2
  refine A0.path hp w1 (tabOk_nil g) fun g1 st1 A1 low tab m1 d1 k1 ↦ ?_
  have ho : ∀ lf ∈ lv, ∃ o ∈ L.outs, lf.conds = o.1 ∧ lf.stop = .at o.2 := fun lf hlf ↦ by
    have h := List.all_eq_true.mp e2 lf hlf
    simp only [PM.leafOk, Bool.and_eq_true] at h
    obtain ⟨o, ho, h'⟩ := List.any_eq_true.mp h.1.1.1.1.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact ⟨o, ho, h'⟩
  refine A1.leaves hp w2 (List.all_eq_true.mpr fun lf hlf ↦ ?_) fun lf hlf st2 ⟨hm, hco, hst⟩ m2 ↦ ?_
  · have h := List.all_eq_true.mp e2 lf hlf
    simp only [PM.leafOk, Bool.and_eq_true] at h
    obtain ⟨o, -, -, h'⟩ := ho lf hlf
    rw [h']
    exact Bool.and_eq_true_iff.mpr ⟨h.1.1.1.1.1, rfl⟩
  have h := List.all_eq_true.mp e2 lf hlf
  simp only [PM.leafOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨-, h4⟩, h5⟩, h6⟩, h7⟩ := h
  obtain ⟨o, hoL, hcd, hst'⟩ := ho lf hlf
  have s0 : sumE (inG g) [0] = x := sumE_one 0
  have s1 : sumE (inG g) [1] = s := sumE_one 1
  have lim : ∀ {q : Nat} {y : Sym}, q < 3 → limbOk e q y = true → y.eval (C.envAt k g1 st1.data) = limb (mul x s) q := fun hq hy ↦ by
    rcases Bool.or_eq_true_iff.mp hy with hy | hy
    · have := isLimb_sound (env := C.envAt k g1 st1.data) (el := inG g) tab hq hy
      rw [s0, s1] at this
      exact this.trans (congrArg (limb · _) (add_zeroE _))
    · refine (Round.isLimb_sound (env := C.envAt k g1 st1.data) (el := inG g) (fun p hp ↦ ?_) hq hy).trans ?_
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        have hj := List.mem_range.mp hj
        refine (low (100 + j) (by omega)).trans ?_
        interval_cases j <;> exact (BitVec.xor_zero).symm
      · show limb (((mul (sumE (inG g) [0]) (sumE (inG g) [1]))).add _) _ = _
        rw [s0, s1]
        exact congrArg (limb · _) (add_zeroE _)
  have fx : ∀ p ∈ L.fixV, VecOk (C.envAt k g1 st1.data) p.2 (st2.data.zmms.get512 p.1) := fun p hp ↦ hm.vregs _ _ (of_decide_eq_true (List.all_eq_true.mp h5 p hp))
  have lo : ∀ j < 200, (Sym.var j).eval (C.envAt k g1 st1.data) = g j := low
  have lx : ∀ {a b : Nat}, a < 200 → b < 200 → (xV a b).eval (C.envAt k g1 st1.data) = g a ^^^ g b := fun {a b} ha hb ↦ by
    rw [ev_xV]; exact congrArg₂ (· ^^^ ·) (low a ha) (low b hb)
  refine cont st2 o (C.envAt k g1 st1.data) hoL (fun r hr ↦ k1 r hr) (fun p hp ↦ mem_of_allOf hco (hcd ▸ hp)) ?_ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩ ⟨?_, ?_, ?_, ?_⟩ (fun q hq ↦ ?_) (m2.trans m1) (hm.df.trans d1)
    fun r hr ↦ ((hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp h4 r hr))).trans rfl).trans (k1 r hr)
  · rw [hst'] at hst; exact hst
  · have h := List.all_eq_true.mp h6 p hp
    rw [Bool.and_eq_true] at h
    obtain ⟨hq, h⟩ := h
    split at h
    · rename_i y hy
      exact (hm.regs _ _ hy).trans (lim (of_decide_eq_true hq) h)
    · cases h
  · have h := List.all_eq_true.mp h7 p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨q1, q2⟩, h⟩ := h
    split at h
    · rename_i y z hy
      rw [Bool.and_eq_true] at h
      have := vecOk_xmm (hm.vregs _ _ hy)
      rwa [lim q1 h.1, lim q2 h.2] at this
    · cases h
  · have := vecOk_xmm (fx (L.s0, [.var 103, .var 104]) (by simp [PM.fixV]))
    rwa [lo 103 (by decide), lo 104 (by decide)] at this
  · have := vecOk_xmm (fx (L.s1, [.var 105, xV 103 104]) (by simp [PM.fixV]))
    rwa [lo 105 (by decide), lx (by decide) (by decide)] at this
  · have := vecOk_xmm (fx (L.s2, [xV 103 105, xV 104 105]) (by simp [PM.fixV]))
    rwa [lx (by decide) (by decide), lx (by decide) (by decide)] at this
  · exact vecOk_xmm (fx (L.tab, tabS) (by simp [PM.fixV]))
  · have hl : q.2 < L.xv.length := by have := List.mem_zipIdx hq; omega
    have := vecOk_xmm (fx (q.1, [.var (62 + 2 * q.2), .var (63 + 2 * q.2)]) (by simp only [PM.fixV, List.mem_cons, List.mem_map]; exact .inr (.inr (.inr (.inr ⟨q, hq, rfl⟩)))))
    rwa [lo _ (by omega), lo _ (by omega), (gv' _ hl).1, (gv' _ hl).2] at this

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.PM.run
