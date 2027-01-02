module

public import ProverAsm.Bus.X64.LeafFill.WalksA
public import ProverAsm.Bus.X64.LeafFill.WalksC

/-!
# `LeafBlock::fill`: a copy of `g_pow`

`pow_loop`: from the head of a copy `c` with an exponent `e > 0` left, the run gets to the next cut `N` with the power. The leaves of the
head's walk are an even or an odd turn back to the head, the end of the power at `N`, and a test that the next exponent is `0` modulo `2^64`,
which the bound on the rows excludes (`PowLeaf`).
-/

namespace ProverAsm.Bus.X64.LeafFill

open ProverAsm.Runtime NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverX64V3Clmul.Bus.LeafBlockFill (code)
open ProverX64V3Clmul.Pool.GPowers (powAcc powAcc_pos powAcc_zero gWord gWord_eq_powAcc)
open ProverAsm.FieldE (mul64 square64)

set_option Elab.async false

@[expose] public section

/-- **A leaf of a copy's head**: a turn back to the head, the end at `N` with the ghosts `sN v`, `v` the power, or the test `Z`. -/
def PowLeaf (c : Gp) (N : Cut2) (sN : Sym → List (Nat × Sym)) (Z : SBool) (lf : Leaf) : Prop :=
  (Z, true) ∈ lf.conds ∨ ∃ v odd, (v = .var 50 ∧ odd = false ∨ v = accP ∧ odd = true) ∧ (even, !odd) ∈ lf.conds ∧
    ((lf.stop = .at c.h.i ∧ (exp0, false) ∈ lf.conds ∧ eOk (sTurn v) c.h c.h [] 8 [] lf.S [] = true) ∨
      (lf.stop = .at N.i ∧ (exp0, true) ∈ lf.conds ∧ eOk (sN v) c.h N [] 8 [] lf.S [] = true))

/-- **At a copy's head** with the power `b` to compute, the facts `F` beside it: the exponent `e` left. -/
def PowQ (F : (Nat → BitVec 64) → MachineData → Prop) (b e : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  0 < e ∧ e < 2 ^ 64 ∧ g 52 = BitVec.ofNat 64 e ∧ g 53 = 0 ∧ powAcc (g 50) (g 51) e = gWord b ∧ F g d

/-- Facts that a turn keeps. -/
def Keeps [Host] (x : Ctx) (F : (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ g g' d d', (∀ j, j < 50 ∨ 54 ≤ j → g' j = g j) → Same x d d' → F g d → F g' d'

end

public section

section
variable [Host] {k : Nat} {x : Ctx} {bf : Option (BitVec 64)} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem allOf_mem {α : Type} {p : α → Prop} : ∀ {l : List α}, AllOf p l → ∀ a ∈ l, p a
  | _ :: _, h, _, .head _ => h.1
  | _ :: _, h, _, .tail _ hm => allOf_mem h.2 _ hm

theorem holds_cond {lf : Leaf} {env : Env} {st' : MachineState} (h : lf.Holds env k st') {c : SBool} {b : Bool}
    (hc : (c, b) ∈ lf.conds) : c.eval env = b := by
  obtain ⟨-, h, -⟩ := h
  exact allOf_mem h _ hc

theorem pow_loop {ρ : RunCfg} {Sr : Nat} (hr : InRun ρ x Sr) (hp : Placed code k) (hx : Ok x) {c : Gp} {N : Cut2} {sN : Sym → List (Nat × Sym)} {Z : SBool} {lv : List Leaf}
    (hw : run code jt cuts c.h.i c.h.S = some lv) (hlv : ∀ lf ∈ lv, PowLeaf c N sN Z lf)
    (hret : ∀ lf ∈ lv, ∀ env, lf.stop.RetOk env k)
    (hNr : N.rs.length = 8) (hNa : N.aliases = []) {F QN : (Nat → BitVec 64) → MachineData → Prop} (hF : Keeps x F) {b : Nat}
    (hZ : ∀ g d, F g d → Z.eval (c.h.envAt k g d) = false)
    (hN : ∀ g d d' v, F g d → Same x d d' → v.eval (c.h.envAt k g d) = gWord b → QN (gOf (sN v) (c.h.envAt k g d)) d')
    {e : Nat} (hA : At k x bf c.h (PowQ F b e) g st) :
    Eventually ρ.tr (fun st' ↦ ∃ g', At k x bf N QN g' st') st := by
  induction e using Nat.strongRecOn generalizing g st with
  | ind e ih =>
    obtain ⟨-, he0, he, h52, h53, hpw, hf⟩ := hA.p
    obtain ⟨e1, e2, e3, e4⟩ := exp_eval (env := c.h.envAt k g st.data) he h52 h53
    refine hA.walk hr hp hx hw (allOf_of_forall fun lf hl ↦ hret lf hl _) (allOf_of_forall fun lf hl st' h ↦ ?_)
    have hm := h.1
    rcases hlv lf hl with hz | ⟨v, odd, hv, hev, hr⟩
    · have := holds_cond h hz
      rw [hZ g st.data hf] at this
      cases this
    · have hodd : odd = decide (e % 2 = 1) := by
        have := holds_cond h hev
        rw [e4] at this
        cases odd <;> simp only [Bool.not_false, Bool.not_true, decide_eq_true_eq, decide_eq_false_iff_not] at this <;>
          simp only [Bool.true_eq, Bool.false_eq, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
      have hval : v.eval (c.h.envAt k g st.data) = if e % 2 = 1 then mul64 (g 50) (g 51) else g 50 := by
        rcases hv with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
        · rw [h'] at hodd
          rw [ite_eq_right (by simpa using hodd)]
          rfl
        · rw [h'] at hodd
          rw [ite_eq_left (by simpa using hodd)]
          exact prodS_eval _ _
      have hpow : powAcc (v.eval (c.h.envAt k g st.data)) (square64 (g 51)) (e / 2) = gWord b := by
        rw [hval, ← powAcc_pos _ _ (by omega : e ≠ 0), hpw]
      rcases hr with ⟨hs, h0, hok⟩ | ⟨hs, h0, hok⟩
      · have hpc := h.2.2
        rw [hs] at hpc
        have h0' := holds_cond h h0
        rw [e3, decide_eq_false_iff_not] at h0'
        refine ih (e / 2) (by omega) (edge0 hx hA hm hpc hok (Q' := PowQ F b (e / 2)) rfl rfl fun hS ↦ ?_)
        refine ⟨by omega, by omega, e1, e2, ?_, hF g _ _ _ (fun j hj ↦ gOf_none fun q hq ↦ ?_) hS hf⟩
        · show powAcc (v.eval _) ((sqS (.var 51)).eval _) (e / 2) = _
          rw [sqS_eval]
          exact hpow
        · simp only [sTurn, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> simp only <;> omega
      · have hpc := h.2.2
        rw [hs] at hpc
        have h0' := holds_cond h h0
        rw [e3, decide_eq_true_eq] at h0'
        rw [h0', powAcc_zero] at hpow
        exact .done _ ⟨_, edge0 hx hA hm hpc hok hNr hNa fun hS ↦ hN _ _ _ _ hf hS hpow⟩

end

end

end ProverAsm.Bus.X64.LeafFill
