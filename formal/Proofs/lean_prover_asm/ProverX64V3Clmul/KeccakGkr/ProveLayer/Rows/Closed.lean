module

public import Elf.X64.Sym.Basic
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# Symbolic values of one variable (x86-64)

`clS v x e`: the value of `e` where the variable `v` is `x` and `e` has no other; so the indices that the code computes from a loop's counter are checked for each of its values (`clS_sound`).
`panOk`: for each value below `n` the walk's leaves but those at `b` have a condition that fails (`TAt.noPanic`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

mutual

/-- The value of an expression in the variable `v`, whose value is `x`. -/
def clS (v : Nat) (x : BitVec 64) : Sym → Option (BitVec 64)
  | .lit n => some (BitVec.ofNat 64 n)
  | .var i => if i = v then some x else none
  | .bin op w a b => (clS v x a).bind fun a ↦ (clS v x b).map fun b ↦ op.apply w a b
  | .un op w a => (clS v x a).map fun a ↦ op.apply w a
  | .ite c a b => (clB v x c).bind fun c ↦ (clS v x a).bind fun a ↦ (clS v x b).map fun b ↦ if c then a else b
  | _ => none

/-- … of a condition. -/
def clB (v : Nat) (x : BitVec 64) : SBool → Option Bool
  | .lit b => some b
  | .not b => (clB v x b).map (!·)
  | .and b c => (clB v x b).bind fun b ↦ (clB v x c).map fun c ↦ b && c
  | .or b c => (clB v x b).bind fun b ↦ (clB v x c).map fun c ↦ b || c
  | .cmp op w a b => (clS v x a).bind fun a ↦ (clS v x b).map fun b ↦ op.apply w a b
  | _ => none

end
/-- The leaves of a walk but those at `b` are calls that return to `r` and need a condition that fails, for each value of the variable `v` below `n`. -/
def panOk (v n b r : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ decide (lf.stop = .at b) || (match lf.stop with | .call _ i => decide (i = r) | _ => false) &&
    (List.range n).all fun i ↦ lf.conds.any fun q ↦ decide (clB v (BitVec.ofNat 64 i) q.1 = some !q.2)


end

public section

mutual

theorem clS_sound [Kraken.Labels] {env : Env} {v : Nat} {x : BitVec 64} (hx : env.vars v = x) : ∀ {e : Sym} {y : BitVec 64}, clS v x e = some y → e.eval env = y
  | .lit _, _, h => by cases h; rfl
  | .var i, _, h => by
    simp only [clS] at h
    split at h
    · rename_i e; cases h; rw [← hx, ← e]; rfl
    · cases h
  | .bin _ _ a b, _, h => by
    simp only [clS, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    rw [← clS_sound hx h1, ← clS_sound hx h2]; rfl
  | .un _ _ a, _, h => by
    simp only [clS, Option.map_eq_some_iff] at h
    obtain ⟨_, h1, rfl⟩ := h
    rw [← clS_sound hx h1]; rfl
  | .ite c a b, _, h => by
    simp only [clS, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, h0, _, h1, _, h2, rfl⟩ := h
    rw [← clB_sound hx h0, ← clS_sound hx h1, ← clS_sound hx h2]; rfl
  | .reg _, _, h | .ptr _ _, _, h | .label _, _, h | .load _ _ _, _, h | .loadx _ _ _ _, _, h | .retAddr, _, h | .vreg _ _, _, h | .tern _ _ _ _ _, _, h => by simp [clS] at h

theorem clB_sound [Kraken.Labels] {env : Env} {v : Nat} {x : BitVec 64} (hx : env.vars v = x) : ∀ {e : SBool} {y : Bool}, clB v x e = some y → e.eval env = y
  | .lit _, _, h => by cases h; rfl
  | .not b, _, h => by
    simp only [clB, Option.map_eq_some_iff] at h
    obtain ⟨_, h1, rfl⟩ := h
    rw [← clB_sound hx h1]; rfl
  | .and b c, _, h => by
    simp only [clB, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    rw [← clB_sound hx h1, ← clB_sound hx h2]; rfl
  | .or b c, _, h => by
    simp only [clB, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    rw [← clB_sound hx h1, ← clB_sound hx h2]; rfl
  | .cmp _ _ a b, _, h => by
    simp only [clB, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, h1, _, h2, rfl⟩ := h
    rw [← clS_sound hx h1, ← clS_sound hx h2]; rfl
  | .beq _ _, _, h | .ite _ _ _, _, h | .msb _ _, _, h | .flagCF, _, h | .flagZF, _, h | .flagSF, _, h | .flagOF, _, h => by simp [clB] at h

end

/-- **A walk past bounds checks** that never fail. -/
theorem TAt.noPanic [Host] {k : Nat} {c : LCall} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {code : List Directive} {jt : List (Nat × Nat)} {cts : List Nat}
    {lv : List Leaf} {v n b i : Nat} {R : MachineState → Prop} (hp : Placed code k) (hA : TAt k c A P g st) (hw : run code jt cts A.i A.S = some lv)
    (h : panOk v n b A.ret ((run code jt cts A.i A.S).getD []) = true) (hi : i < n) (hv : g v = BitVec.ofNat 64 i)
    (cont : AllOf (fun lf ↦ lf.stop = .at b → ∀ st1, Match (A.envAt k g st.data) lf.S st1.data → CondsOk (A.envAt k g st.data) lf.conds → st1.pc = Host.addrOf (k + b) → Eventually (step1 Host.exe) R st1) lv) :
    Eventually (step1 Host.exe) R st := by
  rw [hw] at h
  have h' := List.all_eq_true.mp h
  refine hA.walk hp hw (allOf_of_forall fun lf hlf ↦ ?_) (allOf_of_forall fun lf hlf st1 ⟨hm, hc, hst⟩ ↦ ?_)
  · have := h' lf hlf
    rcases Bool.or_eq_true_iff.mp this with e | e
    · rw [of_decide_eq_true e]; trivial
    · have e := (Bool.and_eq_true_iff.mp e).1
      split at e
      · rename_i e2
        rw [e2, of_decide_eq_true e]
        rfl
      · cases e
  · rcases Bool.or_eq_true_iff.mp (h' lf hlf) with e | e
    · have e := of_decide_eq_true e
      rw [e] at hst
      exact mem_of_allOf cont hlf e st1 hm hc hst
    · obtain ⟨q, hq, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp e).2 i (List.mem_range.mpr hi))
      have h1 := clB_sound (env := A.envAt k g st.data) hv (of_decide_eq_true e)
      have h2 := mem_of_allOf hc hq
      rw [h1] at h2
      cases hq2 : q.2 <;> rw [hq2] at h2 <;> cases h2

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.clS_sound
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.TAt.noPanic
