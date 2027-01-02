module

public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Contract.Whir.Layout
import ProverAsm.Heavy

/-!
# Jobs whose claims write elements of fixed values

A claim `c` of such a job writes the bytes `W c` of `K` bytes from `b`, which hold the elements `new`. `elemEff`: that effect; unlike one that writes the whole buffer back it is confined to `W c` in each memory
(`elem_conf`). `ClaimRunAlloc.elem`: a contract with either effect gives the other. `elem_run`: the buffer after all claims.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open LeanVM.Parameters

@[expose] public section

/-- The bytes `f` at the places of `P` among the first `n` from `b`. -/
def writeIf (d : DataMem) (b : BitVec 64) (P : BitVec 64 → Prop) [DecidablePred P] (f : Nat → UInt8) : Nat → DataMem
  | 0 => d
  | n + 1 => if P (b + BitVec.ofNat 64 n) then (writeIf d b P f n).insert (b + BitVec.ofNat 64 n) (f n) else writeIf d b P f n

/-- Byte `x` of the elements `new`. -/
def elemByte (new : Nat → E) (x : Nat) : UInt8 := (new (x / 24)).toBytes.getD (x % 24) 0

/-- **A claim writes its bytes of the elements `new`**, `K` bytes from `b`. -/
def elemEff (b : BitVec 64) (K : Nat) (W : Claim → BitVec 64 → Prop) [∀ c, DecidablePred (W c)] (new : Nat → E) (c : Claim) (d : DataMem) : DataMem := writeIf d b (W c) (elemByte new) K

end

public section

theorem get?_writeIf (d : DataMem) (b q : BitVec 64) (P : BitVec 64 → Prop) [DecidablePred P] (f : Nat → UInt8) : ∀ n, n ≤ 2 ^ 64 →
    (writeIf d b P f n).get? q = if (q - b).toNat < n ∧ P q then some (f (q - b).toNat) else d.get? q
  | 0, _ => by simp [writeIf]
  | n + 1, hn => by
    have ih := get?_writeIf d b q P f n (by omega)
    have e : b + BitVec.ofNat 64 n = q ↔ (q - b).toNat = n := by
      constructor
      · rintro rfl
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      · intro h
        rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    unfold writeIf
    by_cases hq : (q - b).toNat = n
    · have hq' := e.mpr hq
      rw [hq', hq]
      by_cases hp : P q
      · rw [ite_eq_left hp, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
        simp [hp]
      · rw [ite_eq_right hp, ih]
        simp [hp]
    · have hne : ¬ b + BitVec.ofNat 64 n = q := fun h ↦ hq (e.mp h)
      have h1 : ((q - b).toNat < n + 1 ∧ P q) ↔ ((q - b).toNat < n ∧ P q) := and_congr_left fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      have h2 : (if P (b + BitVec.ofNat 64 n) then (writeIf d b P f n).insert (b + BitVec.ofNat 64 n) (f n) else writeIf d b P f n).get? q = (writeIf d b P f n).get? q := by
        split
        · rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?]
          simp [hne]
        · rfl
      rw [h2, ih]
      simp only [h1]

section
variable {b : BitVec 64} {K : Nat} {W R : Claim → BitVec 64 → Prop} [∀ c, DecidablePred (W c)] {new : Nat → E} {cell q : BitVec 64}

theorem elem_get (hK : K ≤ 18446744073709551616) (c : Claim) (d : DataMem) : (elemEff b K W new c d).get? q = if (q - b).toNat < K ∧ W c q then some (elemByte new (q - b).toNat) else d.get? q := get?_writeIf d b q (W c) _ K (by omega)

theorem elem_conf (hK : K ≤ 18446744073709551616) (hW : ∀ c q, W c q → (q - b).toNat < K) (hc : ∀ c i, i < 8 → ¬ W c (cell + BitVec.ofNat 64 i) ∧ ¬ R c (cell + BitVec.ofNat 64 i)) : Confined (elemEff b K W new) W R cell :=
  ⟨fun c d q hq ↦ by rw [elem_get hK, ite_eq_right fun h ↦ hq h.2], fun c d d' _ q hq ↦ by rw [elem_get hK, elem_get hK, ite_eq_left ⟨hW c q hq, hq⟩, ite_eq_left ⟨hW c q hq, hq⟩], hc⟩

/-- **The contract with the effect that writes the whole buffer back** gives that with `elemEff`. -/
theorem ClaimRunAlloc.elem [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {ids : Prop} {job : Job} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {N : Claim → Nat} {stop : MachineState → Prop} (hK : K ≤ 18446744073709551616)
    (hW : ∀ c q, W c q → (q - b).toNat < K) {eff : Claim → DataMem → DataMem}
    (he : ∀ c d, eff c d = writeBytes d b (fun x ↦ if W c (b + BitVec.ofNat 64 x) then (new (x / 24)).toBytes.getD (x % 24) 0 else (d.get? (b + BitVec.ofNat 64 x)).getD 0) K)
    (h : ClaimRunAlloc rt S T tbs ids job cell Inv J eff W R N stop) : ClaimRunAlloc rt S T tbs ids job cell Inv J (elemEff b K W new) W R N stop := fun c hc m hm hg hi hh ↦ by
  have e : (fun (bs : List (BitVec 64 × Nat)) (st : MachineState) ↦ bs = [] ∧ ClaimEnd (elemEff b K W new) W c m st) = fun bs st ↦ bs = [] ∧ ClaimEnd eff W c m st := by
    funext bs st
    unfold ClaimEnd
    have key : ∀ q, W c q → (elemEff b K W new c m.dmem).get? q = (eff c m.dmem).get? q := fun q hq ↦ by
      have hx := hW c q hq
      have ha : b + BitVec.ofNat 64 (q - b).toNat = q := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [elem_get hK, ite_eq_left ⟨hx, hq⟩, he, get?_writeBytes _ _ _ _ _ (by omega), ite_eq_left hx, ha, ite_eq_left hq]
      rfl
    refine propext (and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_)
    rw [key q hq]
  rw [e]
  exact h c hc m hm hg hi hh

/-- **A byte after claims**: one that some claim writes has the element's, another is as before. -/
theorem elem_claims (hK : K ≤ 18446744073709551616) (hW : ∀ c q, W c q → (q - b).toNat < K) : ∀ (cs : List Claim) (d : DataMem),
    ((∃ c ∈ cs, W c q) → (runClaims (elemEff b K W new) cs d).get? q = some (elemByte new (q - b).toNat)) ∧ ((∀ c ∈ cs, ¬ W c q) → (runClaims (elemEff b K W new) cs d).get? q = d.get? q)
  | [], d => ⟨fun ⟨c, hc, _⟩ ↦ absurd hc List.not_mem_nil, fun _ ↦ rfl⟩
  | c :: cs, d => by
    obtain ⟨h1, h2⟩ := elem_claims hK hW cs (elemEff b K W new c d)
    refine ⟨fun h ↦ ?_, fun h ↦ (h2 fun c' hc ↦ h c' (List.mem_cons_of_mem _ hc)).trans ?_⟩
    · show (runClaims (elemEff b K W new) cs (elemEff b K W new c d)).get? q = _
      by_cases hx : ∃ c' ∈ cs, W c' q
      · exact h1 hx
      · obtain ⟨c', hc, hw⟩ := h
        have hw : W c q := (List.mem_cons.mp hc).elim (fun e ↦ e ▸ hw) fun hc ↦ absurd ⟨c', hc, hw⟩ hx
        rw [h2 fun c' hc hw ↦ hx ⟨c', hc, hw⟩, elem_get hK, ite_eq_left ⟨hW c q hw, hw⟩]
    · rw [elem_get hK, ite_eq_right fun hw ↦ h c List.mem_cons_self hw.2]

/-- **Each task is in a claim** of a tiling. -/
theorem Tiles.cover {T : Nat} : ∀ {c n : Nat} {cs : List Claim}, Tiles T c n cs → ∀ i, c ≤ i → i < n → ∃ k ∈ cs, k.start ≤ i ∧ i < k.stop
  | c, n, [], h, i, h1, h2 => absurd (Nat.lt_of_lt_of_le h2 h) (Nat.not_lt.mpr h1)
  | c, n, k :: ks, ⟨e, _, _, _, h⟩, i, h1, h2 => by
    by_cases hi : i < k.stop
    · exact ⟨k, List.mem_cons_self, by omega, hi⟩
    · obtain ⟨k', hk, h3⟩ := Tiles.cover h i (by omega) h2
      exact ⟨k', List.mem_cons_of_mem _ hk, h3⟩

end

#guard_axioms elem_conf
#guard_axioms ClaimRunAlloc.elem
#guard_axioms elem_claims
#guard_axioms Tiles.cover

end

end ProverAsm.Runtime
