module

public import ProverAsm.Bus.X64.Products.Slots.Words
public import ProverAsm.Bus.X64.Products.Slots.Effect
import ProverAsm.Bus.X64.Products.Slots.Admissible
import ProverAsm.Heavy

/-!
# The sum over the slots

`slots_sum`: after the claims of a `drain_into_slots` job without other outputs, from slots that are empty, the slots' values add up to the tasks' values, word by word, in whatever order and by whatever workers the
claims ran; and each slot's tag is `0` or `1`.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus LeanVM.Parameters

@[expose] public section

/-- The XOR of the words `f i` for `i` in `l`. -/
def xorAll (f : Nat → BitVec 64) (l : List Nat) : BitVec 64 := l.foldl (fun a i ↦ a ^^^ f i) 0

/-- Word `w` of the value of slot `s`, zero if the slot is empty. -/
def slotWord (y : SlotView) (d : DataMem) (w s : Nat) : BitVec 64 := accW (y.vals d (y.slot s)) w

/-- Each slot's tag says that it is empty or not. -/
def TagsOk (y : SlotView) (d : DataMem) : Prop := ∀ s < y.T, wordOf d (y.slot s) 8 = 0 ∨ wordOf d (y.slot s) 8 = 1

end

public section

theorem xorAll_from (f : Nat → BitVec 64) : ∀ (l : List Nat) (a : BitVec 64), l.foldl (fun a i ↦ a ^^^ f i) a = a ^^^ xorAll f l
  | [], a => by rw [xorAll, List.foldl_nil, List.foldl_nil]; exact (BitVec.xor_zero).symm
  | i :: l, a => by
    rw [List.foldl_cons, xorAll, List.foldl_cons, xorAll_from f l, xorAll_from f l, BitVec.xor_assoc, show (0 : BitVec 64) ^^^ f i = f i from BitVec.zero_xor]

theorem xorAll_cons (f : Nat → BitVec 64) (i : Nat) (l : List Nat) : xorAll f (i :: l) = f i ^^^ xorAll f l := by
  rw [xorAll, List.foldl_cons, xorAll_from, show (0 : BitVec 64) ^^^ f i = f i from BitVec.zero_xor]

theorem xorAll_append (f : Nat → BitVec 64) (l l' : List Nat) : xorAll f (l ++ l') = xorAll f l ^^^ xorAll f l' := by
  rw [xorAll, List.foldl_append, xorAll_from]
  rfl

theorem xorAll_congr {f g : Nat → BitVec 64} {l : List Nat} (h : ∀ i ∈ l, f i = g i) : xorAll f l = xorAll g l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [xorAll_cons, xorAll_cons, h i (.head _), ih fun j hj ↦ h j (.tail _ hj)]

/-- One term changes. -/
theorem xorAll_update {f g : Nat → BitVec 64} {v : BitVec 64} {i : Nat} : ∀ {l : List Nat}, l.Nodup → i ∈ l → g i = f i ^^^ v → (∀ j ∈ l, j ≠ i → g j = f j) → xorAll g l = xorAll f l ^^^ v
  | [], _, h, _, _ => nomatch h
  | j :: l, hn, h, hi, hj => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    rw [xorAll_cons, xorAll_cons]
    rcases List.mem_cons.mp h with rfl | h
    · rw [hi, xorAll_congr fun k hk ↦ hj k (.tail _ hk) fun e ↦ n1 (e ▸ hk), BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm v]
    · rw [hj j (.head _) fun e ↦ n1 (e ▸ h), xorAll_update n2 h hi fun k hk ↦ hj k (.tail _ hk), BitVec.xor_assoc]

theorem xorAll_zero {f : Nat → BitVec 64} {l : List Nat} (h : ∀ i ∈ l, f i = 0) : xorAll f l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [xorAll_cons, h i (.head _), ih fun j hj ↦ h j (.tail _ hj)]; rfl

/-- The sum of a claim, word by word. -/
theorem accW_accAt {val : Nat → List E} {k : Nat} (hval : ∀ j, (val j).length = k) {v0 : List E} (h0 : v0.length = k) {w : Nat} (hw : w < 3 * k) (start : Nat) :
    ∀ n, accW (accAt val start v0 (start + n)) w = accW v0 w ^^^ xorAll (fun j ↦ accW (val j) w) (List.range' start n)
  | 0 => by rw [Nat.add_zero, accAt_start]; exact (BitVec.xor_zero).symm
  | n + 1 => by
    rw [← Nat.add_assoc, accW_accAt_succ hval (Nat.le_add_right _ _) h0 hw, accW_accAt hval h0 hw start n, List.range'_1_concat, xorAll_append, xorAll_cons, BitVec.xor_assoc]
    congr 2
    exact (BitVec.xor_zero).symm

section
variable [Kraken.Labels] {y : SlotView} {val : Nat → List E}

omit [Kraken.Labels] in
/-- A claim without other outputs. -/
theorem slotJobEff_none (c : Claim) (d : DataMem) : slotJobEff y val (fun _ d ↦ d) c d = y.slotEff val c d := by
  rw [slotJobEff]
  congr 1
  unfold loopEff
  generalize List.range' _ _ = l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons]; exact ih

omit [Kraken.Labels] in
/-- **One claim**: its worker's slot gets its tasks' values, the other slots are as before. -/
theorem slot_claim (hst : 8 + 24 * y.k ≤ y.stride) (hnw : y.slots.toNat + y.stride * y.T < 2 ^ 64) (hval : ∀ j, (val j).length = y.k) {c : Claim} (hw : c.worker < y.T) (hc : c.start ≤ c.stop) {d : DataMem} (ht : TagsOk y d) :
    TagsOk y (y.slotEff val c d) ∧ ∀ w < 3 * y.k, slotWord y (y.slotEff val c d) w c.worker = slotWord y d w c.worker ^^^ xorAll (fun j ↦ accW (val j) w) (List.range' c.start (c.stop - c.start)) ∧
      ∀ s < y.T, s ≠ c.worker → slotWord y (y.slotEff val c d) w s = slotWord y d w s := by
  have le : ∀ {s : Nat}, s < y.T → y.stride * s + y.stride ≤ y.stride * y.T := fun hs ↦ by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hs
  have hk : 8 + 24 * y.k < 2 ^ 64 := by have := le hw; omega
  have at' : ∀ {s : Nat}, s < y.T → (y.slot s).toNat = y.slots.toNat + y.stride * s := fun hs ↦ Sym.toNat_add_ofNat _ _ (by have := le hs; omega)
  have out : ∀ {s : Nat}, s < y.T → s ≠ c.worker → ∀ q, InRange (y.slot s) (8 + 24 * y.k) q → (y.slotEff val c d).get? q = d.get? q := fun {s} hs hne q hq ↦ by
    exact SlotView.slotEff_same hk val c d (SlotView.slotB_apart hst hnw hs hw hne hq)
  let acc := accAt val c.start (y.vals d (y.slot c.worker)) c.stop
  have hl0 : (y.vals d (y.slot c.worker)).length = y.k := SlotView.length_vals d _
  have hl : acc.length = y.k := length_accAt hval c.start hl0 c.stop
  have hb : y.slotBytes val c d = LeanVM.Protocol.KeccakHash.wordBytes (1 : UInt64) ++ acc.flatMap E.toBytes := rfl
  have h8 : (LeanVM.Protocol.KeccakHash.wordBytes (1 : UInt64)).length = 8 := by simp [LeanVM.Protocol.KeccakHash.wordBytes]
  have hlen : (y.slotBytes val c d).length = 8 + 24 * y.k := by rw [hb, List.length_append, h8, SlotView.length_flatMap_toBytes, hl]
  have byte : ∀ i < 8 + 24 * y.k, (y.slotEff val c d).get? (off (y.slot c.worker) i) = some ((y.slotBytes val c d).getD i 0) := fun i hi ↦ by
    have e : (off (y.slot c.worker) i - y.slot c.worker).toNat = i := by rw [off, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [SlotView.get?_slotEff hk, e, hlen, ite_eq_left hi]
  have tag : wordOf (y.slotEff val c d) (y.slot c.worker) 8 = 1 := by
    refine (wordAt_of_digits (v := 1) (by decide) fun i hi ↦ ?_).2
    have := byte i (by omega)
    rw [off] at this
    rw [this, hb, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [h8]; exact hi), ← List.getD_eq_getElem?_getD]
    exact congrArg some ((by decide : ∀ i < 8, (LeanVM.Protocol.KeccakHash.wordBytes (1 : UInt64)).getD i 0 = UInt8.ofNat (1 / 256 ^ i)) i hi)
  have es : EsAt (y.slotEff val c d) (off (y.slot c.worker) 8) acc := by
    refine ⟨?_, fun i hi ↦ ?_⟩
    · have := at' hw
      have := le hw
      have e : (off (y.slot c.worker) 8).toNat = (y.slot c.worker).toNat + 8 := Sym.toNat_add_ofNat _ _ (by omega)
      unfold NoWrap
      rw [e, hl]
      omega
    · have hi' : i < 24 * y.k := by rwa [SlotView.length_flatMap_toBytes, hl] at hi
      rw [off_add, byte (8 + i) (by omega), hb, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [h8]; omega), h8, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi, Option.getD_some]
  refine ⟨fun s hs ↦ ?_, fun w hwk ↦ ⟨?_, fun s hs hne ↦ ?_⟩⟩
  · by_cases e : s = c.worker
    · exact .inr (e ▸ tag)
    · rw [wordOf_congr fun i hi ↦ out hs e _ (inRange_off_self (by omega))]
      exact ht s hs
  · rw [slotWord, accW_vals _ _ _ hwk, tag, ite_eq_left (by decide), ← off_add, slotWord]
    refine (wordOf_esAt es (by rw [hl]; exact hwk)).trans ?_
    have := accW_accAt hval hl0 hwk c.start (c.stop - c.start)
    rwa [show c.start + (c.stop - c.start) = c.stop by omega] at this
  · rw [slotWord, slotWord, SlotView.vals_congr fun p hp ↦ out hs hne p hp]

omit [Kraken.Labels] in
/-- **The slots add up to the tasks.** -/
theorem slots_sum (hst : 8 + 24 * y.k ≤ y.stride) (hnw : y.slots.toNat + y.stride * y.T < 2 ^ 64) (hval : ∀ j, (val j).length = y.k) {n : Nat} : ∀ {cs : List Claim} {a : Nat} {d : DataMem}, Tiles y.T a n cs → a ≤ n → TagsOk y d →
    TagsOk y (runClaims (slotJobEff y val fun _ d ↦ d) cs d) ∧ ∀ w < 3 * y.k, xorAll (slotWord y (runClaims (slotJobEff y val fun _ d ↦ d) cs d) w) (List.range y.T) =
      xorAll (slotWord y d w) (List.range y.T) ^^^ xorAll (fun j ↦ accW (val j) w) (List.range' a (n - a))
  | [], a, d, h, ha, ht => ⟨ht, fun w _ ↦ by rw [show n - a = 0 from Nat.sub_eq_zero_of_le h]; exact (BitVec.xor_zero).symm⟩
  | c :: cs, a, d, ⟨h1, h2, h3, h4, h5⟩, ha, ht => by
    obtain ⟨t1, k1⟩ := slot_claim hst hnw hval h4 (by omega) ht
    rw [runClaims, slotJobEff_none]
    obtain ⟨t2, k2⟩ := slots_sum hst hnw hval h5 h3 t1
    refine ⟨t2, fun w hw ↦ ?_⟩
    obtain ⟨k3, k4⟩ := k1 w hw
    rw [k2 w hw, xorAll_update (i := c.worker) List.nodup_range (List.mem_range.mpr h4) k3 fun s hs hne ↦ k4 s (List.mem_range.mp hs) hne, BitVec.xor_assoc, ← xorAll_append, h1]
    congr 2
    rw [show n - a = (c.stop - a) + (n - c.stop) by omega, ← List.range'_append_1, show a + (c.stop - a) = c.stop by omega]

end

end

#guard_axioms slots_sum

end ProverAsm.Bus.X64.Products
