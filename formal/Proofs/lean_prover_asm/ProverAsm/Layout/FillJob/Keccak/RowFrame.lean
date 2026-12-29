module

public import ProverAsm.Layout.FillJob.Keccak.RowEdge

/-!
# `KECCAK`'s rows: values in frame words

`FrW`: frame words (offsets from the frame region's base) hold values of row `j`. `frOk` checks a leaf for a list of
such words: each is stored whole with a value known at the cut, or was held before and no store meets it. `frW_leaf`:
then the words hold after the leaf; `frW_load`: a load of one at a cut is its value.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (frameSize)

@[expose] public section

/-- **Frame words hold values**: at offset `p.1` of the frame region, the low `p.2.1` bytes of the value `p.2.2`. -/
def FrW [Kraken.Labels] (J : Job) (j : Nat) (L : List (Nat × Nat × Val)) (m : MachineData) : Prop :=
  ∀ p ∈ L, ∀ u < p.2.1, m.dmem.get? (Fragment.fragBase J.m0 + BitVec.ofNat 64 (p.1 + u)) =
    some (Sym.byteOf (J.val j p.2.2) u)

/-- **A leaf leaves the words `L'`**, from `L` and the values `K` known at the cut. -/
def frOk (K : List (Sym × Val)) (L L' : List (Nat × Nat × Val)) (S : SState) : Bool :=
  L'.all fun p => Nat.ble (p.1 + p.2.1) (frameSize + 8) &&
    ((offWs S.mem 0 p.1 p.2.1 && L.contains p) || match firstOverlap 0 p.1 p.2.1 S.mem with
      | some w => Nat.beq w.off p.1 && Nat.beq w.n p.2.1 && K.contains (w.v, p.2.2)
      | none => false)

/-- The frame words' loads and their values. -/
def frK (L : List (Nat × Nat × Val)) : List (Sym × Val) := L.map fun p => (.load 0 p.1 p.2.1, p.2.2)

/-- The words are 8 bytes, or an index's 4. -/
def szOk (L : List (Nat × Nat × Val)) : Bool :=
  L.all fun p => Nat.beq p.2.1 8 || (Nat.beq p.2.1 4 && match p.2.2 with | .ix _ => true | _ => false)

end

public section
variable [Host] {k : Nat} {J : Job}

theorem frW_leaf {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat} {L L' : List (Nat × Nat × Val)}
    (hL : FrW J j L st.data) {K : List (Sym × Val)} (hK : ∀ p ∈ K, p.1.eval (A.envAt k g st.data) = J.val j p.2)
    {S : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S d) (h : frOk K L L' S = true) :
    FrW J j L' d := by
  intro p hp u hu
  have h := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, List.contains_iff_mem] at h
  obtain ⟨hle, h⟩ := h
  have hr := frame_region hcA.k hA st.data
  have hsz : shape.fs = frameSize + 8 := rfl
  rcases h with ⟨ho, hin⟩ | h
  · have hs := ProverAsm.Bus.X64.LayoutTables.untouched_same hm hr (by rw [hsz]; exact hle)
      (untouched_of_offWs ho) u hu
    rw [add_off] at hs
    exact hs.trans (hL p hin u hu)
  · split at h
    · rename_i w hw
      simp only [Bool.and_eq_true, Nat.beq_eq, List.contains_iff_mem] at h
      obtain ⟨⟨hoff, hn⟩, hv⟩ := h
      rw [hm.mem 0 _ _ hr _ (by rw [hsz]; omega)]
      unfold memByte
      rw [findWrite_some hw (by omega) (by omega) (by omega), hoff, Nat.add_sub_cancel_left]
      exact congrArg (fun x => some (Sym.byteOf x u)) (hK _ hv)
    · cases h

theorem frW_load {A : Cut2} (hcA : RCut A) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {j : Nat} (hlt : ∀ i, J.ix j i < 2 ^ 32)
    {L : List (Nat × Nat × Val)} (hL : FrW J j L st.data) (hs : szOk L = true) :
    ∀ p ∈ frK L, p.1.eval (A.envAt k g st.data) = J.val j p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hr := frame_region hcA.k hA st.data
  have hv : (J.val j q.2.2).toNat < 2 ^ (8 * q.2.1) := by
    have h := List.all_eq_true.mp hs q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
    rcases h with h | ⟨h, hx⟩
    · rw [h]; exact (J.val j q.2.2).isLt
    · split at hx
      · rename_i i hi
        rw [h, hi]
        show (BitVec.ofNat 64 (J.ix j i)).toNat < _
        rw [BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hlt i)
      · cases hx
  show (A.envAt k g st.data).load 0 q.1 q.2.1 = _
  unfold Env.load
  have e : (List.range q.2.1).map (fun i => ((A.envAt k g st.data).mem0.get?
      ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (q.1 + i))).getD 0) =
      (List.range q.2.1).map fun i => Sym.byteOf (J.val j q.2.2) (0 + i) :=
    List.map_congr_left fun i hi => by
      rw [Env.base_eq hr, Nat.zero_add]
      exact congrArg (·.getD 0) (hL q hq i (List.mem_range.mp hi))
  rw [e, ofBytes_byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hv, BitVec.ofInt_natCast,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end ProverAsm.Layout.FillJob.Keccak
