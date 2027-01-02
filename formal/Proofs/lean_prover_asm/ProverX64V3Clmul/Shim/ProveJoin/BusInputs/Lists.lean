import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Callees
import ProverAsm.Heavy

/-!
# The loop over the six tables: its state

The code makes three lists of pairs, the sources of the push, the pull and the count side's blocks. `Loop` is what it holds in table `t`: the lists so far, the tables from `t` on in the result of `tables`, and the frame's words.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.LayoutTables (TableAt TableShape)
open ProverAsm.Model.Layout.Verifier (tablesRs)

/-- The sources of the push side's blocks, and of the pull side's: the framework's three, then `t + 2` for each block of table `t`. -/
def srcB : List Nat := [0, 1, 0] ++ (List.range 6).flatMap fun t ↦ List.replicate (nB t) (t + 2)
/-- The sources of the count side's blocks. -/
def srcC : List Nat := (List.range 6).flatMap fun t ↦ List.replicate (nC t) (t + 2)

theorem src_lengths : srcB.length = 59 ∧ srcC.length = 49 := by decide
theorem srcB_at : ∀ t < 6, aB (t + 1) = aB t + nB t ∧ 0 < nB t ∧ ∀ i < nB t, srcB.getD (aB t + i) 0 = t + 2 := by decide
theorem srcC_at : ∀ t < 6, aC (t + 1) = aC t + nC t ∧ 0 < nC t ∧ ∀ i < nC t, srcC.getD (aC t + i) 0 = t + 2 := by decide
theorem a_small : ∀ t < 7, aB t ≤ 59 ∧ aC t ≤ 49 := by decide

/-- **A list of `n` sources** in the `RawVec` `v`: the first word of each pair. -/
structure PList (d : DataMem) (v : VecHdr) (n : Nat) (src : List Nat) : Prop where
  room : n ≤ v.cap.toNat
  top : v.cap.toNat < 2 ^ 60
  vals : ∀ j < n, WordAt d (v.ptr + BitVec.ofNat 64 (16 * j)) 8 (src.getD j 0)

/-- The words of the frame, by offset. -/
def Ws (m0 : MachineData) (d : DataMem) (ws : List (Nat × Nat)) : Prop := ∀ p ∈ ws, WordAt d (fr m0 p.1) 8 p.2

theorem Ws.keep {m0 : MachineData} {d d' : DataMem} {ws : List (Nat × Nat)} {L : List (Nat × Nat)} (h : Ws m0 d ws) (hf : FrSame m0 L d d') (hc : (ws.map (·.1)).all (fun o ↦ clear L o 8 && Nat.ble (o + 8) 2888) = true) : Ws m0 d' ws := fun p hp ↦ by
  have := List.all_eq_true.mp hc p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  rw [Bool.and_eq_true, Nat.ble_eq] at this
  exact hf.word this.1 this.2 (h p hp)

theorem Ws.sub {m0 : MachineData} {d : DataMem} {ws ws' : List (Nat × Nat)} (h : Ws m0 d ws) (hs : ∀ p ∈ ws', p ∈ ws) : Ws m0 d ws' := fun p hp ↦ h p (hs p hp)

/-- Words of eight bytes at an offset in a range that stayed. -/
theorem word_block {d d' : DataMem} {b : BitVec 64 × Nat} {o v : Nat} (hs : ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) (ho : o + 8 ≤ b.2) (h : WordAt d (b.1 + BitVec.ofNat 64 o) 8 v) : WordAt d' (b.1 + BitVec.ofNat 64 o) 8 v :=
  h.of_agree fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hs _ (inRange_lt' (by omega))

theorem block_cap {v : VecHdr} {n : Nat} (h0 : 0 < n) (h : n ≤ v.cap.toNat) : v.block 16 = [(v.ptr, 16 * v.cap.toNat)] := by
  unfold VecHdr.block
  rw [ite_eq_right]
  intro e
  rw [e] at h
  simp at h
  omega

theorem PList.keep {d d' : DataMem} {v : VecHdr} {n : Nat} {src : List Nat} (h : PList d v n src) (hs : OwnSame (v.block 16) d d') : PList d' v n src :=
  ⟨h.room, h.top, fun j hj ↦ word_block (b := (v.ptr, 16 * v.cap.toNat)) (fun q hq ↦ hs _ (by rw [block_cap (Nat.lt_of_le_of_lt (Nat.zero_le j) hj) h.room]; exact List.mem_singleton_self _) q hq) (by have := h.room; simp only; omega) (h.vals j hj)⟩

/-- **The blocks of the tables from `t` on.** -/
def rest (ss : List TableShape) (t : Nat) : List (BitVec 64 × Nat) := (ss.drop t).flatMap TableShape.blocks

theorem rest_cons {ss : List TableShape} {t : Nat} (h : t < ss.length) : rest ss t = ss[t].blocks ++ rest ss (t + 1) := by
  unfold rest
  rw [List.drop_eq_getElem_cons h, List.flatMap_cons]

/-- **The tables from `t` on** are in the buffer `tp`. -/
def TabsAt (d : DataMem) (tp : BitVec 64) (ss : List TableShape) (t : Nat) : Prop := ∀ i (h : i < tablesRs.length) (h' : i < ss.length), t ≤ i → TableAt d (off tp (104 * i)) tablesRs[i] ss[i]

theorem TabsAt.keep {d d' : DataMem} {tp : BitVec 64} {ss : List TableShape} {t z : Nat} (h : TabsAt d tp ss t) (hz : 624 ≤ z) (h6 : tablesRs.length = 6) (hs : ∀ q, InRange tp z q → d'.get? q = d.get? q) (hr : OwnSame (rest ss t) d d') : TabsAt d' tp ss t :=
  fun i hi hi' ht ↦ (h i hi hi' ht).move (fun j hj ↦ by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs _ (inRange_lt' (by omega))) fun q ⟨b, hb, hq⟩ ↦ hr b (List.mem_flatMap.mpr ⟨ss[i], List.mem_drop_iff_getElem.mpr ⟨i - t, by omega, by simp only [Nat.add_sub_cancel' ht]⟩, hb⟩) q hq

section
variable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks W : List (BitVec 64 × Nat)) (m0 : MachineData) (lines' : Nat → BitVec 64 × Nat)
  (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (s0 : MachineState)

/-- The stretch's blocks in the loop. -/
abbrev loopXs (vP vQ vC : VecHdr) (tp : BitVec 64) (tc : Nat) (ss : List TableShape) (t : Nat) : List (BitVec 64 × Nat) := vP.block 16 ++ (vQ.block 16 ++ (vC.block 16 ++ ((tp, 104 * tc) :: rest ss t)))

/-- The words of the frame that the loop keeps: the sides' lengths, and where the tables are. -/
abbrev loopW (tp : BitVec 64) (tc : Nat) : List (Nat × Nat) := [(72, 59), (80, tc), (88, 59), (136, 49), (96, tp.toNat), (104, (tp + 624#64).toNat)]

/-- **The loop in table `t`**: the lists have `nP`, `nQ` and `nZ` sources. -/
structure Loop (f : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (vP vQ vC : VecHdr) (nP nQ nZ : Nat) (tp : BitVec 64) (tc : Nat) (ss : List TableShape) (t : Nat) (st : MachineState) : Prop where
  now : Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 f (loopXs vP vQ vC tp tc ss t) σ' own st
  six : ss.length = 6 ∧ 6 ≤ tc
  P : PList st.data.dmem vP nP srcB
  Q : PList st.data.dmem vQ nQ srcB
  C : PList st.data.dmem vC nZ srcC
  hP : WordAt st.data.dmem (fr m0 1264) 8 vP.cap.toNat ∧ WordAt st.data.dmem (fr m0 1272) 8 vP.ptr.toNat
  hQ : WordAt st.data.dmem (fr m0 1712) 8 vQ.cap.toNat ∧ WordAt st.data.dmem (fr m0 1720) 8 vQ.ptr.toNat
  hC : WordAt st.data.dmem (fr m0 320) 8 vC.cap.toNat ∧ WordAt st.data.dmem (fr m0 328) 8 vC.ptr.toNat
  ws : Ws m0 st.data.dmem (loopW tp tc)
  tabs : TabsAt st.data.dmem tp ss t

end

#guard_axioms TabsAt.keep
#guard_axioms srcB_at

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
