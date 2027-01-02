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

theorem word_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := h.2 ▸ ProverAsm.Runtime.wordOf_lt_pow d a 8

/-- A word whose bytes are at another address. -/
theorem word_move {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v) (hk : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a' n v := by
  refine ⟨fun i hi ↦ (congrArg Option.isSome (hk i hi)).trans (h.1 i hi), ?_⟩
  rw [← h.2]
  unfold wordOf
  exact congrArg List.sum (List.map_congr_left fun i hi ↦ by rw [hk i (List.mem_range.mp hi)])

/-- More pairs after the first `o`, in the same buffer. -/
theorem PList.fill {d d' : DataMem} {v : VecHdr} {o n : Nat} {src : List Nat} (h : PList d v o src) (hr : o + n ≤ v.cap.toNat) (hw : ∀ j < n, WordAt d' (v.ptr + BitVec.ofNat 64 (16 * (o + j))) 8 (src.getD (o + j) 0))
    (hk : ∀ i < 16 * o, d'.get? (v.ptr + BitVec.ofNat 64 i) = d.get? (v.ptr + BitVec.ofNat 64 i)) : PList d' v (o + n) src :=
  ⟨hr, h.top, fun j hj ↦ by
    by_cases hx : j < o
    · exact (h.vals j hx).of_agree fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk (16 * j + i) (by omega)
    · have := hw (j - o) (by omega)
      rwa [Nat.add_sub_cancel' (by omega : o ≤ j)] at this⟩

/-- The list in another buffer with the same bytes. -/
theorem PList.moved {d d' : DataMem} {v v' : VecHdr} {n : Nat} {src : List Nat} (h : PList d v n src) (hr : n ≤ v'.cap.toNat) (ht : v'.cap.toNat < 2 ^ 60)
    (hk : ∀ i < 16 * n, d'.get? (v'.ptr + BitVec.ofNat 64 i) = d.get? (v.ptr + BitVec.ofNat 64 i)) : PList d' v' n src :=
  ⟨hr, ht, fun j hj ↦ word_move (h.vals j hj) fun i hi ↦ by simp only [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hk (16 * j + i) (by omega)⟩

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

/-- **The loop in table `t`**: the lists have `nP`, `nQ` and `nZ` sources; `ws` has the words of the frame that it holds. -/
structure Loop (f : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (vP vQ vC : VecHdr) (nP nQ nZ : Nat) (tp : BitVec 64) (tc : Nat) (ss : List TableShape) (t : Nat) (ws : List (Nat × Nat)) (st : MachineState) : Prop where
  now : Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0 f (loopXs vP vQ vC tp tc ss t) σ' own st
  six : ss.length = 6 ∧ 6 ≤ tc
  P : PList st.data.dmem vP nP srcB
  Q : PList st.data.dmem vQ nQ srcB
  C : PList st.data.dmem vC nZ srcC
  hP : WordAt st.data.dmem (fr m0 1264) 8 vP.cap.toNat ∧ WordAt st.data.dmem (fr m0 1272) 8 vP.ptr.toNat
  hQ : WordAt st.data.dmem (fr m0 1712) 8 vQ.cap.toNat ∧ WordAt st.data.dmem (fr m0 1720) 8 vQ.ptr.toNat
  hC : WordAt st.data.dmem (fr m0 320) 8 vC.cap.toNat ∧ WordAt st.data.dmem (fr m0 328) 8 vC.ptr.toNat
  ws : Ws m0 st.data.dmem ws
  tabs : TabsAt st.data.dmem tp ss t

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W : List (BitVec 64 × Nat)} {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat}
  {own own'' own0 : List (BitVec 64 × Nat)} {d0 : DataMem} {s0 st st' : MachineState} {f f' nP nQ nZ tc t : Nat} {vP vQ vC vP' vQ' vC' : VecHdr} {tp : BitVec 64} {ss : List TableShape} {ws ws' : List (Nat × Nat)} {L : List (Nat × Nat)}

local notation "Lp" => Loop rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

omit [Host] in
theorem tables_six : tablesRs.length = 6 := by decide +kernel

/-- The offsets of the lists' headers. -/
abbrev hdrs : List Nat := [1264, 1272, 1712, 1720, 320, 328]

/-- **The loop after code that wrote the ranges `L` of the frame**, none of the lists' headers, and no byte of a block. -/
theorem Loop.keep (h : Lp f σ' own vP vQ vC nP nQ nZ tp tc ss t ws st) (N : Now f' (loopXs vP vQ vC tp tc ss t) σ'' own'' st') (hf : FrSame m0 L st.data.dmem st'.data.dmem) (hs : OwnSame (loopXs vP vQ vC tp tc ss t ++ own0) st.data.dmem st'.data.dmem)
    (hw : ∀ p ∈ ws', p ∈ ws) (hc : ((hdrs ++ ws'.map (·.1)).all fun o ↦ clear L o 8 && Nat.ble (o + 8) 2888) = true) : Lp f' σ'' own'' vP vQ vC nP nQ nZ tp tc ss t ws' st' := by
  rw [List.all_append, Bool.and_eq_true] at hc
  obtain ⟨c1, c2⟩ := hc
  have w : ∀ o ∈ hdrs, ∀ {v : Nat}, WordAt st.data.dmem (fr m0 o) 8 v → WordAt st'.data.dmem (fr m0 o) 8 v := fun o ho v hv ↦ by
    have := List.all_eq_true.mp c1 o ho
    rw [Bool.and_eq_true, Nat.ble_eq] at this
    exact hf.word this.1 this.2 hv
  have m : ∀ {Ys : List (BitVec 64 × Nat)}, (∀ b ∈ Ys, b ∈ loopXs vP vQ vC tp tc ss t) → OwnSame Ys st.data.dmem st'.data.dmem := fun hY b hb ↦ hs b (List.mem_append_left _ (hY b hb))
  refine ⟨N, h.six, h.P.keep (m fun b hb ↦ ?_), h.Q.keep (m fun b hb ↦ ?_), h.C.keep (m fun b hb ↦ ?_), ⟨w _ (by simp) h.hP.1, w _ (by simp) h.hP.2⟩, ⟨w _ (by simp) h.hQ.1, w _ (by simp) h.hQ.2⟩, ⟨w _ (by simp) h.hC.1, w _ (by simp) h.hC.2⟩,
    (h.ws.sub hw).keep hf c2, h.tabs.keep (z := 104 * tc) (by have := h.six.2; omega) tables_six (fun q hq ↦ hs (tp, 104 * tc) (by simp [loopXs]) q hq) (m fun b hb ↦ ?_)⟩ <;> simp [hb, loopXs]

theorem Loop.add (h : Lp f σ' own vP vQ vC nP nQ nZ tp tc ss t ws st) (hw : Ws m0 st.data.dmem ws') : Lp f σ' own vP vQ vC nP nQ nZ tp tc ss t (ws' ++ ws) st :=
  ⟨h.now, h.six, h.P, h.Q, h.C, h.hP, h.hQ, h.hC, fun p hp ↦ (List.mem_append.mp hp).elim (hw p) (h.ws p), h.tabs⟩

end

#guard_axioms TabsAt.keep
#guard_axioms Loop.keep
#guard_axioms srcB_at

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
