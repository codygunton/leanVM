module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroFacts
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.AddCall
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The call of `Round::add` with one row four times (x86-64)

`zArgs`: the arguments; `srcs_ok`: the callee's constants are in the file; `RoundOk.addData`, `addReads`: what `LRun.add` asks; `RdHeld.addData`, `zAddReads`: in a round.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.Commit
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (Args AddPre srcLabels srcWords WordsAt)
open ProverX64V3Clmul.Field.Powers (F192At)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt scratchBlocks)
open ToRound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

@[expose] public section

/-- The arguments, the row at `p`: the sums are at `u` of the frame, the slices at `r`, the weight at `e`. -/
def zArgs (m0 : MachineData) (P : Ptrs3) (u r e : Nat) (p : BitVec 64) : Args :=
  ⟨lf m0 1136, P.split, P.consts, lf m0 1552, P.basis, lf m0 u, lf m0 r, fun _ ↦ p, lf m0 e⟩

/-- Constant `i` is in the file's table `t`, with its alignment. -/
def srcChk (i : Nat) (t : Label × List UInt8) : Bool := decide (t.1 = srcLabels.getD i "") && decide (t.2.length = 32) && decide ((t.1, 32) ∈ proveImageAll.aligns) &&
  (List.range 4).all fun j ↦ (List.range 8).all fun b ↦ decide (t.2.getD (8 * j + b) 0 = NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 ((srcWords.getD i []).getD j 0)) b)

end

public section

theorem srcChk_ok : ((List.range 12).all fun i ↦ proveImageAll.tables.any (srcChk i)) = true := by heavy_decide
theorem srcWords_lt : ((List.range 12).all fun i ↦ (List.range 4).all fun j ↦ decide ((srcWords.getD i []).getD j 0 < 2 ^ 64)) = true := by decide +kernel

/-- A `usize` from its word. -/
theorem usize_word {d : DataMem} {p : BitVec 64} {v : Nat} (h : WordAt d p 8 v) : UsizeAt d p v := by
  have hv := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 h
  have hb := word_kw (v := BitVec.ofNat 64 v) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]; exact h)
  refine ⟨hv, fun i hi ↦ ?_⟩
  simp only [show v.toUInt64 = UInt64.ofBitVec (BitVec.ofNat 64 v) from rfl, NativeRustcX64.Hasher.wordBytes_ofBitVec, List.length_map, List.length_range] at hi ⊢
  rw [List.getElem_map, List.getElem_range]
  exact (hb i (by simpa using hi)).trans (by simp)

section
variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} {u : Nat}

/-- **The callee's constants.** -/
theorem srcs_ok (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) {i : Nat} (hi : i < 12) :
    ((addrOf (srcLabels.getD i "")).toNat % 32 = 0 ∧ WordsAt m.dmem (addrOf (srcLabels.getD i "")) 4 fun w ↦ (srcWords.getD i []).getD w 0) ∧ ReadR c σ m.dmem (u + 16) (addrOf (srcLabels.getD i ""), 32) := by
  obtain ⟨t, ht, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp srcChk_ok i (List.mem_range.mpr hi))
  simp only [srcChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨t1, -, t3⟩ := R.tableAt he (l := t.1) (bs := t.2) ht
  have hN : NoWrap (addrOf t.1) t.2.length := he.link.noWrap _ (List.mem_append_left _ (ProverAsm.Contract.Prove.EntryImage.table_fixed ht))
  have t2 := he.link.align _ h3
  rw [h1] at t1 t2 t3 hN
  rw [h2] at t3 hN
  refine ⟨⟨t2, hN, fun j hj ↦ ?_⟩, Nat.succ_pos 31, hN, fun q hq ↦ .inl (t3 q hq)⟩
  have hw := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp srcWords_lt i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj))
  have e : (BitVec.ofNat 64 ((srcWords.getD i []).getD j 0)).toNat = (srcWords.getD i []).getD j 0 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  show WordAt _ _ 8 ((srcWords.getD i []).getD j 0)
  rw [← e]
  refine wordAt_of_kw fun b hb ↦ ?_
  have hb : b < 8 := by simpa using hb
  have hlt : 8 * j + b < t.2.length := by rw [h2]; omega
  have hc := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h4 j (List.mem_range.mpr hj)) b (List.mem_range.mpr hb))
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hc
  rw [Prove.add_add_ofNat, t1 _ hlt, hc]
  simp

/-- A part of the frame off the sums, as the callee reads it. -/
theorem readFr (he : LEntry c) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ u ∨ u + 576 ≤ o) (h2 : o + 16 + n ≤ 74480) : ReadR c σ m.dmem (u + 16) (lf c.m0 o, n) := by
  have hfr := he.frameOk.1
  have hb : (c.l + BitVec.ofNat 64 (o + 16)).toNat = c.l.toNat + (o + 16) := hfr.base_add (o := o + 16) (show o + 16 < 74480 by omega)
  have hcl : c.l.toNat + 74480 ≤ 2 ^ 64 := hfr.frame_nw
  refine ⟨hn, ?_, fun q hq ↦ .inr ?_⟩
  · show (lf c.m0 o).toNat + n ≤ _
    rw [lf_eq, hb]; omega
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact ⟨o + 16 + j, by omega, by omega, by omega, by show lf c.m0 o + _ = _; rw [lf_eq, Prove.add_add_ofNat]⟩

/-- A part of an object, as the callee reads it. -/
theorem readB (he : LEntry c) (R : LRun c lines bl sp pf pv σ m) {b : Region} (hb : KeptB c bl b) {p : BitVec 64} {n : Nat} (hn : 0 < n) (hN : NoWrap p n) (hin : ∀ q, InRange p n q → InRange b.1 b.2 q) : ReadR c σ m.dmem (u + 16) (p, n) :=
  ⟨hn, hN, fun q hq ↦ .inl (hb.keep he R (hin q hq))⟩

end

variable [Host] {rt : Runtime} {S : Nat} {a : LayerArgs} {i : Nat} {u e r : Nat} {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {P : Ptrs3} {h : Bool} {x : LayerState} {bd : List E} {tw : TailStateW} {padsW : Array WRow}
  {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {p : BitVec 64} {row : WRow} {w : E} {s : SumsW}

/-- **What the callee reads.** -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.RoundOk.addData (he : LEntry (a.call rt S m0)) (R : LRun (a.call rt S m0) lines bl sp pf pv σ m) (Ro : RoundOk a m0 P x.s m) (F : FieldOk a m0 P.toPtrs2 x.s m) (w1 : FW m0 m 1168 P.split.toNat)
    (w2 : FW m0 m 1192 P.consts.toNat) (hr : WordsAt m.dmem p 4800 row)
    (hrs : ∀ k < 4, WordAt m.dmem (lf m0 (r + 16 * k)) 8 p.toNat ∧ WordAt m.dmem (lf m0 (r + 16 * k + 8)) 8 4800) (hw : ElemAt m.dmem (lf m0 e) w)
    (hs : WordsAt m.dmem (lf m0 u) 72 fun n ↦ s ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9)) (r1 : reg m .rdi = lf m0 1136) (r2 : reg m .rsi = lf m0 u) (r3 : reg m .rdx = lf m0 r) (r4 : reg m .rcx = lf m0 e) :
    AddData (zArgs m0 P u r e p) (fieldOf (basisAt x.s) x.s) (basisAt x.s) ((fieldOf (basisAt x.s) x.s).splitRow (rowWords (basisAt x.s) fun j ↦ (roundData a x.s).weights.getD j 0) keccakBits)
      (rowWords (basisAt x.s) (roundData a x.s).constant) (fun _ ↦ row) s (toF w) m where
  regs := ⟨r1, r2, r3, r4⟩
  round := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (lf_add m0 1136 32).symm ▸ usize_word w1
    · exact (lf_add m0 1136 40).symm ▸ usize_word Ro.lens.2.1
    · exact (lf_add m0 1136 56).symm ▸ usize_word w2
    · exact (lf_add m0 1136 64).symm ▸ usize_word Ro.lens.2.2
    · exact (lf_add m0 1136 72).symm ▸ usize_word Ro.field
  tabs := ⟨Ro.split, Ro.consts, F.field⟩
  rows k := by
    obtain ⟨h1, h2⟩ := hrs k.1 k.2
    exact ⟨(lf_add m0 r (16 * k.1)).symm ▸ usize_word h1, (lf_add m0 r (16 * k.1 + 8)).symm ▸ usize_word h2, hr⟩
  eq := hw
  srcs _ hi := (srcs_ok (u := u) he R hi).1
  sums := hs

/-- … in a round. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.RdHeld.addData (he : LEntry (a.call rt S m0)) (R : LRun (a.call rt S m0) lines bl sp pf pv σ m) (H : RdHeld a m0 P h x bd tw padsW m) (hr : WordsAt m.dmem p 4800 row)
    (hrs : ∀ k < 4, WordAt m.dmem (lf m0 (r + 16 * k)) 8 p.toNat ∧ WordAt m.dmem (lf m0 (r + 16 * k + 8)) 8 4800) (hw : ElemAt m.dmem (lf m0 e) w)
    (hs : WordsAt m.dmem (lf m0 u) 72 fun n ↦ s ⟨n / 9 % 8, Nat.mod_lt _ (by decide)⟩ (n % 9)) (r1 : reg m .rdi = lf m0 1136) (r2 : reg m .rsi = lf m0 u) (r3 : reg m .rdx = lf m0 r) (r4 : reg m .rcx = lf m0 e) :
    AddData (zArgs m0 P u r e p) (fieldOf (basisAt x.s) x.s) (basisAt x.s) ((fieldOf (basisAt x.s) x.s).splitRow (rowWords (basisAt x.s) fun j ↦ (roundData a x.s).weights.getD j 0) keccakBits)
      (rowWords (basisAt x.s) (roundData a x.s).constant) (fun _ ↦ row) s (toF w) m :=
  H.roundOk.addData he R H.field H.words4.split.2 H.words4.consts.2 hr hrs hw hs r1 r2 r3 r4

/-- **Each region that it reads** is in the frame off the sums, or the run keeps it. -/
theorem addReads (he : LEntry (a.call rt S m0)) (R : LRun (a.call rt S m0) lines bl sp pf pv σ m) (hbl : ∀ b ∈ [(P.split, 115200), (P.consts, 38400), (P.basis, 147456)], b ∈ bl) (hr : WordsAt m.dmem p 4800 row)
    (hu : 1216 ≤ u ∧ (u + 576 ≤ r ∨ r + 64 ≤ u) ∧ r + 64 ≤ 74000 ∧ (e + 24 ≤ u ∨ u + 576 ≤ e) ∧ e ≤ 74000 ∧ (u + 576 ≤ 1552 ∨ 1648 ≤ u)) (hp : ∃ b ∈ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)], ∀ q, InRange p 38400 q → InRange b.1 b.2 q) : ∀ b ∈ (zArgs m0 P u r e p).reads, ReadR (a.call rt S m0) σ m.dmem (u + 16) b := by
  have blk : ∀ {q : BitVec 64} {n : Nat}, (q, n) ∈ [(P.split, 115200), (P.consts, 38400), (P.basis, 147456)] → 0 < n → ReadR (a.call rt S m0) σ m.dmem (u + 16) (q, n) := fun hq hn ↦
    readB he R (b := (_, _)) (.inl (hbl _ hq)) hn (KeptB.ok he R (.inl (hbl _ hq))) fun _ h ↦ h
  have rowR : ReadR (a.call rt S m0) σ m.dmem (u + 16) (p, 8 * 3 * Layer.RoundAdd.width) := by
    obtain ⟨b, hb, hin⟩ := hp
    exact readB he R (.inr (scratch_rs hb)) (by decide) hr.1 hin
  intro b hr'
  simp only [Args.reads, zArgs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with ⟨j, hj, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (srcs_ok he R hj).2
  · exact readFr (c := a.call rt S m0) he (by decide) (by omega) (by omega)
  · exact blk (by simp [Layer.RoundAdd.width, keccakBits]) (by decide)
  · exact blk (by simp [Layer.RoundAdd.width, keccakBits]) (by decide)
  · exact readFr (c := a.call rt S m0) he (by decide) (by omega) (by omega)
  · exact blk (by simp) (by decide)
  · exact readFr (c := a.call rt S m0) he (by decide) (by omega) (by omega)
  · exact rowR
  · exact rowR
  · exact rowR
  · exact rowR
  · exact readFr (c := a.call rt S m0) he (by decide) (by omega) (by omega)

/-- … in a round, which holds all the blocks. -/
theorem zAddReads (he : LEntry (a.call rt S m0)) (R : LRun (a.call rt S m0) lines bl sp pf pv σ m) (hbl : ∀ b ∈ P.blocks a.claim.point.length, b ∈ bl) (hr : WordsAt m.dmem p 4800 row)
    (hu : 1216 ≤ u ∧ u + 576 ≤ r ∧ r + 64 ≤ 74000 ∧ (e + 24 ≤ u ∨ u + 576 ≤ e) ∧ e ≤ 74000 ∧ (u + 576 ≤ 1552 ∨ 1648 ≤ u)) (hp : ∃ b ∈ [(a.table.1, 8 * a.table.2), (a.pads.1, 8 * a.pads.2)], ∀ q, InRange p 38400 q → InRange b.1 b.2 q) : ∀ b ∈ (zArgs m0 P u r e p).reads, ReadR (a.call rt S m0) σ m.dmem (u + 16) b :=
  addReads he R (fun b hb ↦ hbl b (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    simp only [Ptrs3.blocks, Ptrs2.blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto)) hr ⟨hu.1, .inl hu.2.1, hu.2.2⟩ hp

end

#guard_axioms RdHeld.addData
#guard_axioms zAddReads

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
