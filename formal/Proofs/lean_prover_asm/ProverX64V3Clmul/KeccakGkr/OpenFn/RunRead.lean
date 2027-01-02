module

public import ProverAsm.Contract.Prove.ImageProjectDef
public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunDisp
public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunCalls

/-!
# What `open`'s run only reads (x86-64)

The claim with its two blocks, the scratch's object, and the constants of the linked file are as at the entry in each state of the run (`ORun.claim_get`, `ORun.img_get`). `rs_area`, `img_area`, `frame_area`: as
operands of a callee that dispatches, as `eq_table`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverAsm.Contract.Prove.EntryImage (LinkOk proveImageAll table_fixed)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area AreaRo)
open ProverX64V3Clmul.KeccakGkr.Prove (claimBlocks eq_add_of_inRange not_unm_of_isSome inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- A byte of an object that the call only reads: the claim with its two blocks, the headers of `eq` and of the `AtInstance`. -/
def ClB (c : OCall) (q : BitVec 64) : Prop := InRegions ((c.ca, 456) :: (c.ea, 24) :: (c.ia, 72) :: claimBlocks c.pb c.wb) q

end

public section

variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData} {q : BitVec 64}

/-! ## The entry -/

omit [Kraken.Labels] in
theorem clb_rs (hq : ClB c q) : InRegions c.objs q := by
  obtain ⟨b, hb, hin⟩ := hq
  exact ⟨b, List.mem_cons_of_mem _ hb, hin⟩

theorem OEntry.rs_mapped (he : OEntry c) (hq : InRegions c.objs q) : (c.m0.dmem.get? q).isSome := by
  obtain ⟨b, hb, hin⟩ := hq
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hin
  exact (he.rsOk b hb).2 i hi

/-- The claim's bytes are none that the run writes or hands out. -/
theorem OEntry.clb_off (he : OEntry c) (hq : ClB c q) : ¬Wr c q ∧ ¬Prov c q := by
  have hr := clb_rs hq
  obtain ⟨h1, -, h3, h4, h5, -⟩ := he.rsOff q hr
  have hs := he.shared q (.inr (.inr (.inr (.inl hr))))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hap := he.rsApart
    have key : ¬InRange c.out 48 q := fun hin ↦ by
      obtain ⟨b, hb, hq⟩ := hq
      exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp hap).1 b hb) (he.rsOk (c.out, 48) (List.mem_cons_self ..)).1 (he.rsOk b (List.mem_cons_of_mem _ hb)).1 hq hin
    rcases h with h | h | h | h
    · exact h1 (scratch_ret h)
    · exact key h
    · exact h3 h
    · exact hs (.inl h)
  · rcases h with h | h | h | h
    · exact h5 h
    · exact not_unm_of_isSome (he.rs_mapped hr) h
    · exact hs (oldLine_shared h)
    · exact objs_takes he hr h

/-- **A byte of the linked file's read-only objects** is data memory, none that the run writes or hands out, and off the call's stack. -/
theorem OEntry.img (he : OEntry c) (hq : InRegions proveImageAll.fixed q) : (c.m0.dmem.get? q).isSome ∧ ¬Wr c q ∧ ¬Prov c q ∧ ¬scratchRet c.m0 c.N q := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := he.image.2 q hq
  refine ⟨h0, ?_, ?_, h2⟩
  · rintro (h | h | h | h)
    · exact h2 (scratch_ret h)
    · exact h3 (inObjs_rs (out_rs h))
    · exact h4 h
    · exact h6 h
  · rintro (h | h | h | h)
    · exact h1 h
    · exact not_unm_of_isSome h0 h
    · exact h6 (.inr (.inr h))
    · exact takes_off h5 h3 h

/-! ## The run -/

/-- A byte that the run does not write and can not hand out keeps its value, and the runtime does not get it. -/
theorem ORun.same_of_off (h : ORun c lines bl sp' pf' pv σc d) (hm : (c.m0.dmem.get? q).isSome) (h1 : ¬Wr c q) (h2 : ¬Prov c q) :
    d.dmem.get? q = c.m0.dmem.get? q ∧ ¬Born σc d.dmem q :=
  ⟨h.frame.get_eq (fun ho ↦ h2 (.inl ho)) h1 (fun hg ↦ h2 (.inr (.inr hg))) hm, fun hb ↦ h2 (h.born hb)⟩

theorem ORun.claim_get (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hq : ClB c q) : d.dmem.get? q = c.m0.dmem.get? q :=
  (h.same_of_off (he.rs_mapped (clb_rs hq)) (he.clb_off hq).1 (he.clb_off hq).2).1

theorem ORun.img_get (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hq : InRegions proveImageAll.fixed q) : d.dmem.get? q = c.m0.dmem.get? q :=
  (h.same_of_off (he.img hq).1 (he.img hq).2.1 (he.img hq).2.2.1).1

/-- **A table of the linked file** is in memory along the run. -/
theorem ORun.table (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) :
    BytesAt d.dmem (addrOf t.1) t.2 ∧ NoWrap (addrOf t.1) t.2.length := by
  have hf := table_fixed ht
  exact ⟨fun i hi ↦ (h.img_get he ⟨_, hf, inRange_of_lt _ hi⟩).trans ((he.image.1.table t ht).1 i hi), he.link.noWrap _ (List.mem_append_left _ hf)⟩

/-- **A table of the linked file as a region of a walk.** -/
theorem ORun.table_reg (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) (h0 : 0 < t.2.length) : Reg1 c.dc d (addrOf t.1, t.2.length) := by
  obtain ⟨hb, hn⟩ := h.table he ht
  refine ⟨h0, fun i hi ↦ by rw [hb i hi]; rfl, hn, fun q hq hin ↦ (he.img ⟨_, table_fixed ht, hq⟩).2.2.2 (he.stk_ret (he.frameOk.1.frame_stk hin))⟩

/-- A byte of the claim is a region's byte of a walk. -/
theorem ORun.clb_reg (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {a : BitVec 64} {n : Nat} (hn : 0 < n) (hw : NoWrap a n) (hq : ∀ q, InRange a n q → ClB c q) : Reg1 c.dc d (a, n) :=
  ⟨hn, fun i hi ↦ by rw [h.claim_get he (hq _ (inRange_of_lt _ hi))]; exact he.rs_mapped (clb_rs (hq _ (inRange_of_lt _ hi))), hw,
    fun q h' hin ↦ (he.rsOff q (clb_rs (hq q h'))).1 (he.stk_ret (he.frameOk.1.frame_stk hin))⟩

/-- **A block of the run as a region of a walk.** -/
theorem ORun.block_reg (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) {b : Region} (hb : b ∈ bl) : Reg1 c.dc d b := by
  obtain ⟨hl, h0, -⟩ := h.blocks b hb
  obtain ⟨hm, hn, -⟩ := h.frame.2.2.1.2.2 b hl
  exact ⟨h0, hm, hn, fun q hq hin ↦ (h.block_off he hb hq).1 (he.stk_ret (he.frameOk.1.frame_stk hin))⟩

/-! ## Operands of a callee that dispatches -/

section
variable {S : Nat}

/-- **The regions of the call as an operand.** -/
theorem ORun.rs_area (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) (hS : Fits c S) {a : BitVec 64} {n : Nat} (hw : NoWrap a n) (hq : ∀ q, InRange a n q → InRegions c.objs q) :
    Area S σc c.X lines d a n := by
  obtain ⟨-, -, hS'⟩ := h.callPre he hr hdf hS
  have hb : ∀ i < n, ¬Born σc d.dmem (a + BitVec.ofNat 64 i) := fun i hi ↦ h.fix_off he (.inr (.inr (hq _ (inRange_of_lt _ hi))))
  refine ⟨fun i hi ↦ ?_, hw, fun i hi hs ↦ (he.rsOff _ (hq _ (inRange_of_lt _ hi))).1 (he.stk_ret (scratchRet_stk he.frameOk.1 hr hS' hs)), fun l hl i hi hin ↦ ?_,
    fun i hi ↦ ⟨fun ho ↦ hb i hi (.inl ho), h.stackX _ (.inr (.inr (.inr (hq _ (inRange_of_lt _ hi)))))⟩⟩
  · refine Classical.byContradiction fun hn ↦ hb i hi (.inr ?_)
    cases hq' : d.dmem.get? (a + BitVec.ofNat 64 i) <;> simp_all
  · exact (he.rsOff _ (hq _ hin)).2.2.2.2.2 l hl i hi (by unfold InRange; simp)

/-- **A part of the frame as an operand.** -/
theorem ORun.frame_area (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) (hS : Fits c S) {o n : Nat} (ho : 16 ≤ o) (hn : o + n ≤ 840) :
    Area S σc c.X lines d (c.l + BitVec.ofNat 64 o) n := by
  obtain ⟨-, -, hS'⟩ := h.callPre he hr hdf hS
  have L := h.lst he (r := 8) hr hdf
  have hb := he.frameOk.1.base_add (o := o)
  have hnw := he.frameOk.1.frame_nw
  refine ⟨fun i hi ↦ by rw [Prove.add_add_ofNat]; exact (L.frameAt (by omega)).1, ?_, fun i hi ↦ by rw [Prove.add_add_ofNat]; exact L.offScratch hS' (by omega) (by omega), L.gotFrame hn,
    fun i hi ↦ by rw [Prove.add_add_ofNat]; exact ⟨(L.frameAt (by omega)).2, h.stackX _ (.inl (he.stk_ret (he.frameOk.1.frame_stack (by show o + i < 840; omega))))⟩⟩
  rcases Nat.lt_or_ge o 840 with ho' | ho'
  · have hb : (c.l + BitVec.ofNat 64 o).toNat = c.l.toNat + o := hb ho'
    have hnw : c.l.toNat + 840 ≤ 2 ^ 64 := hnw
    unfold NoWrap
    omega
  · have : n = 0 := by omega
    subst this
    exact Nat.le_of_lt (BitVec.isLt _)

/-- **A part of a block of the run as an operand.** -/
theorem ORun.block_area (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) (hS : Fits c S) {b : Region} (hb : b ∈ bl) {n : Nat} (hn : n ≤ b.2) :
    Area S σc c.X lines d b.1 n := by
  obtain ⟨-, -, hS'⟩ := h.callPre he hr hdf hS
  obtain ⟨hl, -, -⟩ := h.blocks b hb
  obtain ⟨hm, hw, -⟩ := h.frame.2.2.1.2.2 b hl
  have hin : ∀ i < n, InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := fun i hi ↦ inRange_of_lt _ (Nat.lt_of_lt_of_le hi hn)
  exact ⟨fun i hi ↦ hm i (Nat.lt_of_lt_of_le hi hn), Nat.le_trans (Nat.add_le_add_left hn _) hw, fun i hi hs ↦ (h.block_off he hb (hin i hi)).1 (he.stk_ret (scratchRet_stk he.frameOk.1 hr hS' hs)),
    fun l hl' i hi hin' ↦ h.frame.2.2.2.2.2.1.2.1 b hl l hl' i hi (Nat.lt_of_lt_of_le hin' hn), fun i hi ↦ ⟨fun ho ↦ h.live_off hl (hin i hi) (.inl ho), (h.blOff b hb _ (hin i hi)).1⟩⟩

/-- An empty operand may be anywhere. -/
theorem area_zero (a : BitVec 64) : Area S σc c.X lines d a 0 :=
  ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), Nat.le_of_lt (BitVec.isLt _), fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- **A table of the linked file as an operand that is only read.** -/
theorem ORun.img_area (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) (hS : Fits c S) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) :
    AreaRo S σc c.X lines d (addrOf t.1) t.2.length := by
  obtain ⟨-, -, hS'⟩ := h.callPre he hr hdf hS
  obtain ⟨hb, hn⟩ := h.table he ht
  have hf := table_fixed ht
  have img := fun i (hi : i < t.2.length) ↦ he.img ⟨_, hf, inRange_of_lt (addrOf t.1) hi⟩
  refine ⟨fun i hi ↦ by rw [hb i hi]; rfl, hn, fun i hi hs ↦ (img i hi).2.2.2 (he.stk_ret (scratchRet_stk he.frameOk.1 hr hS' hs)), he.link.got _ (List.mem_append_left _ hf),
    fun i hi ↦ ⟨fun ho ↦ (img i hi).2.2.1 (h.born (.inl ho)), fun hw ↦ ?_⟩⟩
  rcases Disp.W_since (h.started he) hw with hw | hw | ⟨j, hj, hw⟩
  · exact (img i hi).2.1 (.inr (.inr (.inr (.inl hw))))
  · exact (img i hi).2.1 (.inr (.inr (.inr (.inr (.inl hw)))))
  · exact (img i hi).2.2.1 (h.linesFrom j hj _ hw)

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.claim_get
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.table
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.img_area
