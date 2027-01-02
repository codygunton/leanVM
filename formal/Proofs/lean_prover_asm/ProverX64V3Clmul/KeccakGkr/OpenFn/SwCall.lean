module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Claim
public import ProverX64V3Clmul.KeccakGkr.Prove.SwCall

/-!
# `open` calls `slot_weights` (x86-64)

- `SlotWeightsAbort`: `slot_weights`' contract, for sizes that its checks take, a refused allocation its one other end, and the hole left alone;
- `ORun.slotWeights`, `AtCall.slotWeights`: a call of it on the call's claim, its `Vec` at a place of the frame: the run holds the new block, with the model's `slotWeights`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (PsHeap psSize InRegions Region ProverStateAt VecHdr)
open ProverAsm.Statement (tableAlign)
open ProverAsm.Statement.Commit.X64 (oodTables)
open ProverAsm.Contract.Prove.EntryImage (LinkOk proveImageAll table_fixed)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area AreaRo stackFor)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.Mle.EqTab (EqTabPre EqTabPost frameSize)
open ProverX64V3Clmul.Mle.MleEval (bytesVal)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (SwPre SwPost frameBytes tableLabel)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt areaX_of_fill vecBlock claimBlocks)
open ProverAsm.Model.KeccakGkr (Shape slotWeights)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `slot_weights`' contract with `S + 128` bytes of stack, a refused allocation its one other end. -/
def SlotWeightsAbort [Host] (rt : Runtime) (S Sc : Nat) (X : Disp) : Prop :=
  ∀ σ lines D sh cl pp wp first count, SlotWeights.SwFits sh cl first count → SpecOrAbort (Kraken.label! OpenSlotWeights.entryLabel) (SwPre rt S Sc σ X lines D sh cl pp wp first count)
    (fun m m' ↦ SwPost rt S σ X lines D sh cl first count m m' ∧ HoleKept m m')

end

public section

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

/-- A part of the claim's header is none of its blocks, and the two blocks are apart. -/
theorem OEntry.claim_parts (he : OEntry c) : (∀ q, InRange c.ca 456 q → ∀ b ∈ claimBlocks c.pb c.wb, ¬InRange b.1 b.2 q) ∧
    ∀ q, InRange c.pb.1 (24 * c.cl.point.length) q → ¬InRange c.wb.1 (24 * c.cl.weights.length) q := by
  have hap := (List.pairwise_cons.mp (List.pairwise_cons.mp he.rsApart).2)
  have hN : ∀ b ∈ claimBlocks c.pb c.wb, NoWrap b.1 b.2 := fun b hb ↦ (he.rsOk b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))))).1
  refine ⟨fun q hq b hb hin ↦ ?_, fun q h1 h2 ↦ ?_⟩
  · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart (hap.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))) (he.rsOk (c.ca, 456) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1 (hN b hb) hin hq
  · have hcb := (List.pairwise_cons.mp (List.pairwise_cons.mp hap.2).2).2
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := he.claimAt
    have v1 := (vec_of a1 a2 a3).2.1
    have v2 := (vec_of a4 a5 (by rw [Prove.add_add_ofNat]; exact a6)).2.1
    have hp0 : c.pb.2 ≠ 0 := by have := he.facts.point; omega
    have hw0 : c.wb.2 ≠ 0 := by have := he.facts.weights; omega
    have e : claimBlocks c.pb c.wb = [vecBlock c.pb] ++ [vecBlock c.wb] := by unfold claimBlocks; rw [ite_eq_right hp0, ite_eq_right hw0]
    have hpm : vecBlock c.pb ∈ claimBlocks c.pb c.wb := by rw [e]; simp
    have hwm : vecBlock c.wb ∈ claimBlocks c.pb c.wb := by rw [e]; simp
    rw [e] at hcb
    exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_append.mp hcb).2.2 _ (List.mem_singleton_self _) _ (List.mem_singleton_self _)) (hN _ hpm) (hN _ hwm)
      (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ v2)) (Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ v1))

end

section
variable [Host] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {S Sc : Nat} {R : MachineState → Prop}

/-- **A call of `slot_weights`** on the claim, the `Vec` at the frame's offset `o`. -/
theorem ORun.slotWeights (hsw : SlotWeightsAbort c.rt S Sc c.X) (hSc : 160 ≤ Sc) (hE : frameSize + stackFor (c.cl.point.length - c.shape.packVars) Sc ≤ S) (he : OEntry c)
    (h : ORun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false) (hpc : st.pc = Kraken.label! OpenSlotWeights.entryLabel) (hS : Fits c (S + frameBytes)) {o : Nat}
    (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 24 ≤ 840) (hsi : reg st.data .rsi = BitVec.ofNat 64 c.shape.nLog) (hdx : reg st.data .rdx = BitVec.ofNat 64 c.shape.depth)
    (hcx : reg st.data .rcx = c.ca) {first count : Nat} (h8 : reg st.data .r8 = BitVec.ofNat 64 first) (h9 : reg st.data .r9 = BitVec.ofNat 64 count) (hfit : SlotWeights.SwFits c.shape c.cl first count) (hfc : first + count < 2 ^ 40) (hlt : c.nv < 2 ^ 59)
    (hpl : c.cl.point.length - c.shape.packVars < 59)
    (hab : ∀ st', AllocAbort st' → Reaches st st' → R st')
    (cont : ∀ st' σ' lines' buf, st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → ORun c lines' ((buf, 24 * (64 * 2 ^ c.shape.slotLog)) :: bl) sp' pf' pv σ' st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (LineB c lines) fun q ↦ c.X.W lines st.data.dmem q ∨ False) [(0, 16), (o, o + 24)] st.data σ' st'.data →
      WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 (64 * 2 ^ c.shape.slotLog) → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 8)) 8 buf.toNat →
      WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 (64 * 2 ^ c.shape.slotLog) →
      (∀ i < 64 * 2 ^ c.shape.slotLog, EAt st'.data.dmem (buf + BitVec.ofNat 64 (24 * i)) ((slotWeights c.shape c.cl first count).getD i 0)) → buf.toNat % 8 = 0 → Reaches st st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, hS'⟩ := h.callPre he hr hdf hS
  have m1 : ((oneConst, LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0) : Label × List UInt8) ∈ proveImageAll.tables :=
    ProverAsm.Contract.Prove.EntryImage.oodTables_mem (by simp [oodTables, oneConst])
  have m32 : ((spill32, ProverAsm.Statement.Commit.X64.layersShuffleBytes) : Label × List UInt8) ∈ proveImageAll.tables :=
    ProverAsm.Contract.Prove.EntryImage.oodTables_mem (by simp [oodTables, spill32])
  have m16 : ((spill16, ProverAsm.Statement.Commit.X64.reduceShuffleBytes) : Label × List UInt8) ∈ proveImageAll.tables :=
    ProverAsm.Contract.Prove.EntryImage.oodTables_mem (by simp [oodTables, spill16])
  have mT : ((tableLabel, ProverAsm.Statement.Commit.X64.reduceShuffleBytes) : Label × List UInt8) ∈ proveImageAll.tables := by decide +kernel
  have w32 := h.table_word he m32
  have w16 := h.table_word he m16
  have wT := h.table_word he mT
  have a1 := h.img_area he hr hdf hS m1
  have hl1 : 16 ≤ (LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0).length := by decide
  obtain ⟨c1, c2, c3, c4⟩ := h.claim_words he
  obtain ⟨p1, p2, p3, p4⟩ := h.claim_vec he (.inl ⟨rfl, rfl⟩)
  obtain ⟨q1, q2, q3, q4⟩ := h.claim_vec he (.inr ⟨rfl, rfl⟩)
  have hplen := he.facts.point
  have hwlen := he.facts.weights
  have hclR : ∀ q, InRange c.ca 48 q → ClB c q := fun q hq ↦ ⟨_, List.mem_cons_self .., Nat.lt_of_lt_of_le hq (show 48 ≤ 456 by decide)⟩
  have hcaN : NoWrap c.ca 456 := (he.rsOk (c.ca, 456) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
  have aP := h.rs_area he hr hdf hS p2 fun q hq ↦ clb_rs (p4 q hq)
  have aW := h.rs_area he hr hdf hS q2 fun q hq ↦ clb_rs (q4 q hq)
  have aC := h.rs_area (n := 48) he hr hdf hS (Nat.le_trans (Nat.add_le_add_left (by decide) _) hcaN) fun q hq ↦ clb_rs (hclR q hq)
  have aO := h.frame_area he hr hdf hS ho ho'
  have hro : ∀ {a : BitVec 64} {n : Nat}, 0 < n → AreaRo (S + frameBytes) σc c.X lines st.data a n → SlotWeights.Area S σc (c.X.W lines st.data.dmem) st.data a n := fun hn h ↦ Prove.area_of_ro rfl hn h
  have hclB : ∀ q, ClB c q → ¬scratchRet c.m0 c.N q := fun q hq ↦ (he.rsOff q (clb_rs hq)).1
  have himgC : ∀ q, InRange (addrOf tableLabel) 16 q → ¬InRegions c.rs q ∧ ¬scratchRet c.m0 c.N q := fun q hq ↦ by
    have hf := ProverAsm.Contract.Prove.EntryImage.table_fixed mT
    obtain ⟨-, -, o3, o4, -⟩ := he.image.2 q ⟨_, hf, hq⟩
    exact ⟨o4, o3⟩
  have hfrm : ∀ q, InRange (c.l + BitVec.ofNat 64 o) 24 q → scratchRet c.m0 c.N q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    rw [Prove.add_add_ofNat]
    exact he.stk_ret (he.frameOk.1.frame_stack (by show o + i < 840; omega))
  have ap : ∀ {a b : BitVec 64} {n n' : Nat}, 0 < n → 0 < n' → (∀ q, InRange a n q → ¬InRange b n' q) → Apart a n b n' ∨ n = 0 ∨ n' = 0 := fun {a b n n'} hn hn' hd ↦
    .inl (ProverX64V3Clmul.KeccakGkr.Prove.apart_of_bytes hn hn' fun i hi hin ↦ hd _ hin (inRange_of_lt _ hi))
  obtain ⟨cp1, cp2⟩ := he.claim_parts
  have hpb : ∀ q, InRange c.pb.1 (24 * c.cl.point.length) q → ∃ b ∈ claimBlocks c.pb c.wb, InRange b.1 b.2 q := fun q hq ↦ by
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := he.claimAt
    have v1 := (vec_of a1 a2 a3).2.1
    refine ⟨vecBlock c.pb, List.mem_append_left _ ?_, Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left _ v1)⟩
    rw [ite_eq_right (by omega)]; exact List.mem_singleton_self _
  have hwb : ∀ q, InRange c.wb.1 (24 * c.cl.weights.length) q → ∃ b ∈ claimBlocks c.pb c.wb, InRange b.1 b.2 q := fun q hq ↦ by
    obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := he.claimAt
    have v1 := (vec_of a4 a5 (by rw [Prove.add_add_ofNat]; exact a6)).2.1
    refine ⟨vecBlock c.wb, List.mem_append_right _ ?_, Nat.lt_of_lt_of_le hq (Nat.mul_le_mul_left _ v1)⟩
    rw [ite_eq_right (by omega)]; exact List.mem_singleton_self _
  have h456 : ∀ q, InRange c.ca 48 q → InRange c.ca 456 q := fun q hq ↦ Nat.lt_of_lt_of_le hq (by decide)
  have hpre' : SwPre c.rt S Sc σc c.X lines (c.X.W lines st.data.dmem) c.shape c.cl c.pb.1 c.wb.1 first count st.data := {
    rt := hpre
    df := hdf
    rsp16 := hcr.1
    nLog := hsi
    depth := hdx
    depth0 := by show 0 < 12; decide
    depthLt := by show 12 < 2 ^ 64; decide
    nLogLt := Nat.lt_trans hlt (by decide)
    eqLen := hpl
    firstR := h8
    countR := h9
    small := hfc
    claim := by
      rw [hcx]
      exact ⟨c1, by rw [hplen]; exact c2, c3, by rw [hwlen]; exact c4, p3, q3⟩
    claimA := by rw [hcx]; exact (areaX_of_fill rfl (by decide) aC).1
    pointA := (areaX_of_fill rfl (by omega) aP).1
    weightsA := (areaX_of_fill rfl (by omega) aW).1
    out := by rw [hdi]; exact (areaX_of_fill rfl (by decide) aO).1
    outS := fun i hi ↦ by rw [hdi]; exact (aO.2.2.2.2 i hi).2
    table := by have := wT.1; rw [ProverX64V3Clmul.Mle.MleEval.bytesVal_spill16] at this; exact this
    table16 := wT.2
    tableA := hro (by decide) (h.img_area he hr hdf hS mT)
    apart := by
      rw [hdi, hcx]
      refine List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, List.pairwise_singleton ..⟩⟩⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      · rcases hb with rfl | rfl | rfl | rfl
        · exact ap (Nat.succ_pos _) (Nat.succ_pos _) fun q hq hq' ↦ hclB q (hclR q hq') (hfrm q hq)
        · exact ap (Nat.succ_pos _) (by omega) fun q hq hq' ↦ hclB q (p4 q hq') (hfrm q hq)
        · exact ap (Nat.succ_pos _) (by omega) fun q hq hq' ↦ hclB q (q4 q hq') (hfrm q hq)
        · exact ap (Nat.succ_pos _) (Nat.succ_pos _) fun q hq hq' ↦ (himgC q hq').2 (hfrm q hq)
      · rcases hb with rfl | rfl | rfl
        · exact ap (Nat.succ_pos _) (by omega) fun q hq hq' ↦ (hpb q hq').elim fun b hb ↦ cp1 q (h456 q hq) b hb.1 hb.2
        · exact ap (Nat.succ_pos _) (by omega) fun q hq hq' ↦ (hwb q hq').elim fun b hb ↦ cp1 q (h456 q hq) b hb.1 hb.2
        · exact ap (Nat.succ_pos _) (Nat.succ_pos _) fun q hq hq' ↦ (himgC q hq').1 (inObjs_rs (clb_rs (hclR q hq)))
      · rcases hb with rfl | rfl
        · exact ap (by omega) (by omega) cp2
        · exact ap (by omega) (Nat.succ_pos _) fun q hq hq' ↦ (himgC q hq').1 (inObjs_rs (clb_rs (p4 q hq)))
      · subst hb
        exact ap (by omega) (Nat.succ_pos _) fun q hq hq' ↦ (himgC q hq').1 (inObjs_rs (clb_rs (q4 q hq)))
    dNotStack := fun q hq hs ↦ h.stackX q (.inl (he.stk_ret (scratchRet_stk he.frameOk.1 hr hS' hs))) (.inl hq)
    dNotGot := fun l hl i hi hq ↦ (h.disp.own_W hq).2 l hl i hi (ProverX64V3Clmul.Mle.FillTab.inRange_self _)
    eqStack := hE
    hSc := hSc
    pointS := fun i hi ↦ (aP.2.2.2.2 i hi).2
    one := wordAt_of_digits (by decide) fun i hi ↦ ((h.table he m1).1 i (Nat.lt_of_lt_of_le hi hl1)).trans (congrArg some (ProverX64V3Clmul.Mle.PackedEq.one_bytes i hi))
    oneA := hro (by decide) ⟨fun i hi ↦ a1.1 i (Nat.lt_of_lt_of_le hi hl1), Nat.le_trans (Nat.add_le_add_left hl1 _) a1.2.1, fun i hi ↦ a1.2.2.1 i (Nat.lt_of_lt_of_le hi hl1), fun l hl i hi hin ↦ a1.2.2.2.1 l hl i hi (Nat.lt_of_lt_of_le hin hl1), fun i hi ↦ a1.2.2.2.2 i (Nat.lt_of_lt_of_le hi hl1)⟩
    s32 := by have := w32.1; rw [ProverX64V3Clmul.Mle.MleEval.bytesVal_layers] at this; exact this
    s32Al := w32.2
    s32A := hro (by decide) (h.img_area he hr hdf hS m32)
    s16 := by have := w16.1; rw [ProverX64V3Clmul.Mle.MleEval.bytesVal_spill16] at this; exact this
    s16Al := w16.2
    s16A := hro (by decide) (h.img_area he hr hdf hS m16)
    disp := h.disp
    stackX := fun q hq ↦ h.stackX q (.inl (he.stk_ret (scratchRet_stk he.frameOk.1 hr hS' hq)))
    there := fun hT ↦ h.there he hT
    dW := fun _ hq ↦ hq }
  have hrun := hsw σc lines _ c.shape c.cl c.pb.1 c.wb.1 first count hfit st.data hpre'
  rw [← hpc] at hrun
  refine (eventually_reaches (s := st) hrun).bind fun st' ⟨hs, hre⟩ ↦ ?_
  rcases hs with ⟨h1, h2, hpost, hhk⟩ | hab'
  swap
  · exact .done _ (hab st' hab' hre)
  obtain ⟨hsv, hdf', σ', buf, hF, w0, w8, w16', hE, -, hal, hlive, hown, hkeep, hnl, lines', hdisp, hnew, hnb, hsi'⟩ := hpost
  rw [hdi] at hF w0 w8 w16'
  have hN : 0 < 24 * (64 * 2 ^ c.shape.slotLog) := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
  have hnb' : ∀ b ∈ [(buf, 24 * (64 * 2 ^ c.shape.slotLog))], b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → (Born σc st.data.dmem q ∨ LineB c lines q) ∧ ¬LineB c lines' q := fun b hb ↦ by
    obtain rfl := List.mem_singleton.mp hb
    refine ⟨hlive, hN, fun q hq ↦ ⟨?_, fun ⟨i, hi, hl⟩ ↦ hnb i hi q hl hq⟩⟩
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact or_assoc.mpr (hown i hi)
  obtain ⟨a1, a2⟩ := h.dispatch he hr hdf hS (W := fun q ↦ InRange (c.l + BitVec.ofNat 64 o) 24 q ∨ c.X.W lines st.data.dmem q) (E := fun _ ↦ False) (dr := [(0, 16), (o, o + 24)]) (nb := [(buf, 24 * (64 * 2 ^ c.shape.slotLog))])
    ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2, hhk⟩ h2 hdf' (List.mem_cons_self ..)
    (fun q hq ↦ hq.imp (fun hq ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), o + i, by omega, by simp, by simp only; omega, Prove.add_add_ofNat _ _ _⟩) .inl) (fun _ hq ↦ hq.elim) hkeep hdisp
    (fun q ⟨i, hi, hq⟩ ↦ (hnew i hi q hq).elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr h)) .inr) hsi' (fun b hb ↦ or_iff_not_imp_left.mpr fun hn ↦ .inl fun q hq ↦ or_assoc.mpr (hnl b hb hn q hq)) hnb' (List.pairwise_singleton ..)
  exact cont st' σ' lines' buf h1 (fun r hr ↦ hsv.1 r hr) a1 a2 w0 (by rw [← Prove.add_add_ofNat]; exact w8) (by rw [← Prove.add_add_ofNat]; exact w16') hE hal hre

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.slotWeights
