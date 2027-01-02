module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunRead
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunCalls2
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutRow
public import ProverX64V3Clmul.Mle.PackedEq.Call
public import ProverAsm.Contract.Prove.LateImage

/-!
# `prove_layer`'s calls of `eq_table` (x86-64)

`LRun.eqTable`: on a slice of the claim or of the frame; the table is a new block of the run, its `Vec` in the frame.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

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
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.Mle.EqTab (EqTabPre EqTabPost frameSize)
open ProverX64V3Clmul.Mle.MleEval (bytesVal)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- `eq_table`'s contract, a refused allocation its one other end. -/
def EqTableAbort [Host] (rt : Runtime) (Sc : Nat) (X : Disp) : Prop :=
  ∀ S σ lines D r, SpecOrAbort (Kraken.label! Field.MultilinearEqTable.entryLabel) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)

end

public section

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

omit [Kraken.Labels] in
/-- Bytes are a word, little-endian. -/
theorem word_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) : WordAt d a bs.length (bytesVal bs) := by
  refine ⟨fun i hi ↦ by rw [h i hi]; rfl, ?_⟩
  unfold wordOf bytesVal
  refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
  rw [List.mem_range] at hi
  rw [h i hi]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- **A table of the linked file as a word.** -/
theorem LRun.table_word (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) :
    WordAt d.dmem (addrOf t.1) t.2.length (bytesVal t.2) ∧ (addrOf t.1).toNat % tableAlign t.1 = 0 :=
  ⟨word_of_bytes (h.table he ht).1, (he.image.1.table t ht).2⟩

end

section
variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {Sc : Nat} {R : MachineState → Prop}

/-- A part of the claim is apart from a part of the frame. -/
theorem LEntry.clb_frame (he : LEntry c) {a : BitVec 64} {n o m : Nat} (hm : 0 < m) (ho : o + m ≤ 74480) (hcl : ∀ q, InRange a n q → ClB c q) : Apart (c.l + BitVec.ofNat 64 o) m a n ∨ n = 0 := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact .inr h0
  refine .inl (ProverX64V3Clmul.KeccakGkr.Prove.apart_of_bytes hm h0 fun i hi hin ↦ ?_)
  obtain ⟨j, hj, e⟩ := eq_add_of_inRange hin
  rw [Prove.add_add_ofNat] at e
  refine (he.rsOff _ (clb_rs (hcl _ (inRange_of_lt _ hi)))).1 ?_
  rw [e]
  exact he.stk_ret (he.frameOk.1.frame_stack (by show o + j < 74480; omega))

/-- **A call of `eq_table`** on the slice `xs` at `a`, the `Vec` at the frame's offset `o`. -/
theorem LRun.eqTable (heq : EqTableAbort c.rt Sc c.X) (hSc : 160 ≤ Sc) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false)
    (hpc : st.pc = Kraken.label! Field.MultilinearEqTable.entryLabel) {xs : List E} (hlen : xs.length < 59) (hS : Fits c (frameSize + stackFor xs.length Sc)) {o : Nat}
    (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o) (ho : 16 ≤ o) (ho' : o + 24 ≤ 74480) {a : BitVec 64} (hsi : reg st.data .rsi = a) (hdx : reg st.data .rdx = BitVec.ofNat 64 xs.length)
    (hA : Area (frameSize + stackFor xs.length Sc) σc c.X lines st.data a (24 * xs.length)) (hap : Apart (c.l + BitVec.ofNat 64 o) 24 a (24 * xs.length) ∨ xs.length = 0) (hat : EsAt st.data.dmem a xs) (hab : ∀ st', AllocAbort st' → Reaches st st' → R st')
    (cont : ∀ st' σ' lines' buf, st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines' ((buf, 24 * 2 ^ xs.length) :: bl) sp' pf' pv σ' st'.data →
      LSt c.dc 16 (KeepBut c σc st.data.dmem (LineB c lines) fun q ↦ c.X.W lines st.data.dmem q ∨ False) [(0, 16), (o, o + 24)] st.data σ' st'.data →
      WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 (2 ^ xs.length) → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 8)) 8 buf.toNat → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 (2 ^ xs.length) →
      (∀ x < 2 ^ xs.length, EAt st'.data.dmem (buf + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight xs x)) → buf.toNat % 8 = 0 → Reaches st st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, hS'⟩ := h.callPre he hr hdf hS
  have m1 : ((oneConst, LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0) : Label × List UInt8) ∈ proveImageAll.tables :=
    ProverAsm.Contract.Prove.EntryImage.oodTables_mem (by simp [oodTables, oneConst])
  have m32 : ((spill32, ProverAsm.Statement.Commit.X64.layersShuffleBytes) : Label × List UInt8) ∈ proveImageAll.tables :=
    ProverAsm.Contract.Prove.EntryImage.oodTables_mem (by simp [oodTables, spill32])
  have m16 : ((spill16, ProverAsm.Statement.Commit.X64.reduceShuffleBytes) : Label × List UInt8) ∈ proveImageAll.tables :=
    ProverAsm.Contract.Prove.EntryImage.oodTables_mem (by simp [oodTables, spill16])
  have w32 := h.table_word he m32
  have w16 := h.table_word he m16
  have a1 := h.img_area he hr hdf hS m1
  have hl1 : 16 ≤ (LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0).length := by decide
  have hpre' : EqTabPre c.rt (frameSize + stackFor xs.length Sc) Sc σc c.X lines (c.X.W lines st.data.dmem) xs st.data := {
    rt := hpre
    df := hdf
    rsp16 := hcr.1
    hS := Nat.le_refl _
    hSc := hSc
    len := hlen
    rdx := hdx
    rAt := by rw [hsi]; exact hat
    rA := by rw [hsi]; exact hA
    out := by rw [hdi]; exact h.frame_area he hr hdf hS ho ho'
    apOut := by rw [hdi, hsi]; exact hap
    one := wordAt_of_digits (by decide) fun i hi ↦ ((h.table he m1).1 i (Nat.lt_of_lt_of_le hi hl1)).trans (congrArg some (ProverX64V3Clmul.Mle.PackedEq.one_bytes i hi))
    oneA := ⟨fun i hi ↦ a1.1 i (Nat.lt_of_lt_of_le hi hl1), Nat.le_trans (Nat.add_le_add_left hl1 _) a1.2.1, fun i hi ↦ a1.2.2.1 i (Nat.lt_of_lt_of_le hi hl1), fun l hl i hi hin ↦ a1.2.2.2.1 l hl i hi (Nat.lt_of_lt_of_le hin hl1), fun i hi ↦ a1.2.2.2.2 i (Nat.lt_of_lt_of_le hi hl1)⟩
    s32 := by have := w32.1; rw [ProverX64V3Clmul.Mle.MleEval.bytesVal_layers] at this; exact this
    s32Al := w32.2
    s32A := h.img_area he hr hdf hS m32
    s16 := by have := w16.1; rw [ProverX64V3Clmul.Mle.MleEval.bytesVal_spill16] at this; exact this
    s16Al := w16.2
    s16A := h.img_area he hr hdf hS m16
    disp := h.disp
    stack := fun q hq ↦ h.stackX q (.inl (he.stk_ret (scratchRet_stk he.frameOk.1 hr hS' hq)))
    there := fun hT ↦ h.there he hT
    dW := fun _ hq ↦ hq }
  have hrun := heq _ σc lines _ xs st.data hpre'
  rw [← hpc] at hrun
  refine (eventually_reaches (s := st) hrun).bind fun st' ⟨hs, hre⟩ ↦ ?_
  rcases hs with ⟨h1, h2, hpost⟩ | hab'
  swap
  · exact .done _ (hab st' hab' hre)
  obtain ⟨hsv, hdf', hhk, σ', buf, hF, w0, w8, w16', hE, -, hal, hlive, hown, hkeep, lines', hdisp, hnew, hnb, hsi', hnl⟩ := hpost
  rw [hdi] at hF w0 w8 w16'
  have hN : 0 < 24 * 2 ^ xs.length := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have hnl' : ∀ b ∈ σ'.live, b ∈ σc.live ∨ b ∈ [(buf, 24 * 2 ^ xs.length)] ∨ ∃ i < c.X.T, b = lineBlock (lines' i) := fun b hb ↦ by
    by_cases hb' : b ∈ σc.live
    · exact .inl hb'
    · exact .inr (hnl b hb (.inl hb'))
  have hnb' : ∀ b ∈ [(buf, 24 * 2 ^ xs.length)], b ∈ σ'.live ∧ 0 < b.2 ∧ ∀ q, InRange b.1 b.2 q → (Born σc st.data.dmem q ∨ LineB c lines q) ∧ ¬LineB c lines' q := fun b hb ↦ by
    obtain rfl := List.mem_singleton.mp hb
    refine ⟨hlive, hN, fun q hq ↦ ⟨.inl ?_, fun ⟨i, hi, hl⟩ ↦ hnb i hi q hl hq⟩⟩
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact hown i hi
  obtain ⟨a1, a2⟩ := h.dispatch he hr hdf hS (W := fun q ↦ InRange (c.l + BitVec.ofNat 64 o) 24 q ∨ c.X.W lines st.data.dmem q) (E := fun _ ↦ False) (dr := [(0, 16), (o, o + 24)]) (nb := [(buf, 24 * 2 ^ xs.length)])
    ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2, hhk⟩ h2 hdf' (hsv.1 .rbp rfl) (List.mem_cons_self ..)
    (fun q hq ↦ hq.imp (fun hq ↦ by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), o + i, by omega, by simp, by simp only; omega, Prove.add_add_ofNat _ _ _⟩) .inl) (fun _ hq ↦ hq.elim) hkeep hdisp
    (fun q ⟨i, hi, hq⟩ ↦ (hnew i hi q hq).elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr h)) fun h ↦ .inr (.inr (.inr h))) hsi' hnl' hnb' (List.pairwise_singleton ..)
  exact cont st' σ' lines' buf h1 (fun r hr ↦ hsv.1 r hr) a1 a2 w0 (by rw [← Prove.add_add_ofNat]; exact w8) (by rw [← Prove.add_add_ofNat]; exact w16') hE hal hre

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.LRun.eqTable
