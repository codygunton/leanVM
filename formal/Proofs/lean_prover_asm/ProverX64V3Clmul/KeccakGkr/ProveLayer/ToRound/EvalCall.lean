module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Obj
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Eval
import ProverAsm.Heavy

/-!
# `prove_layer`'s calls of `PolyEval::new` (x86-64)

`evalG`: `PolyEval::new(s, n)`, both the point and the result in the frame; the tables are a new block of the run.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Callees (toF toE_toF)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.Field.Powers (Area F192At oneLabel spillLabel spillBytes)
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open ProverX64V3Clmul.KeccakGkr.PolyEval (PolyEvalPre PolyEvalPost frameBytes)
open ProverX64V3Clmul.Field.Powers (powersFrame)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.FieldE
open Rows (Goes)
open Row (lf layerCode LayerRefused)

@[expose] public section

/-- `PolyEval::new`'s contract, a refused allocation its one other end. -/
def EvalAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ s, SpecOrAbort (Kraken.Labels.label! PolyEvalNew.entryLabel) (PolyEvalPre rt S σ s) fun m m' ↦ PolyEvalPost rt S σ s m m' ∧ HoleKept m m'

end

public section

theorem one_mem : (oneLabel, [1, 0, 0, 0]) ∈ proveImageAll.tables := by decide +kernel
theorem spill_mem : (spillLabel, spillBytes) ∈ proveImageAll.tables := by decide +kernel
theorem spill_align : ProverAsm.Statement.tableAlign spillLabel % 16 = 0 := by decide +kernel

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {d : MachineData}

/-- Kept bytes off the callee's stack are an operand. -/
theorem keep_area (he : LEntry c) (h : LRun c lines bl sp pf pv σ d) (hr : rspOf d = c.l + 8#64) (hdf : d.df = false) {S : Nat} (hS : S ≤ 32760) {a : BitVec 64} {n : Nat} (hn : 0 < n) (hN : NoWrap a n)
    (hk : ∀ q, InRange a n q → (d.dmem.get? q).isSome ∧ ¬σ.own q ∧ ¬scratchRet d S q) : Area S σ d a n := by
  obtain ⟨hpre, -, -⟩ := h.callPre he hr hdf hS
  have hs := hpre.1
  refine ⟨fun i hi ↦ (hk _ (inRange_of_lt _ hi)).1, hN, ?_, fun i hi ↦ (hk _ (inRange_of_lt _ hi)).2.1⟩
  have hsn : NoWrap (rspOf d - BitVec.ofNat 64 S) (S + 8) := by
    have a1 := hs.1
    have a2 := hs.2.1
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; exact (Nat.mod_le _ _).trans a1), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt a1 (BitVec.isLt _))]
    omega
  exact apart_of_off hN hsn hn (Nat.succ_pos _) fun q hq hq' ↦ (hk q hq).2.2 hq'

end

section
variable [Host] {k S : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {i : Nat} {st : MachineState} {s0 : MachineState} {M : MachineState → Prop}

/-- **A call of `PolyEval::new`** for `n` bytes at the point at the frame's `os`, the result's `Vec` at `o`. -/
theorem evalG (hev : EvalAbort c.rt S) (hS : S + 6752 ≤ 32760) (he : LEntry c) (h : AtCall k c lines bl sp pf pv σ PolyEvalNew.entryLabel i st) {o os n : Nat} {s : E} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 o)
    (hsi : reg st.data .rsi = c.l + BitVec.ofNat 64 os) (hdx : reg st.data .rdx = BitVec.ofNat 64 n) (ho : 16 ≤ o ∧ o + 24 ≤ 74480) (hos : 16 ≤ os ∧ os + 24 ≤ 74480) (hap : o + 24 ≤ os ∨ os + 24 ≤ o) (hn : 0 < n ∧ n < 2 ^ 50)
    (hs : ElemAt st.data.dmem (c.l + BitVec.ofNat 64 os) s) {ic : Nat} (hic : (ic, some PolyEvalNew.entryLabel) ∈ callsIn layerCode 0 layerCode.length)
    (ok : ∀ st' σ' buf, AtL k c lines ((buf, 6144 * n) :: bl) sp pf pv σ' i st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ K, (∀ b ∈ K, KeptB c bl b) → Eff c K [(0, 16), (o, o + 24)] st.data.dmem st'.data.dmem) → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 o) 8 n → WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 8)) 8 buf.toNat →
      WordAt st'.data.dmem (c.l + BitVec.ofNat 64 (o + 16)) 8 n → EvalAt st'.data.dmem buf s n → Goes k s0 M st') : Goes k s0 M st := by
  have hfr := he.frameOk.1
  have hS1 : S + frameBytes + powersFrame ≤ 32760 := by unfold frameBytes powersFrame; omega
  have hS2 : S + frameBytes ≤ 32760 := by unfold frameBytes; omega
  obtain ⟨hpre, hcr, hS'⟩ := h.run.callPre he h.rsp h.df hS1
  obtain ⟨-, -, hS2'⟩ := h.run.callPre he h.rsp h.df hS2
  have L := h.run.lst he (r := 8) h.rsp h.df
  have hfN : c.l.toNat + 74480 ≤ 2 ^ 64 := hfr.frame_nw
  have hoA : ∀ {o : Nat}, o < 74480 → (c.l + BitVec.ofNat 64 o).toNat = c.l.toNat + o := fun ho ↦ hfr.base_add (show _ < 74480 from ho)
  have aF : ∀ {o : Nat}, 16 ≤ o → o + 24 ≤ 74480 → Area (S + frameBytes) σ st.data (c.l + BitVec.ofNat 64 o) 24 := fun {o} h1 h2 ↦ by
    refine keep_area he h.run h.rsp h.df hS2 (by decide) (by unfold NoWrap; rw [hoA (by omega)]; omega) fun q hq ↦ ?_
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [add_add_ofNat]
    exact ⟨(L.frameAt (by omega)).1, (L.frameAt (by omega)).2, L.offScratch hS2' (by omega) (by omega)⟩
  have aT : ∀ {l : Label} {bs : List UInt8}, (l, bs) ∈ proveImageAll.tables → 0 < bs.length → Area (S + frameBytes) σ st.data (addrOf l) bs.length ∧ Apart (reg st.data .rdi) 24 (addrOf l) bs.length := fun {l bs} hl hb ↦ by
    have hk := (h.run.tableAt he hl).2.2
    have hN : NoWrap (addrOf l) bs.length := he.link.noWrap _ (List.mem_append_left _ (show (addrOf l, bs.length) ∈ proveImageAll.fixed from
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hl, rfl⟩)))))
    refine ⟨keep_area he h.run h.rsp h.df hS2 hb hN fun q hq ↦ ⟨(hk q hq).1, (hk q hq).2.1, fun hq' ↦ (hk q hq).2.2 (scratchRet_stk hfr h.rsp hS2' hq')⟩, ?_⟩
    rw [hdi]
    refine apart_of_off hN (by unfold NoWrap; rw [hoA (by omega)]; omega) hb (by decide) fun q hq hq' ↦ (hk q hq).2.2 ?_
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq'
    rw [add_add_ofNat]
    exact hfr.frame_stack (show _ < 74480 by omega)
  have hsp16 := (h.run.tableAt he spill_mem).2.1
  have hP : PolyEvalPre c.rt S σ (toF s) st.data :=
    { rt := hpre, df := h.df, rsp16 := hcr.1
      n := by rw [hdx, BitVec.toNat_ofNat]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn.2
      got := by
        refine ⟨fun l hl ↦ ?_, ?_⟩
        · have hl' : l ∈ runtimeSyms := (by decide : ∀ l ∈ PolyEval.gotSyms, l ∈ runtimeSyms) l hl
          obtain ⟨hw, hN, -⟩ := L.rt.2.2.1 l hl'
          refine ⟨bytesAt_of_word hw, hN, ?_, fun _ h ↦ (List.not_mem_nil h).elim⟩
          have hs := hpre.1
          have hsn : NoWrap (rspOf st.data - BitVec.ofNat 64 (S + frameBytes + powersFrame)) (S + frameBytes + powersFrame + 8) := by
            have a1 := hs.1
            have a2 := hs.2.1
            unfold NoWrap
            rw [toNat_sub_of_le a1]
            omega
          exact apart_of_off hsn hN (Nat.succ_pos _) (by decide) fun q hq hin ↦ by
            obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
            exact hpre.2.2.2.2.2 l hl' j hj hq
        · have hg := L.rt.2.2.2.2
          refine List.Pairwise.imp_of_mem (R := (· ≠ ·)) (fun {a b} ha hb hne ↦ ?_) (by decide : PolyEval.gotSyms.Nodup)
          have hs : ∀ l ∈ PolyEval.gotSyms, l ∈ runtimeSyms := by decide
          have : Std.Symm fun l l' : Label ↦ Apart (gotAddr l) 8 (gotAddr l') 8 := ⟨fun _ _ h ↦ h.symm⟩
          exact hg.forall (hs a ha) (hs b hb) hne
      out := by rw [hdi]; exact aF ho.1 ho.2
      outGot := by rw [hdi]; exact L.gotFrame ho.2
      xp := by rw [hsi]; exact aF hos.1 hos.2
      x := by rw [hsi]; exact hs
      one := (aT one_mem (by decide)).1
      oneBytes := (h.run.tableAt he one_mem).1
      spill := (aT spill_mem (by decide)).1
      spillBytes := (h.run.tableAt he spill_mem).1
      spill16 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero spill_align) (Nat.dvd_of_mod_eq_zero hsp16))
      outX := by
        rw [hdi, hsi]
        unfold Apart
        rw [hoA (by omega), hoA (by omega)]
        omega
      outOne := (aT one_mem (by decide)).2
      outSpill := (aT spill_mem (by decide)).2 }
  have hrun := hev σ (toF s) st.data hP
  rw [← h.pc] at hrun
  intro hr0
  refine (eventually_reaches (s := st) hrun).bind fun st' ⟨h', hre⟩ ↦ ?_
  rcases h' with ⟨h1, h2, ⟨hsv, hdf', σ', cap, buf, c1, c2, c3, htab, hF, hlv⟩, hhk⟩ | hab
  swap
  · exact .done _ ⟨hr0.trans hre, .inr (Rows.refused_sub hic (by decide) hr0 h.pc hab hre)⟩
  have hnn : (reg st.data .rdx).toNat = n := by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hnn] at hlv htab
  obtain ⟨-, hcap, hlive, hfresh⟩ := hlv.resolve_left fun h ↦ by omega
  rw [hdi] at c1 c2 c3 hF
  rw [hdx] at hcap c3
  rw [hcap] at c1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat] at c2
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat] at c3
  have hF' := Skip.Frame.of_base hF hhk
  obtain ⟨g1, g2⟩ := h.run.after (D := fun _ ↦ False) (bl' := (buf, 6144 * n) :: bl) (dr := [(0, 16), (o, o + 24)]) he h.rsp h.df hS1 hF' h2 hdf' (List.mem_cons_self ..)
    (fun q hq ↦ hq.imp_right fun hq ↦ .inl (by
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), o + j, by omega, by simp, by simp only; omega, add_add_ofNat ..⟩)) (fun _ hq ↦ hq.elim) (fun _ hq ↦ hq.elim)
    (fun b hb ↦ .inl (by rw [hlive]; exact List.mem_cons_of_mem _ hb)) (fun b hb ↦ by
      rw [hlive] at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · refine .inr fun q hq ↦ .inl ?_
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
        exact hfresh j hj
      · exact .inl hb)
    (fun b hb ↦ by
      rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨by rw [hlive]; exact List.mem_cons_self .., .inr fun q hq ↦ .inl ?_⟩
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
        exact hfresh j hj
      · exact ⟨by rw [hlive]; exact List.mem_cons_of_mem _ (h.run.blocks b hb).1, .inl hb⟩)
    (List.pairwise_cons.mpr ⟨fun b hb ↦ by
      refine ProverX64V3Clmul.KeccakGkr.Prove.apart_of_bytes (show 0 < 6144 * n by omega) (h.run.blocks b hb).2.1 fun j hj hin ↦ ?_
      exact h.run.live_off (h.run.blocks b hb).1 hin (hfresh j hj), h.run.blApart⟩)
  refine ok st' σ' buf (h.back he h1 (fun r hr ↦ hsv.1 r hr) g2 (fun _ hq ↦ (hq.elim id id).elim) g1) (fun r hr ↦ hsv.1 r hr) (fun K hK ↦ g2.eff fun b hb q hq ↦ ⟨(hK b hb).keep he h.run hq, id, id⟩) ?_
    (Round.wordAt_of_kw c2) ?_ (fun j hj ↦ ?_) (hr0.trans hre)
  · have := Round.wordAt_of_kw c1
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  · have := Round.wordAt_of_kw c3
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  · obtain ⟨e, h3, h4⟩ := htab (j / 256) (Nat.div_lt_of_lt_mul hj) (j % 256) (Nat.mod_lt _ (by decide))
    rw [show 6144 * (j / 256) + 24 * (j % 256) = 24 * j by omega] at h3
    rw [toE_toF] at h4
    show F192At _ _ (toF _)
    rw [← h4, Round.toF_toE]
    exact h3

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.evalG
