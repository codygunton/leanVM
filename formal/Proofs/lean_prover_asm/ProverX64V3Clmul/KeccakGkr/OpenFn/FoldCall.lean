module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Tools
public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunRead
public import ProverX64V3Clmul.KeccakGkr.OpenFn.EqCall
public import ProverX64V3Clmul.KeccakGkr.SlotFold.FoldContract
public import ProverAsm.Field.F192Lanes
import ProverAsm.Heavy

/-!
# `open` calls `slot_sumcheck`'s `fold` (x86-64)

- `ORun.perm`: the run's blocks in another order;
- `ORun.red_tab`: the reduction's table of the body in memory;
- `AtCall.fold`: a call of `fold` on a table in a block of the run, the challenge at the kit's offset `288`, the `Vec` at `512`: the folded table is a new block, or the piece ends.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll)
open ProverAsm.Model.KeccakGkr (foldSlots)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt apart_of_bytes)
open ProverX64V3Clmul.KeccakGkr.SlotFold (FoldPre FoldPost FoldSpec nextTable)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

public section

theorem redTab_mem : ((".LCPI227_0", ProverAsm.Statement.Commit.X64.reduceShuffleBytes) : Label × List UInt8) ∈ proveImageAll.tables ∧ ((nextTable, ProverAsm.Statement.Commit.X64.reduceShuffleBytes) : Label × List UInt8) ∈ proveImageAll.tables := by
  decide +kernel

theorem redTab_bytes : (∀ i < 8, (ProverAsm.Statement.Commit.X64.reduceShuffleBytes)[i]? = some (UInt8.ofNat (ProverAsm.Field.Lanes.tab0 / 256 ^ i))) ∧
    (∀ i < 8, (ProverAsm.Statement.Commit.X64.reduceShuffleBytes)[8 + i]? = some (UInt8.ofNat (ProverAsm.Field.Lanes.tab1 / 256 ^ i))) ∧
      ProverAsm.Field.Lanes.tab0 < 2 ^ 64 ∧ ProverAsm.Field.Lanes.tab1 < 2 ^ 64 := by decide +kernel

section
variable [Kraken.Labels] {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl bl' : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData}

/-- **The run's blocks in another order.** -/
theorem ORun.perm (h : ORun c lines bl sp' pf' pv σc d) (p : bl'.Perm bl) : ORun c lines bl' sp' pf' pv σc d :=
  { h with
    blocks := fun b hb ↦ h.blocks b (p.subset hb)
    blApart := (p.pairwise_iff fun h ↦ Or.symm h).mpr h.blApart
    blOff := fun b hb ↦ h.blOff b (p.subset hb) }

/-- **The reduction's table of the body**, by its two words. -/
theorem ORun.red_tab (he : OEntry c) (h : ORun c lines bl sp' pf' pv σc d) : Reg1 c.dc d (addrOf ".LCPI227_0", 16) ∧ WordAt d.dmem (addrOf ".LCPI227_0" + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0).toNat ∧
    WordAt d.dmem (addrOf ".LCPI227_0" + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1).toNat ∧ (addrOf ".LCPI227_0").toNat % 16 = 0 := by
  have hb := (h.table he redTab_mem.1).1
  have get : ∀ (i : Nat) (v : UInt8), (ProverAsm.Statement.Commit.X64.reduceShuffleBytes)[i]? = some v → d.dmem.get? (addrOf ".LCPI227_0" + BitVec.ofNat 64 i) = some v := fun i v hv ↦ by
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    exact hb i hi
  refine ⟨h.table_reg he redTab_mem.1 (by decide), ?_, ?_, (h.table_word he redTab_mem.1).2⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt redTab_bytes.2.2.1]
    refine wordAt_of_digits redTab_bytes.2.2.1 fun i hi ↦ ?_
    rw [Prove.add_add_ofNat, Nat.zero_add]
    exact get i _ (redTab_bytes.1 i hi)
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt redTab_bytes.2.2.2]
    refine wordAt_of_digits redTab_bytes.2.2.2 fun i hi ↦ ?_
    rw [Prove.add_add_ofNat]
    exact get (8 + i) _ (redTab_bytes.2.1 i hi)

/-- The facts of an area of the kit's, in the fold's form. -/
theorem foldArea {S n : Nat} {a : BitVec 64} (hn : 0 < n) (h1 : Mapped d.dmem a n) (h2 : NoWrap a n) (h3 : ∀ i < n, ¬scratchRet d (S + 400) (a + BitVec.ofNat 64 i)) (h4 : GotApart a n) (h5 : ∀ i < n, ¬σc.own (a + BitVec.ofNat 64 i)) :
    SlotFold.Area S σc d a n := ⟨h1, h2, apart_of_bytes (by omega) hn fun i hi hin ↦ h3 i hi hin, h4, h5⟩

end

section
variable [Host] {k S i : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {A : MachineState → Prop}

/-- **A call of `fold`** on the table `tab` at the start of the block `b`. -/
theorem AtCall.fold (hf : ∀ σ T cp tab ch, FoldSpec c.rt S σ T cp tab ch) (hS : Fits c (S + 400)) (h8 : 8 ≤ S) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc KeccakGkr.SlotSumcheckClosure0.entryLabel (i + 1) st)
    (hi : (i, some KeccakGkr.SlotSumcheckClosure0.entryLabel) ∈ callsIn openCode 0 openCode.length) {b : Region} (hb : b ∈ bl) {tab : Array E} {ch : E} (hdi : reg st.data .rdi = c.l + BitVec.ofNat 64 512) (hsi : reg st.data .rsi = b.1)
    (hdx : reg st.data .rdx = BitVec.ofNat 64 tab.size) (hcx : reg st.data .rcx = c.l + BitVec.ofNat 64 288) (h128 : 128 ≤ tab.size) (hle : 24 * tab.size ≤ b.2) (hT : EsF st.data.dmem b.1 tab.size fun i ↦ tab.getD i 0)
    (hc : EAt st.data.dmem (c.l + BitVec.ofNat 64 288) ch)
    (cont : ∀ st' σ' buf cap, AtL k c lines ((buf, 24 * cap) :: bl) sp' pf' pv σ' (i + 1) st' → Kp c σc [(0, 16), (512, 536)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' →
      FWs c st'.data.dmem [(512, BitVec.ofNat 64 cap), (520, buf), (528, BitVec.ofNat 64 (64 * (tab.size / 128)))] → 64 * (tab.size / 128) ≤ cap → EsF st'.data.dmem buf (64 * (tab.size / 128)) (fun i ↦ (foldSlots tab ch).getD i 0) →
      buf.toNat % 8 = 0 → BlSame bl st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have hr := H.rsp
  have hdf := H.df
  obtain ⟨hpre, hcr, hS'⟩ := H.run.callPre he hr hdf hS
  have aO := H.run.frame_area (n := 24) (o := 512) he hr hdf hS (by decide) (by decide)
  have aC := H.run.frame_area (n := 24) (o := 288) he hr hdf hS (by decide) (by decide)
  have aB := H.run.block_area he hr hdf hS hb hle
  have aT := H.run.img_area he hr hdf hS redTab_mem.2
  have wT := H.run.table_word he redTab_mem.2
  have hbk := H.run.frame.2.2.1.2.2 b (H.run.blocks b hb).1
  have hfr : ∀ o, o + 24 ≤ 840 → ∀ q, InRange (c.l + BitVec.ofNat 64 o) 24 q → scratchRet c.m0 c.N q := fun o ho q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    rw [Prove.add_add_ofNat]
    exact he.stk_ret (he.frameOk.1.frame_stack (by show o + i < 840; omega))
  have hbl : ∀ q, InRange b.1 (24 * tab.size) q → InRange b.1 b.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hle
  have him : ∀ q, InRange (addrOf nextTable) 16 q → ¬Prov c q ∧ ¬scratchRet c.m0 c.N q := fun q hq ↦ by
    have := he.img ⟨_, ProverAsm.Contract.Prove.EntryImage.table_fixed redTab_mem.2, hq⟩
    exact ⟨this.2.2.1, this.2.2.2⟩
  have ap : ∀ {a b : BitVec 64} {n n' : Nat}, 0 < n → 0 < n' → (∀ q, InRange a n q → ¬InRange b n' q) → Apart a n b n' := fun {a b n n'} hn hn' hd ↦ apart_of_bytes hn hn' fun i hi hin ↦ hd _ hin (inRange_of_lt _ hi)
  have hl : tab.toList.length = tab.size := Array.length_toList
  have hP : FoldPre c.rt S σc b.1 (c.l + BitVec.ofNat 64 288) tab.toList ch st.data := {
    rt := hpre
    hS := h8
    rule := hcr
    tabR := hsi
    lenR := by rw [hl]; exact hdx
    cR := hcx
    pairs := by rw [hl]; exact h128
    entries := fun i hi ↦ by
      rw [hl] at hi
      have := hT i hi
      dsimp only at this
      rwa [show tab.getD i 0 = tab.toList[i] from by simp [Array.getD_eq_getD_getElem?, hi]] at this
    t0 := hbk.2.2.1
    tLt := by rw [hl]; have := hbk.2.2.2.2.2; omega
    few := by rw [hl]; have := hbk.2.2.2.1; omega
    cAt := hc
    table := by have := wT.1; rw [ProverX64V3Clmul.Mle.MleEval.bytesVal_spill16] at this; exact this
    table16 := wT.2
    out := by rw [hdi]; exact foldArea (by decide) aO.1 aO.2.1 aO.2.2.1 aO.2.2.2.1 fun i hi ↦ (aO.2.2.2.2 i hi).1
    tabA := by rw [hl]; exact foldArea (by omega) aB.1 aB.2.1 aB.2.2.1 aB.2.2.2.1 fun i hi ↦ (aB.2.2.2.2 i hi).1
    cA := foldArea (by decide) aC.1 aC.2.1 aC.2.2.1 aC.2.2.2.1 fun i hi ↦ (aC.2.2.2.2 i hi).1
    tableA := foldArea (by decide) aT.1 aT.2.1 aT.2.2.1 aT.2.2.2.1 fun i hi ↦ (aT.2.2.2.2 i hi).1
    apart := by
      rw [hdi, hl]
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, List.pairwise_singleton ..⟩⟩⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      · rcases hx with rfl | rfl | rfl
        · exact ap (Nat.succ_pos _) (by omega) fun q hq hq' ↦ (H.run.block_off he hb (hbl q hq')).1 (hfr 512 (show 512 + 24 ≤ 840 by decide) q hq)
        · refine ap (Nat.succ_pos _) (Nat.succ_pos _) fun q hq hq' ↦ ?_
          obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq'
          rw [Prove.add_add_ofNat] at hq
          exact not_part (.inl (by omega)) (show 512 + 24 ≤ 2 ^ 64 by decide) (by omega) hq
        · exact ap (Nat.succ_pos _) (Nat.succ_pos _) fun q hq hq' ↦ (him q hq').2 (hfr 512 (show 512 + 24 ≤ 840 by decide) q hq)
      · rcases hx with rfl | rfl
        · exact ap (by omega) (Nat.succ_pos _) fun q hq hq' ↦ (H.run.block_off he hb (hbl q hq)).1 (hfr 288 (show 288 + 24 ≤ 840 by decide) q hq')
        · exact ap (by omega) (Nat.succ_pos _) fun q hq hq' ↦ (him q hq').1 ((H.run.blocks b hb).2.2 q (hbl q hq))
      · subst hx
        exact ap (Nat.succ_pos _) (Nat.succ_pos _) fun q hq hq' ↦ (him q hq').2 (hfr 288 (show 288 + 24 ≤ 840 by decide) q hq) }
  have hrun := hf σc b.1 _ tab.toList ch st.data hP
  rw [← H.pc] at hrun
  refine (eventually_reaches (s := st) hrun).bind fun st' ⟨hs, hre⟩ ↦ ?_
  rcases hs with ⟨h1, h2, hpost⟩ | hab
  swap
  · exact .done _ (.inr (.inl (stop_sub (mem_subs hi (by decide +kernel)) h0 H.pc hre hab)))
  unfold FoldPost at hpost
  dsimp only at hpost
  rw [hl, hdi] at hpost
  obtain ⟨hsv, hdf', σ', cap, buf, hF, w0, w1, w2, hcap, hcapl, hE, hlv, hborn, hkeep, hnew, hal, hhk⟩ := hpost
  have hborn' : ∀ q, InRange buf (24 * cap.toNat) q → Born σc st.data.dmem q := fun q hq ↦ hborn q hq
  have hla := hF.2.2.1
  have hb0 : 0 < 24 * cap.toNat := by omega
  obtain ⟨a1, a2⟩ := H.run.after (bl' := (buf, 24 * cap.toNat) :: bl) (D := fun _ ↦ False) (dr := [(0, 16), (512, 536)]) he hr hdf hS
    (show Skip.Frame c.rt σc σ' _ _ st.data st'.data from ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2, hhk⟩) h2 hdf' (List.mem_cons_self ..)
    (fun q hq ↦ hq.imp_right fun hq ↦ .inl (by
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), 512 + i, by omega, by simp, by simp only; omega, Prove.add_add_ofNat _ _ _⟩))
    (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun x hx ↦ .inl (hkeep x hx (H.run.frame.2.2.1.2.2 x hx).2.2.2.2.1))
    (fun x hx ↦ (hnew x hx).imp_right fun e q hq ↦ .inl (hborn' q (by subst e; exact hq)))
    (fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ by subst e; exact ⟨hlv, .inr fun q hq ↦ .inl (hborn' q hq)⟩) fun hx ↦ ⟨hkeep x (H.run.blocks x hx).1 (H.run.blocks x hx).2.1, .inl hx⟩)
    (List.pairwise_cons.mpr ⟨fun x hx ↦ apart_of_bytes hb0 (H.run.blocks x hx).2.1 fun i hi hin ↦ H.run.live_off (H.run.blocks x hx).1 (inRange_of_lt _ hi) (hborn' _ hin), H.run.blApart⟩)
  have K : Kp c σc [(0, 16), (512, 536)] (fun _ ↦ False) (fun _ ↦ False) σ' st st' := ⟨fun r hr ↦ hsv.1 r hr, a2⟩
  have e0 : (BitVec.ofNat 64 cap.toNat) = cap := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsz : 64 * (tab.size / 128) < 2 ^ 64 := by have := hbk.2.2.2.1; omega
  have w1' : WordAt st'.data.dmem (c.l + BitVec.ofNat 64 520) 8 buf.toNat := by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat] at w1; exact w1
  have w2' : WordAt st'.data.dmem (c.l + BitVec.ofNat 64 528) 8 (BitVec.ofNat 64 (64 * (tab.size / 128))).toNat := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat] at w2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
    exact w2
  refine cont st' σ' buf cap.toNat (H.back he h1 a2 (fun _ h ↦ (h.elim id id).elim) a1) K (.cons (by rw [e0]; exact w0) (.cons w1' (.cons w2' .nil))) hcap
    (fun i hi ↦ hE i hi) hal (K.bl he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) (h0.trans hre)

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.AtCall.fold
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.ORun.red_tab
