module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Groups
public import ProverX64V3Clmul.Mle.FillDbl.Proof
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Groups
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: the packs' weights (x86-64)

- `AtCall.pure`: a call of a function that leaves the runtime alone;
- `packs_run`: from directive `960` to `970`: a new block has the `eq` table over the first five coordinates of the claim's point, or the allocation was refused.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement.Commit.X64 (oodTables)
open ProverAsm.Contract.Prove.EntryImage (proveImageAll table_fixed)
open ProverX64V3Clmul.Mle.FillDbl (FillDblPre FillDblPost oneConst spill32 spill16 spill32Word)

set_option Elab.async false

@[expose] public section

def fillDbl : Label := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear16fill_eq_doubling"

def pkF : SState := withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [⟨0, 576, 8, .var 0⟩] [] []))
def toPkA : To where
  stop := .call "malloc" 962
  rsp := 8
  regs := same [.r15] ++ [(.rdi, .lit 768)]
def toPkF : To where
  stop := .call fillDbl 970
  rsp := 8
  regs := same [.r15] ++ [(.rcx, .lit 32), (.rdx, .reg .rax), (.rsi, .lit 5), (.rdi, .var 0), (.r14, .reg .rax)]

/-- Bytes that no code writes. -/
def RoOff [Kraken.Labels] (c : LCall) (a : BitVec 64) (n : Nat) : Prop := NoWrap a n ∧ 0 < n ∧ ∀ q, InRange a n q → ¬Prov c q ∧ ¬scratchRet c.m0 c.N q

end

public section

sym_walk kpkA := run Rows.layerCode jumpTargets [] 959 (libS "malloc")
sym_walk kpkF := run Rows.layerCode jumpTargets [10527] 962 pkF
sym_walk krf962 := run Rows.layerCode jumpTargets [] 962 rf51

theorem okpkA : ∃ lv, run Rows.layerCode jumpTargets [] 959 (libS "malloc") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toPkA].any (·.ok lf)) = true := ⟨_, kpkA, by heavy_decide⟩
theorem okpkF : ∃ lv, run Rows.layerCode jumpTargets [10527] 962 pkF = some lv ∧ lv.all (fun lf ↦ deadLf nullD lf || [toPkF].any (·.ok lf)) = true := ⟨_, kpkF, by heavy_decide⟩
theorem okrf962 : ∃ lv, run Rows.layerCode jumpTargets [] 962 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10531 8].any (·.ok lf)) = true := ⟨_, krf962, by heavy_decide⟩
theorem call961 : (961, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

section
variable [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData} {a : BitVec 64} {n : Nat}

theorem RoOff.of_claim (he : LEntry c) (hw : NoWrap a n) (h0 : 0 < n) (hq : ∀ q, InRange a n q → ClB c q) : RoOff c a n := ⟨hw, h0, fun q h ↦ ⟨(he.clb_off (hq q h)).2, (he.rsOff q (clb_rs (hq q h))).1⟩⟩

theorem RoOff.of_table (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc d) {t : Label × List UInt8} (ht : t ∈ proveImageAll.tables) (h0 : 0 < n) (hn : n ≤ t.2.length) : RoOff c (addrOf t.1) n := by
  have hw : (addrOf t.1).toNat + t.2.length ≤ 2 ^ 64 := (h.table he ht).2
  refine ⟨Nat.le_trans (Nat.add_le_add_left hn _) hw, h0, fun q hq ↦ ?_⟩
  have hq' : InRange (addrOf t.1) t.2.length q := Nat.lt_of_lt_of_le hq hn
  exact (he.img ⟨_, table_fixed ht, hq'⟩).2.2

theorem RoOff.block (h : RoOff c a n) (he : LEntry c) (R : LRun c lines bl sp' pf' pv σc d) {b : Region} (hb : b ∈ bl) : Apart b.1 b.2 a n :=
  apart_of_off h.1 (R.block_reg he hb).2.2.1 h.2.1 (R.block_reg he hb).1 fun q h1 h2 ↦ (h.2.2 q h1).1 ((R.blocks _ hb).2.2 q h2)

end

section
variable [Host] {k S : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {l : Label} {j : Nat}

/-- **A call of a function that leaves the runtime alone**: it writes its stack and `D`. -/
theorem AtCall.pure {R : MachineState → Prop} {Si : Nat} (hSi : Fits c Si) (he : LEntry c) (h0 : Reaches s st) (H : AtCall k c lines bl sp' pf' pv σc l j st) {D : BitVec 64 → Prop} (hD : ∀ q, D q → Ours c bl q) {Q : MachineData → Prop}
    (hrun : RtPre c.rt Si σc st.data → CallRule st.data → Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ NativeRustcX64.Saved st.data st'.data ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ scratch st.data Si q ∨ D q) ∧ st'.data.df = false ∧ Q st'.data) st)
    (cont : ∀ st', AtL k c lines bl sp' pf' pv σc j st' → Kp c σc [(0, 16)] (fun _ ↦ False) D σc st st' → Q st'.data → Reaches s st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hpre, hcr, -⟩ := H.run.callPre he H.rsp H.df hSi
  refine (eventually_reaches (hrun hpre hcr)).bind fun st' ⟨⟨h1, h2, h3, h4, h5, h6⟩, hre⟩ ↦ ?_
  have ok : ∀ q, D q → _ := fun q hq ↦ H.run.dst_ok he H.rsp H.df hSi (dr := []) (.inr (hD q hq))
  have hF : Skip.Frame c.rt σc σc (fun q ↦ scratch st.data Si q ∨ D q) (fun _ ↦ False) st.data st'.data := by
    refine .of_heap_writes hpre.2.1 hpre.2.2.1 hpre.2.2.2.2.1 h3.2 h4 (fun q hq ho ↦ ?_) (fun q hq ↦ ?_) fun l hl i hi hq ↦ ?_
    · exact hq.elim (fun h ↦ hpre.2.2.2.1 q (scratch_ret h) ho) fun h ↦ (ok q h).1 (.inl ho)
    · refine hq.elim (fun h ↦ by obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange (scratch_ret h); exact hpre.1.2.2 i hi) fun h ↦ ?_
      cases hx : st.data.dmem.get? q with
      | none => exact absurd (.inr (by rw [hx]; rfl)) (ok q h).1
      | some _ => rfl
    · exact hq.elim (fun h ↦ hpre.2.2.2.2.2 l hl i hi (scratch_ret h)) fun h ↦ (ok _ h).2.2 l hl i hi rfl
  obtain ⟨R1, L1⟩ := H.run.after he H.rsp H.df hSi (dr := [(0, 16)]) (D := D) hF h2 h5 (h3.1 .rbp rfl) (List.mem_cons_self ..) (fun q hq ↦ hq.imp_right .inr) hD (fun _ h ↦ h.elim) (fun b hb ↦ .inl hb) (fun b hb ↦ .inl hb)
    (bl' := bl) (fun b hb ↦ ⟨(H.run.blocks b hb).1, .inl hb⟩) H.run.blApart
  exact cont st' (H.back he h1 h3.1 L1 (fun q hq ↦ hq.elim False.elim fun h ↦ ours_stk he H.run (hD q h)) R1) ⟨h3.1, L1⟩ h6 (h0.trans hre)

variable {P d₀ : Nat} {ws : List (Nat × BitVec 64)}

/-- **The packs' weights.** -/
theorem packs_run (hp : Placed Rows.layerCode k) {kf : Nat} (hpf : Placed Field.MultilinearFillEqDoubling.code kf) (L : Lib c S) (hS : Fits c 152) (he : LEntry c) (N : Nums c P d₀) (H : AtL k c lines bl sp' pf' pv σc 959 st)
    (f : FWs c st.data.dmem ((576, c.pb.1) :: ws)) (ho : ((ws.map (·.1)).all fun o ↦ decide (o + 8 ≤ 74480) && decide (16 ≤ o)) = true) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ W σ', AtL k c lines ((W, 768) :: bl) sp' pf' pv σ' 970 st' ∧ reg st'.data .r14 = W ∧ reg st'.data .r15 = reg st.data .r15 ∧ EsF st'.data.dmem W 32 (ProverAsm.Mle.eqWeight (c.cl.point.take 5)) ∧
      FWs c st'.data.dmem ((576, c.pb.1) :: ws) ∧ BlSame bl st.data.dmem st'.data.dmem) st := by
  have hP := N.low
  have how : ∀ {dr : List (Nat × Nat)}, dr = [(0, 16)] ∨ dr = [(0, 16), (0, 16)] → offW dr ((576, c.pb.1) :: ws) := fun h p hp ↦ by
    have hq : p.1 + 8 ≤ 74480 ∧ 16 ≤ p.1 := by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨(by decide : 576 + 8 ≤ 74480), (by decide : 16 ≤ 576)⟩
      · have := List.all_eq_true.mp ho _ (List.mem_map_of_mem (f := (·.1)) hp)
        simpa using this
    refine ⟨hq.1, fun ab hab ↦ .inr ?_⟩
    have : ab = (0, 16) := by rcases h with rfl | rfl <;> simpa using hab
    rw [this]
    exact hq.2
  have g := H.got he (f := "malloc") (by decide)
  refine H.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 962)).toBitVec (known := []) okpkA ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := "malloc") (j := 962) rfl rfl
  have f1 := f.keep W1.lst (how (.inl rfl))
  refine H1.malloc L hp he W1.reach (i := 961) (n := 768) (by rw [W1.reg (r := .rdi) (v := .lit 768) (by simp [toPkA]) rfl]; rfl) (by decide) call961 (by decide) okrf962 fun st2 σ2 H2 hne K2 _ B2 R2 ↦ ?_
  generalize hW : reg st2.data .rax = W at H2 hne
  have f2 := f1.keep K2.lst (how (.inl rfl))
  have B02 := (W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).trans B2
  have r15₂ : reg st2.data .r15 = reg st.data .r15 := (K2.regs .r15 rfl).trans (W1.sam rfl (by simp [toPkA, same]))
  refine H2.goV hp he [] [] (vals [c.pb.1]) (Host.addrOf (k + 970)).toBitVec (known := []) (lb := []) (al := []) (vr := []) okpkF trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial ⟨f2.get 0 rfl, trivial⟩ trivial trivial trivial ⟨?_, trivial⟩ ⟨rfl, trivial⟩
    ⟨ours0 rfl, trivial⟩ ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  · simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap, hW]
    intro h
    exact hne (by simpa [CmpOp.apply, low] using h)
  have H3 := W3.call he H2 (ours0 rfl) (l := fillDbl) (j := 970) rfl rfl
  have f3 := f2.keep W3.lst (how (.inl rfl))
  have hm : (W, 768) ∈ (W, 768) :: bl := List.mem_cons_self ..
  have hx : (c.cl.point.take 5).length = 5 := by rw [List.length_take, N.point]; omega
  obtain ⟨-, c2, c3, c4⟩ := H3.run.claim_vec he (b := c.pb) (xs := c.cl.point) (.inl ⟨rfl, rfl⟩)
  rw [N.point] at c2 c4
  have rdi : reg st3.data .rdi = c.pb.1 := W3.reg (v := .var 0) (by simp [toPkF]) rfl
  have rdx : reg st3.data .rdx = W := W3.reg (v := .reg .rax) (by simp [toPkF]) hW
  have m1 : ((oneConst, LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0) : Label × List UInt8) ∈ proveImageAll.tables := ProverAsm.Contract.Prove.EntryImage.oodTables_mem (by simp [oodTables, oneConst])
  have m32 : ((spill32, ProverAsm.Statement.Commit.X64.layersShuffleBytes) : Label × List UInt8) ∈ proveImageAll.tables := ProverAsm.Contract.Prove.EntryImage.oodTables_mem (by simp [oodTables, spill32])
  have m16 : ((spill16, ProverAsm.Statement.Commit.X64.reduceShuffleBytes) : Label × List UInt8) ∈ proveImageAll.tables := ProverAsm.Contract.Prove.EntryImage.oodTables_mem (by simp [oodTables, spill16])
  have w32 := H3.run.table_word he m32
  have w16 := H3.run.table_word he m16
  have hl1 : 16 ≤ (LeanVM.Protocol.KeccakHash.wordBytes 1 ++ List.replicate 16 0).length := by decide
  have o1 := RoOff.of_table he H3.run m1 (n := 16) (by decide) hl1
  have o32 := RoOff.of_table he H3.run m32 (n := 32) (by decide) (by decide)
  have o16 := RoOff.of_table he H3.run m16 (n := 16) (by decide) (by decide)
  have op : RoOff c c.pb.1 (24 * 5) := .of_claim he (by unfold NoWrap at c2 ⊢; omega) (by decide) fun q hq ↦ c4 q (Nat.lt_of_lt_of_le hq (by omega))
  obtain ⟨-, hnW, hnw⟩ := id (H3.run.block_reg he hm)
  obtain ⟨hpre, -, hS'⟩ := H3.run.callPre he H3.rsp H3.df hS
  have hsn : NoWrap (rspOf st3.data - BitVec.ofNat 64 152) 160 := by
    obtain ⟨a1, a2, -⟩ := hpre.1
    unfold NoWrap
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hsc : ∀ q, InRange (rspOf st3.data - BitVec.ofNat 64 152) 160 q → scratchRet c.m0 c.N q := fun q hq ↦ he.stk_ret (scratchRet_stk he.frameOk.1 H3.rsp hS' hq)
  have apS : ∀ {a n}, RoOff c a n → Apart (rspOf st3.data - BitVec.ofNat 64 152) 160 a n := fun h ↦ apart_of_off h.1 hsn h.2.1 (by decide) fun q h1 h2 ↦ (h.2.2 q h1).2 (hsc q h2)
  have hpr : FillDblPre (c.cl.point.take 5) st3.data := {
    rAt := fun i hi ↦ by
      rw [rdi, List.getElem_take]
      exact c3 i (by rw [N.point]; omega)
    rsi := by rw [hx]; exact W3.reg (v := .lit 5) (by simp [toPkF]) rfl
    nwR := by rw [rdi, hx]; exact op.1
    rcx := by rw [hx]; exact W3.reg (v := .lit 32) (by simp [toPkF]) rfl
    out := by rw [rdx, hx]; exact hnW
    nwO := by rw [rdx, hx]; exact hnw.1
    one := wordAt_of_digits (by decide) fun i hi ↦ ((H3.run.table he m1).1 i (Nat.lt_of_lt_of_le hi hl1)).trans (congrArg some (ProverX64V3Clmul.Mle.PackedEq.one_bytes i hi))
    nwOne := o1.1
    s32 := by have := w32.1; rw [ProverX64V3Clmul.Mle.MleEval.bytesVal_layers] at this; exact this
    s32A := w32.2
    nwS32 := o32.1
    s16 := by have := w16.1; rw [ProverX64V3Clmul.Mle.MleEval.bytesVal_spill16] at this; exact this
    s16A := w16.2
    nwS16 := o16.1
    stack := hpre.1
    apOF := by
      rw [rdx, hx]
      exact apart_of_off hsn hnw.1 (by decide) (by decide) fun q h1 h2 ↦ (ours_stk he H3.run (.inr ⟨_, hm, h2⟩)) (hsc q h1)
    apOR := fun _ ↦ by rw [rdx, rdi, hx]; exact op.block he H3.run hm
    apFR := fun _ ↦ by rw [rdi, hx]; exact apS op
    apOOne := by rw [rdx, hx]; exact o1.block he H3.run hm
    apOS32 := by rw [rdx, hx]; exact o32.block he H3.run hm
    apOS16 := by rw [rdx, hx]; exact o16.block he H3.run hm
    apFOne := apS o1
    apFS32 := apS o32
    apFS16 := apS o16 }
  refine H3.pure hS he (R2.trans W3.reach) (D := InRange W 768) (fun q hq ↦ .inr ⟨_, hm, hq⟩) (Q := fun m ↦ EsF m.dmem W 32 (ProverAsm.Mle.eqWeight (c.cl.point.take 5))) (fun _ _ ↦ ?_) fun st4 H4 K4 E4 R4 ↦ .done _ (.inl ?_)
  · have hrun := Mle.FillDbl.fill_eq_doubling_df hpf (c.cl.point.take 5) st3.data hpr
    rw [show Kraken.label! Field.MultilinearFillEqDoubling.entryLabel = st3.pc from H3.pc.symm] at hrun
    refine hrun.mono fun st' h ↦ ?_
    obtain ⟨h1, h2, ⟨e1, e2, e3⟩, h4⟩ := h
    rw [rdx, hx] at e1 e2
    exact ⟨h1, h2, e3, fun q hq ↦ e2 q fun h ↦ hq (h.elim .inr .inl), h4.trans H3.df, e1⟩
  · refine ⟨W, σ2, H4, (K4.regs .r14 rfl).trans (W3.reg (v := .reg .rax) (by simp [toPkF]) hW), (K4.regs .r15 rfl).trans ((W3.sam rfl (by simp [toPkF, same])).trans r15₂), E4, f3.keep K4.lst (how (.inl rfl)), ?_⟩
    have B3 := W3.blocks he H2.run (bl' := bl) (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ _ _ _ ↦ heap0 rfl
    exact (B02.trans B3).trans (K4.bl he H3.run (fun _ h ↦ List.mem_cons_of_mem _ h) fun b hb q hq ↦ ⟨id, H3.run.head_off he hb hq⟩)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.packs_run
