module

public import ProverAsm.Bus.X64.Balance.Decompose.OAcc
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Edge

/-!
# `decompose_prove`'s owned blocks: the pass over one

`own_walk`: from an owned block's arm (`cOf s`, `POf s b`) to the blocks loop's head with the forms of the first `b + 1` blocks (`PH s b`), or the exit of a refused allocation of the selector's bits' buffer, or a
stop of `accumulate_form`. The code's panics, at `μ < κ`, at a table with no form and at a coordinate past `w`, are refuted.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance (code jumpTargets)
open ProverX64V3Clmul.Mle (EqEval.EqEvalPre EqEval.EqEvalPost)
open ProverAsm.Commit.X64.Absorb (eq_apply)

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sa : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData} {s0 : MachineState} {Stp : MachineState → Prop}

/-- **`cC s`'s walk**: `accumulate_form` on coordinate `i`. -/
theorem cC_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSa : Sa + 80 + fsz ≤ S) (hj : JumpOk S σ0 a m0) (hac : AccTo s0 Stp rt Sa) {s b i : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState} (hr0 : Reaches s0 st)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cC s) (PC rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cAc s) (PAc rt S σ0 m0 a o s b i) g' st2 (rtRel (widen a σ0).own)) ∨ Stp st2) st := by
  obtain ⟨-, -, -, σ, -, -, w, beta, zeta, -, -, -, hDS, -, -, _, -, -, L, -, -, -, -, -, -, -, ⟨⟨⟨⟨-, hown, -⟩, -⟩, -⟩, ⟨hi, -⟩, -, h111⟩⟩ := id hA.p
  have hi16 : i < 16 := by have := own_len h.bounded hs hown; omega
  have h60 := (w_new hDS hs hi16).2.2.2
  have hcond : (SBool.cmp .eq .W64 (sv s 60) (.bin .add .W64 (.var 111) (.lit 1))).eval ((cC s).envAt k g st.data) = false := by
    have hsv : (sv s 60).eval ((cC s).envAt k g st.data) = g (60 + 7 * s) := by
      have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    show CmpOp.apply .eq .W64 ((sv s 60).eval _) (BinOp.apply .add .W64 (g 111) (BitVec.ofNat 64 1)) = _
    rw [eq_apply, hsv, h60]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show g 111 + BitVec.ofNat 64 1 = BitVec.ofNat 64 i from h111, BitVec.toNat_ofNat]
    exact decide_eq_false (by omega)
  have go : ∀ {S0 S1 : SState}, run code jumpTargets cutsK (cC s).i (cC s).S = some
      [⟨[(.cmp .eq .W64 (sv s 60) (.bin .add .W64 (.var 111) (.lit 1)), true)], S0, .at 5403⟩, ⟨[(.cmp .eq .W64 (sv s 60) (.bin .add .W64 (.var 111) (.lit 1)), false)], S1, .call accFormSym 5218⟩] →
      cCChk s S0 S1 = true → Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cAc s) (PAc rt S σ0 m0 a o s b i) g' st2 (rtRel (widen a σ0).own)) ∨ Stp st2) st := fun {S0 S1} hw hc => by
    simp only [cCChk, Bool.and_eq_true] at hc
    exact At2.walkReach hp hA hw ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨_, hc', _⟩ _ => absurd (hcond.symm.trans hc'.1) (fun h => Bool.noConfusion h), fun st1 hl hr1 =>
      acc_call h hSa hj hac hs hr0 hA (leafOk_callTo_conds.trans hc.2) hl hr1 rfl, trivial⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cC0 w_cC0_ok
  · exact go w_cC1 w_cC1_ok
  · exact go w_cC2 w_cC2_ok

/-- **`cAc s`'s walk**: the next coordinate, or after the last the blocks loop's head. -/
theorem cAc_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr) {s b i : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cAc s) (PAc rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cC s) (PC rt S σ0 m0 a o s b (i + 1)) g' st2 (rtRel (widen a σ0).own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a o s b) g' st2 (rtRel (widen a σ0).own)) st := by
  have hS : fsz ≤ S := by omega
  obtain ⟨-, -, -, σ1, -, -, w, beta, zeta, -, -, -, hDS, -, -, _, -, -, L, -, -, -, -, -, -, -, ⟨⟨⟨⟨hbf, hown, -⟩, h102⟩, -⟩, ⟨hi, ⟨p, hpn, hpco, h112⟩, h113⟩, h121, h111⟩⟩ := id hA.p
  have hlen := own_len h.bounded hs hown
  have h32 : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 113) = BitVec.ofNat 64 (32 * ((blkOf a s b).coords.length - (i + 1))) := by
    rw [h113]
    have key : ∀ n : Fin 16, BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (BitVec.ofNat 64 (32 * (n.val + 1))) = BitVec.ofNat 64 (32 * n.val) := by decide +kernel
    have := key ⟨(blkOf a s b).coords.length - (i + 1), by omega⟩
    dsimp only at this
    rwa [show (blkOf a s b).coords.length - (i + 1) + 1 = (blkOf a s b).coords.length - i by omega] at this
  have c0' : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.var 113)) (.lit 0)).eval ((cAc s).envAt k g st.data) = decide (i + 1 = (blkOf a s b).coords.length) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584) (g 113)) (BitVec.ofNat 64 0) = _
    rw [eq_apply, h32, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact decide_eq_decide.mpr (by omega)
  have c1' : (SBool.cmp .eq .W64 (.var 102) (.lit 0)).eval ((cAc s).envAt k g st.data) = decide (selLen a s b = 0) := by
    show CmpOp.apply .eq .W64 (g 102) (BitVec.ofNat 64 0) = _
    rw [eq_apply, h102]; rfl
  have hacc : i + 1 = (blkOf a s b).coords.length → ∀ r cs, accO a s b (i + 1) r cs = blocksRun a r s cs (b + 1) := fun he r cs => by rw [he]; exact accO_last hbf.1 hown
  have hleaf : ∀ {Sy : SState} {st' : MachineState}, Match ((cAc s).envAt k g st.data) Sy st'.data → writesWithin Sy limO = true → PAc rt S σ0 m0 a o s b i g st'.data := fun hm hw =>
    psideO_leaf h hS (by omega) hA (region0 (c := cAc s) rfl (base17 hA)) hA.p hm hw (fun _ _ => rfl) rfl fun σ r cs L hDS hB hLk ⟨⟨⟨hq, h102⟩, hco⟩, hr⟩ => by
      have hJL : ∀ x ∈ jobsW g ++ L, x ∈ oW a s b g ++ L := fun x hx => (List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (List.mem_append_left _ hx)) fun hx => List.mem_append_right _ hx
      exact ⟨⟨⟨hq.keep hs (fun _ _ => rfl) rfl rfl rfl rfl (fun x hx => hB.nw x (hJL x hx)) fun q hq => hLk q (InBlk.mono hJL hq), h102⟩, hco⟩, hr⟩
  have hlt : ∀ {v : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.var 113)) (.lit 0)).not.eval ((cAc s).envAt k g st.data) = v → (!decide (i + 1 = (blkOf a s b).coords.length)) = v := fun he => by
    rw [← he]; show _ = !(SBool.eval _ _); rw [c0']
  have go : ∀ {S0 S1 S2 : SState}, run code jumpTargets cutsK (cAc s).i (cAc s).S = some
      [⟨[((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.var 113)) (.lit 0)).not, true)], S0, .at 5161⟩,
        ⟨[(.cmp .eq .W64 (.var 102) (.lit 0), true), ((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.var 113)) (.lit 0)).not, false)], S1, .at 4871⟩,
        ⟨[(.cmp .eq .W64 (.var 102) (.lit 0), false), ((SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551584) (.var 113)) (.lit 0)).not, false)], S2, .call "free" 5227⟩] →
      cAcChk s S0 S1 S2 = true → Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cC s) (PC rt S σ0 m0 a o s b (i + 1)) g' st2 (rtRel (widen a σ0).own)) ∨
      ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a o s b) g' st2 (rtRel (widen a σ0).own)) st := fun {S0 S1 S2} hw hc => by
    simp only [cAcChk, Bool.and_eq_true] at hc
    obtain ⟨⟨k0, k1⟩, k2⟩ := hc
    refine At2.walk hp hA hw ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc', hpc⟩ => .done _ (.inl ?_), fun st' ⟨hm, hc', hpc⟩ => .done _ (.inr ⟨_, plain_edge h hS hA k1 hm hpc rfl (bCut_nib hA) ?_⟩), fun st1 hl => ?_, trivial⟩
    · have hne : i + 1 ≠ (blkOf a s b).coords.length := by simpa using hlt hc'.1
      have gne : ∀ j, j ≠ 110 → j ≠ 112 → j ≠ 113 → gOf σAc ((cAc s).envAt k g st.data) j = g j := fun j h1 h2 h3 => gOf_ne (by simp [σAc, h1, h2, h3])
      have e110 : gOf σAc ((cAc s).envAt k g st.data) 110 = off (g (59 + 7 * s)) (24 * (i + 1)) := by
        show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 121)) (BitVec.ofNat 64 16) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [h121, BitVec.add_comm, off, off_off, show 24 * i + 16 + 24 = 24 * (i + 1) + 16 by omega, ← off_off, BitVec.add_sub_cancel]
      have e112 : gOf σAc ((cAc s).envAt k g st.data) 112 = off p (32 * (i + 1)) := by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g 112) = _
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [h112, BitVec.add_comm, off, off_off, show 32 * i + 32 = 32 * (i + 1) by omega]
      have e113 : gOf σAc ((cAc s).envAt k g st.data) 113 = BitVec.ofNat 64 (32 * ((blkOf a s b).coords.length - (i + 1))) := h32
      refine ⟨_, cC_edge h hS hA k0 hm hpc (fun r hr => gne r (by omega) (by omega) (by omega)) ((gne 140 (by decide) (by decide) (by decide)).trans (bCut_nib hA)) (by rw [e110]; exact (w_new hDS hs (by omega)).2.1) ?_⟩
      refine psideO_leaf h hS (by omega) hA (region0 (c := cAc s) rfl (base17 hA)) hA.p hm (by unfold writesWithin; rw [show S0.mem = _ from leafOk_edge_ws k0]; decide) (fun j hj => gne j (by omega) (by omega) (by omega))
        (oW_ghosts (gne 82 (by decide) (by decide) (by decide)) (gne 84 (by decide) (by decide) (by decide)) (gne 100 (by decide) (by decide) (by decide))) fun σ r cs L hDS hB hLk ⟨⟨⟨hq, h102⟩, he, e120⟩, hr⟩ => ?_
      have hJL : ∀ x ∈ jobsW g ++ L, x ∈ oW a s b g ++ L := fun x hx => (List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (List.mem_append_left _ hx)) fun hx => List.mem_append_right _ hx
      refine ⟨⟨⟨hq.keep hs (fun j hj => gne j (by omega) (by omega) (by omega)) (gne 93 (by decide) (by decide) (by decide)) (gne 98 (by decide) (by decide) (by decide)) (gne 99 (by decide) (by decide) (by decide)) (gne 101 (by decide) (by decide) (by decide))
        (fun x hx => hB.nw x (hJL x hx)) fun q hq => hLk q (InBlk.mono hJL hq), by rw [gne 102 (by decide) (by decide) (by decide)]; exact h102⟩, ?_, ?_⟩, ⟨by omega, ⟨p, hpn, hpco, e112⟩, e113⟩, ?_, ?_⟩
      · simp only [gne 114 (by decide) (by decide) (by decide), gne 115 (by decide) (by decide) (by decide), gne 116 (by decide) (by decide) (by decide), gne 117 (by decide) (by decide) (by decide), gne 118 (by decide) (by decide) (by decide), gne 119 (by decide) (by decide) (by decide)]
        exact he
      · rw [gne 120 (by decide) (by decide) (by decide), gne (78 + s) (by omega) (by omega) (by omega)]; exact e120
      · rw [e110, gne (59 + 7 * s) (by omega) (by omega) (by omega)]
      · rw [gne 111 (by decide) (by decide) (by decide), h111, ← BitVec.ofNat_add]
    · have h0 : selLen a s b = 0 := of_decide_eq_true (c1'.symm.trans hc'.1)
      have h1 : i + 1 = (blkOf a s b).coords.length := by simpa using hlt hc'.2.1
      have hP := hleaf hm (by unfold writesWithin; rw [show S1.mem = _ from leafOk_edge_ws k1]; decide)
      unfold PAc at hP
      rw [oW_none h0] at hP
      exact PSideG.mono (fun r cs L hq => by
        have := hq.1.1.1.1
        unfold BlkFacts at this ⊢
        rw [hacc h1] at this
        exact this) hP
    · have h0 : selLen a s b ≠ 0 := of_decide_eq_false (c1'.symm.trans hl.2.1.1)
      have h1 : i + 1 = (blkOf a s b).coords.length := by simpa using hlt hl.2.1.2.1
      have hP := hleaf hl.1 (by unfold writesWithin; rw [show S2.mem = _ from leafOk_call_ws (c := cbFb s [] []) rfl k2]; decide)
      refine Eventually.bind (bits_free h hSr hfree hs hA (ext := []) rfl rfl (by simp [cAc, bCut]) (bCut_nib hA) (leafOk_callTo_conds.trans k2) hl rfl (fun _ => rfl) h0 (hacc h1) (PSideG.mono (fun r cs L hq => hq.1.1.1.1) hP) fun σ L hrt hB hF r b' n hr hb' t ht => ?_)
        fun st2 ⟨g', hB⟩ => (cFr_walk hp h hS hs hB).mono fun _ h => .inr h
      rw [Cut.regions_get, show (cAc s).rs = c0.rs ++ [(140, 16)] from rfl, c0_rs, List.getElem?_eq_none (by simp; omega)] at hb'
      cases hb'
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cAc0 w_cAc0_ok
  · exact go w_cAc1 w_cAc1_ok
  · exact go w_cAc2 w_cAc2_ok

/-- **The coordinates' loop**, from coordinate `i`. -/
theorem coords_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hSa : Sa + 80 + fsz ≤ S) (hfree : FreeSpec rt Sr) (hj : JumpOk S σ0 a m0) (hac : AccTo s0 Stp rt Sa) {s b : Nat} (hs : s < 3) :
    ∀ (e i : Nat), (blkOf a s b).coords.length - i ≤ e → ∀ {g : Nat → BitVec 64} {st : MachineState}, Reaches s0 st → At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cC s) (PC rt S σ0 m0 a o s b i) g st (rtRel (widen a σ0).own) →
      Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a o s b) g' st2 (rtRel (widen a σ0).own)) ∨ Stp st2) st := by
  intro e
  induction e with
  | zero =>
    intro i he g st _ hA
    obtain ⟨-, -, -, σ, -, -, w, beta, zeta, -, -, -, -, -, -, _, -, -, L, -, -, -, -, -, -, -, ⟨-, ⟨hi, -⟩, -⟩⟩ := id hA.p
    omega
  | succ e ih =>
    intro i he g st hr hA
    refine Eventually.bind (eventually_reaches (cC_walk hp h hSa hj hac hs hr hA)) fun st2 ⟨hx, hr2⟩ => ?_
    rcases hx with ⟨g2, hB⟩ | hx
    · refine Eventually.bind (eventually_reaches (cAc_walk hp h hSr hfree hs hB)) fun st3 ⟨hx, hr3⟩ => ?_
      rcases hx with ⟨g3, hC⟩ | hx
      · exact ih (i + 1) (by omega) ((hr.trans hr2).trans hr3) hC
      · exact .done _ (.inl hx)
    · exact .done _ (.inr hx)

/-- **The pass over an owned block.** -/
theorem own_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hSa : Sa + 80 + fsz ≤ S) (hral : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (heq : ∀ r x, Spec (Kraken.label! eqEvalSym) (EqEval.EqEvalPre r x) (fun m m' => EqEval.EqEvalPost r x m m' ∧ m'.df = m.df)) (hj : JumpOk S σ0 a m0) (hac : AccTo s0 Stp rt Sa) {s b : Nat} (hs : s < 3)
    {g : Nat → BitVec 64} {st : MachineState} (hr : Reaches s0 st) (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cOf s) (POf rt S σ0 m0 a o s b) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a o s b) g' st2 (rtRel (widen a σ0).own)) ∨ AllocRef k 4916 s0 st2 ∨ Stp st2) st := by
  have hS : fsz ≤ S := by omega
  refine Eventually.bind (eventually_reaches (cOf_walk hp h hSr hral hs hA)) fun st2 ⟨hx, hr2⟩ => ?_
  rcases hx with ⟨g2, hB⟩ | ⟨h1, r, h2, h3⟩
  · refine Eventually.bind (eventually_reaches (cSel_walk hp h hS heq hs hB)) fun st3 ⟨⟨g3, hC⟩, hr3⟩ => ?_
    refine Eventually.bind (eventually_reaches (cE_walk hp h hS hs hC)) fun st4 ⟨⟨g4, hD⟩, hr4⟩ => ?_
    refine Eventually.bind (eventually_reaches (cFo_walk hp h hSr hfree hs hD)) fun st5 ⟨hx, hr5⟩ => ?_
    rcases hx with ⟨g5, hE⟩ | hx
    · exact (coords_walk hp h hSr hSa hfree hj hac hs _ 0 le_rfl ((((hr.trans hr2).trans hr3).trans hr4).trans hr5) hE).mono fun _ h => h.imp_right .inr
    · exact .done _ (.inl hx)
  · exact .done _ (.inr (.inl ⟨h1, r, h2.pre hr, h3⟩))

end

end

#guard_axioms own_walk

end ProverAsm.Bus.X64.Balance.Decompose
