module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PackWeights
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.CutState
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.PackWeights
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverX64V3Clmul.Mle.MleEval.Pre
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Heavy

/-!
# `prove_layer`: the product polynomial is sent (x86-64)

`sends_run`: from directive `1093` to `1239`: the `47` coefficients go to their place in the frame, and each into the transcript, or an allocation was refused.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement.Transcript
open ProverX64V3Clmul.KeccakGkr.Prove (drive)

set_option Elab.async false

@[expose] public section

def sdA : SState := vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "memcpy"⟩] [] [(.label "memcpy@GOTPCREL", 1, 0)]
def toSdA : To where
  stop := .call "memcpy" 1098
  rsp := 8
  regs := same [.r14, .r15] ++ [(.rbx, .ptr 0 3816), (.rdx, .lit 1128), (.rsi, .ptr 0 11472), (.rdi, .ptr 0 3816)]
def sdS : SState := vS [] [] [(.rsp, .ptr 0 16), (.rbx, .ptr 0 3816)] []
def toSd (i : Nat) : To where
  stop := .call addScalarSym (1101 + 3 * i)
  rsp := 8
  regs := same [.r14, .r15] ++ [(.rbx, .ptr 0 3816), (.rdi, .reg .r15), (.rsi, .ptr 0 (3816 + 24 * i : Nat))]

end

public section

sym_walk ksdA := run Rows.layerCode jumpTargets [] 1093 sdA
theorem oksdA : ∃ lv, run Rows.layerCode jumpTargets [] 1093 sdA = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toSdA].any (·.ok lf)) = true := ⟨_, ksdA, by heavy_decide⟩

theorem oksd : (List.range 47).all (fun i ↦ walkOk [] (1098 + 3 * i) sdS [] [toSd i]) = true := by decide +kernel
theorem call1100 : (1100, some addScalarSym) ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

/-- An element at another place. -/
theorem eAt_move {d d' : DataMem} {a a' : BitVec 64} {x : E} (h : EAt d a x) (e : ∀ t < 24, d'.get? (a' + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) : EAt d' a' x := by
  obtain ⟨h0, h1, h2⟩ := h.at3
  have A : Arr 8 d a 3 fun i ↦ (lm x i).toNat := fun i hi ↦ match i, hi with
    | 0, _ => h0
    | 1, _ => h1
    | 2, _ => h2
  have B := A.move e
  exact eAt_of3 (B 0 (by decide)) (B 1 (by decide)) (B 2 (by decide))

section
variable [Host] {k S Sa : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' sp2 : Sponge} {pf' pf2 : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState}

/-- **The rest of the elements are sent**, `xs`, from the `i`-th on. -/
theorem sends_loop (hp : Placed Rows.layerCode k) (hadd : AddScalarAt c.rt Sa) (hSi : Fits c (addScalarStack Sa)) (he : LEntry c) : ∀ (xs : List E) (i : Nat), i + xs.length = 47 → ∀ {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState},
    AtL k c lines bl sp' pf' pv σc (1098 + 3 * i) st → sp'.ground = none → pf'.length + 24 * xs.length < 2 ^ 61 → drive (Script.sendList xs) sp' pf' = some ((), sp2, pf2) → reg st.data .r15 = c.ps → reg st.data .rbx = c.l + BitVec.ofNat 64 3816 →
      (∀ t (h : t < xs.length), EAt st.data.dmem (c.l + BitVec.ofNat 64 (3816 + 24 * (i + t))) xs[t]) →
      Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ pv' σ', AtL k c lines bl sp2 pf2 pv' σ' 1239 st' ∧ reg st'.data .r15 = c.ps ∧ reg st'.data .r14 = reg st.data .r14 ∧ BlSame bl st.data.dmem st'.data.dmem ∧
        ∀ j < 74480, 16 ≤ j → st'.data.dmem.get? (c.l + BitVec.ofNat 64 j) = st.data.dmem.get? (c.l + BitVec.ofNat 64 j)) st
  | [], i, hi, sp', pf', pv, σc, st, H, hg, hl, hd, r15, rbx, hx => by
    obtain rfl : i = 47 := by simpa using hi
    cases hd
    exact .done _ (.inl ⟨pv, σc, H, r15, rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩)
  | x :: xs, i, hi, sp', pf', pv, σc, st, H, hg, hl, hd, r15, rbx, hx => by
    have hi' : i < 47 := by rw [List.length_cons] at hi; omega
    have hn : c.l.toNat + 74536 ≤ 2 ^ 64 := by have := he.l_ok; have := (rspOf c.m0).isLt; omega
    refine H.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + (1101 + 3 * i))).toBitVec (known := [(.rbx, .ptr 0 3816)]) (walkOk.ex (List.all_eq_true.mp oksd i (List.mem_range.mpr hi'))) trivial trivial (fun _ _ _ _ h ↦ by cases h) ⟨rbx, trivial⟩ trivial trivial trivial
      trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
    have H1 := W1.call he H (ours0 rfl) (l := addScalarSym) (j := 1101 + 3 * i) rfl rfl
    have x0 := hx 0 (by simp)
    have fr1 : ∀ j < 74480, 16 ≤ j → st1.data.dmem.get? (c.l + BitVec.ofNat 64 j) = st.data.dmem.get? (c.l + BitVec.ofNat 64 j) := fun j hj hj' ↦ W1.lst.frame j hj fun ab hab hq ↦ by
      obtain rfl := List.mem_singleton.mp hab
      dsimp only at hq
      omega
    have hn24 : NoWrap (c.l + BitVec.ofNat 64 (3816 + 24 * i)) 24 := by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
    have hb : BytesAt st1.data.dmem (c.l + BitVec.ofNat 64 (3816 + 24 * i)) x.toBytes := fun t ht ↦ by
      have ht' : t < 24 := ht
      have := Mle.MleEval.bytes_of_eAt hn24 x0 t ht
      rw [Prove.add_add_ofNat] at this ⊢
      rw [fr1 _ (by omega) (by omega)]
      exact this
    have E1 : Eventually (step1 Host.exe) (fun st2 ↦ ProverX64V3Clmul.Runtime.AllocAbort st2 ∨ ∃ σ2 pv2, st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ LRun c lines bl (observed sp' x) (pf' ++ x.toBytes) pv2 σ2 st2.data ∧
        LSt c.dc 16 (KeepBut c σc st1.data.dmem (InRegions (pv.block 1)) (InRange c.ps psSize)) [(0, 16)] st1.data σ2 st2.data) st1 :=
      H1.run.addScalar hadd hSi he H1.rsp H1.df H1.pc ((W1.reg (v := .reg .r15) (by simp [toSd]) rfl).trans r15) (o := 3816 + 24 * i) (W1.reg (v := .ptr 0 (3816 + 24 * i : Nat)) (by simp [toSd]) (congrArg (c.l + ·) (BitVec.ofInt_natCast ..))) (by omega) (by omega) hb hg
        (by rw [List.length_cons] at hl; omega) (fun _ h _ ↦ .inl h) fun _ σ2 pv2 h1 h2 h3 h4 ↦ .done _ (.inr ⟨σ2, pv2, h1, h2, h3, h4⟩)
    refine (eventually_reaches E1).bind fun st2 ⟨h, hre1⟩ ↦ ?_
    rcases h with h | ⟨σ2, pv2, h1, h2, h3, h4⟩
    · exact .done _ (.inr (.inl (stop_sub (mem_subs call1100 (by decide +kernel)) W1.reach H1.pc hre1 h)))
    have H2 : AtL k c lines bl (observed sp' x) (pf' ++ x.toBytes) pv2 σ2 (1098 + 3 * (i + 1)) st2 := by
      have := H1.back he h1 h2 h4 (fun q hq ↦ ps_stk he H1.run hq) h3
      rwa [show 1101 + 3 * i = 1098 + 3 * (i + 1) by omega] at this
    have K2 : Kp c σc [(0, 16)] (InRegions (pv.block 1)) (InRange c.ps psSize) σ2 st1 st2 := ⟨h2, h4⟩
    have B2 := (W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).trans (K2.bl he H1.run (fun _ h ↦ h) fun b hb q hq ↦ ⟨fun h ↦ (H1.run.blOff b hb q hq).2.2 (block_blocks h), (H1.run.blOff b hb q hq).2.1⟩)
    have fr2 : ∀ j < 74480, 16 ≤ j → st2.data.dmem.get? (c.l + BitVec.ofNat 64 j) = st.data.dmem.get? (c.l + BitVec.ofNat 64 j) := fun j hj hj' ↦ (h4.frame j hj fun ab hab hq ↦ by
      obtain rfl := List.mem_singleton.mp hab
      dsimp only at hq
      omega).trans (fr1 j hj hj')
    have hlx : x.toBytes.length = 24 := rfl
    have ih := sends_loop hp hadd hSi he xs (i + 1) (by rw [List.length_cons] at hi; omega) H2 ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground sp' x).trans hg) (by rw [List.length_append, hlx]; rw [List.length_cons] at hl; omega) hd
      ((h2 .r15 rfl).trans ((W1.sam rfl (by simp [toSd, same])).trans r15)) ((h2 .rbx rfl).trans (W1.reg (v := .ptr 0 3816) (by simp [toSd]) rfl)) fun t ht ↦ by
        have := hx (t + 1) (by rw [List.length_cons]; omega)
        rw [show i + (t + 1) = i + 1 + t by omega] at this
        rw [List.length_cons] at hi
        refine eAt_move this fun t' ht' ↦ ?_
        rw [Prove.add_add_ofNat]
        exact fr2 _ (by omega) (by omega)
    have hre : Reaches st st2 := W1.reach.trans hre1
    exact ih.mono fun st3 h ↦ h.elim (fun ⟨pv3, σ3, g1, g2, g3, g4, g5⟩ ↦ .inl ⟨pv3, σ3, g1, g2, g3.trans ((h2 .r14 rfl).trans (W1.sam rfl (by simp [toSd, same]))), B2.trans g4, fun j hj hj' ↦ (g5 j hj hj').trans (fr2 j hj hj')⟩) fun h ↦ .inr (reach_refused hre h)

/-- **The product polynomial is sent.** -/
theorem sends_run (hp : Placed Rows.layerCode k) (L : Lib c S) (hadd : AddScalarAt c.rt Sa) (hSi : Fits c (addScalarStack Sa)) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc 1093 st) (hg : sp'.ground = none) (hl : pf'.length + 1128 < 2 ^ 61)
    {f : Nat → E} (hf : EsF st.data.dmem (c.l + BitVec.ofNat 64 11472) 47 f) (hd : drive (Script.sendList ((List.range 47).map f)) sp' pf' = some ((), sp2, pf2)) (r15 : reg st.data .r15 = c.ps) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ pv' σ', AtL k c lines bl sp2 pf2 pv' σ' 1239 st' ∧ reg st'.data .r15 = c.ps ∧ reg st'.data .r14 = reg st.data .r14 ∧ BlSame bl st.data.dmem st'.data.dmem ∧ EsF st'.data.dmem (c.l + BitVec.ofNat 64 3816) 47 f ∧
      ∀ j < 74480, 16 ≤ j → (j < 3816 ∨ 4944 ≤ j) → st'.data.dmem.get? (c.l + BitVec.ofNat 64 j) = st.data.dmem.get? (c.l + BitVec.ofNat 64 j)) st := by
  have hn : c.l.toNat + 74536 ≤ 2 ^ 64 := by have := he.l_ok; have := (rspOf c.m0).isLt; omega
  have g := H.got he (f := "memcpy") (by decide)
  refine H.go hp he [(gotAddr "memcpy", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1098)).toBitVec (known := []) oksdA ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "memcpy" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H (ours0 rfl) (l := "memcpy") (j := 1098) rfl rfl
  have fr1 : ∀ j < 74480, 16 ≤ j → st1.data.dmem.get? (c.l + BitVec.ofNat 64 j) = st.data.dmem.get? (c.l + BitVec.ofNat 64 j) := fun j hj hj' ↦ W1.lst.frame j hj fun ab hab hq ↦ by
    obtain rfl := List.mem_singleton.mp hab
    dsimp only at hq
    omega
  have nw : ∀ o, o + 1128 ≤ 74480 → NoWrap (c.l + BitVec.ofNat 64 o) 1128 ∧ (c.l + BitVec.ofNat 64 o).toNat = c.l.toNat + o := fun o ho ↦ by
    have := Sym.toNat_add_ofNat c.l o (by omega)
    exact ⟨by unfold NoWrap; rw [this]; omega, this⟩
  obtain ⟨n1, e1⟩ := nw 3816 (by decide)
  obtain ⟨n2, e2⟩ := nw 11472 (by decide)
  have hmp : Mapped st1.data.dmem (c.l + BitVec.ofNat 64 11472) 1128 := fun i hi ↦ by
    rw [Prove.add_add_ofNat]
    exact (W1.lst.stk _ (he.frameOk.1.frame_stk (inRange_of_lt _ (by show 11472 + i < 74480; omega)))).1
  refine H1.memcpy L he W1.reach (p := c.l + BitVec.ofNat 64 3816) (a := c.l + BitVec.ofNat 64 11472) (n := 1128) (W1.reg (v := .ptr 0 3816) (by simp [toSdA]) rfl) (W1.reg (v := .ptr 0 11472) (by simp [toSdA]) rfl)
    (by rw [W1.reg (r := .rdx) (v := .lit 1128) (by simp [toSdA]) rfl]; rfl) (by decide) n1 hmp n2 (.inl (by rw [e1, e2]; omega)) (dr := [(0, 16), (3816, 4944)]) (fun q hq ↦ ?_) (List.mem_cons_self ..) fun st2 H2 K2 hB hre ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    exact .inl ⟨(3816, 4944), by simp, 3816 + i, by omega, by omega, by show 3816 ≤ _; omega, by show _ < 4944; omega, by rw [Prove.add_add_ofNat]⟩
  have fr2 : ∀ j < 74480, 16 ≤ j → (j < 3816 ∨ 4944 ≤ j) → st2.data.dmem.get? (c.l + BitVec.ofNat 64 j) = st.data.dmem.get? (c.l + BitVec.ofNat 64 j) := fun j hj hj' ho ↦ (K2.lst.frame j hj fun ab hab hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
    rcases hab with rfl | rfl <;> dsimp only at hq <;> omega).trans (fr1 j hj hj')
  have hf2 : EsF st2.data.dmem (c.l + BitVec.ofNat 64 3816) 47 f := fun i hi ↦ by
    have e : ∀ t < 24, st2.data.dmem.get? (c.l + BitVec.ofNat 64 3816 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 t) = st.data.dmem.get? (c.l + BitVec.ofNat 64 11472 + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 t) := fun t ht ↦ by
      rw [Prove.add_add_ofNat _ (24 * i) t, Prove.add_add_ofNat _ (24 * i) t, copy_get hB hmp (by omega), Prove.add_add_ofNat]
      exact fr1 _ (by omega) (by omega)
    exact eAt_move (hf i hi) e
  have B2 := (W1.blocks he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).trans (K2.bl he H1.run (fun _ h ↦ h) fun b hb q hq ↦ ⟨id, fun h ↦ (H1.run.block_off he hb hq).1 (he.stk_ret (he.frameOk.1.frame_stk (inRange_sub h (by decide))))⟩)
  have hlm : ((List.range 47).map f).length = 47 := by simp
  refine (sends_loop hp hadd hSi he ((List.range 47).map f) 0 (by rw [hlm]) H2 hg (by rw [hlm]; omega) hd ((K2.regs .r15 rfl).trans ((W1.sam rfl (by simp [toSdA, same])).trans r15)) ((K2.regs .rbx rfl).trans (W1.reg (v := .ptr 0 3816) (by simp [toSdA]) rfl))
    fun t ht ↦ ?_).mono fun st3 h ↦ h.elim (fun ⟨pv3, σ3, g1, g2, g3, g4, g5⟩ ↦ .inl ⟨pv3, σ3, g1, g2, g3.trans ((K2.regs .r14 rfl).trans (W1.sam rfl (by simp [toSdA, same]))), B2.trans g4, hf2.agree fun j hj ↦ ?_, fun j hj hj' ho ↦ (g5 j hj hj').trans (fr2 j hj hj' ho)⟩)
      fun h ↦ .inr (reach_refused hre h)
  · rw [hlm] at ht
    have := hf2 t ht
    rw [Prove.add_add_ofNat] at this
    rw [List.getElem_map, List.getElem_range, Nat.zero_add]
    exact this
  · rw [Prove.add_add_ofNat]
    exact g5 _ (by omega) (by omega)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.sends_run
