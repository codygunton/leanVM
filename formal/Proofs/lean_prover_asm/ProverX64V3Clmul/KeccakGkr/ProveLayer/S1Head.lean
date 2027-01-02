module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Alloc
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Prologue
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Alloc
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: the layer's rounds and the blocks' `eq` table (x86-64)

`head_run`: from directive `19` to `132`: `rounds` is a block with the two rounds `12 - d` and `24 - d`, and `eq_table` has made the table over the claim's point from coordinate `5` on.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

/-- To the division. -/
def hdA : SState := vS [88] [1] [(.rsp, .ptr 0 16), (.rdx, .ptr 1 0)] [⟨1, 72, 8, .lit 12⟩, ⟨1, 64, 8, .var 0⟩]
def toHdA : To where
  stop := .stuck 30
  regs := [(.rax, .lit 24), (.rdx, .lit 0), (.r10, .lit 12), (.rbx, .ptr 1 0), (.rsi, .reg .rsi), (.rcx, .reg .rcx), (.r8, .reg .r8), (.r9, .reg .r9)]
  words := [(0, 1408, .var 0), (0, 1984, .reg .rdi)]
  fr := [(1408, 1416), (1984, 1992)]

/-- To `malloc` for the rounds. -/
def hdB : SState := vS [8] [1] [(.rsp, .ptr 0 16), (.rax, .lit 2), (.r10, .lit 12)] [⟨1, 0, 8, .label "malloc"⟩] [] [(.label "malloc@GOTPCREL", 1, 0)]
def toHdB : To where
  stop := .call "malloc" 51
  rsp := 8
  regs := [(.rdi, .lit 16), (.r12, .lit 16), (.r14, .lit 2), (.rbx, .lit 12), (.r13, .reg .r8), (.r15, .reg .r9)]
  words := [(0, 400, .reg .rbx), (0, 608, .reg .rsi), (0, 1840, .reg .rcx)]
  fr := [(400, 408), (608, 616), (1840, 1848)]

/-- After a refused `malloc`. -/
def rf51 : SState := vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []

/-- The two rounds, to `eq_table`. -/
def hdC : SState := vS [16, 456] [2] [(.rsp, .ptr 0 16), (.rax, .ptr 1 0), (.rbx, .lit 12), (.r14, .lit 2), (.r13, .var 0), (.r15, .ptr 2 0)]
  [⟨0, 400, 8, .var 1⟩, ⟨2, 8, 8, .var 2⟩, ⟨2, 16, 8, .var 3⟩]
def deadC : List (SBool × Bool) := [(.cmp .ult .W64 (.var 3) (.lit 5), true), (.cmp .eq .W64 (.bin .and .W64 (.ptr 1 0) (.ptr 1 0)) (.lit 0), true)]
abbrev ptS : Sym := .bin .add .W64 (.var 2) (.lit 120)
abbrev ptN : Sym := .bin .add .W64 (.lit 18446744073709551611) (.var 3)
def toHdC : To where
  stop := .call Field.MultilinearEqTable.entryLabel 132
  rsp := 8
  regs := [(.rdi, .ptr 0 11472), (.rsi, ptS), (.rdx, ptN), (.r15, .var 2)]
  words := [(1, 0, .bin .sub .W64 (.lit 12) (.var 0)), (1, 8, .bin .add .W64 (.lit 12) (.bin .sub .W64 (.lit 12) (.var 0))),
    (0, 48, .ptr 2 0), (0, 168, .var 3), (0, 368, .lit 12), (0, 1072, ptN), (0, 1104, .lit 2), (0, 1112, .ptr 1 0), (0, 1120, .lit 2), (0, 1128, .var 1), (0, 1888, ptS)]
  fr := [(48, 56), (168, 176), (368, 376), (1072, 1080), (1104, 1136), (1888, 1896)]
  hp := [(1, [(0, 16)])]

/-- The words of the frame at `132`, by their offsets from the frame's base. -/
def W132 (c : LCall) (P : Nat) (rounds eqb : BitVec 64) : List (Nat × BitVec 64) :=
  [(11472, BitVec.ofNat 64 (2 ^ (P - 4))), (11480, eqb), (11488, BitVec.ofNat 64 (2 ^ (P - 4))), (48, c.ca), (168, BitVec.ofNat 64 (P + 1)), (368, 12#64), (1072, BitVec.ofNat 64 (P - 4)), (1104, 2#64), (1112, rounds), (1120, 2#64), (1128, c.wit),
    (1888, c.pb.1 + 120#64), (400, c.wit), (608, c.ps), (1840, c.scr), (1408, BitVec.ofNat 64 (P + 4)), (1984, c.out)]

/-- The rounds: `12 - d`, `24 - d`. -/
def RoundsAt (d : Nat) (dm : DataMem) (rounds : BitVec 64) : Prop := WordAt dm rounds 8 (12 - d) ∧ WordAt dm (rounds + 8#64) 8 (24 - d)

/-- **At `132`**. -/
structure At132 [Host] (k : Nat) (c : LCall) (P d : Nat) (rounds eqb : BitVec 64) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines [(eqb, 24 * 2 ^ (P - 4)), (rounds, 16)] c.sp c.pf c.h.proof σc 132 st
  words : FWs c st.data.dmem (W132 c P rounds eqb)
  r15 : reg st.data .r15 = c.pb.1
  rounds : RoundsAt d st.data.dmem rounds
  eq : EsF st.data.dmem eqb (2 ^ (P - 4)) (ProverAsm.Mle.eqWeight (c.cl.point.drop 5))

end

public section

sym_walk khdA := run Rows.layerCode jumpTargets [] 19 hdA
sym_walk khdB := run Rows.layerCode jumpTargets [] 31 hdB
sym_walk krf51 := run Rows.layerCode jumpTargets [] 51 rf51
sym_walk khdC := run Rows.layerCode jumpTargets [9936, 9937, 10495, 10496] 51 hdC

theorem okhdA : ∃ lv, run Rows.layerCode jumpTargets [] 19 hdA = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toHdA].any (·.ok lf)) = true := ⟨_, khdA, by heavy_decide⟩
theorem okhdB : ∃ lv, run Rows.layerCode jumpTargets [] 31 hdB = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toHdB].any (·.ok lf)) = true := ⟨_, khdB, by heavy_decide⟩
theorem okrf51 : ∃ lv, run Rows.layerCode jumpTargets [] 51 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10499 8].any (·.ok lf)) = true := ⟨_, krf51, by heavy_decide⟩
theorem okhdC : ∃ lv, run Rows.layerCode jumpTargets [9936, 9937, 10495, 10496] 51 hdC = some lv ∧ lv.all (fun lf ↦ deadLf deadC lf || [toHdC].any (·.ok lf)) = true := ⟨_, khdC, by heavy_decide⟩

theorem call50 : (50, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel
theorem call131 : (131, some Field.MultilinearEqTable.entryLabel) ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

variable [Host] {k : Nat} {c : LCall} {P d S Sc : Nat}

/-- From `19` to `31`: the division `24 / 12`. -/
theorem hd19 (hp : Placed Rows.layerCode k) (he : LEntry c) (N : Nums c P d) {st : MachineState} (H : AtL k c c.lines [] c.sp c.pf c.h.proof c.σ 19 st) (ha : ∀ r ∈ argRegs, reg st.data r = reg c.m0 r) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c c.lines [] c.sp c.pf c.h.proof c.σ 31 st' ∧ FWs c st'.data.dmem [(1408, BitVec.ofNat 64 (P + 4)), (1984, c.out)] ∧ reg st'.data .rax = 2#64 ∧ reg st'.data .r10 = 12#64 ∧
      reg st'.data .rbx = c.wit ∧ reg st'.data .rsi = c.ps ∧ reg st'.data .rcx = c.scr ∧ reg st'.data .r8 = BitVec.ofNat 64 d ∧ reg st'.data .r9 = c.ca) st := by
  have hP' := N.high
  obtain ⟨w1, w2, w3⟩ := H.run.wit_words he N
  have t4 : (BitVec.ofNat 64 (P + 4)).toNat = P + 4 := by rw [BitVec.toNat_ofNat]; omega
  refine H.go hp he [(c.wit, 88)] [1] (vals [BitVec.ofNat 64 (P + 4)]) 0 (known := [(.rdx, .ptr 1 0)]) okhdA ⟨rfl, trivial⟩ ⟨H.run.wit_reg he N, trivial⟩ (ap_ro (by simp))
    ⟨(ha .rdx (by simp)).trans (BitVec.add_zero _).symm, trivial⟩ ⟨w2, by rw [← t4] at w1; exact w1, trivial⟩ trivial trivial trivial ⟨trivial, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.at he H (ours0 rfl) (j := 30) (.inr rfl) rfl
  have f1 : FWs c st1.data.dmem [(1408, BitVec.ofNat 64 (P + 4)), (1984, c.out)] := W1.fws [(1408, .var 0, BitVec.ofNat 64 (P + 4)), (1984, .reg .rdi, c.out)] (by simp [toHdA]) ⟨rfl, ha .rdi (by simp), trivial⟩
  have rax : reg st1.data .rax = 24#64 := W1.reg (v := .lit 24) (by simp [toHdA]) rfl
  have r10 : reg st1.data .r10 = 12#64 := W1.reg (v := .lit 12) (by simp [toHdA]) rfl
  refine H1.div hp he (.inl rfl) (r := .r10) rfl (by rw [W1.reg (r := .rdx) (v := .lit 0) (by simp [toHdA]) rfl]; rfl) (by rw [r10]; decide) fun st2 H2 hd2 r2 _ k2 _ ↦ ?_
  rw [rax, r10] at r2
  refine .done _ ⟨H2, fun p hp' ↦ (f1 p hp').of_agree fun _ _ ↦ hd2 _, r2.trans (by decide), (k2 .r10 (by decide) (by decide)).trans r10, (k2 .rbx (by decide) (by decide)).trans (W1.reg (v := .ptr 1 0) (by simp [toHdA]) (BitVec.add_zero _)),
    (k2 .rsi (by decide) (by decide)).trans (W1.reg (v := .reg .rsi) (by simp [toHdA]) (ha .rsi (by simp))), (k2 .rcx (by decide) (by decide)).trans (W1.reg (v := .reg .rcx) (by simp [toHdA]) (ha .rcx (by simp))),
    (k2 .r8 (by decide) (by decide)).trans (W1.reg (v := .reg .r8) (by simp [toHdA]) ((ha .r8 (by simp)).trans N.step.1)), (k2 .r9 (by decide) (by decide)).trans (W1.reg (v := .reg .r9) (by simp [toHdA]) (ha .r9 (by simp)))⟩

/-- From `31` to `51`: the rounds' block. -/
theorem hd31 (hp : Placed Rows.layerCode k) (L : Lib c S) (he : LEntry c) {st : MachineState} (H : AtL k c c.lines [] c.sp c.pf c.h.proof c.σ 31 st)
    (f : FWs c st.data.dmem [(1408, BitVec.ofNat 64 (P + 4)), (1984, c.out)]) (rax : reg st.data .rax = 2#64) (r10 : reg st.data .r10 = 12#64) (rbx : reg st.data .rbx = c.wit) (rsi : reg st.data .rsi = c.ps)
    (rcx : reg st.data .rcx = c.scr) (r8 : reg st.data .r8 = BitVec.ofNat 64 d) (r9 : reg st.data .r9 = c.ca) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ rounds σ', AtL k c c.lines [(rounds, 16)] c.sp c.pf c.h.proof σ' 51 st' ∧ rounds ≠ 0 ∧ reg st'.data .rax = rounds ∧ reg st'.data .rbx = 12#64 ∧ reg st'.data .r14 = 2#64 ∧
      reg st'.data .r13 = BitVec.ofNat 64 d ∧ reg st'.data .r15 = c.ca ∧ FWs c st'.data.dmem [(400, c.wit), (608, c.ps), (1840, c.scr), (1408, BitVec.ofNat 64 (P + 4)), (1984, c.out)]) st := by
  have g := H.got he (f := "malloc") (by decide)
  refine H.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 51)).toBitVec (known := [(.rax, .lit 2), (.r10, .lit 12)]) okhdB ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp))
    ⟨rax, r10, trivial⟩ ⟨g.2, trivial⟩ trivial ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  have H3 := W3.call he H (ours0 rfl) (l := "malloc") (j := 51) rfl rfl
  have f3 : FWs c st3.data.dmem [(400, c.wit), (608, c.ps), (1840, c.scr), (1408, BitVec.ofNat 64 (P + 4)), (1984, c.out)] :=
    (W3.fws [(400, .reg .rbx, c.wit), (608, .reg .rsi, c.ps), (1840, .reg .rcx, c.scr)] (by simp [toHdB]) ⟨rbx, rsi, rcx, trivial⟩).append (W3.fwKeep f)
  refine H3.malloc L hp he W3.reach (i := 50) (n := 16) (by rw [W3.reg (r := .rdi) (v := .lit 16) (by simp [toHdB]) rfl]; rfl) (by decide) call50 (by decide) okrf51 fun st4 σ4 H4 hne K4 _ _ _ ↦ .done _ (.inl ?_)
  exact ⟨_, σ4, H4, hne, rfl, (K4.regs .rbx rfl).trans (W3.reg (v := .lit 12) (by simp [toHdB]) rfl), (K4.regs .r14 rfl).trans (W3.reg (v := .lit 2) (by simp [toHdB]) rfl),
    (K4.regs .r13 rfl).trans (W3.reg (v := .reg .r8) (by simp [toHdB]) r8), (K4.regs .r15 rfl).trans (W3.reg (v := .reg .r9) (by simp [toHdB]) r9), K4.fw f3⟩

/-- From `51` to `132`: the two rounds, `eq_table`. -/
theorem hd51 (hp : Placed Rows.layerCode k) {Sc : Nat} (heq : EqTableAbort c.rt Sc c.X) (hSc : 160 ≤ Sc) (hSe : Fits c (frameSize + stackFor (P - 4) Sc)) (he : LEntry c) (N : Nums c P d) {st : MachineState} {rounds : BitVec 64}
    {σc : RtState} (H : AtL k c c.lines [(rounds, 16)] c.sp c.pf c.h.proof σc 51 st) (hne : rounds ≠ 0) (rax : reg st.data .rax = rounds) (rbx : reg st.data .rbx = 12#64) (r14 : reg st.data .r14 = 2#64)
    (r13 : reg st.data .r13 = BitVec.ofNat 64 d) (r15 : reg st.data .r15 = c.ca) (f : FWs c st.data.dmem [(400, c.wit), (608, c.ps), (1840, c.scr), (1408, BitVec.ofNat 64 (P + 4)), (1984, c.out)]) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ rounds eqb lines σ', At132 k c P d rounds eqb lines σ' st') st := by
  have hP := N.low
  have hP' := N.high
  have hd := N.step.2
  obtain ⟨v1, v2, -, -⟩ := H.run.claim_words he N
  have t1 : (BitVec.ofNat 64 (P + 1)).toNat = P + 1 := by rw [BitVec.toNat_ofNat]; omega
  rw [← t1] at v2
  have hr0 : (rounds, 16) ∈ [(rounds, 16)] := List.mem_singleton_self _
  refine H.go hp he [(rounds, 16), (c.ca, 456)] [2] (vals [BitVec.ofNat 64 d, c.wit, c.pb.1, BitVec.ofNat 64 (P + 1)]) (Host.addrOf (k + 132)).toBitVec (known := [(.rax, .ptr 1 0), (.rbx, .lit 12), (.r14, .lit 2), (.r13, .var 0), (.r15, .ptr 2 0)])
    okhdC ⟨rfl, rfl, trivial⟩ ⟨H.run.block_reg he hr0, H.run.claim_reg he, trivial⟩ ?_ ⟨rax.trans (BitVec.add_zero _).symm, rbx, r14, r13, r15.trans (BitVec.add_zero _).symm, trivial⟩ ⟨f.get 0 rfl, v1, v2, trivial⟩ trivial trivial
    ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, trivial⟩ ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  · -- the block is apart from the claim
    intro i j a b hi hj hij hr
    match i, j, hi, hj with
    | 0, 0, _, _ => exact absurd rfl hij
    | 0, 1, hi, hj =>
      cases hi; cases hj
      have n1 := (H.run.block_reg he hr0).2.2.1
      have n2 := (H.run.claim_reg he).2.2.1
      exact apart_of_off n2 n1 (by show 0 < 456; decide) (by show 0 < 16; decide) fun q hq hq' ↦ (he.prov_off ((H.run.blocks _ hr0).2.2 q hq')).2.2 (clb_rs ⟨_, List.mem_cons_self .., hq⟩)
    | 1, _, _, _ => exact absurd (by simp) hr
    | 0, j + 2, _, hj => cases hj
    | i + 2, _, hi, _ => cases hi
  · show CmpOp.apply .ult .W64 (BitVec.ofNat 64 (P + 1)) (BitVec.ofNat 64 5) ≠ true
    rw [ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide)]
    simp; omega
  · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (rounds + BitVec.ofInt 64 0) (rounds + BitVec.ofInt 64 0)) (BitVec.ofNat 64 0) ≠ true
    rw [show rounds + BitVec.ofInt 64 0 = rounds from BitVec.add_zero _, and64_self']
    intro h0
    exact hne (by simpa [CmpOp.apply, low] using h0)
  · rintro q ⟨x, hx, b, n, hb, hq⟩
    obtain rfl := List.mem_singleton.mp hx
    cases hb
    exact .inr ⟨_, hr0, hq⟩
  have hB : ∀ q, toHdC.Heap (VEnv st.data c.dc [(rounds, 16), (c.ca, 456)] [2] (vals [BitVec.ofNat 64 d, c.wit, c.pb.1, BitVec.ofNat 64 (P + 1)]) (Host.addrOf (k + 132)).toBitVec) q → Ours c [(rounds, 16)] q := by
    rintro q ⟨x, hx, b, n, hb, hq⟩
    obtain rfl := List.mem_singleton.mp hx
    cases hb
    exact .inr ⟨_, hr0, hq⟩
  have H3 := W3.call he H hB (l := Field.MultilinearEqTable.entryLabel) (j := 132) rfl rfl
  have hx : (c.cl.point.drop 5).length = P - 4 := by rw [List.length_drop, N.point]; omega
  have hn : ptN.eval (VEnv st.data c.dc [(rounds, 16), (c.ca, 456)] [2] (vals [BitVec.ofNat 64 d, c.wit, c.pb.1, BitVec.ofNat 64 (P + 1)]) (Host.addrOf (k + 132)).toBitVec) = BitVec.ofNat 64 (P - 4) := by
    show BitVec.ofNat 64 18446744073709551611 + BitVec.ofNat 64 (P + 1) = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  obtain ⟨c1, c2, c3, c4⟩ := H3.run.claim_vec he (b := c.pb) (xs := c.cl.point) (.inl ⟨rfl, rfl⟩)
  have c2' : c.pb.1.toNat + 24 * c.cl.point.length ≤ 2 ^ 64 := c2
  rw [N.point] at c2'
  have e120 : (c.pb.1 + 120#64).toNat = c.pb.1.toNat + 120 := Sym.toNat_add_ofNat _ _ (by omega)
  have hsub : ∀ q, InRange (c.pb.1 + 120#64) (24 * (c.cl.point.drop 5).length) q → ClB c q := fun q hq ↦ c4 q (by
    rw [hx] at hq
    rw [N.point]
    unfold InRange at hq ⊢
    bv_omega)
  have hw : NoWrap (c.pb.1 + 120#64) (24 * (c.cl.point.drop 5).length) := by unfold NoWrap; rw [e120, hx]; omega
  have f3 : FWs c st3.data.dmem ((W132 c P rounds 0).drop 3) :=
    (W3.fws [(48, .ptr 2 0, c.ca), (168, .var 3, BitVec.ofNat 64 (P + 1)), (368, .lit 12, 12#64), (1072, ptN, BitVec.ofNat 64 (P - 4)), (1104, .lit 2, 2#64), (1112, .ptr 1 0, rounds), (1120, .lit 2, 2#64), (1128, .var 1, c.wit),
      (1888, ptS, c.pb.1 + 120#64)] (by simp [toHdC]) ⟨BitVec.add_zero _, rfl, rfl, hn, rfl, BitVec.add_zero _, rfl, rfl, rfl, trivial⟩).append (W3.fwKeep f)
  have hr1 : RoundsAt d st3.data.dmem rounds := by
    have q0 := W3.words (1, 0, .bin .sub .W64 (.lit 12) (.var 0)) (by simp [toHdC])
    have q1 := W3.words (1, 8, .bin .add .W64 (.lit 12) (.bin .sub .W64 (.lit 12) (.var 0))) (by simp [toHdC])
    have e0 : (12#64 - BitVec.ofNat 64 d).toNat = 12 - d := by bv_omega
    have e1 : (12#64 + (12#64 - BitVec.ofNat 64 d)).toNat = 24 - d := by bv_omega
    refine ⟨?_, ?_⟩
    · rw [← e0, ← BitVec.add_zero rounds]; exact q0
    · rw [← e1]; exact q1
  refine H3.eqTable heq hSc he W3.reach (i := 131) call131 (xs := c.cl.point.drop 5) (by rw [hx]; omega) (by rw [hx]; exact hSe) (o := 11472) (W3.reg (v := .ptr 0 11472) (by simp [toHdC]) (by show c.l + BitVec.ofInt 64 ((11472 : Nat) : Int) = _; rw [BitVec.ofInt_natCast]))
    (by decide) (by decide) (a := c.pb.1 + 120#64) (W3.reg (v := ptS) (by simp [toHdC]) rfl) (by rw [hx]; exact W3.reg (v := ptN) (by simp [toHdC]) hn)
    (H3.run.rs_area he H3.rsp H3.df (by rw [hx]; exact hSe) hw fun q hq ↦ clb_rs (hsub q hq)) ((he.clb_frame (o := 11472) (m := 24) (by decide) (by decide) hsub).imp_right fun h ↦ by omega) (fun i hi ↦ ?_) fun st4 σ4 l4 buf H4 K4 w0 w8 w16 hE _ hb4 re4 ↦ .done _ (.inl ?_)
  · have hi' : 5 + i < c.cl.point.length := by rw [List.length_drop] at hi; omega
    have := c3 (5 + i) hi'
    rw [List.getElem_drop]
    rwa [show c.pb.1 + 120#64 + BitVec.ofNat 64 (24 * i) = c.pb.1 + BitVec.ofNat 64 (24 * (5 + i)) from by
      rw [show (120#64 : BitVec 64) = BitVec.ofNat 64 120 from rfl, Prove.add_add_ofNat]; congr 2; omega]
  · rw [hx] at H4 w0 w16 hE
    have h2 : 2 ^ (P - 4) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
    have tn : (BitVec.ofNat 64 (2 ^ (P - 4))).toNat = 2 ^ (P - 4) := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
    refine ⟨rounds, buf, l4, σ4, ⟨H4, .cons (by rw [tn]; exact w0) (.cons w8 (.cons (by rw [tn]; exact w16) (K4.fw f3))), (K4.regs .r15 rfl).trans (W3.reg (v := .var 2) (by simp [toHdC]) rfl), ⟨?_, ?_⟩, hE⟩⟩
    · have := hb4.word (m := 16) (List.mem_singleton_self _) (o := 0) (n := 8) (by decide) (by rw [show rounds + BitVec.ofNat 64 0 = rounds from BitVec.add_zero _]; exact hr1.1)
      rwa [show rounds + BitVec.ofNat 64 0 = rounds from BitVec.add_zero _] at this
    · exact hb4.word (m := 16) (List.mem_singleton_self _) (o := 8) (n := 8) (by decide) hr1.2

/-- **The layer's rounds, and the `eq` table over the blocks.** -/
theorem head_run (hp : Placed Rows.layerCode k) (L : Lib c S) {Sc : Nat} (heq : EqTableAbort c.rt Sc c.X) (hSc : 160 ≤ Sc) (hSe : Fits c (frameSize + stackFor (P - 4) Sc)) (he : LEntry c) (N : Nums c P d) {st : MachineState}
    (H : AtL k c c.lines [] c.sp c.pf c.h.proof c.σ 19 st) (ha : ∀ r ∈ argRegs, reg st.data r = reg c.m0 r) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ rounds eqb lines σ', At132 k c P d rounds eqb lines σ' st') st :=
  bindR ((hd19 hp he N H ha).mono fun _ h ↦ .inl h) fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ _ ↦ bindR (hd31 (P := P) hp L he h1 h2 h3 h4 h5 h6 h7 h8 h9)
    fun _ ⟨_, _, g1, g2, g3, g4, g5, g6, g7, g8⟩ _ ↦ hd51 hp heq hSc hSe he N g1 g2 g3 g4 g5 g6 g7 g8

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.head_run
