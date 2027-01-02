module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Prologue
public import ProverX64V3Clmul.KeccakGkr.OpenFn.SwCall
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Prologue
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.SwCall
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
import ProverAsm.Heavy

/-!
# `open` makes the inputs' weights (x86-64)

- `inWs`: the frame's words from here to the sums' end; `InAt`: the run at a place with them and the inputs' weights in the block at `inP`;
- `InAt.keep`: across a stretch that writes none of them;
- `slotOne_run`: the division of `24` by the depth and the call of `slot_weights`, from directive `38` to `73`, where the scan of the slots begins.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Statement.Transcript (sampled)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (frameBytes)
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The first challenge, `γ`. -/
def OCall.gam (c : OCall) : E := (sampled c.sp).1

/-- The sponge after `γ`. -/
def OCall.sp1 (c : OCall) : Sponge := (sampled c.sp).2

/-- **The frame's words** from the inputs' weights to their sums. -/
def inWs (c : OCall) (inP : BitVec 64) : List (Nat × BitVec 64) :=
  [(24, BitVec.ofNat 64 c.nv), (128, BitVec.ofNat 64 c.col.size), (368, BitVec.ofNat 64 c.nv), (376, c.ps), (456, inP), (464, BitVec.ofNat 64 4096), (480, c.colP), (560, BitVec.ofNat 64 c.n),
    (592, BitVec.ofNat 64 c.n), (624, BitVec.ofNat 64 12), (672, BitVec.ofNat 64 4096), (680, inP), (688, BitVec.ofNat 64 4096), (752, (lE c.gam).c0), (760, (lE c.gam).c1), (768, (lE c.gam).c2), (808, c.out)]

/-- The inputs' weights' block. -/
abbrev inB (inP : BitVec 64) : Region := (inP, 98304)

/-- **The run at directive `i`** with the inputs' weights: the blocks `bl` besides theirs and the moved ones. -/
structure InAt [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (inP : BitVec 64) (σc : RtState) (i : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines (bl ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σc i st
  ws : FWs c st.data.dmem (inWs c inP)
  ins : EsF st.data.dmem inP 4096 fun i ↦ c.inputsT.getD i 0
  al : inP.toNat % 8 = 0
  /-- The moved arguments' blocks have the bytes of the entry. -/
  held : BlSame c.mv.taken c.m0.dmem st.data.dmem

/-- At `slot_weights`. -/
def toSw : To where
  stop := .call OpenSlotWeights.entryLabel 50
  rsp := 8
  regs := [(.rdi, .ptr 0 672), (.rsi, .reg .r12), (.rdx, .lit 12), (.rcx, .reg .rcx), (.r8, .lit 0), (.r9, .lit 2), (.r12, .reg .r12)]
  words := [(0, 376, .reg .rbx), (0, 624, .lit 12)]
  fr := [(376, 384), (624, 632)]

/-- `2^(n mod 64)`, as the code makes it. -/
def powS : Sym := .bin .shl .W64 (.lit 1) (.bin .and .W32 (.un .trunc .W32 (.reg .r12)) (.lit 63))

/-- At the scan's head. -/
def toScan0 : To where
  stop := .at 73
  regs := [(.r8, .var 1), (.r15, .lit 4096), (.rbx, .lit 64), (.rax, .lit 65), (.rcx, .bin .add .W64 (.var 1) (.lit 40)), (.r14, .lit 0)]
  words := [(0, 456, .var 1), (0, 464, .lit 4096), (0, 24, .bin .and .W32 (.un .trunc .W32 (.reg .r12)) (.lit 63)), (0, 560, powS), (0, 592, powS), (0, 104, .lit 0), (0, 112, .lit 8), (0, 120, .lit 0), (0, 368, .reg .r12)]
  fr := [(24, 32), (104, 128), (368, 376), (456, 472), (560, 568), (592, 600)]

end

public section

sym_walk kSw := run code jumpTargets [] 39 (vS [8, 8, 8] [1, 2, 3] ((.rsp, .ptr 0 16) :: [(.r14, .lit 12), (.rax, .lit 2)]) [⟨2, 0, 8, .var 0⟩, ⟨3, 0, 8, .var 1⟩] [] (argAl 1))
theorem okSw : ∃ lv, run code jumpTargets [] 39 (vS [8, 8, 8] [1, 2, 3] ((.rsp, .ptr 0 16) :: [(.r14, .lit 12), (.rax, .lit 2)]) [⟨2, 0, 8, .var 0⟩, ⟨3, 0, 8, .var 1⟩] [] (argAl 1)) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toSw].any (·.ok lf)) = true := ⟨_, kSw, by heavy_decide⟩

sym_walk kS0 := run code jumpTargets [73, 100] 50 (gS0 [] [] [] [⟨0, 680, 8, .var 1⟩, ⟨0, 688, 8, .lit 4096⟩])
theorem okS0 : ∃ lv, run code jumpTargets [73, 100] 50 (gS0 [] [] [] [⟨0, 680, 8, .var 1⟩, ⟨0, 688, 8, .lit 4096⟩]) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toScan0].any (·.ok lf)) = true :=
  ⟨_, kS0, by heavy_decide⟩

theorem callSw : (49, some OpenSlotWeights.entryLabel) ∈ callsIn code 0 code.length := by decide +kernel

section
variable [Host] {k : Nat} {c : OCall} {lines lines' : Nat → BitVec 64 × Nat} {bl bl' : List Region} {inP : BitVec 64} {σc σ' : RtState} {i j : Nat} {st st' : MachineState}

omit [Host] in
/-- The weights of `64` slots have `4096` entries. -/
theorem inputsT_size (c : OCall) : c.inputsT.size = 4096 := by
  unfold OCall.inputsT
  rw [ProverAsm.Model.KeccakGkr.size_slotWeights]
  show 64 * 2 ^ LeanVM.log2Ceil (25 * (24 / 12)) = 4096
  decide

/-- Few steps: the column has `2^nv · 64` words, which fit the memory. -/
theorem OEntry.nv_lt (he : OEntry c) : c.nv < 56 := by
  obtain ⟨-, -, h1, -⟩ := he.colAt
  have hl : c.col.toList.length = 64 * 2 ^ c.nv := by rw [Array.length_toList]; exact he.facts.column
  rw [hl] at h1
  by_contra hn
  have h2 : 2 ^ 56 ≤ 2 ^ c.nv := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **Across a stretch** that writes none of the words and takes or writes nothing of the block. -/
theorem InAt.keep (he : OEntry c) (h : InAt k c lines bl inP σc i st) {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} (K : Ke c rs dr G D σc σ' st st')
    (H : AtL k c lines' (bl' ++ inB inP :: c.mv.taken) c.sp1 c.pf c.h.proof σ' j st') (hD : ∀ b ∈ inB inP :: c.mv.taken, ∀ q, InRange b.1 b.2 q → ¬G q ∧ ¬D q)
    (ho : (((inWs c inP).map (·.1)).all fun o ↦ decide (o + 8 ≤ 840) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl) : InAt k c lines' bl' inP σ' j st' :=
  ⟨H, K.fw h.ws ho, h.ins.same (K.blk he h.at_.run (bl' := [inB inP]) (fun b hb ↦ by rw [List.mem_singleton.mp hb]; simp) fun b hb q hq ↦ hD b (List.mem_singleton.mp hb ▸ List.mem_cons_self ..) q hq) (List.mem_singleton_self _) (by decide), h.al,
    h.at_.run.held he (fun b hb ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hb)) h.held K.lst fun b hb ↦ hD b (List.mem_cons_of_mem _ hb)⟩

/-- **The scan's start** (directive `73`). -/
structure At73 (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP : BitVec 64) (σc : RtState) (st : MachineState) : Prop where
  in_ : InAt k c lines [] inP σc 73 st
  r8 : reg st.data .r8 = inP
  r15 : reg st.data .r15 = BitVec.ofNat 64 4096
  rbx : reg st.data .rbx = BitVec.ofNat 64 64
  rax : reg st.data .rax = BitVec.ofNat 64 65
  rcx : reg st.data .rcx = inP + BitVec.ofNat 64 40
  r14 : reg st.data .r14 = 0
  vec : FWs c st.data.dmem [(104, 0), (112, 8), (120, 0)]

omit [Host] in
/-- **The sizes of the claim pass `slot_weights`' checks**: `1600` weights, and two segments of twelve rounds. -/
theorem OEntry.swFits [Kraken.Labels] (he : OEntry c) : SlotWeights.SwFits c.shape c.cl 0 2 := by
  have h1 := he.facts.point
  refine ⟨Nat.le_add_left 4 c.P, by rw [h1]; exact Nat.le_succ c.P, ?_, he.facts.weights.ge, ?_⟩
  · show 2 ≤ 2 ^ (c.cl.point.drop c.P).length
    rw [List.length_drop, h1, Nat.add_sub_cancel_left]
    decide
  · rw [show c.shape.slotLog = 6 from ProverAsm.Model.KeccakGkr.slotLog_shapeOf c.P]
    decide

/-- **The inputs' weights are made.** -/
theorem slotOne_run {S Sc : Nat} (hsw : SlotWeightsAbort c.rt S Sc c.X) (hSc : 160 ≤ Sc) (hE : frameSize + stackFor 1 Sc ≤ S) (hS : Fits c (S + frameBytes)) (hp : Placed code k) (he : OEntry c)
    (H : At38 k c st) : Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ lines inP σ, At73 k c lines inP σ st') st := by
  have hnv := he.nv_lt
  refine H.at_.div hp he (.inl rfl) (r := .r14) rfl (by rw [H.rdx]; rfl) (by rw [H.r14]; decide) fun st1 H1 hm hax _ hr hre1 ↦ ?_
  rw [H.rax, H.r14] at hax
  have hax : reg st1.data .rax = 2 := hax.trans (by decide)
  have hA := H1.run.arg_regs he
  have hF1 : FWs c st1.data.dmem [(128, BitVec.ofNat 64 c.col.size), (480, c.colP), (808, c.out)] := fun p hp' ↦ (H.ws p hp').of_agree fun i _ ↦ hm _
  obtain ⟨g0, g1, g2⟩ := H.gamma
  rw [of_eq] at g0 g1 g2
  have hG1 : FWs c st1.data.dmem [(752, (lE c.gam).c0), (760, (lE c.gam).c1), (768, (lE c.gam).c2)] := fun p hp' ↦ by
    have e : ∀ o : Nat, c.l + BitVec.ofNat 64 (736 + 16) + BitVec.ofNat 64 o = c.l + BitVec.ofNat 64 (752 + o) := fun o ↦ Prove.add_add_ofNat _ _ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact g0.of_agree fun i _ ↦ hm _
    · rw [← e 8]; exact g1.of_agree fun i _ ↦ hm _
    · rw [← e 16]; exact g2.of_agree fun i _ ↦ hm _
  have d12 := (hr .r12 (by decide) (by decide)).trans H.r12
  refine H1.go hp he c.argRs [1, 2, 3] (vals [c.ea, c.ia]) (Host.addrOf (k + 50)).toBitVec (known := [(.r14, .lit 12), (.rax, .lit 2)]) okSw ⟨rfl, rfl, rfl, trivial⟩
    ⟨hA _ (by simp [OCall.argRs]), hA _ (by simp [OCall.argRs]), hA _ (by simp [OCall.argRs]), trivial⟩ (ap_ro (by simp [OCall.argRs]; decide)) ⟨(hr .r14 (by decide) (by decide)).trans H.r14, hax, trivial⟩ ⟨?_, ?_, trivial⟩ trivial
    ⟨argAl_ok0 c, argAl_ok c 8, argAl_ok c 16, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩ ⟨fun st2 W _ ↦ ?_, trivial⟩
  · show WordAt _ (c.argP + 8#64 + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact (H1.run.arg_words he).2.1
  · show WordAt _ (c.argP + 16#64 + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact (H1.run.arg_words he).2.2
  have H2 := W.call he H1 (fun q h ↦ absurd h (heap0 rfl)) rfl rfl
  have hlen : c.cl.point.length - c.shape.packVars = 1 := by rw [he.facts.point]; show c.P + 1 - (c.P + 4 - 4) = 1; omega
  have hrg : ∀ r v, (r, v) ∈ toSw.regs → reg st2.data r = v.eval _ := fun r v h ↦ W.regs (r, v) h
  refine H2.run.slotWeights hsw hSc (by rw [hlen]; exact hE) he H2.rsp H2.df H2.pc hS (o := 672) (hrg .rdi (.ptr 0 672) (by simp [toSw])) (by decide) (by decide)
    ((hrg .rsi (.reg .r12) (by simp [toSw])).trans d12) (hrg .rdx (.lit 12) (by simp [toSw])) ((hrg .rcx (.reg .rcx) (by simp [toSw])).trans ((hr .rcx (by decide) (by decide)).trans H.rcx)) (first := 0) (count := 2)
    (hrg .r8 (.lit 0) (by simp [toSw])) (hrg .r9 (.lit 2) (by simp [toSw])) he.swFits (by decide) (by omega) (by rw [hlen]; decide)
    (fun st' ha hr' ↦ .inr (.inl (stop_sub (mem_subs callSw (by decide +kernel)) (hre1.trans W.reach) H2.pc hr' ha)))
    fun st3 σ3 lines3 inP hpc3 hsv R3 L3 w0 w8 w16 hE3 hal hre3 ↦ ?_
  have hsh : ∀ q, LineB c c.lines q ∨ (c.X.W c.lines st2.data.dmem q ∨ False) → c.X.Shared c.lines st2.data.dmem q := fun q hq ↦ hq.elim (fun hq ↦ .inl (.inr (.inr hq))) fun hq ↦ .inl (hq.resolve_right id)
  have d3 : BlSame c.mv.taken c.m0.dmem st3.data.dmem := H2.run.held he (fun _ h ↦ h) (H.held.trans (.trans (fun _ _ q _ ↦ hm q) (W.blocks he H1.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl))) L3 fun b hb q hq ↦
    have ho := (H2.run.blOff b hb q hq).1
    ⟨fun h ↦ ho (hsh q (.inl h)), fun h ↦ ho (hsh q (.inr h))⟩
  have H3 := H2.back he hpc3 L3 (fun q hq hs ↦ H2.run.stackX q (.inl hs) (hsh q hq)) R3
  have hslot : 64 * 2 ^ c.shape.slotLog = 4096 := by show 64 * 2 ^ LeanVM.log2Ceil (25 * (24 / 12)) = 4096; decide
  rw [hslot] at H3 w0 w16 hE3
  rw [show 24 * 4096 = 98304 by decide] at H3
  have hW2 := W.fws [(376, .reg .rbx, c.ps), (624, .lit 12, 12)] (by simp [toSw]) ⟨(hr .rbx (by decide) (by decide)).trans H.rbx, rfl, trivial⟩
  have hF3 := (((W.fwKeep hF1).keep L3 (offW_of rfl)).append ((W.fwKeep hG1).keep L3 (offW_of rfl))).append (hW2.keep L3 (offW_of rfl))
  have e12 : reg st3.data .r12 = BitVec.ofNat 64 c.nv := (hsv .r12 rfl).trans ((hrg .r12 (.reg .r12) (by simp [toSw])).trans d12)
  refine H3.goW hp he [] (vals [0, inP]) (known := []) okS0 trivial rfl trivial (ap_ro (by simp)) trivial ⟨w8, by exact w16, trivial⟩ trivial trivial trivial trivial ⟨(fun q h ↦ absurd h (heap0 rfl)), trivial⟩
    ⟨fun st4 H4 W4 ↦ .done _ (.inl ⟨lines3, inP, σ3, ?_⟩), trivial⟩
  have hrg4 : ∀ r v, (r, v) ∈ toScan0.regs → reg st4.data r = v.eval _ := fun r v h ↦ W4.regs (r, v) h
  have hlow : BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 c.nv)) 63 = BitVec.ofNat 64 c.nv :=
    (by decide +kernel : ∀ n < 56, BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) 63 = BitVec.ofNat 64 n) _ hnv
  have hpow : BinOp.apply .shl .W64 1 (BitVec.ofNat 64 c.nv) = BitVec.ofNat 64 c.n :=
    (by decide +kernel : ∀ n < 56, BinOp.apply .shl .W64 1 (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ n)) _ hnv
  have hW4 := W4.fws [(456, .var 1, inP), (464, .lit 4096, BitVec.ofNat 64 4096), (24, .bin .and .W32 (.un .trunc .W32 (.reg .r12)) (.lit 63), BitVec.ofNat 64 c.nv), (560, powS, BitVec.ofNat 64 c.n), (592, powS, BitVec.ofNat 64 c.n),
      (104, .lit 0, 0), (112, .lit 8, 8), (120, .lit 0, 0), (368, .reg .r12, BitVec.ofNat 64 c.nv)] (by simp [toScan0])
    ⟨rfl, rfl, by show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st3.data .r12)) 63 = _; rw [e12]; exact hlow,
      by show BinOp.apply .shl .W64 1 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st3.data .r12)) 63) = _; rw [e12, hlow]; exact hpow,
      by show BinOp.apply .shl .W64 1 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st3.data .r12)) 63) = _; rw [e12, hlow]; exact hpow, rfl, rfl, rfl, e12, trivial⟩
  have hwv : FWs c st3.data.dmem [(672, BitVec.ofNat 64 4096), (680, inP), (688, BitVec.ofNat 64 4096)] := FWs.cons w0 (FWs.cons w8 (FWs.cons w16 FWs.nil))
  have hall := ((W4.fwKeep hF3).append (W4.fwKeep hwv)).append hW4
  have hin : c.inputsT = ProverAsm.Model.KeccakGkr.slotWeights c.shape c.cl 0 2 :=
    congrArg (ProverAsm.Model.KeccakGkr.slotWeights c.shape c.cl 0) (by show 24 / 12 = 2; decide)
  have hR3 := H3.run
  have hs34 : BlSame [inB inP] st3.data.dmem st4.data.dmem := W4.blocks he hR3 (fun b hb ↦ List.mem_cons.mpr (.inl (List.mem_singleton.mp hb))) fun _ _ _ _ ↦ heap0 rfl
  have hE4 : EsF st4.data.dmem inP 4096 fun i ↦ (ProverAsm.Model.KeccakGkr.slotWeights c.shape c.cl 0 2).getD i 0 :=
    EsF.same (m := 98304) hE3 hs34 (List.mem_singleton_self _) (show 24 * 4096 ≤ 98304 by decide)
  refine ⟨⟨H4, hall.sub fun p hp' ↦ ?_, by rw [hin]; exact hE4, hal, d3.trans (W4.blocks he hR3 (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ _ _ _ ↦ heap0 rfl)⟩, hrg4 .r8 (.var 1) (by simp [toScan0]), hrg4 .r15 (.lit 4096) (by simp [toScan0]), hrg4 .rbx (.lit 64) (by simp [toScan0]), hrg4 .rax (.lit 65) (by simp [toScan0]),
    hrg4 .rcx (.bin .add .W64 (.var 1) (.lit 40)) (by simp [toScan0]), hrg4 .r14 (.lit 0) (by simp [toScan0]), hall.sub fun p hp' ↦ ?_⟩
  · simp only [inWs, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;> simp

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slotOne_run
