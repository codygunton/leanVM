module

public import ProverAsm.FieldLanes64.Tactic

/-! Two variants of `F192x4 * F192x4` of the pinned assembly whose programs interleave, proved by `field_x4p`. -/

namespace ProverAsm.FieldLanes64.ScrP

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldLanes64.Tactic Kraken.Stack

set_option linter.unusedSimpArgs false
set_option maxRecDepth 40000
@[expose] public section

/-- Lines 98655 to 98801 of the pinned `prover-x86v3clmul.s`. -/
def s98655Prog : Program := ⸨prog|
  vpclmulqdq $0, %ymm7, %ymm6, %ymm1
  vpclmulqdq $0, %ymm8, %ymm5, %ymm2
  vpclmulqdq $0, %ymm11, %ymm4, %ymm9
  vpxor %ymm6, %ymm5, %ymm13
  vpxor %ymm7, %ymm8, %ymm14
  vpclmulqdq $0, %ymm14, %ymm13, %ymm10
  vpxor %ymm6, %ymm4, %ymm15
  vmovdqu %ymm15, -64(%rsp)
  vpxor %ymm5, %ymm4, %ymm0
  vmovdqu %ymm0, -32(%rsp)
  vpxor %ymm8, %ymm11, %ymm3
  vpclmulqdq $0, %ymm3, %ymm0, %ymm12
  vpxor %ymm1, %ymm12, %ymm12
  vpxor %ymm2, %ymm9, %ymm9
  vpxor %ymm12, %ymm9, %ymm0
  vmovdqu %ymm0, (%rsp)
  vpxor %ymm10, %ymm12, %ymm0
  vmovdqu %ymm0, 128(%rsp)
  vpxor %ymm7, %ymm11, %ymm0
  vpxor %ymm2, %ymm1, %ymm1
  vpclmulqdq $0, %ymm0, %ymm15, %ymm2
  vpxor %ymm2, %ymm1, %ymm1
  vmovdqu %ymm1, 160(%rsp)
  vmovdqa 96(%rsi), %ymm15
  vpclmulqdq $17, %ymm7, %ymm6, %ymm6
  vmovdqa 128(%rsi), %ymm9
  vpclmulqdq $17, %ymm8, %ymm5, %ymm5
  vmovdqa 160(%rsi), %ymm10
  vpclmulqdq $17, %ymm11, %ymm4, %ymm4
  vmovdqa 96(%rdx), %ymm12
  vpclmulqdq $17, %ymm14, %ymm13, %ymm7
  vmovdqa 128(%rdx), %ymm13
  vpclmulqdq $17, -64(%rsp), %ymm0, %ymm0
  vmovdqa 160(%rdx), %ymm14
  vpclmulqdq $17, -32(%rsp), %ymm3, %ymm3
  vpxor %ymm6, %ymm3, %ymm3
  vpxor %ymm5, %ymm4, %ymm4
  vpxor %ymm3, %ymm4, %ymm11
  vpxor %ymm7, %ymm3, %ymm8
  vpxor %ymm5, %ymm6, %ymm3
  vpxor %ymm0, %ymm3, %ymm0
  vmovdqu %ymm0, -64(%rsp)
  vpclmulqdq $0, %ymm12, %ymm15, %ymm3
  vpxor %ymm9, %ymm10, %ymm6
  vpxor %ymm13, %ymm14, %ymm4
  vpclmulqdq $0, %ymm4, %ymm6, %ymm5
  vpxor %ymm3, %ymm5, %ymm5
  vpclmulqdq $0, %ymm13, %ymm9, %ymm0
  vpclmulqdq $0, %ymm14, %ymm10, %ymm7
  vpxor %ymm0, %ymm7, %ymm7
  vpxor %ymm5, %ymm7, %ymm1
  vmovdqu %ymm1, -128(%rsp)
  vpxor %ymm15, %ymm9, %ymm2
  vpxor %ymm12, %ymm13, %ymm1
  vpclmulqdq $0, %ymm1, %ymm2, %ymm7
  vpxor %ymm7, %ymm5, %ymm5
  vmovdqu %ymm5, -96(%rsp)
  vpxor %ymm0, %ymm3, %ymm0
  vpxor %ymm15, %ymm10, %ymm3
  vpxor %ymm12, %ymm14, %ymm7
  vpclmulqdq $0, %ymm7, %ymm3, %ymm5
  vpxor %ymm5, %ymm0, %ymm0
  vpclmulqdq $17, %ymm12, %ymm15, %ymm5
  vpclmulqdq $17, %ymm13, %ymm9, %ymm9
  vpclmulqdq $17, %ymm14, %ymm10, %ymm10
  vpclmulqdq $17, %ymm1, %ymm2, %ymm1
  vpclmulqdq $17, %ymm7, %ymm3, %ymm2
  vpclmulqdq $17, %ymm4, %ymm6, %ymm3
  vpxor %ymm5, %ymm3, %ymm3
  vpxor %ymm9, %ymm10, %ymm4
  vpxor %ymm3, %ymm4, %ymm12
  vpxor %ymm1, %ymm3, %ymm10
  vpxor %ymm5, %ymm9, %ymm1
  vpxor %ymm2, %ymm1, %ymm9
  vmovdqu (%rsp), %ymm2
  vpunpcklqdq %ymm11, %ymm2, %ymm1
  vpunpckhqdq %ymm11, %ymm2, %ymm2
  vpsrlq $60, %ymm2, %ymm3
  vmovdqa .LCPI311_0(%rip), %ymm4
  vpshufb %ymm3, %ymm4, %ymm3
  vpxor %ymm3, %ymm1, %ymm1
  vpaddq %ymm2, %ymm2, %ymm3
  vpxor %ymm2, %ymm3, %ymm2
  vpsllq $3, %ymm2, %ymm3
  vpxor %ymm3, %ymm1, %ymm1
  vpxor %ymm2, %ymm1, %ymm1
  vmovdqu %ymm1, (%rsp)
  vmovdqu 128(%rsp), %ymm2
  vpunpcklqdq %ymm8, %ymm2, %ymm1
  vpunpckhqdq %ymm8, %ymm2, %ymm2
  vpsrlq $60, %ymm2, %ymm3
  vpshufb %ymm3, %ymm4, %ymm3
  vpxor %ymm3, %ymm1, %ymm1
  vpaddq %ymm2, %ymm2, %ymm3
  vpxor %ymm2, %ymm3, %ymm2
  vpsllq $3, %ymm2, %ymm3
  vpxor %ymm3, %ymm1, %ymm1
  vpxor %ymm2, %ymm1, %ymm1
  vmovdqu %ymm1, -32(%rsp)
  vmovdqu 160(%rsp), %ymm2
  vmovdqu -64(%rsp), %ymm3
  vpunpcklqdq %ymm3, %ymm2, %ymm1
  vpunpckhqdq %ymm3, %ymm2, %ymm2
  vpsrlq $60, %ymm2, %ymm3
  vpshufb %ymm3, %ymm4, %ymm3
  vpxor %ymm3, %ymm1, %ymm1
  vpaddq %ymm2, %ymm2, %ymm3
  vpxor %ymm2, %ymm3, %ymm2
  vpsllq $3, %ymm2, %ymm3
  vpxor %ymm3, %ymm1, %ymm1
  vpxor %ymm2, %ymm1, %ymm1
  vmovdqu %ymm1, 96(%rsp)
  vmovdqu -128(%rsp), %ymm2
  vpunpcklqdq %ymm12, %ymm2, %ymm1
  vpunpckhqdq %ymm12, %ymm2, %ymm2
  vpsrlq $60, %ymm2, %ymm5
  vpshufb %ymm5, %ymm4, %ymm5
  vpxor %ymm5, %ymm1, %ymm1
  vpaddq %ymm2, %ymm2, %ymm5
  vpxor %ymm2, %ymm5, %ymm2
  vpsllq $3, %ymm2, %ymm5
  vpxor %ymm5, %ymm1, %ymm1
  vpxor %ymm2, %ymm1, %ymm1
  vmovdqu %ymm1, 160(%rsp)
  vmovdqu -96(%rsp), %ymm2
  vpunpcklqdq %ymm10, %ymm2, %ymm1
  vpunpckhqdq %ymm10, %ymm2, %ymm2
  vpsrlq $60, %ymm2, %ymm5
  vpshufb %ymm5, %ymm4, %ymm5
  vpxor %ymm5, %ymm1, %ymm1
  vpaddq %ymm2, %ymm2, %ymm5
  vpxor %ymm2, %ymm5, %ymm2
  vpsllq $3, %ymm2, %ymm5
  vpxor %ymm5, %ymm1, %ymm1
  vpxor %ymm2, %ymm1, %ymm1
  vmovdqu %ymm1, 128(%rsp)
  vpunpcklqdq %ymm9, %ymm0, %ymm1
  vpunpckhqdq %ymm9, %ymm0, %ymm0
  vpsrlq $60, %ymm0, %ymm2
  vpshufb %ymm2, %ymm4, %ymm2
  vpxor %ymm2, %ymm1, %ymm1
  vpaddq %ymm0, %ymm0, %ymm2
  vpxor %ymm0, %ymm2, %ymm0
  vpsllq $3, %ymm0, %ymm2
  vpxor %ymm2, %ymm1, %ymm1
  vpxor %ymm0, %ymm1, %ymm0
  vmovdqu %ymm0, -64(%rsp)⸩

set_option maxHeartbeats 1200000 in
theorem s98655_spec [Kraken.Labels] (n : Fin 147 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b c d : Fin 3 → BitVec 256)
    (R : Mem 64 → Prop)
    (ha0 : s.zmms.get (⸨reg| %ymm6 ⸩) = a 0)
    (ha1 : s.zmms.get (⸨reg| %ymm5 ⸩) = a 1)
    (ha2 : s.zmms.get (⸨reg| %ymm4 ⸩) = a 2)
    (hb0 : s.zmms.get (⸨reg| %ymm7 ⸩) = b 0)
    (hb1 : s.zmms.get (⸨reg| %ymm8 ⸩) = b 1)
    (hb2 : s.zmms.get (⸨reg| %ymm11 ⸩) = b 2)
    (htal : isAligned 32 (Kraken.label! ".LCPI311_0").toBitVec = true)
    (hpal0 : isAligned 32 (s.regs.rdx.toBitVec + 96) = true)
    (hpal1 : isAligned 32 (s.regs.rdx.toBitVec + 128) = true)
    (hpal2 : isAligned 32 (s.regs.rdx.toBitVec + 160) = true)
    (hpal3 : isAligned 32 (s.regs.rsi.toBitVec + 96) = true)
    (hpal4 : isAligned 32 (s.regs.rsi.toBitVec + 128) = true)
    (hpal5 : isAligned 32 (s.regs.rsi.toBitVec + 160) = true)
    (hmem : OwnedL [(32, s.regs.rsp.toBitVec + 18446744073709551552), (32, s.regs.rsp.toBitVec + 18446744073709551584), (32, s.regs.rsp.toBitVec + 0), (32, s.regs.rsp.toBitVec + 128), (32, s.regs.rsp.toBitVec + 160), (32, s.regs.rsp.toBitVec + 18446744073709551488), (32, s.regs.rsp.toBitVec + 18446744073709551520), (32, s.regs.rsp.toBitVec + 96)]
      (HoldsL [(32, s.regs.rsi.toBitVec + 96, (c 0).toInt), (32, s.regs.rsi.toBitVec + 128, (c 1).toInt), (32, s.regs.rsi.toBitVec + 160, (c 2).toInt), (32, s.regs.rdx.toBitVec + 96, (d 0).toInt), (32, s.regs.rdx.toBitVec + 128, (d 1).toInt), (32, s.regs.rdx.toBitVec + 160, (d 2).toInt), (32, (Kraken.label! ".LCPI311_0").toBitVec, (gSpillTable .W256).toInt)] R) s.dmem)
    (hpost : ∀ (z : RegZmms) (v u : Fin 3 → BitVec 256) (w : Fin 8 → BitVec 256),
      v = (F192x4.mul ⟨a⟩ ⟨b⟩).regs → u = (F192x4.mul ⟨c⟩ ⟨d⟩).regs →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → r ≠ .mm10 → r ≠ .mm11 → r ≠ .mm12 → r ≠ .mm13 → r ≠ .mm14 → r ≠ .mm15 → z.get512 r = s.zmms.get512 r) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with zmms := z, dmem := (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 18446744073709551552) 32 (w 0).toInt) (s.regs.rsp.toBitVec + 18446744073709551584) 32 (w 1).toInt) (s.regs.rsp.toBitVec + 0) 32 (w 2).toInt) (s.regs.rsp.toBitVec + 128) 32 (w 3).toInt) (s.regs.rsp.toBitVec + 160) 32 (w 4).toInt) (s.regs.rsp.toBitVec + 18446744073709551552) 32 (w 5).toInt) (s.regs.rsp.toBitVec + 18446744073709551488) 32 (w 6).toInt) (s.regs.rsp.toBitVec + 18446744073709551520) 32 (w 7).toInt) (s.regs.rsp.toBitVec + 0) 32 (v 0).toInt) (s.regs.rsp.toBitVec + 18446744073709551584) 32 (v 1).toInt) (s.regs.rsp.toBitVec + 96) 32 (v 2).toInt) (s.regs.rsp.toBitVec + 160) 32 (u 0).toInt) (s.regs.rsp.toBitVec + 128) 32 (u 1).toInt) (s.regs.rsp.toBitVec + 18446744073709551552) 32 (u 2).toInt) }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk s98655Prog (List.ofFn n)) s pc ret).All post := by
  simp -failIfUnchanged only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits, addrIdx,
    Int64.toBitVec_neg, BitVec.reduceNeg, BitVec.ofNat_eq_ofNat] at ha0 ha1 ha2 hb0 hb1 hb2 htal hpal0 hpal1 hpal2 hpal3 hpal4 hpal5
  have hHolds := holdsAll_of hmem
  simp only [HoldsAll] at hHolds
  simp only [s98655Prog, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  iterate 8 (intros; first | field_step [ha0, ha1, ha2, hb0, hb1, hb2, htal, hpal0, hpal1, hpal2, hpal3, hpal4, hpal5, isAligned_lit, isAligned_zero32, Nat.reducePow, Nat.reduceMod, beq_self_eq_true, loadInt_storeInt_self, BitVec.ofInt_ofBytes_toBytes 256 32 rfl, loadInt_storeInt_off, BitVec.reduceSub, BitVec.reduceToNat, and_self, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, Int64.toBitVec_neg, BitVec.reduceNeg, BitVec.ofNat_eq_ofNat, hHolds _ hmem] | field_step [ha0, ha1, ha2, hb0, hb1, hb2, htal, hpal0, hpal1, hpal2, hpal3, hpal4, hpal5, isAligned_lit, isAligned_zero32, Nat.reducePow, Nat.reduceMod, beq_self_eq_true, loadInt_storeInt_self, BitVec.ofInt_ofBytes_toBytes 256 32 rfl, loadInt_storeInt_off, BitVec.reduceSub, BitVec.reduceToNat, and_self, Nat.reduceAdd, Nat.reduceLeDiff, Nat.reduceLT, Int64.toBitVec_neg, BitVec.reduceNeg, BitVec.ofNat_eq_ofNat])
  run_tac do
    let t := (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)).cleanupAnnotations
    let e := t.getAppArgs.back!
    Lean.logInfo m!"HEAD {e.getAppFn} ARGS {e.getAppArgs.toList.take 3}"
  refine All_storeAvx_ownedL_mem hmem ?_ (fun h' ↦ by exact absurd h' (by decide)) (fun hmem ↦ ?_)
  · run_tac do
      Lean.logInfo m!"MEMGOAL {← Lean.Elab.Tactic.getMainTarget}"
    sorry
  trace_state
  sorry

end

end ProverAsm.FieldLanes64.ScrP
