module

public import ProverAsm.Contract.Prove.WarmCuts
public import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Heavy

/-!
# What is said at the cuts of the build does not depend on masked code (x86-64)

A stretch of the build is taken at a host with data at its end (`Host.mask`). What it leaves at this end is what the next stretch takes, at another such host. The facts name the host only for the labels' and the directives' addresses, and these stay. So each of them is the same at every masked host.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
    ProverAsm.Layout.X64.Build.S3
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

variable [H : Host] {N : Nat → Prop} [DecidablePred N]

private theorem envAt_mask (c : Cut) : @Cut.envAt (H.mask N) c = @Cut.envAt H c := by
  funext k g d
  unfold Cut.envAt
  simp only [mask_addrOf]

theorem at2_mask : @At2 (H.mask N) = @At2 H := by
  funext k m0 fsz Out Hp c P g st rel
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    rw [mask_addrOf] at h1
    rw [envAt_mask] at h3 h4 h6
    rw [mask_inst] at h4
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    refine @At2.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ ?_ h2 ?_ ?_ h5 ?_ h7 h8 h9
    · rw [mask_addrOf]; exact h1
    · rw [envAt_mask]; exact h3
    · rw [envAt_mask, mask_inst]; exact h4
    · rw [envAt_mask]; exact h6

/-- `h` is the goal, but for the host (masked or not) at which the labels and the facts with an equation in the list are taken. -/
local macro "field_mask" h:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | exact $h
    | (rw [mask_inst] at $h:ident; exact $h)
    | (rw [mask_inst]; exact $h)
    | (simp only [$l,*] at $h:ident; first | exact $h | (rw [mask_inst] at $h:ident; exact $h))
    | (simp only [$l,*]; first | exact $h | (rw [mask_inst]; exact $h))
    | (unfold Shared at $h:ident ⊢; first | (rw [mask_inst] at $h:ident; exact $h) | (rw [mask_inst]; exact $h)))

private theorem startG_mask : @startG (H.mask N) = @startG H := by
  delta startG
  rw [mask_inst]

private theorem lateOwn_mask : @LateOwn (H.mask N) = @LateOwn H := by
  delta LateOwn
  rw [mask_inst]

private theorem setupStatic_mask : @SetupStatic (H.mask N) = @SetupStatic H := by
  delta SetupStatic
  rw [mask_inst]

private theorem wordsOff_mask : @WordsOff (H.mask N) = @WordsOff H := by
  delta WordsOff
  simp only [setupStatic_mask]
  rw [mask_inst]

private theorem poolProg_mask : @PoolProg (H.mask N) = @PoolProg H := by
  delta PoolProg
  rw [mask_inst]

private theorem buildRot_mask : @buildRot (H.mask N) = @buildRot H := by
  delta buildRot
  rw [mask_inst]

private theorem ownFrame_mask : @OwnFrame (H.mask N) = @OwnFrame H := by
  funext x0 x1 x2
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact @OwnFrame.mk H _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 []) (by field_mask h4 []) (by field_mask h5 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
    exact @OwnFrame.mk (H.mask N) _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 []) (by field_mask h4 []) (by field_mask h5 [])

private theorem bufMem_mask : @BufMem (H.mask N) = @BufMem H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact @BufMem.mk H _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 []) (by field_mask h4 []) (by field_mask h5 []) (by field_mask h6 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact @BufMem.mk (H.mask N) _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 []) (by field_mask h4 []) (by field_mask h5 []) (by field_mask h6 [])

private theorem padAt_mask : @S3.PadAt (H.mask N) = @S3.PadAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact @S3.PadAt.mk H _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 []) (by field_mask h4 []) (by field_mask h5 []) (by field_mask h6 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact @S3.PadAt.mk (H.mask N) _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 []) (by field_mask h4 []) (by field_mask h5 []) (by field_mask h6 [])

private theorem firm_mask : @Firm (H.mask N) = @Firm H := by
  funext x0 x1 x2 x3 x4
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @Firm.mk H _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 [])
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @Firm.mk (H.mask N) _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 [])

private theorem poolPlaces_mask : @PoolPlaces (H.mask N) = @PoolPlaces H := by
  funext x0 x1 x2 x3 x4 x5 x6
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @PoolPlaces.mk H _ _ _ _ _ _ _
      (by field_mask h0 [wordsOff_mask, poolProg_mask]) (by field_mask h1 [wordsOff_mask, poolProg_mask]) (by field_mask h2 [wordsOff_mask, poolProg_mask]) (by field_mask h3 [wordsOff_mask, poolProg_mask])
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @PoolPlaces.mk (H.mask N) _ _ _ _ _ _ _
      (by field_mask h0 [wordsOff_mask, poolProg_mask]) (by field_mask h1 [wordsOff_mask, poolProg_mask]) (by field_mask h2 [wordsOff_mask, poolProg_mask]) (by field_mask h3 [wordsOff_mask, poolProg_mask])

private theorem noPool_mask : @NoPool (H.mask N) = @NoPool H := by
  funext x0 x1 x2 x3 x4
  unfold NoPool
  rw [mask_inst]

private theorem poolAtStart_mask : @PoolAtStart (H.mask N) = @PoolAtStart H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7
  unfold PoolAtStart
  simp only [noPool_mask]
  rw [mask_inst]

private theorem tlsByte_mask : @TlsByte (H.mask N) = @TlsByte H := by
  funext x0 x1 x2
  unfold TlsByte
  rw [mask_inst]

private theorem poolPlaced_mask : @PoolPlaced (H.mask N) = @PoolPlaced H := by
  funext x0 x1 x2 x3 x4 x5 x6
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @PoolPlaced.mk H _ _ _ _ _ _ _
      (by field_mask h0 [tlsByte_mask]) (by field_mask h1 [tlsByte_mask]) (by field_mask h2 [tlsByte_mask]) (by field_mask h3 [tlsByte_mask])
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @PoolPlaced.mk (H.mask N) _ _ _ _ _ _ _
      (by field_mask h0 [tlsByte_mask]) (by field_mask h1 [tlsByte_mask]) (by field_mask h2 [tlsByte_mask]) (by field_mask h3 [tlsByte_mask])

private theorem imageList_mask : @imageList (H.mask N) = @imageList H := by
  funext x0
  unfold imageList
  rw [mask_inst]

private theorem warmList_mask : @warmList (H.mask N) = @warmList H := by
  funext x0
  unfold warmList
  rw [mask_inst]

private theorem buildLink_mask : @BuildLink (H.mask N) = @BuildLink H := by
  unfold BuildLink
  simp only [buildRot_mask]
  rw [mask_inst]

private theorem dispatchRtAt_mask : @DispatchRtAt (H.mask N) = @DispatchRtAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  unfold DispatchRtAt
  simp only [poolAtStart_mask]
  rw [mask_inst]

private theorem jobByte_mask : @Disp.JobByte (H.mask N) = @Disp.JobByte H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @Disp.JobByte.mk H _ _ _ _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 [])
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @Disp.JobByte.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 [])

private theorem pastLAt_mask : @PastLAt (H.mask N) = @PastLAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact @PastLAt.mk H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by field_mask h0 [dispatchRtAt_mask]) (by field_mask h1 [dispatchRtAt_mask]) (by field_mask h2 [dispatchRtAt_mask]) (by field_mask h3 [dispatchRtAt_mask]) (by field_mask h4 [dispatchRtAt_mask]) (by field_mask h5 [dispatchRtAt_mask]) (by field_mask h6 [dispatchRtAt_mask]) (by field_mask h7 [dispatchRtAt_mask]) (by field_mask h8 [dispatchRtAt_mask]) (by field_mask h9 [dispatchRtAt_mask]) (by field_mask h10 [dispatchRtAt_mask])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact @PastLAt.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by field_mask h0 [dispatchRtAt_mask]) (by field_mask h1 [dispatchRtAt_mask]) (by field_mask h2 [dispatchRtAt_mask]) (by field_mask h3 [dispatchRtAt_mask]) (by field_mask h4 [dispatchRtAt_mask]) (by field_mask h5 [dispatchRtAt_mask]) (by field_mask h6 [dispatchRtAt_mask]) (by field_mask h7 [dispatchRtAt_mask]) (by field_mask h8 [dispatchRtAt_mask]) (by field_mask h9 [dispatchRtAt_mask]) (by field_mask h10 [dispatchRtAt_mask])

private theorem pb_mask : @PB (H.mask N) = @PB H := by
  funext x0 x1 x2 x3 x4
  unfold PB
  simp only [envAt_mask, startG_mask]
  rw [mask_inst]

/-- `h` is the goal, but for the host (masked or not) at which the labels, the addresses and the facts with an equation in the list are taken. -/
local macro "same_at_mask" h:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | (rw [mask_addrOf] at $h:ident; exact $h)
    | (rw [mask_addrOf]; exact $h)
    | (simp only [$l,*] at $h:ident; first | exact $h | (rw [mask_inst] at $h:ident; exact $h))
    | (simp only [$l,*]; first | exact $h | (rw [mask_inst]; exact $h))
    | (rw [mask_inst] at $h:ident; exact $h)
    | (rw [mask_inst]; exact $h)
    | (simp only [lateOwn_mask, padAt_mask, bufMem_mask, firm_mask, ownFrame_mask, poolPlaces_mask, poolAtStart_mask, tlsByte_mask, poolPlaced_mask, imageList_mask, warmList_mask, buildLink_mask, jobByte_mask, pastLAt_mask] at $h:ident; first | exact $h | (rw [mask_inst] at $h:ident; exact $h))
    | (simp only [lateOwn_mask, padAt_mask, bufMem_mask, firm_mask, ownFrame_mask, poolPlaces_mask, poolAtStart_mask, tlsByte_mask, poolPlaced_mask, imageList_mask, warmList_mask, buildLink_mask, jobByte_mask, pastLAt_mask]; first | exact $h | (rw [mask_inst]; exact $h))
    | (unfold Shared at $h:ident ⊢; first
      | (rw [mask_inst] at $h:ident; exact $h)
      | (rw [mask_inst]; exact $h)
      | (simp only [firm_mask] at $h:ident; rw [mask_inst] at $h:ident; exact $h)
      | (simp only [firm_mask]; rw [mask_inst]; exact $h))
    | exact $h)

private theorem baseE_mask : @BaseE (H.mask N) = @BaseE H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact @BaseE.mk H _ _ _ _ _ _ _ _
      (by same_at_mask h0 [pb_mask]) (by same_at_mask h1 [pb_mask]) (by same_at_mask h2 [pb_mask]) (by same_at_mask h3 [pb_mask]) (by same_at_mask h4 [pb_mask]) (by same_at_mask h5 [pb_mask]) (by same_at_mask h6 [pb_mask]) (by same_at_mask h7 [pb_mask]) (by same_at_mask h8 [pb_mask]) (by same_at_mask h9 [pb_mask]) (by same_at_mask h10 [pb_mask])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact @BaseE.mk (H.mask N) _ _ _ _ _ _ _ _
      (by same_at_mask h0 [pb_mask]) (by same_at_mask h1 [pb_mask]) (by same_at_mask h2 [pb_mask]) (by same_at_mask h3 [pb_mask]) (by same_at_mask h4 [pb_mask]) (by same_at_mask h5 [pb_mask]) (by same_at_mask h6 [pb_mask]) (by same_at_mask h7 [pb_mask]) (by same_at_mask h8 [pb_mask]) (by same_at_mask h9 [pb_mask]) (by same_at_mask h10 [pb_mask])

private theorem baseK_mask : @BaseK (H.mask N) = @BaseK H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := h
    exact @BaseK.mk H _ _ _ _ _ _ _ _
      (by same_at_mask h0 [baseE_mask]) (by same_at_mask h1 [baseE_mask])
  · obtain ⟨h0, h1⟩ := h
    exact @BaseK.mk (H.mask N) _ _ _ _ _ _ _ _
      (by same_at_mask h0 [baseE_mask]) (by same_at_mask h1 [baseE_mask])

private theorem pv_mask : @PV (H.mask N) = @PV H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  unfold PV
  simp only [baseK_mask, pastLAt_mask, bufMem_mask]
  rw [mask_inst]

theorem pd_mask : @S3.PD (H.mask N) = @S3.PD H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  unfold S3.PD
  simp only [pv_mask, padAt_mask]

private theorem pad3_mask : @Pad3 (H.mask N) = @Pad3 H := by
  delta Pad3
  simp only [padAt_mask]

private theorem at3_mask : @D3.At3 (H.mask N) = @D3.At3 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := h
    exact @D3.At3.mk H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 []) (by same_at_mask h13 []) (by same_at_mask h14 []) (by same_at_mask h15 []) (by same_at_mask h16 []) (by same_at_mask h17 []) (by same_at_mask h18 []) (by same_at_mask h19 []) (by same_at_mask h20 []) (by same_at_mask h21 []) (by same_at_mask h22 []) (by same_at_mask h23 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := h
    exact @D3.At3.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 []) (by same_at_mask h13 []) (by same_at_mask h14 []) (by same_at_mask h15 []) (by same_at_mask h16 []) (by same_at_mask h17 []) (by same_at_mask h18 []) (by same_at_mask h19 []) (by same_at_mask h20 []) (by same_at_mask h21 []) (by same_at_mask h22 []) (by same_at_mask h23 [])

private theorem end3_mask : @D3.End3 (H.mask N) = @D3.End3 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
    exact @D3.End3.mk H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
    exact @D3.End3.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 [])

theorem joinedAt_mask : @JoinedAt (H.mask N) = @JoinedAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  unfold JoinedAt
  simp only [AtT, at2_mask, pd_mask, pv_mask, at3_mask, end3_mask, pad3_mask]
  rw [mask_inst]

theorem warmStartAt_mask : @WarmStartAt (H.mask N) = @WarmStartAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36⟩ := h
    exact @WarmStartAt.mk H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 []) (by same_at_mask h13 []) (by same_at_mask h14 []) (by same_at_mask h15 []) (by same_at_mask h16 []) (by same_at_mask h17 []) (by same_at_mask h18 []) (by same_at_mask h19 []) (by same_at_mask h20 []) (by same_at_mask h21 []) (by same_at_mask h22 []) (by same_at_mask h23 []) (by same_at_mask h24 []) (by same_at_mask h25 []) (by same_at_mask h26 []) (by same_at_mask h27 []) (by same_at_mask h28 []) (by same_at_mask h29 []) (by same_at_mask h30 []) (by same_at_mask h31 []) (by same_at_mask h32 []) (by same_at_mask h33 []) (by same_at_mask h34 []) (by same_at_mask h35 []) (by same_at_mask h36 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36⟩ := h
    exact @WarmStartAt.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 []) (by same_at_mask h13 []) (by same_at_mask h14 []) (by same_at_mask h15 []) (by same_at_mask h16 []) (by same_at_mask h17 []) (by same_at_mask h18 []) (by same_at_mask h19 []) (by same_at_mask h20 []) (by same_at_mask h21 []) (by same_at_mask h22 []) (by same_at_mask h23 []) (by same_at_mask h24 []) (by same_at_mask h25 []) (by same_at_mask h26 []) (by same_at_mask h27 []) (by same_at_mask h28 []) (by same_at_mask h29 []) (by same_at_mask h30 []) (by same_at_mask h31 []) (by same_at_mask h32 []) (by same_at_mask h33 []) (by same_at_mask h34 []) (by same_at_mask h35 []) (by same_at_mask h36 [])

private theorem setupLeft_mask : @SetupLeft (H.mask N) = @SetupLeft H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h
    exact @SetupLeft.mk H _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 [])
  · obtain ⟨h0, h1, h2⟩ := h
    exact @SetupLeft.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 [])

private theorem startKept_mask : @StartKept (H.mask N) = @StartKept H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
    exact @StartKept.mk H _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 [setupLeft_mask]) (by same_at_mask h1 [setupLeft_mask]) (by same_at_mask h2 [setupLeft_mask]) (by same_at_mask h3 [setupLeft_mask]) (by same_at_mask h4 [setupLeft_mask]) (by same_at_mask h5 [setupLeft_mask]) (by same_at_mask h6 [setupLeft_mask]) (by same_at_mask h7 [setupLeft_mask]) (by same_at_mask h8 [setupLeft_mask]) (by same_at_mask h9 [setupLeft_mask]) (by same_at_mask h10 [setupLeft_mask]) (by same_at_mask h11 [setupLeft_mask]) (by same_at_mask h12 [setupLeft_mask]) (by same_at_mask h13 [setupLeft_mask])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
    exact @StartKept.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 [setupLeft_mask]) (by same_at_mask h1 [setupLeft_mask]) (by same_at_mask h2 [setupLeft_mask]) (by same_at_mask h3 [setupLeft_mask]) (by same_at_mask h4 [setupLeft_mask]) (by same_at_mask h5 [setupLeft_mask]) (by same_at_mask h6 [setupLeft_mask]) (by same_at_mask h7 [setupLeft_mask]) (by same_at_mask h8 [setupLeft_mask]) (by same_at_mask h9 [setupLeft_mask]) (by same_at_mask h10 [setupLeft_mask]) (by same_at_mask h11 [setupLeft_mask]) (by same_at_mask h12 [setupLeft_mask]) (by same_at_mask h13 [setupLeft_mask])

private theorem buildPreAt_mask : @BuildPreAt (H.mask N) = @BuildPreAt H := by
  delta BuildPreAt
  simp only [poolAtStart_mask]
  rw [mask_inst]

theorem started_mask : @Cx.Started (H.mask N) = @Cx.Started H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact @Cx.Started.mk H _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h1 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h2 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h3 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h4 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h5 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h6 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (let ⟨a2, gone, q1, q2, q3, q4, q5, q6⟩ := h7; ⟨a2, gone, q1, q2, q3, q4, by same_at_mask q5 [WarmStart, warmStartAt_mask], by same_at_mask q6 [Cx.cell, startKept_mask]⟩)
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact @Cx.Started.mk (H.mask N) _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h1 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h2 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h3 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h4 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h5 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (by same_at_mask h6 [Cx.cell, WarmStart, warmStartAt_mask, buildPreAt_mask]) (let ⟨a2, gone, q1, q2, q3, q4, q5, q6⟩ := h7; ⟨a2, gone, q1, q2, q3, q4, by same_at_mask q5 [WarmStart, warmStartAt_mask], by same_at_mask q6 [Cx.cell, startKept_mask]⟩)

theorem warm18_mask : @Warm18 (H.mask N) = @Warm18 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  unfold Warm18
  simp only [AtT, at2_mask, pd_mask]
  rw [mask_inst]

theorem warm20_mask : @Warm20 (H.mask N) = @Warm20 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  unfold Warm20
  simp only [joinedAt_mask]
  rw [mask_inst]

theorem cold1856_mask : @Cx.Cold1856 (H.mask N) = @Cx.Cold1856 H := by
  funext c s
  unfold Cx.Cold1856
  simp only [Cx.cell, AtT, at2_mask, pd_mask]
  rw [mask_inst]

theorem warm1856_mask : @Cx.Warm1856 (H.mask N) = @Cx.Warm1856 H := by
  funext c s
  unfold Cx.Warm1856
  simp only [Cx.cell, AtT, at2_mask, pd_mask, started_mask, poolPlaced_mask, poolPlaces_mask]
  rw [mask_inst]

theorem cold2009_mask : @Cx.Cold2009 (H.mask N) = @Cx.Cold2009 H := by
  funext c s st
  unfold Cx.Cold2009
  simp only [Cx.cell, joinedAt_mask]
  rw [mask_inst]

theorem warm2009_mask : @Cx.Warm2009 (H.mask N) = @Cx.Warm2009 H := by
  funext c s st
  unfold Cx.Warm2009
  simp only [Cx.cell, joinedAt_mask, started_mask]
  rw [mask_inst]

theorem ended_mask : @Cx.Ended (H.mask N) = @Cx.Ended H := by
  funext c cut stop
  unfold Cx.Ended
  simp only [Cx.cell, started_mask]
  rw [mask_inst]

end

#guard_axioms joinedAt_mask
#guard_axioms warm1856_mask
#guard_axioms ended_mask

end ProverAsm.Contract.Prove.EntryImage
