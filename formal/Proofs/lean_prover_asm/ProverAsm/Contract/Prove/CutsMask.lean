module

public import ProverAsm.Contract.Prove.WarmCuts
public import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Heavy

/-!
# What is said at the cuts of the build does not depend on masked code (x86-64)

A stretch of the build is taken at a host with data at its end (`Host.mask`). What it leaves at this end is what the next stretch takes, at another such host. The facts name the host only for the labels' and the directives' addresses, and these stay. So each of them is the same at every host with the same labels and addresses (`SameLabels`), and so at every masked host.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
    ProverAsm.Layout.X64.Build.S3
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

public section

/-- **The hosts `H` and `H'` have the same labels and the same addresses of directives.** -/
structure SameLabels (H H' : Host) : Prop where
  inst : @instLabelsOfHost H' = @instLabelsOfHost H
  addr : ∀ n, @Host.addrOf H' n = @Host.addrOf H n

theorem SameLabels.mask {H : Host} {N : Nat → Prop} [DecidablePred N] : SameLabels H (H.mask N) := ⟨mask_inst, mask_addrOf⟩

section
variable {H H' : Host} (hs : SameLabels H H')
include hs

private theorem envAt_same (c : Cut) : @Cut.envAt H' c = @Cut.envAt H c := by
  funext k g d
  unfold Cut.envAt
  simp only [hs.addr]

theorem at2_same : @At2 H' = @At2 H := by
  funext k m0 fsz Out Hp c P g st rel
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    rw [hs.addr] at h1
    rw [envAt_same hs] at h3 h4 h6
    rw [hs.inst] at h4
    exact @At2.mk H _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
    refine @At2.mk H' _ _ _ _ _ _ _ _ _ _ ?_ h2 ?_ ?_ h5 ?_ h7 h8 h9
    · rw [hs.addr]; exact h1
    · rw [envAt_same hs]; exact h3
    · rw [envAt_same hs, hs.inst]; exact h4
    · rw [envAt_same hs]; exact h6

set_option hygiene false in
/-- `h` is the goal, but for the host (masked or not) at which the labels and the facts with an equation in the list are taken. -/
local macro "field_mask" h:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | exact $h
    | (rw [hs.inst] at $h:ident; exact $h)
    | (rw [hs.inst]; exact $h)
    | (simp only [$l,*] at $h:ident; first | exact $h | (rw [hs.inst] at $h:ident; exact $h))
    | (simp only [$l,*]; first | exact $h | (rw [hs.inst]; exact $h))
    | (unfold Shared at $h:ident ⊢; first | (rw [hs.inst] at $h:ident; exact $h) | (rw [hs.inst]; exact $h)))

private theorem startG_same : @startG H' = @startG H := by
  delta startG
  rw [hs.inst]

omit hs in
private theorem bufMem_same : @BufMem H' = @BufMem H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact @BufMem.mk H _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 []) (by field_mask h4 []) (by field_mask h5 []) (by field_mask h6 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact @BufMem.mk H' _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 []) (by field_mask h4 []) (by field_mask h5 []) (by field_mask h6 [])

omit hs in
private theorem padAt_same : @S3.PadAt H' = @S3.PadAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact @S3.PadAt.mk H _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 []) (by field_mask h4 []) (by field_mask h5 []) (by field_mask h6 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := h
    exact @S3.PadAt.mk H' _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 []) (by field_mask h4 []) (by field_mask h5 []) (by field_mask h6 [])

private theorem firm_same : @Firm H' = @Firm H := by
  funext x0 x1 x2 x3 x4
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @Firm.mk H _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 [])
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @Firm.mk H' _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 [])

theorem poolPlaced_same : @PoolPlaced H' = @PoolPlaced H := by
  funext x0 x1 x2 x3 x4 x5 x6
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @PoolPlaced.mk H _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 [])
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @PoolPlaced.mk H' _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 [])

theorem imageList_same : @imageList H' = @imageList H := by
  funext x0
  unfold imageList
  rw [hs.inst]

private theorem warmList_same : @warmList H' = @warmList H := by
  funext x0
  unfold warmList
  rw [hs.inst]

private theorem dispatchRtAt_same : @DispatchRtAt H' = @DispatchRtAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  unfold DispatchRtAt
  rw [hs.inst]

private theorem jobByte_same : @Disp.JobByte H' = @Disp.JobByte H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @Disp.JobByte.mk H _ _ _ _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 [])
  · obtain ⟨h0, h1, h2, h3⟩ := h
    exact @Disp.JobByte.mk H' _ _ _ _ _ _ _ _ _ _ _ _
      (by field_mask h0 []) (by field_mask h1 []) (by field_mask h2 []) (by field_mask h3 [])

private theorem pastLAt_same : @PastLAt H' = @PastLAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact @PastLAt.mk H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by field_mask h0 [dispatchRtAt_same hs]) (by field_mask h1 [dispatchRtAt_same hs]) (by field_mask h2 [dispatchRtAt_same hs]) (by field_mask h3 [dispatchRtAt_same hs]) (by field_mask h4 [dispatchRtAt_same hs]) (by field_mask h5 [dispatchRtAt_same hs]) (by field_mask h6 [dispatchRtAt_same hs]) (by field_mask h7 [dispatchRtAt_same hs]) (by field_mask h8 [dispatchRtAt_same hs]) (by field_mask h9 [dispatchRtAt_same hs]) (by field_mask h10 [dispatchRtAt_same hs])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact @PastLAt.mk H' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by field_mask h0 [dispatchRtAt_same hs]) (by field_mask h1 [dispatchRtAt_same hs]) (by field_mask h2 [dispatchRtAt_same hs]) (by field_mask h3 [dispatchRtAt_same hs]) (by field_mask h4 [dispatchRtAt_same hs]) (by field_mask h5 [dispatchRtAt_same hs]) (by field_mask h6 [dispatchRtAt_same hs]) (by field_mask h7 [dispatchRtAt_same hs]) (by field_mask h8 [dispatchRtAt_same hs]) (by field_mask h9 [dispatchRtAt_same hs]) (by field_mask h10 [dispatchRtAt_same hs])

private theorem pb_same : @PB H' = @PB H := by
  funext x0 x1 x2 x3 x4
  unfold PB
  simp only [envAt_same hs, startG_same hs]
  rw [hs.inst]

set_option hygiene false in
/-- `h` is the goal, but for the host (masked or not) at which the labels, the addresses and the facts with an equation in the list are taken. -/
local macro "same_at_mask" h:ident "[" l:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | (rw [hs.addr] at $h:ident; exact $h)
    | (rw [hs.addr]; exact $h)
    | (simp only [$l,*] at $h:ident; first | exact $h | (rw [hs.inst] at $h:ident; exact $h))
    | (simp only [$l,*]; first | exact $h | (rw [hs.inst]; exact $h))
    | (rw [hs.inst] at $h:ident; exact $h)
    | (rw [hs.inst]; exact $h)
    | (simp only [padAt_same (H := H) (H' := H'), bufMem_same (H := H) (H' := H'), firm_same hs, poolPlaced_same hs, imageList_same hs, warmList_same hs, jobByte_same hs, pastLAt_same hs] at $h:ident; first | exact $h | (rw [hs.inst] at $h:ident; exact $h))
    | (simp only [padAt_same (H := H) (H' := H'), bufMem_same (H := H) (H' := H'), firm_same hs, poolPlaced_same hs, imageList_same hs, warmList_same hs, jobByte_same hs, pastLAt_same hs]; first | exact $h | (rw [hs.inst]; exact $h))
    | (unfold Shared at $h:ident ⊢; first
      | (rw [hs.inst] at $h:ident; exact $h)
      | (rw [hs.inst]; exact $h)
      | (simp only [firm_same hs] at $h:ident; rw [hs.inst] at $h:ident; exact $h)
      | (simp only [firm_same hs]; rw [hs.inst]; exact $h))
    | exact $h)

private theorem baseE_same : @BaseE H' = @BaseE H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact @BaseE.mk H _ _ _ _ _ _ _ _
      (by same_at_mask h0 [pb_same hs]) (by same_at_mask h1 [pb_same hs]) (by same_at_mask h2 [pb_same hs]) (by same_at_mask h3 [pb_same hs]) (by same_at_mask h4 [pb_same hs]) (by same_at_mask h5 [pb_same hs]) (by same_at_mask h6 [pb_same hs]) (by same_at_mask h7 [pb_same hs]) (by same_at_mask h8 [pb_same hs]) (by same_at_mask h9 [pb_same hs]) (by same_at_mask h10 [pb_same hs])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
    exact @BaseE.mk H' _ _ _ _ _ _ _ _
      (by same_at_mask h0 [pb_same hs]) (by same_at_mask h1 [pb_same hs]) (by same_at_mask h2 [pb_same hs]) (by same_at_mask h3 [pb_same hs]) (by same_at_mask h4 [pb_same hs]) (by same_at_mask h5 [pb_same hs]) (by same_at_mask h6 [pb_same hs]) (by same_at_mask h7 [pb_same hs]) (by same_at_mask h8 [pb_same hs]) (by same_at_mask h9 [pb_same hs]) (by same_at_mask h10 [pb_same hs])

private theorem baseK_same : @BaseK H' = @BaseK H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := h
    exact @BaseK.mk H _ _ _ _ _ _ _ _
      (by same_at_mask h0 [baseE_same hs]) (by same_at_mask h1 [baseE_same hs])
  · obtain ⟨h0, h1⟩ := h
    exact @BaseK.mk H' _ _ _ _ _ _ _ _
      (by same_at_mask h0 [baseE_same hs]) (by same_at_mask h1 [baseE_same hs])

private theorem pv_same : @PV H' = @PV H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  unfold PV
  simp only [baseK_same hs, pastLAt_same hs, bufMem_same (H := H) (H' := H')]
  rw [hs.inst]

theorem pd_same : @S3.PD H' = @S3.PD H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  unfold S3.PD
  simp only [pv_same hs, padAt_same (H := H) (H' := H')]

omit hs in
private theorem pad3_same : @Pad3 H' = @Pad3 H := by
  delta Pad3
  simp only [padAt_same (H := H) (H' := H')]

private theorem at3_same : @D3.At3 H' = @D3.At3 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := h
    exact @D3.At3.mk H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 []) (by same_at_mask h13 []) (by same_at_mask h14 []) (by same_at_mask h15 []) (by same_at_mask h16 []) (by same_at_mask h17 []) (by same_at_mask h18 []) (by same_at_mask h19 []) (by same_at_mask h20 []) (by same_at_mask h21 []) (by same_at_mask h22 []) (by same_at_mask h23 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩ := h
    exact @D3.At3.mk H' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 []) (by same_at_mask h13 []) (by same_at_mask h14 []) (by same_at_mask h15 []) (by same_at_mask h16 []) (by same_at_mask h17 []) (by same_at_mask h18 []) (by same_at_mask h19 []) (by same_at_mask h20 []) (by same_at_mask h21 []) (by same_at_mask h22 []) (by same_at_mask h23 [])

private theorem end3_same : @D3.End3 H' = @D3.End3 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
    exact @D3.End3.mk H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
    exact @D3.End3.mk H' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 [])

theorem joinedAt_same : @JoinedAt H' = @JoinedAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  unfold JoinedAt
  simp only [AtT, at2_same hs, pd_same hs, pv_same hs, at3_same hs, end3_same hs, pad3_same (H := H) (H' := H')]
  rw [hs.inst]

theorem warmStartAt_same : @WarmStartAt H' = @WarmStartAt H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36⟩ := h
    exact @WarmStartAt.mk H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 []) (by same_at_mask h13 []) (by same_at_mask h14 []) (by same_at_mask h15 []) (by same_at_mask h16 []) (by same_at_mask h17 []) (by same_at_mask h18 []) (by same_at_mask h19 []) (by same_at_mask h20 []) (by same_at_mask h21 []) (by same_at_mask h22 []) (by same_at_mask h23 []) (by same_at_mask h24 []) (by same_at_mask h25 []) (by same_at_mask h26 []) (by same_at_mask h27 []) (by same_at_mask h28 []) (by same_at_mask h29 []) (by same_at_mask h30 []) (by same_at_mask h31 []) (by same_at_mask h32 []) (by same_at_mask h33 []) (by same_at_mask h34 []) (by same_at_mask h35 []) (by same_at_mask h36 [])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36⟩ := h
    exact @WarmStartAt.mk H' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 []) (by same_at_mask h3 []) (by same_at_mask h4 []) (by same_at_mask h5 []) (by same_at_mask h6 []) (by same_at_mask h7 []) (by same_at_mask h8 []) (by same_at_mask h9 []) (by same_at_mask h10 []) (by same_at_mask h11 []) (by same_at_mask h12 []) (by same_at_mask h13 []) (by same_at_mask h14 []) (by same_at_mask h15 []) (by same_at_mask h16 []) (by same_at_mask h17 []) (by same_at_mask h18 []) (by same_at_mask h19 []) (by same_at_mask h20 []) (by same_at_mask h21 []) (by same_at_mask h22 []) (by same_at_mask h23 []) (by same_at_mask h24 []) (by same_at_mask h25 []) (by same_at_mask h26 []) (by same_at_mask h27 []) (by same_at_mask h28 []) (by same_at_mask h29 []) (by same_at_mask h30 []) (by same_at_mask h31 []) (by same_at_mask h32 []) (by same_at_mask h33 []) (by same_at_mask h34 []) (by same_at_mask h35 []) (by same_at_mask h36 [])

private theorem setupLeft_same : @SetupLeft H' = @SetupLeft H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2⟩ := h
    exact @SetupLeft.mk H _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 [])
  · obtain ⟨h0, h1, h2⟩ := h
    exact @SetupLeft.mk H' _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 []) (by same_at_mask h1 []) (by same_at_mask h2 [])

private theorem startKept_same : @StartKept H' = @StartKept H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
    exact @StartKept.mk H _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 [setupLeft_same hs]) (by same_at_mask h1 [setupLeft_same hs]) (by same_at_mask h2 [setupLeft_same hs]) (by same_at_mask h3 [setupLeft_same hs]) (by same_at_mask h4 [setupLeft_same hs]) (by same_at_mask h5 [setupLeft_same hs]) (by same_at_mask h6 [setupLeft_same hs]) (by same_at_mask h7 [setupLeft_same hs]) (by same_at_mask h8 [setupLeft_same hs]) (by same_at_mask h9 [setupLeft_same hs]) (by same_at_mask h10 [setupLeft_same hs]) (by same_at_mask h11 [setupLeft_same hs]) (by same_at_mask h12 [setupLeft_same hs]) (by same_at_mask h13 [setupLeft_same hs])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
    exact @StartKept.mk H' _ _ _ _ _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 [setupLeft_same hs]) (by same_at_mask h1 [setupLeft_same hs]) (by same_at_mask h2 [setupLeft_same hs]) (by same_at_mask h3 [setupLeft_same hs]) (by same_at_mask h4 [setupLeft_same hs]) (by same_at_mask h5 [setupLeft_same hs]) (by same_at_mask h6 [setupLeft_same hs]) (by same_at_mask h7 [setupLeft_same hs]) (by same_at_mask h8 [setupLeft_same hs]) (by same_at_mask h9 [setupLeft_same hs]) (by same_at_mask h10 [setupLeft_same hs]) (by same_at_mask h11 [setupLeft_same hs]) (by same_at_mask h12 [setupLeft_same hs]) (by same_at_mask h13 [setupLeft_same hs])

theorem started_same : @Cx.Started H' = @Cx.Started H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact @Cx.Started.mk H _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h1 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h2 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h3 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h4 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h5 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h6 [Cx.cell, WarmStart, warmStartAt_same hs]) (let ⟨a2, gone, q1, q2, q3, q4, q5, q6⟩ := h7; ⟨a2, gone, q1, q2, q3, q4, by same_at_mask q5 [WarmStart, warmStartAt_same hs], by same_at_mask q6 [Cx.cell, startKept_same hs]⟩)
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact @Cx.Started.mk H' _ _ _ _ _ _ _ _ _
      (by same_at_mask h0 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h1 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h2 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h3 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h4 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h5 [Cx.cell, WarmStart, warmStartAt_same hs]) (by same_at_mask h6 [Cx.cell, WarmStart, warmStartAt_same hs]) (let ⟨a2, gone, q1, q2, q3, q4, q5, q6⟩ := h7; ⟨a2, gone, q1, q2, q3, q4, by same_at_mask q5 [WarmStart, warmStartAt_same hs], by same_at_mask q6 [Cx.cell, startKept_same hs]⟩)

theorem warm18_same : @Warm18 H' = @Warm18 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
  unfold Warm18
  simp only [AtT, at2_same hs, pd_same hs]
  rw [hs.inst]

theorem warm20_same : @Warm20 H' = @Warm20 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  unfold Warm20
  simp only [joinedAt_same hs]
  rw [hs.inst]

theorem cold1856_same : @Cx.Cold1856 H' = @Cx.Cold1856 H := by
  funext c s
  unfold Cx.Cold1856
  simp only [Cx.cell, AtT, at2_same hs, pd_same hs]
  rw [hs.inst]

theorem warm1856_same : @Cx.Warm1856 H' = @Cx.Warm1856 H := by
  funext c s
  unfold Cx.Warm1856
  simp only [Cx.cell, AtT, at2_same hs, pd_same hs, started_same hs, poolPlaced_same hs]
  rw [hs.inst]

theorem cold2009_same : @Cx.Cold2009 H' = @Cx.Cold2009 H := by
  funext c s st
  unfold Cx.Cold2009
  simp only [Cx.cell, joinedAt_same hs]
  rw [hs.inst]

theorem warm2009_same : @Cx.Warm2009 H' = @Cx.Warm2009 H := by
  funext c s st
  unfold Cx.Warm2009
  simp only [Cx.cell, joinedAt_same hs, started_same hs]
  rw [hs.inst]

theorem ended_same : @Cx.Ended H' = @Cx.Ended H := by
  funext c cut stop
  unfold Cx.Ended
  simp only [Cx.cell, started_same hs]
  rw [hs.inst]

end

/-! ## At a host with masked code -/

section
variable {H : Host} {N : Nat → Prop} [DecidablePred N]

theorem warmStartAt_mask : @WarmStartAt (H.mask N) = @WarmStartAt H := warmStartAt_same .mask

theorem cold1856_mask : @Cx.Cold1856 (H.mask N) = @Cx.Cold1856 H := cold1856_same .mask

theorem warm1856_mask : @Cx.Warm1856 (H.mask N) = @Cx.Warm1856 H := warm1856_same .mask

theorem cold2009_mask : @Cx.Cold2009 (H.mask N) = @Cx.Cold2009 H := cold2009_same .mask

theorem warm2009_mask : @Cx.Warm2009 (H.mask N) = @Cx.Warm2009 H := warm2009_same .mask

theorem warm18_mask : @Warm18 (H.mask N) = @Warm18 H := warm18_same .mask

theorem warm20_mask : @Warm20 (H.mask N) = @Warm20 H := warm20_same .mask

theorem ended_mask : @Cx.Ended (H.mask N) = @Cx.Ended H := ended_same .mask

theorem imageList_mask : @imageList (H.mask N) = @imageList H := imageList_same .mask

end

end

#guard_axioms joinedAt_same
#guard_axioms warm1856_same
#guard_axioms ended_same

end ProverAsm.Contract.Prove.EntryImage
