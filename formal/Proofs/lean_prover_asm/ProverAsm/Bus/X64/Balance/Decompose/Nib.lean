module

public import ProverAsm.Bus.X64.Balance.Decompose.Owners
public import ProverAsm.Bus.X64.Balance.Decompose.Boundary
public import ProverAsm.Bus.X64.Balance.Decompose.Wide

/-!
# `prove_balance`'s blocks loop: `.LCPI332_6`

The products' reduction reads `.LCPI332_6` (`reduceNibbles`, 16 bytes) by `vmovdqa`, a region of the blocks
loop's cuts. `BalancePre` gives it (`nib_facts`): its bytes at the entry, data memory, not wrapping, 16-aligned
(`RodataPre`); apart from the frame (off the stack, apart from the stack arguments) and the result (`Regions`); not
outer memory (none of the runtime's or the pool's, `RodataSafe`; none of the scratches', `ScratchPre`; off the
stack).
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Runtime.Fragment (not_apart)

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- `.LCPI332_6`'s address. -/
abbrev nibAt : BitVec 64 := (Kraken.label! ".LCPI332_6").toBitVec

omit [Kraken.Labels] in
theorem nib_mem : (".LCPI332_6", reduceNibbles) ∈ balanceRodata := by simp [balanceRodata]

theorem nib_region : (nibAt, 16) ∈ tableRegions balanceRodata :=
  List.mem_map.mpr ⟨_, nib_mem, rfl⟩

/-- **`.LCPI332_6`'s facts at the entry.** -/
theorem nib_facts (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) :
    BytesAt m0.dmem nibAt reduceNibbles ∧ Mapped m0.dmem nibAt 16 ∧ NoWrap nibAt 16 ∧ nibAt.toNat % 16 = 0 ∧
      Apart nibAt 16 (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 72) ∧ Apart nibAt 16 (reg m0 .rdi) 120 ∧
      ∀ i < 16, ¬Quiet σ0 S a m0 (nibAt + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hby, hal⟩, hmap, hnw, hstk⟩ := h.tables _ nib_mem
  change BytesAt m0.dmem nibAt reduceNibbles at hby
  change nibAt.toNat % tableAlign ".LCPI332_6" = 0 at hal
  change Mapped m0.dmem nibAt reduceNibbles.length at hmap
  change NoWrap nibAt reduceNibbles.length at hnw
  have hlen : reduceNibbles.length = 16 := rfl
  rw [hlen] at hmap hnw
  have hro := h.regionsRo
  have hW : ∀ {x}, x ∈ preRs m0 a → x ∈ preRs m0 a ++ balanceBlocks m0 a := fun hx => List.mem_append_left _ hx
  have hA : Apart (off (rspOf m0) 8) 64 nibAt 16 := hro.cross' (r := (off (rspOf m0) 8, 64)) (hW List.mem_cons_self) nib_region
  have hR : Apart (reg m0 .rdi) 120 nibAt 16 :=
    hro.cross' (r := (reg m0 .rdi, 120)) (hW (List.mem_cons_of_mem _ List.mem_cons_self)) nib_region
  have hP : ∀ x ∈ a.ps.regions (BitVec.ofNat 64 (stackArg m0 8)), Apart x.1 x.2 nibAt 16 := fun x hx =>
    hro.cross' (hW (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) nib_region
  have hPnw : ∀ x ∈ a.ps.regions (BitVec.ofNat 64 (stackArg m0 8)), NoWrap x.1 x.2 := fun x hx =>
    (hro.entry (List.mem_append_left _ (hW (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))))).1.1
  obtain ⟨hoffs, hown, -⟩ := hro.entry (r := (nibAt, 16)) (List.mem_append_right _ nib_region)
  have hS0 : S ≤ (rspOf m0).toNat := (pre_rt h.toBalanceEntry).1.1
  have h72 := h.top
  have hlo : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := toNat_sub_ofNat hS0
  have hlf : (rspOf m0 - BitVec.ofNat 64 fsz).toNat = (rspOf m0).toNat - fsz := toNat_sub_ofNat (by omega)
  have hargs : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hst := hoffs.2
  unfold Apart at hA hst
  unfold NoWrap at hnw
  rw [hargs] at hA
  rw [hlo] at hst
  dsimp only at hst
  have hfz : fsz = 2464 := rfl
  refine ⟨hby, hmap, hnw, by rw [show tableAlign ".LCPI332_6" = 16 by decide] at hal; exact hal,
    ?_, Or.comm.mp hR, fun i hi => not_out_of (hown i hi) (fun ⟨x, hx, hr⟩ => ?_) (offStack_not_ret h.toBalanceEntry hoffs hi) (hmap i hi)⟩
  · unfold Apart
    rw [hlf]
    omega
  · exact not_apart (hPnw x hx) hnw hr (inRange_off hi) (hP x hx)

/-- `.LCPI332_6` is data memory at each cut. -/
theorem nib_mapped (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {d : DataMem} (hk : KeptRel (rtRel (widen a σ0).own) m0.dmem d) :
    Mapped d nibAt 16 := fun i hi =>
  let ⟨_, hmap, _, _, _, _, hq⟩ := nib_facts h hS
  hk.getRt (fun ho => hq i hi (ho.elim .inl (pb_out h hS))) (hmap i hi)

end

end

end ProverAsm.Bus.X64.Balance.Decompose
