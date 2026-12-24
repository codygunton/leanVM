module

public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# `coords`: the entry

The entry cut (`Cut2.entryGot`: the frame, the result, the GOT slots) from `CoordFromIterPre`
(`entry_at`). Its walk (`entry_step`): no tuple returns the empty `Vec` (`n = 0`); otherwise `malloc(24 n)`,
which returns to `mo`. The `capacity_overflow` of a size past `isize::MAX` and the `posix_memalign` of a
size below `8` are unreachable: the size is `24 n`, `0 < n < 2^32`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutOf
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverX64V3Clmul.Bus.LeafCoordFromIter

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {fss : List (List FormRs)}
  {rows : List FormsShape} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 F (gotLabs gots)

theorem g0_label {j : Nat} (hj : j < 3) :
    g0 m0 (18 + j) = (Kraken.Labels.label! ((gotLabs gots)[j]'(by simp [gots, gotLabs]; omega)).1).toBitVec := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by omega, by simp [gots, gotLabs]; omega⟩]
  simp only [Nat.add_sub_cancel_left]

/-- The entry's regions. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 F, F + 8), (reg m0 .rdi, 24), (gotAddr "malloc", 8),
        (gotAddr "realloc", 8), (gotAddr "posix_memalign", 8)] := by
  show [(g0 m0 17, F + 8), (g0 m0 5, 24), (g0 m0 18, 8), (g0 m0 19, 8), (g0 m0 20, 8)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 F := by rw [g0, entryG_low (by decide)]; rfl
  have h5 : g0 m0 5 = reg m0 .rdi := by rw [g0, entryG_low (by decide)]; exact fixedG_reg m0 F .rdi
  rw [h17, h5, g0_label (j := 0) (by decide), g0_label (j := 1) (by decide),
    g0_label (j := 2) (by decide)]
  rfl

omit [Host] in
theorem entry_std : StdC entry = true := by decide

/-- **The entry's environment is well formed.** -/
theorem entry_wf (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx F S [] σ0 m0) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hS := hC.hS
  obtain ⟨hrt, -, -, -, -, -, -, -, -, hmapR, -, -, hgaR, -⟩ := pre_parts hpre
  obtain ⟨hnwR, -, hapR, -⟩ := pre_apart hpre
  have hgs := hrt.2.2.2.2.1
  have hlo := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have hfr : NoWrap (rspOf m0 - BitVec.ofNat 64 F) (F + 8) := by unfold NoWrap; rw [hlo]; omega
  have hmapF : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 F) (F + 8) := fun i hi =>
    (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).1
  have hFR := apart_frame hC hapR
  have hgot : ∀ l ∈ runtimeSyms, NoWrap (gotAddr l) 8 ∧ Mapped m0.dmem (gotAddr l) 8 ∧
      Apart (rspOf m0 - BitVec.ofNat 64 F) (F + 8) (gotAddr l) 8 ∧ Apart (reg m0 .rdi) 24 (gotAddr l) 8 :=
    fun l hl => ⟨(hgs.1 _ hl).2.1, (hgs.1 _ hl).1.1,
      apart_of_pt (by decide) (by decide) fun i hi j hj he => frame_not_got hC hi hl hj he,
      apart_of_pt (by decide) (by decide) fun i hi j hj he => blk_not_got hgaR (by norm_num) hi hl hj he⟩
  have hm1 : ("malloc" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  have hm2 : ("realloc" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  have hm3 : ("posix_memalign" : Label) ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨n1, p1, f1, r1⟩ := hgot _ hm1
  obtain ⟨n2, p2, f2, r2⟩ := hgot _ hm2
  obtain ⟨n3, p3, f3, r3⟩ := hgot _ hm3
  refine ⟨fun r b n hb => ?_, fun r b n hb => ?_, fun r r' b b' n n' hro hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hfr
    | 1, hb => cases hb; exact hnwR
    | 2, hb => cases hb; exact n1
    | 3, hb => cases hb; exact n2
    | 4, hb => cases hb; exact n3
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; exact hmapF
    | 1, hb => cases hb; exact hmapR
    | 2, hb => cases hb; exact p1
    | 3, hb => cases hb; exact p2
    | 4, hb => cases hb; exact p3
  · have hro' : r ∉ [2, 3, 4] := hro
    rw [entry_regions] at hb hb'
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; exact DyingNext.apart_symm hFR
    | 0, 2, hb, hb' => cases hb; cases hb'; exact f1
    | 0, 3, hb, hb' => cases hb; cases hb'; exact f2
    | 0, 4, hb, hb' => cases hb; cases hb'; exact f3
    | 1, 0, hb, hb' => cases hb; cases hb'; exact hFR
    | 1, 2, hb, hb' => cases hb; cases hb'; exact r1
    | 1, 3, hb, hb' => cases hb; cases hb'; exact r2
    | 1, 4, hb, hb' => cases hb; cases hb'; exact r3
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne
    | 2, _, _, _ => simp at hro'
    | 3, _, _, _ => simp at hro'
    | 4, _, _, _ => simp at hro'

/-- **At the entry**: no block allocated. -/
theorem at_entry (hpre : CoordFromIterPre rt S σ0 fss rows m0) (hC : Ctx F S [] σ0 m0) :
    At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) entry (fun _ d => Mem rt σ0 m0 [] d) (g0 m0)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hrt, hdf, -⟩ := pre_parts hpre
  refine At2.entry2 (entry_wf hpre hC) (entryGot_words fun l hl i hi =>
    GotSlots.byte hrt.2.2.2.2.1 (by simp [gots] at hl; rcases hl with rfl | rfl | rfl <;> simp [runtimeSyms]) hi)
    (fun r b n hr i hi => ?_) (mem_entry hrt hdf)
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
  rw [entry_regions] at hr'
  match r, hr' with
  | 0, hr => cases hr; exact (frame_ok hC (frame_in hC hi).1 (frame_in hC hi).2).2.2
  | 1, hr => cases hr; exact (out_mine hpre hC hi).not_out hC
  | 2, hr => cases hr; exact (got_mine' hpre (by simp [runtimeSyms]) hi).not_out hC
  | 3, hr => cases hr; exact (got_mine' hpre (by simp [runtimeSyms]) hi).not_out hC
  | 4, hr => cases hr; exact (got_mine' hpre (by simp [runtimeSyms]) hi).not_out hC

end

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
