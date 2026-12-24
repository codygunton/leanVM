module

public import ProverAsm.Bus.X64.Products.LayerVecs.OStep

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`: the entry

`e_at`: the entry state is at the entry cut `cE` (the frame, tree 0's header, `free`'s GOT slot).
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned BlocksLive)
open ProverAsm.Commit.X64.Finish
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev gE (m0 : MachineData) : Nat → BitVec 64 := entryG m0 48 (gotLabs ["free"])

theorem gE_17 : gE m0 17 = rspOf m0 - BitVec.ofNat 64 48 := by
  rw [gE, entryG_low (by decide)]; rfl

theorem gE_5 : gE m0 5 = reg m0 .rdi := by
  rw [gE, entryG_low (by decide)]; exact fixedG_reg m0 48 .rdi

theorem gE_18 : gE m0 18 = gotAddr "free" := by
  unfold gE entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs]⟩]
  rfl

omit [Host] in
theorem cE_rs : cE.rs = baseRs 0 ++ [] := rfl

theorem cE_regions {d : MachineData} :
    (cE.envAt k (gE m0) d).regions = [(rspOf m0 - BitVec.ofNat 64 48, 56), (reg m0 .rdi, 24), (gotAddr "free", 8)] := by
  show [(gE m0 17, 56), (gE m0 5, 24), (gE m0 18, 8)] = _
  rw [gE_17, gE_5, gE_18]

/-- The entry's regions. -/
theorem cE_regOk (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {d : MachineData} (r : Nat) (b : BitVec 64)
    (n : Nat) (h : (cE.envAt k (gE m0) d).regions[r]? = some (b, n)) :
    RegOk σ0 S m0 (Xk (hsOf m0) vs 1) 48 b n := by
  rw [cE_regions] at h
  match r, h with
  | 0, h =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact .inl ⟨rfl, rfl⟩
  | 1, h =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have h0 := hdr_outer m0 (t := 0) (by decide)
    rw [show off (reg m0 .rdi) (24 * 0) = reg m0 .rdi from BitVec.add_zero _] at h0
    exact regOk_hdr hpre h0 (by omega) le_rfl
  | 2, h =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact regOk_got hpre
  | r + 3, h => simp at h

/-- The entry's facts. -/
def PE (rt : Runtime) (σ0 : RtState) (vs : List VecHdr) (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  ∃ σ, Inv rt σ0 vs m0 0 1 σ d

/-- **At the entry.** -/
theorem e_at (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) :
    AtX k σ0 S vs m0 1 cE (PE rt σ0 vs m0) (gE m0) ⟨m0, Host.addrOf k⟩ := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  have hX : ∀ a, Xk (hsOf m0) vs 1 a → ¬scratchRet m0 S a := fun a h => xk_off hpre h
  have hl : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hwG, hnwG, -⟩ := hrt.2.2.2.2.1.1 _ hl
  have h0 := hdr_outer m0 (t := 0) (by decide)
  rw [show off (reg m0 .rdi) (24 * 0) = reg m0 .rdi from BitVec.add_zero _] at h0
  obtain ⟨-, -, -, -, ⟨hnwH, hapH⟩, -⟩ := pre_hdr hpre h0
  have h48 := toNat_sub_ofNat (x := rspOf m0) (n := 48) (by omega)
  have hlo := toNat_sub_ofNat (x := rspOf m0) hS0
  have hwf : (cE.envAt k (gE m0) m0).WFRo := by
    refine ⟨fun r b n hb => ?_, fun r b n hb i hi => ((cE_regOk hpre r b n hb).facts hrt hS hX hi).1,
      fun r r' b b' n n' hr hne hb hb' => ?_⟩
    · rw [cE_regions] at hb
      match r, hb with
      | 0, hb => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); rw [h48]; omega
      | 1, hb => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); exact hnwH
      | 2, hb => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); exact hnwG
      | r + 3, hb => simp at hb
    · have hr0 : r = 0 := by
        have : r < 3 := by have := regions_lt (B := cE.toCut) hb; exact this
        revert hr; rw [show (cE.envAt k (gE m0) m0).roRegions = [1, 2] from rfl]; intro hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        omega
      subst hr0
      rw [cE_regions] at hb hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      match r', hb' with
      | 0, _ => exact absurd rfl hne
      | 1, hb' =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        unfold Apart at hapH; rw [hlo] at hapH; rw [h48]; omega
      | 2, hb' =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        rw [h48]
        by_contra hc
        have hg := fun i hi => hrt.2.2.2.2.2 _ hl i hi
        unfold NoWrap at hnwG
        rcases Nat.lt_or_ge (gotAddr "free").toNat ((rspOf m0).toNat - 48) with hlt | hge
        · have := hg 7 (by decide)
          unfold scratchRet at this
          rw [inRange_iff (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by omega)] at this
          omega
        · have := hg 0 (by decide)
          unfold scratchRet at this
          rw [inRange_iff (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by omega)] at this
          omega
      | r' + 3, hb' => simp at hb'
  refine At2.entry2 hwf (fun w hw i hi => ?_) (fun r b n hb i hi => ((cE_regOk (k := k) (d := m0) hpre r b n hb).facts hrt hS hX hi).2)
    ⟨σ0, hpre.2.1, rtIn_entry hpre _, by simp [blk, vecBlocks]⟩
  simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_singleton] at hw
  subst hw
  show m0.dmem.get? ((cE.envAt k (gE m0) m0).base 2 + BitVec.ofNat 64 (0 + i)) = _
  have hb2 : (cE.envAt k (gE m0) m0).base 2 = gotAddr "free" := by
    rw [Env.base_eq (b := gotAddr "free") (n := 8) (by rw [cE_regions]; rfl)]
  rw [hb2, Nat.zero_add]
  exact ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hrt.2.2.2.2.1 hl hi

end

end

end ProverAsm.Bus.X64.Products.LayerVecs
