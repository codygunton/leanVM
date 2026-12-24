module

public import ProverAsm.Bus.X64.Products.LayerVecs.HStep

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`: the outer buffers and the return

`o_step`: from `cO t`, `t < 2`, the outer buffer given back by `free` when it has a capacity, to the
next tree's start `cT (t + 1)`. `o2_step`: from `cO 2`, the return, or the tail call of `free` on the
last outer buffer: `DropVecsPost` (`Done`).
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned BlocksLive)
open ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64.Finish
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (df_leaf eq64 sub64 envAt_vars)
open ProverX64V3Clmul.Field.Gf264x3F192Vec3

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

/-- The glue's return. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (vs : List VecHdr) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ DropVecsPost rt S σ0 layerVecsHdrs vs m0 st.data

/-- Tree `t`'s header, region `hr t` of a cut of tree `t`. -/
theorem hr_region {t : Nat} (ht : t < 3) {c : Cut2} {X : List (Nat × Nat)} (hrs : c.rs = baseRs t ++ X)
    {g : Nat → BitVec 64} {d : MachineData} (h5 : g 5 = reg m0 .rdi)
    (h20 : 0 < t → g 20 = off (reg m0 .rdi) (24 * t)) :
    ∃ sz, (c.envAt k g d).regions[hr t]? = some (off (reg m0 .rdi) (24 * t), sz) := by
  by_cases h0 : t = 0
  · subst h0
    refine ⟨24, ?_⟩
    have : c.rs[1]? = some (5, 24) := by rw [hrs]; rfl
    rw [show hr 0 = 1 from rfl, show (c.envAt k g d).regions = c.regions g from rfl, regions_rs this, h5]
    exact congrArg some (Prod.ext (BitVec.add_zero _).symm rfl)
  · have h0' : 0 < t := Nat.pos_of_ne_zero h0
    refine ⟨24, ?_⟩
    have : c.rs[3]? = some (20, 24) := by
      rw [hrs, List.getElem?_append_left (by simp [baseRs, h0]), (cutOk ht).base3 h0']
    rw [show hr t = 3 by simp [hr, h0], show (c.envAt k g d).regions = c.regions g from rfl, regions_rs this,
      h20 h0']

/-- The runtime's return at a state with the frame popped. -/
theorem post_of (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) {kx : Nat} {σ : RtState} {m1 : MachineData}
    (hsv : Saved m0 m1)
    (hso : SameOutside m0.dmem m1.dmem (fun a =>
      scratch m0 S a ∨ OutF σ0 S 48 m0 (Xk (hsOf m0) vs kx) a ∨ Unm m0 a))
    (hrt : RtIn rt σ0 m0 (Xk (hsOf m0) vs kx) σ m1) :
    RtPost rt S σ0 σ (InRegions (vecBlocks (hsOf m0) vs)) m0 m1 := by
  have hX : ∀ a, Xk (hsOf m0) vs kx a → InRegions (vecBlocks (hsOf m0) vs) a :=
    fun a ⟨r, hr, h⟩ => ⟨r, blk_vec _ _ _ hr, h⟩
  refine ⟨hsv, hrt.1, hrt.2.1, hso.mono fun a h => ?_, fun a h => ?_, hrt.2.2.1⟩
  · rcases h with h | h | h
    · exact .inr (.inl h)
    · rcases out_scratch (pre_rt hpre) h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl (hX a h)))
    · exact .inr (.inr (.inr h))
  · rcases hrt.2.2.2 a h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (hX a h))

/-- The frame's ranges, the outer memory, where the entry had no data memory. -/
theorem so_of (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) {kx : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {d : MachineData}
    (hA : AtX k σ0 S vs m0 kx c P g st) (hrs : c.rs[0]? = some (17, 56)) {l : List (Nat × Nat × Nat)}
    (hl : l.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 48)) = true)
    (h : SameOutside m0.dmem d.dmem (fun q => InLim (c.envAt k g st.data) l q ∨ False ∨
      OutF σ0 S 48 m0 (Xk (hsOf m0) vs kx) q ∨ Unm m0 q)) :
    SameOutside m0.dmem d.dmem (fun a => scratch m0 S a ∨ OutF σ0 S 48 m0 (Xk (hsOf m0) vs kx) a ∨ Unm m0 a) :=
  h.mono fun a h => by
    rcases h with h | h | h | h
    · exact .inl (inLim_scratch (pre_rt hpre) hS hA hrs hl h)
    · exact h.elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-! ## The outer test -/

/-- **From `cO t`**, `t < 2`. -/
theorem o_step (hp : Placed code k) (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hfree : FreeSpec rt Sr)
    (hSr : Sr + 48 ≤ S) {t : Nat} (ht : t < 2) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k σ0 S vs m0 (sT m0 t + nT m0 t + 1) (cO t) (PO rt σ0 vs m0 t) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      ∃ g', AtX k σ0 S vs m0 (sT m0 (t + 1) + 1) (cT (t + 1)) (PT rt σ0 vs m0 (t + 1)) g' st') st := by
  have hS : 48 ≤ S := by omega
  have ht3 : t < 3 := by omega
  have hrt := pre_rt hpre
  have hX : ∀ a, Xk (hsOf m0) vs (sT m0 t + nT m0 t + 1) a → ¬scratchRet m0 S a := fun a h => xk_off hpre h
  have co := cutOk ht3
  have co1 := cutOk (t := t + 1) (by omega)
  obtain ⟨h0O, -, hlO, hdO, -, -, -, -⟩ := co.got (cO t) (by simp)
  obtain ⟨h22, h20, h23, σ, hdf, hσ, hl⟩ := hA.p
  have h23' := h23 ht
  have hh := hdr_outer m0 ht3
  obtain ⟨v, hv, hraw, -⟩ := pre_hdr hpre hh
  have hreg := regOk_O (kx := sT m0 t + nT m0 t + 1) (d := st.data) hpre hA ht3 co.oRs hlO h20 h23 le_rfl
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  obtain ⟨sz, hbR⟩ := hr_region (k := k) (d := st.data) ht3 co.oRs h5 h20
  obtain ⟨hcap, hptr⟩ := hdr_words hpre hS hA hdO hbR hh (Nat.le_refl _) hraw
  have hpv : pT m0 t = v.ptr := by
    have := hraw.2.2
    rw [pT, ← off_off', show off (off (reg m0 .rdi) (24 * t)) 8 = off (reg m0 .rdi) (24 * t) + 8#64 from rfl, this,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hT1rs : (cT (t + 1)).rs = baseRs (t + 1) ++ [] := (List.append_nil _).symm
  have hlT : (cT (t + 1)).S.labels.lookup (gotLabel "free") = some 2 := rfl
  have halT : (cT (t + 1)).aliases = hdrAl (t + 1) := rfl
  obtain ⟨S0, S1, hw, hokT, hcall, hws0, hws1, hrdi, hrsp, hcvT, hcvC⟩ := wO_gen ht
  have hret : (cO t).ret = (cT (t + 1)).i := by
    show (if t < 2 then 30 + 24 * t else 0) = 6 + 24 * (t + 1)
    split
    · omega
    · omega
  refine At2.walk hp hA hw ⟨trivial, by simp only [Stop.RetOk]; rw [← hret]; rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no capacity: the next tree
    have hc0 : v.cap = 0 := (cap_test (b := true) (by have := hc.1; simpa only [SBool.eval, Sym.eval, hcap]
      using this)).mpr rfl
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) hws0 rfl
      (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    let g' := gOf σT ((cO t).envAt k g st.data)
    have e5 : g' 5 = reg m0 .rdi := by show gOf σT _ 5 = _; rw [gOf_eq rfl, envAt_vars, h5]
    have e20 : g' 20 = off (reg m0 .rdi) (24 * (t + 1)) := by
      show (Sym.var 23).eval _ = _; rw [Sym.eval, envAt_vars, h23']
    have hA' := nextX (P' := PT rt σ0 vs m0 (t + 1)) hA hm hpc hokT hcvT (fresh2_none (by rfl))
      (hal_cut (by omega) hT1rs halT e5 fun _ => e20) rfl ⟨e20, σ, (df_leaf hm).trans hdf,
        RtIn.monoX hσ' fun _ h => Xk_mono (by simp only [sT]; omega) h,
        by rw [show sT m0 (t + 1) = sT m0 t + nT m0 t + 1 from rfl, blk_skip hh hv hc0]; exact hl⟩
    refine .done _ ⟨g', AtX.mono hpre hS (by simp only [sT]; omega) hA' rfl ?_ hA'.p⟩
    exact regOk_T hpre hA' (by omega) hT1rs hlT (fun _ => e20) le_rfl
  · -- `free` of the outer buffer
    have hc0 : v.cap ≠ 0 := fun h0 => by
      have := (cap_test (b := false) (by have := hc.1; simpa only [SBool.eval, Sym.eval, hcap] using this)).mp h0
      cases this
    have hblk := block_ne (n := 24) hc0
    have hbm : (v.ptr, 24 * v.cap.toNat) ∈ v.block 24 := by rw [hblk]; exact List.mem_singleton_self _
    have hpos : 0 < 24 * v.cap.toNat := by
      have : v.cap.toNat ≠ 0 := fun h => hc0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      omega
    obtain ⟨hlive, hmap, hnw⟩ := blk_live hpre hh hv hl hbm hpos
    have hXq : ∀ a, InRange v.ptr (24 * v.cap.toNat) a → Xk (hsOf m0) vs (sT m0 t + nT m0 t + 1) a := fun a h =>
      ⟨_, by rw [blk_succ_of hh hv]; exact List.mem_append_right _ hbm, h⟩
    have e5 : ∀ d2, gC σT [] [] ((cO t).envAt k g st.data) d2 5 = reg m0 .rdi := fun d2 => by
      simp [gC, sv, σT]; exact h5
    have e20 : ∀ d2, gC σT [] [] ((cO t).envAt k g st.data) d2 20 = off (reg m0 .rdi) (24 * (t + 1)) := fun d2 => by
      simp [gC, sv, σT]; exact h23'
    have hA' := free_leaf (P' := PT rt σ0 vs m0 (t + 1)) hpre hfree hSr hA hreg hm hpc hcall hws1 (by rfl) h0O
      hcvC hrsp hrdi (by rw [Sym.eval, envAt_vars, h22, hpv]) hσ hdf hlive hmap hnw hXq
      (fun d2 => hal_cut (by omega) hT1rs halT (e5 d2) fun _ => e20 d2) rfl
      (fun d2 σ1 hσ1 hl1 hdf2 => ⟨e20 d2, σ1, hdf2, RtIn.monoX hσ1 fun _ h => Xk_mono (by simp only [sT]; omega) h, by
        rw [show sT m0 (t + 1) = sT m0 t + nT m0 t + 1 from rfl, blk_succ_of hh hv, hblk, hl1, List.append_assoc,
          List.singleton_append]
        exact hl.trans (List.Perm.append_left _ (List.perm_cons_erase hlive))⟩)
    refine Eventually.mono hA' fun st2 h => ⟨_, AtX.mono hpre hS (by simp only [sT]; omega) h rfl ?_ h.p⟩
    exact regOk_T hpre h (by omega) hT1rs hlT (fun _ => e20 st2.data) le_rfl

end

end

end ProverAsm.Bus.X64.Products.LayerVecs
