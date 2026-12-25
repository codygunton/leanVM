module

public import ProverAsm.Bus.X64.Products.LayerVecs.Free
public import ProverAsm.Bus.X64.Products.LayerVecs.Walks

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`: the inner loop

`h_step`: from `cH t` at inner header `j`, its block given back by `free` when it has a capacity (to
`cC t`), else the next header (`cH t`) or, at the last, the outer test (`cO t`). `c_step`: from `cC t`,
the next header or the outer test.
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned BlocksLive)
open ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64.Finish
open ProverAsm.Bus.X64.Coarsen (df_leaf eq64 sub64 envAt_vars)
open ProverX64V3Clmul.Field.Gf264x3F192Vec3

set_option Elab.async false

@[expose] public section

/-! ## Words and tests -/

theorem gOf_eq [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) : gOf σ env j = env.vars j := by
  simp only [gOf, sv, h]; rfl

theorem cap_test {x : BitVec 64} {b : Bool}
    (h : CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) = b) : (x = 0 ↔ b = true) := by
  rw [eq64] at h
  subst h
  simp

/-- A `Vec`'s block, its capacity not `0`. -/
theorem block_ne {v : VecHdr} {n : Nat} (h : v.cap ≠ 0) : v.block n = [(v.ptr, n * v.cap.toNat)] := by
  unfold VecHdr.block
  split
  · next h0 => exact absurd h0 h
  · rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

/-- **A header's capacity and pointer**, as the glue loads them. -/
theorem hdr_words (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) {kx : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k σ0 S vs m0 kx c P g st) (hc : DirtyF 48 c = true) {r : Nat} {a : BitVec 64} {sz idx n : Nat}
    (hb : (c.envAt k g st.data).regions[r]? = some (a, sz)) (h : (hsOf m0)[idx]? = some (a, n))
    (hkx : kx ≤ idx + 1) {v : VecHdr} (hraw : RawVecAt m0.dmem a v) :
    (c.envAt k g st.data).load r 0 8 = v.cap ∧ (c.envAt k g st.data).load r 8 8 = v.ptr := by
  rw [load_hdr hpre hS hA hc hb h hkx (by decide), load_hdr hpre hS hA hc hb h hkx (by decide)]
  have h0 := hraw.1.2
  have h8 := hraw.2.2
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _, h0, show a + BitVec.ofNat 64 8 = a + 8#64 from rfl, h8]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact ⟨rfl, rfl⟩

/-! ## The inner loop's head -/

/-- **From `cH t`** at inner header `j`. -/
theorem h_step (hp : Placed code k) (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hfree : FreeSpec rt Sr)
    (hSr : Sr + 48 ≤ S) {t j : Nat} (ht : t < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k σ0 S vs m0 (sT m0 t + j + 1) (cH t) (PH rt σ0 vs m0 t j) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', AtX k σ0 S vs m0 (sT m0 t + nT m0 t + 1) (cO t) (PO rt σ0 vs m0 t) g' st') ∨
      (∃ g', AtX k σ0 S vs m0 (sT m0 t + (j + 1) + 1) (cH t) (PH rt σ0 vs m0 t (j + 1)) g' st') ∨
      (∃ g', AtX k σ0 S vs m0 (sT m0 t + j + 1) (cC t) (PC rt σ0 vs m0 t j) g' st')) st := by
  have hS : 48 ≤ S := by omega
  have hrt := pre_rt hpre
  have hX : ∀ a, Xk (hsOf m0) vs (sT m0 t + j + 1) a → ¬scratchRet m0 S a := fun a h => xk_off hpre h
  have co := cutOk ht
  obtain ⟨h0H, -, hlH, hdH, hbH, hbdH, halH, -⟩ := co.got (cH t) (by simp)
  obtain ⟨h0O, -, hlO, -, hbO, hbdO, halO, -⟩ := co.got (cO t) (by simp)
  obtain ⟨-, -, hlC, -, -, hbdC, halC, -⟩ := co.got (cC t) (by simp)
  obtain ⟨hj, h19, h21, h22, h20, σ, hdf, hσ, hl⟩ := hA.p
  have hh := hdr_inner m0 ht hj
  obtain ⟨v, hv, hraw, -⟩ := pre_hdr hpre hh
  have hreg := regOk_H (kx := sT m0 t + j + 1) (d := st.data) hpre hA ht co.hRs hlH hj h19 h20 le_rfl
  have hbI : ((cH t).envAt k g st.data).regions[ir t]? = some (off (pT m0 t) (24 * j), 16) := by
    rw [← h19]; exact regions_rs co.hIr
  obtain ⟨hcap, hptr⟩ := hdr_words hpre hS hA hdH hbI hh (Nat.le_refl _) hraw
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := base17 hA
  obtain ⟨S0, S1, hw, hokO, hokN, hcall, hws0, hws1, hrdi, hrsp, hcvO, hcvN, hcvC⟩ := wH_gen ht
  refine At2.walk hp hA hw ⟨trivial, trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last inner header, no capacity: the outer test
    have hlast := sub1_eq0 (by have := hc.1; simpa only [SBool.eval, Sym.eval, envAt_vars] using this)
    have hc0 : v.cap = 0 := (cap_test (b := true) (by have := hc.2.1; simpa only [SBool.eval, Sym.eval, hcap]
      using this)).mpr rfl
    have hlen : j + 1 = nT m0 t := by omega
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) hws0 rfl
      (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    have hk' : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    let g' := gOf (σO t) ((cH t).envAt k g st.data)
    have e5 : g' 5 = reg m0 .rdi := by
      show gOf (σO t) _ 5 = _; rw [gOf_eq (by unfold σO σNext; split <;> rfl), envAt_vars, h5]
    have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := by
      show gOf (σO t) _ 17 = _; rw [gOf_eq (by unfold σO σNext; split <;> rfl), envAt_vars, h17]
    have e20 : 0 < t → g' 20 = off (reg m0 .rdi) (24 * t) := fun h => by
      show gOf (σO t) _ 20 = _; rw [gOf_eq (by unfold σO σNext; split <;> rfl), envAt_vars, h20 h]
    have e22 : g' 22 = pT m0 t := by
      show gOf (σO t) _ 22 = _; rw [gOf_eq (by unfold σO σNext; split <;> rfl), envAt_vars, h22]
    have e23 : t < 2 → g' 23 = off (reg m0 .rdi) (24 * (t + 1)) := fun h2 => by
      have h1r : (cH t).rs[1]? = some (5, (r1 t).2) := by
        rw [co.hRs, List.getElem?_append_left (by simp [baseRs])]
        unfold baseRs r1; split <;> rfl
      show gOf (σO t) _ 23 = _
      unfold σO σNext
      split
      · show ((cH t).envAt k g st.data).base 1 + _ = _
        rw [base_rs h1r, h5, off, BitVec.ofInt_natCast]
      · omega
    have hfr : Fresh2 m0 st'.data (OutF σ0 S 48 m0 (Xk (hsOf m0) vs (sT m0 t + j + 1))) (cO t) g' (baseRs t).length := by
      by_cases h2 : t < 2
      · obtain ⟨hrp, hlenO, hroO⟩ := co.oFresh h2
        refine fresh_hdr hpre hS (hdr_outer m0 (t := t + 1) (by omega)) ?_ hk' hlenO hrp (by decide) (e23 h2)
          hroO h0O e17 hbO
        show sT m0 t + j + 1 ≤ sT m0 t + nT m0 t + 1 + nT m0 (t + 1) + 1
        omega
      · exact fresh2_none (by rw [co.oLen (by omega)])
    have hA' := nextX (P' := PO rt σ0 vs m0 t) hA hm hpc hokO hcvO hfr
      (hal_cut ht co.oRs halO e5 e20) hbdO ⟨e22, e20, e23, σ, (df_leaf hm).trans hdf,
        RtIn.monoX hσ' fun _ h => Xk_mono (by omega) h,
        by rw [show sT m0 t + nT m0 t = sT m0 t + j + 1 by omega, blk_skip hh hv hc0]; exact hl⟩
    refine .done _ (.inl ⟨g', AtX.mono hpre hS (by omega) hA' hbO ?_ hA'.p⟩)
    exact regOk_O hpre hA' ht co.oRs hlO e20 e23 le_rfl
  · -- an inner header with no capacity, not the last: the next one
    have hlast := sub1_ne0 (by have := hc.1; simpa only [SBool.eval, Sym.eval, envAt_vars] using this)
    have hc0 : v.cap = 0 := (cap_test (b := true) (by have := hc.2.1; simpa only [SBool.eval, Sym.eval, hcap]
      using this)).mpr rfl
    have hj1 : j + 1 < nT m0 t := by omega
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) hws0 rfl
      (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    have hk' : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    let g' := gOf (σN t) ((cH t).envAt k g st.data)
    have e5 : g' 5 = reg m0 .rdi := by
      show gOf (σN t) _ 5 = _; rw [gOf_eq rfl, envAt_vars, h5]
    have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := by
      show gOf (σN t) _ 17 = _; rw [gOf_eq rfl, envAt_vars, h17]
    have e20 : 0 < t → g' 20 = off (reg m0 .rdi) (24 * t) := fun h => by
      show gOf (σN t) _ 20 = _; rw [gOf_eq rfl, envAt_vars, h20 h]
    have e22 : g' 22 = pT m0 t := by
      show gOf (σN t) _ 22 = _; rw [gOf_eq rfl, envAt_vars, h22]
    have e19 : g' 19 = off (pT m0 t) (24 * (j + 1)) := by
      show BinOp.apply .sub .W64 (((cH t).envAt k g st.data).base (ir t) + BitVec.ofInt 64 32) (BitVec.ofNat 64 8) = _
      rw [sub64, base_rs co.hIr, h19, off, off]
      bv_omega
    have e21 : (g' 21).toNat = nT m0 t - (j + 1) := by
      show (BinOp.apply .sub .W64 (g 21) (BitVec.ofNat 64 1)).toNat = _
      rw [sub64, BitVec.toNat_sub, BitVec.toNat_ofNat, h21]
      have := (g 21).isLt
      omega
    have hhj := hdr_inner m0 ht hj1
    have hperm : σ0.live.Perm (blk (hsOf m0) vs (sT m0 t + (j + 1)) ++ σ.live) := by
      rw [show sT m0 t + (j + 1) = sT m0 t + j + 1 from rfl, blk_skip hh hv hc0]; exact hl
    have hfr : Fresh2 m0 st'.data (OutF σ0 S 48 m0 (Xk (hsOf m0) vs (sT m0 t + j + 1))) (cH t) g' (ir t) :=
      fresh_hdr hpre hS hhj (by omega) hk' co.hLen co.hIr (by decide) e19 co.hFresh h0H e17 hbH
    have hA' := nextX (P' := PH rt σ0 vs m0 t (j + 1)) hA hm hpc (co.irLen ▸ hokN) hcvN hfr
      (hal_cut ht co.hRs halH e5 e20) hbdH ⟨hj1, e19, e21, e22, e20, σ, (df_leaf hm).trans hdf,
        RtIn.monoX hσ' fun _ h => Xk_mono (by omega) h, hperm⟩
    refine .done _ (.inr (.inl ⟨g', AtX.mono hpre hS (by omega) hA' hbH ?_ hA'.p⟩))
    exact regOk_H hpre hA' ht co.hRs hlH hj1 e19 e20 le_rfl
  · -- `free` of the inner buffer
    have hc0 : v.cap ≠ 0 := fun h0 => by
      have := (cap_test (b := false) (by have := hc.1; simpa only [SBool.eval, Sym.eval, hcap] using this)).mp h0
      cases this
    have hblk := block_ne (n := 24) hc0
    have hbm : (v.ptr, 24 * v.cap.toNat) ∈ v.block 24 := by rw [hblk]; exact List.mem_singleton_self _
    have hpos : 0 < 24 * v.cap.toNat := by
      have : v.cap.toNat ≠ 0 := fun h => hc0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
      omega
    obtain ⟨hlive, hmap, hnw⟩ := blk_live hpre hh hv hl hbm hpos
    have hXq : ∀ a, InRange v.ptr (24 * v.cap.toNat) a → Xk (hsOf m0) vs (sT m0 t + j + 1) a := fun a h =>
      ⟨_, by rw [blk_succ_of hh hv]; exact List.mem_append_right _ hbm, h⟩
    refine Eventually.mono (free_leaf (P' := PC rt σ0 vs m0 t j) hpre hfree hSr hA hreg hm hpc hcall hws1
      (by rw [co.cRs, List.length_append, co.irLen]; rfl) h0H hcvC hrsp hrdi hptr hσ hdf hlive hmap hnw hXq
      (fun d2 => hal_cut ht co.cRs halC (by simp [gC, sv]; exact h5) fun h => by simp [gC, sv]; exact h20 h)
      hbdC (fun d2 σ1 hσ1 hl1 hdf2 => ⟨hj, by simp [gC, sv]; exact h19, by simp [gC, sv]; exact h21,
        by simp [gC, sv]; exact h22, fun h => by simp [gC, sv]; exact h20 h, σ1, hdf2, hσ1, ?_⟩)) fun st2 h =>
        .inr (.inr ⟨_, h⟩)
    rw [blk_succ_of hh hv, hblk, hl1, List.append_assoc, List.singleton_append]
    exact hl.trans (List.Perm.append_left _ (List.perm_cons_erase hlive))

/-! ## After `free` of an inner buffer -/

/-- **From `cC t`** at inner header `j`. -/
theorem c_step (hp : Placed code k) (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S)
    {t j : Nat} (ht : t < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtX k σ0 S vs m0 (sT m0 t + j + 1) (cC t) (PC rt σ0 vs m0 t j) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', AtX k σ0 S vs m0 (sT m0 t + nT m0 t + 1) (cO t) (PO rt σ0 vs m0 t) g' st') ∨
      (∃ g', AtX k σ0 S vs m0 (sT m0 t + (j + 1) + 1) (cH t) (PH rt σ0 vs m0 t (j + 1)) g' st')) st := by
  have hrt := pre_rt hpre
  have hX : ∀ a, Xk (hsOf m0) vs (sT m0 t + j + 1) a → ¬scratchRet m0 S a := fun a h => xk_off hpre h
  have co := cutOk ht
  obtain ⟨h0H, -, hlH, -, hbH, hbdH, halH, -⟩ := co.got (cH t) (by simp)
  obtain ⟨h0O, -, hlO, -, hbO, hbdO, halO, -⟩ := co.got (cO t) (by simp)
  obtain ⟨-, -, hlC, -, -, -, -, -⟩ := co.got (cC t) (by simp)
  obtain ⟨hj, h19, h21, h22, h20, σ, hdf, hσ, hl⟩ := hA.p
  have hreg := regOk_H (kx := sT m0 t + j + 1) (d := st.data) hpre hA ht co.cRs hlC hj h19 h20 le_rfl
  have h5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := base17 hA
  obtain ⟨S0, hw, hokO, hokN, hws0, hcvO, hcvN⟩ := wC_gen ht
  refine At2.walk hp hA hw ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last inner header: the outer test
    have hlast := sub1_eq0 (by have := hc.1; simpa only [SBool.eval, Sym.eval, envAt_vars] using this)
    have hlen : j + 1 = nT m0 t := by omega
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) hws0 rfl
      (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    have hk' : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    let g' := gOf (σO t) ((cC t).envAt k g st.data)
    have e5 : g' 5 = reg m0 .rdi := by
      show gOf (σO t) _ 5 = _; rw [gOf_eq (by unfold σO σNext; split <;> rfl), envAt_vars, h5]
    have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := by
      show gOf (σO t) _ 17 = _; rw [gOf_eq (by unfold σO σNext; split <;> rfl), envAt_vars, h17]
    have e20 : 0 < t → g' 20 = off (reg m0 .rdi) (24 * t) := fun h => by
      show gOf (σO t) _ 20 = _; rw [gOf_eq (by unfold σO σNext; split <;> rfl), envAt_vars, h20 h]
    have e22 : g' 22 = pT m0 t := by
      show gOf (σO t) _ 22 = _; rw [gOf_eq (by unfold σO σNext; split <;> rfl), envAt_vars, h22]
    have e23 : t < 2 → g' 23 = off (reg m0 .rdi) (24 * (t + 1)) := fun h2 => by
      have h1r : (cC t).rs[1]? = some (5, (r1 t).2) := by
        rw [co.cRs, List.getElem?_append_left (by simp [baseRs])]
        unfold baseRs r1; split <;> rfl
      show gOf (σO t) _ 23 = _
      unfold σO σNext
      split
      · show ((cC t).envAt k g st.data).base 1 + _ = _
        rw [base_rs h1r, h5, off, BitVec.ofInt_natCast]
      · omega
    have hfr : Fresh2 m0 st'.data (OutF σ0 S 48 m0 (Xk (hsOf m0) vs (sT m0 t + j + 1))) (cO t) g' (baseRs t).length := by
      by_cases h2 : t < 2
      · obtain ⟨hrp, hlenO, hroO⟩ := co.oFresh h2
        refine fresh_hdr hpre hS (hdr_outer m0 (t := t + 1) (by omega)) ?_ hk' hlenO hrp (by decide) (e23 h2)
          hroO h0O e17 hbO
        show sT m0 t + j + 1 ≤ sT m0 t + nT m0 t + 1 + nT m0 (t + 1) + 1
        omega
      · exact fresh2_none (by rw [co.oLen (by omega)])
    have hA' := nextX (P' := PO rt σ0 vs m0 t) hA hm hpc hokO hcvO hfr
      (hal_cut ht co.oRs halO e5 e20) hbdO ⟨e22, e20, e23, σ, (df_leaf hm).trans hdf,
        RtIn.monoX hσ' fun _ h => Xk_mono (by omega) h, by rw [← hlen]; exact hl⟩
    refine .done _ (.inl ⟨g', AtX.mono hpre hS (by omega) hA' hbO ?_ hA'.p⟩)
    exact regOk_O hpre hA' ht co.oRs hlO e20 e23 le_rfl
  · -- the next inner header
    have hlast := sub1_ne0 (by have := hc.1; simpa only [SBool.eval, Sym.eval, envAt_vars] using this)
    have hj1 : j + 1 < nT m0 t := by omega
    have hσ' := rtIn_leaf hrt hS hX hA hreg hm (lim := []) hws0 rfl
      (fun _ _ _ _ h => by obtain ⟨_, hq, _⟩ := h; cases hq) hσ
    have hk' : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    let g' := gOf (σN t) ((cC t).envAt k g st.data)
    have e5 : g' 5 = reg m0 .rdi := by
      show gOf (σN t) _ 5 = _; rw [gOf_eq rfl, envAt_vars, h5]
    have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := by
      show gOf (σN t) _ 17 = _; rw [gOf_eq rfl, envAt_vars, h17]
    have e20 : 0 < t → g' 20 = off (reg m0 .rdi) (24 * t) := fun h => by
      show gOf (σN t) _ 20 = _; rw [gOf_eq rfl, envAt_vars, h20 h]
    have e22 : g' 22 = pT m0 t := by
      show gOf (σN t) _ 22 = _; rw [gOf_eq rfl, envAt_vars, h22]
    have e19 : g' 19 = off (pT m0 t) (24 * (j + 1)) := by
      show BinOp.apply .sub .W64 (((cC t).envAt k g st.data).base (ir t) + BitVec.ofInt 64 32) (BitVec.ofNat 64 8) = _
      rw [sub64, base_rs co.cIr, h19, off, off]
      bv_omega
    have e21 : (g' 21).toNat = nT m0 t - (j + 1) := by
      show (BinOp.apply .sub .W64 (g 21) (BitVec.ofNat 64 1)).toNat = _
      rw [sub64, BitVec.toNat_sub, BitVec.toNat_ofNat, h21]
      have := (g 21).isLt
      omega
    have hhj := hdr_inner m0 ht hj1
    have hfr : Fresh2 m0 st'.data (OutF σ0 S 48 m0 (Xk (hsOf m0) vs (sT m0 t + j + 1))) (cH t) g' (ir t) :=
      fresh_hdr hpre hS hhj (by omega) hk' co.hLen co.hIr (by decide) e19 co.hFresh h0H e17 hbH
    have hA' := nextX (P' := PH rt σ0 vs m0 t (j + 1)) hA hm hpc (co.irLen ▸ hokN) hcvN hfr
      (hal_cut ht co.hRs halH e5 e20) hbdH ⟨hj1, e19, e21, e22, e20, σ, (df_leaf hm).trans hdf,
        RtIn.monoX hσ' fun _ h => Xk_mono (by omega) h, hl⟩
    refine .done _ (.inr ⟨g', AtX.mono hpre hS (by omega) hA' hbH ?_ hA'.p⟩)
    exact regOk_H hpre hA' ht co.hRs hlH hj1 e19 e20 le_rfl

end

end

end ProverAsm.Bus.X64.Products.LayerVecs
