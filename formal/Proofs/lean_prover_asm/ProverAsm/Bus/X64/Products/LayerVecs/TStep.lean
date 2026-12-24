module

public import ProverAsm.Bus.X64.Products.LayerVecs.Entry

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`: a tree's start

From a tree's start (the entry `cE` for tree 0, `cT t` for trees 1 and 2) the glue loads the outer
pointer and length: an empty tree goes to its outer test `cO t` (`start_O`), else to its first inner
header `cH t` (`start_H`). `e_step`, `t_step`: the walks.
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned BlocksLive)
open ProverAsm.Statement.RawVec
open ProverAsm.Commit.X64.Finish
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (df_leaf eq64 sub64 add64 and64 envAt_vars)
open ProverX64V3Clmul.Field.Gf264x3F192Vec3

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {vs : List VecHdr} {m0 : MachineData}

/-- What a tree's start gives its leaves. -/
structure StartOk (rt : Runtime) (S : Nat) (σ0 : RtState) (vs : List VecHdr) (m0 : MachineData) (t : Nat)
    (A : Cut2) (k : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  ht : t < 3
  rs : A.rs = baseRs t ++ []
  h5 : g 5 = reg m0 .rdi
  h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48
  h20 : 0 < t → g 20 = off (reg m0 .rdi) (24 * t)
  ptr : (A.envAt k g st.data).load (hr t) 8 8 = pT m0 t
  len : (A.envAt k g st.data).load (hr t) 16 8 = BitVec.ofNat 64 (nT m0 t)
  reg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
    RegOk σ0 S m0 (Xk (hsOf m0) vs (sT m0 t + 1)) 48 b n
  inv : ∃ σ, Inv rt σ0 vs m0 (sT m0 t) (sT m0 t + 1) σ st.data

/-- **An empty tree**: its outer test. -/
theorem start_O (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) {t : Nat} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtX k σ0 S vs m0 (sT m0 t + 1) A P g st) (so : StartOk rt S σ0 vs m0 t A k g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cO t).i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 (σSO t) A (cO t) (baseRs t).length Sy lim = true)
    (hcv : (A.dirty ++ lim).all (covered (σSO t) [] A (cO t)) = true) (hws : writesWithin Sy lim = true)
    (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 48)) = true)
    (hlim' : lim.all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) (hrs0 : A.rs[0]? = some (17, 56))
    (hn0 : nT m0 t = 0) :
    ∃ g', AtX k σ0 S vs m0 (sT m0 t + nT m0 t + 1) (cO t) (PO rt σ0 vs m0 t) g' st' := by
  have ht := so.ht
  have hrt := pre_rt hpre
  have hX : ∀ a, Xk (hsOf m0) vs (sT m0 t + 1) a → ¬scratchRet m0 S a := fun a h => xk_off hpre h
  have co := cutOk ht
  obtain ⟨h0O, -, hlO, -, hbO, hbdO, halO, -⟩ := co.got (cO t) (by simp)
  obtain ⟨σ, hdf, hσ, hl⟩ := so.inv
  have hσ' := rtIn_leaf hrt hS hX hA so.reg hm hws hlim' (got_not_frame hrt hS hA hrs0 hlim) hσ
  have hk' : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  let g' := gOf (σSO t) (A.envAt k g st.data)
  have hlk : ∀ j, j ≠ 22 → j ≠ 23 → (σSO t).lookup j = none := fun j h1 h2 => by
    have e1 : (j == 22) = false := by simpa using h1
    have e2 : (j == 23) = false := by simpa using h2
    unfold σSO σNext; split <;> simp only [List.lookup, e1, e2]
  have e5 : g' 5 = reg m0 .rdi := by
    show gOf _ _ 5 = _; rw [gOf_eq (hlk 5 (by decide) (by decide)), envAt_vars, so.h5]
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := by
    show gOf _ _ 17 = _; rw [gOf_eq (hlk 17 (by decide) (by decide)), envAt_vars, so.h17]
  have e20 : 0 < t → g' 20 = off (reg m0 .rdi) (24 * t) := fun h => by
    show gOf _ _ 20 = _; rw [gOf_eq (hlk 20 (by decide) (by decide)), envAt_vars, so.h20 h]
  have e22 : g' 22 = pT m0 t := so.ptr
  have e23 : t < 2 → g' 23 = off (reg m0 .rdi) (24 * (t + 1)) := fun h2 => by
    have h1r : A.rs[1]? = some (5, (r1 t).2) := by
      rw [so.rs, List.getElem?_append_left (by simp [baseRs])]
      unfold baseRs r1; split <;> rfl
    show gOf (σSO t) _ 23 = _
    unfold σSO σNext
    split
    · show (A.envAt k g st.data).base 1 + _ = _
      rw [base_rs h1r, so.h5, off, BitVec.ofInt_natCast]
    · omega
  have hfr : Fresh2 m0 st'.data (OutF σ0 S 48 m0 (Xk (hsOf m0) vs (sT m0 t + 1))) (cO t) g' (baseRs t).length := by
    by_cases h2 : t < 2
    · obtain ⟨hrp, hlenO, hroO⟩ := co.oFresh h2
      refine fresh_hdr hpre hS (hdr_outer m0 (t := t + 1) (by omega)) ?_ hk' hlenO hrp (by decide) (e23 h2)
        hroO h0O e17 hbO
      show sT m0 t + 1 ≤ sT m0 t + nT m0 t + 1 + nT m0 (t + 1) + 1
      omega
    · exact fresh2_none (by rw [co.oLen (by omega)])
  have hA' := nextX (P' := PO rt σ0 vs m0 t) hA hm hpc hok hcv hfr
    (hal_cut ht co.oRs halO e5 e20) hbdO ⟨e22, e20, e23, σ, (df_leaf hm).trans hdf,
      RtIn.monoX hσ' fun _ h => Xk_mono (by omega) h, by rw [hn0, Nat.add_zero]; exact hl⟩
  refine ⟨g', AtX.mono hpre hS (by omega) hA' hbO ?_ hA'.p⟩
  exact regOk_O hpre hA' ht co.oRs hlO e20 e23 le_rfl

/-- **A tree with headers**: its first inner header. -/
theorem start_H (hpre : DropVecsPre rt S σ0 layerVecsHdrs vs m0) (hS : 48 ≤ S) {t : Nat} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState}
    (hA : AtX k σ0 S vs m0 (sT m0 t + 1) A P g st) (so : StartOk rt S σ0 vs m0 t A k g st)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (cH t).i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 (σS (hr t)) A (cH t) (ir t) Sy lim = true)
    (hcv : (A.dirty ++ lim).all (covered (σS (hr t)) [] A (cH t)) = true) (hws : writesWithin Sy lim = true)
    (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ 48)) = true)
    (hlim' : lim.all (fun q => decide (q.2.2 ≤ sizeAt A.toCut q.1)) = true) (hrs0 : A.rs[0]? = some (17, 56))
    (hn0 : nT m0 t ≠ 0) :
    ∃ g', AtX k σ0 S vs m0 (sT m0 t + 0 + 1) (cH t) (PH rt σ0 vs m0 t 0) g' st' := by
  have ht := so.ht
  have hrt := pre_rt hpre
  have hX : ∀ a, Xk (hsOf m0) vs (sT m0 t + 1) a → ¬scratchRet m0 S a := fun a h => xk_off hpre h
  have co := cutOk ht
  obtain ⟨h0H, -, hlH, -, hbH, hbdH, halH, -⟩ := co.got (cH t) (by simp)
  obtain ⟨σ, hdf, hσ, hl⟩ := so.inv
  have hσ' := rtIn_leaf hrt hS hX hA so.reg hm hws hlim' (got_not_frame hrt hS hA hrs0 hlim) hσ
  have hk' : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  let g' := gOf (σS (hr t)) (A.envAt k g st.data)
  have e5 : g' 5 = reg m0 .rdi := by show gOf _ _ 5 = _; rw [gOf_eq rfl, envAt_vars, so.h5]
  have e17 : g' 17 = rspOf m0 - BitVec.ofNat 64 48 := by show gOf _ _ 17 = _; rw [gOf_eq rfl, envAt_vars, so.h17]
  have e20 : 0 < t → g' 20 = off (reg m0 .rdi) (24 * t) := fun h => by
    show gOf _ _ 20 = _; rw [gOf_eq rfl, envAt_vars, so.h20 h]
  have e22 : g' 22 = pT m0 t := so.ptr
  have e19 : g' 19 = off (pT m0 t) (24 * 0) := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 ((A.envAt k g st.data).load (hr t) 8 8) (BitVec.ofNat 64 8))
      (BitVec.ofNat 64 8) = _
    rw [sub64, add64, so.ptr, off]
    bv_omega
  have e21 : (g' 21).toNat = nT m0 t - 0 := by
    show ((A.envAt k g st.data).load (hr t) 16 8).toNat = _
    have hlt : nT m0 t < 2 ^ 64 := wordOf8_lt _ _
    rw [so.len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Nat.sub_zero]
  have hj : 0 < nT m0 t := Nat.pos_of_ne_zero hn0
  have hh0 := hdr_inner m0 ht hj
  have hfr : Fresh2 m0 st'.data (OutF σ0 S 48 m0 (Xk (hsOf m0) vs (sT m0 t + 1))) (cH t) g' (ir t) :=
    fresh_hdr hpre hS hh0 (by omega) hk' co.hLen co.hIr (by decide) e19 co.hFresh h0H e17 hbH
  have hA' := nextX (P' := PH rt σ0 vs m0 t 0) hA hm hpc hok hcv hfr
    (hal_cut ht co.hRs halH e5 e20) hbdH ⟨hj, e19, e21, e22, e20, σ, (df_leaf hm).trans hdf, hσ', hl⟩
  exact ⟨g', hA'⟩

end

end

end ProverAsm.Bus.X64.Products.LayerVecs
