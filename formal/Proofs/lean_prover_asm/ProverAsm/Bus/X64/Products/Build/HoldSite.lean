module

public import ProverAsm.Bus.X64.Products.Build.Hold
public import ProverAsm.Bus.X64.Products.Kit.PathSite
public import ProverAsm.Bus.X64.Products.Kit.Lone
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Runtime.OpenSat
import ProverAsm.Heavy

/-!
# A tree's levels: the stretch over a dispatch

- `Hold.twin`: over writes to the frame, and to `IN_TASK`.
- `Hold.site`: over a dispatch by the pool. `Hold.lone`: over the trampoline's call by the one thread. The claims write the block `b`, which the stretch does not hold.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Runtime.X64.DispSite

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {lines lines1 : Nat → BitVec 64 × Nat} {own hold : List (BitVec 64 × Nat)} {L L1 : List (Nat × Nat)} {d0 : DataMem} {f f' k : Nat} {m m' s u : MachineData} {st : MachineState} {C : SiteC} {b : BitVec 64 × Nat} {vt : Label}

local notation "Hold'" => Hold rt S σ T pool wp tb cell sc blocks rw W m0 L
local notation "it" => tb + addrOf inTaskDtpoffLabel

/-- **The stretch over writes to the frame.** -/
theorem Hold.twin (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (P : Hold' hold d0 lines f own σ' m) (hk : KeptAt rt S σ T pool wp tb cell sc f' blocks W m0 σ' lines own m') (hb : reg m' .rbp = reg m .rbp)
    (hf : FrSame m0 L1 m.dmem m'.dmem) (hL : within L1 L = true) (hs : ∀ q, ¬ scratchRet m0 S q → m'.dmem.get? q = m.dmem.get? q) : Hold' hold d0 lines f' own σ' m' :=
  ⟨hk, hb.trans P.rbp, P.frame.into hf hL, P.sub, P.same.trans fun b hb q hq ↦ hs q (P.kept.own_stk H (P.sub b hb) hq), fun q hq ↦ (hs q fun hx ↦ H.stk_blocks hx (inl_reg hq)).trans (P.written q hq)⟩

/-- **The stretch after a dispatch.** `m` is the state before the store that sets `IN_TASK`, `s` the one at the site's start, `st` the site's end and `u` the state after the clear. The claims write the block `b`. -/
theorem Hold.site (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (P : Hold' hold d0 lines (depth m0) own σ' m)
    (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 C.vt) (hC : C.Ok) (hT : 2 ≤ T) (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hN : C.N = 3072) (hbp : (Reg64.rbp, RV.kept) ∈ C.regs)
    (hs : TaskStep it m s) (hsr : reg s .rbp = reg m .rbp) {J : BitVec 64 → Prop} {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    {Wr : BitVec 64 → Prop} (E : SiteTo C k rt T pool wp cell { sc with lines := lines } (gf m0 0) Sd lines σ' J End Wr s σ1 lines1 st) (hu : TaskStep it st.data u)
    (hz : WordAt u.dmem it 1 0) (hsp : rspOf u = rspOf st.data) (hdf : u.df = false) (hur : reg u .rbp = reg st.data .rbp)
    (hb : b ∈ own) (hn : b ∉ hold) (hW : ∀ q, Wr q → InRange b.1 b.2 q) (hL : within (siteRanges C) L = true) :
    Hold' hold d0 lines1 (depth m0) own σ1 u ∧ FrSame m0 (siteRanges C) m.dmem u.dmem ∧ ∀ b' ∈ own, b' ≠ b → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q := by
  have hd := H.depth
  have hr := H.rsp
  obtain ⟨k1, hsame⟩ := P.kept.site H V hC hT hS hN hs E hu hz hsp hdf fun q hq ↦ .inr (.inr ⟨b, hb, hW q hq⟩)
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have frame_stk : ∀ q, FrW C (gf m0 0) q → scratchRet m0 S q := fun q hq ↦ by
    have hx := frW_frame hC hq
    rw [hN, inRange_iff (by omega), hg] at hx
    exact H.stkR.mpr (by omega)
  have f1 : FrSame m0 (siteRanges C) m.dmem u.dmem := fun i hi hr' ↦ by
    have hv : (gf m0 i).toNat = (rspOf m0).toNat - depth m0 + i := H.gf_nat (by omega)
    refine hsame _ fun hx ↦ ?_
    rcases hx with hx | hx | ⟨x, hx, hin⟩
    · exact P.kept.stk_keep_disp H hS (by omega) (by omega) hx
    · exact P.kept.own_stk H hb (hW _ hx) (H.slot_stk (by omega))
    · have h2 : x.1 + x.2 ≤ C.N := (hC.frW x hx).1
      have e : (gf m0 0 + BitVec.ofNat 64 x.1).toNat = (gf m0 0).toNat + x.1 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e]; omega), e, hv, hg] at hin
      have := hr' _ (List.mem_map_of_mem hx)
      simp only at this
      omega
  have keep : ∀ b' ∈ own, b' ≠ b → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q := fun b' hb' hne q hq ↦ hsame q fun hx ↦ by
    rcases hx with hx | hx | hx
    · exact P.kept.own_keep_disp H hS hb' hq hx
    · exact hne (own_eq P.kept hb' hb hq (hW q hx))
    · exact P.kept.own_stk H hb' hq (frame_stk q hx)
  refine ⟨⟨k1, (hur.trans ((E.regs _ hbp).trans hsr)).trans P.rbp, P.frame.into f1 hL, P.sub, P.same.trans fun b' hb' q hq ↦ keep b' (P.sub b' hb') (fun e ↦ hn (e ▸ hb')) q hq, fun q hq ↦ (hsame q fun hx ↦ ?_).trans (P.written q hq)⟩, f1, keep⟩
  rcases hx with hx | hx | hx
  · exact rw_keep_disp H P.kept hS hq hx
  · exact P.kept.own_rw H hb (hW q hx) hq
  · exact H.stk_blocks (frame_stk q hx) (inl_reg hq)

set_option maxHeartbeats 1000000 in
/-- **The stretch over a trampoline's call by the one thread.** `m` is the twin of the state `st` at the call; the claims write the block `b`. -/
theorem Hold.lone (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (P : Hold' hold d0 lines (depth m0 + 8) own σ' m)
    (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 vt) (hT : T = 1) (hS : Sd + 3184 ≤ S) (tw : Twin it st.data m) (h1 : (st.data.dmem.get? it).isSome) {job : Job} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {eff : Claim → DataMem → DataMem} (hsp : JobSpecTo (fun _ ↦ False) rt Sd T sc.tbs sc.off job cell Inv J (fun _ _ ↦ True) eff Eq (fun _ ↦ [])) (hpc : st.pc = job.entry) (hdi : reg st.data .rdi = job.data)
    (hsi : (reg st.data .rsi).toNat = 0) (hdx : (reg st.data .rdx).toNat = job.tasks) (h0' : 0 < job.tasks) (hInv : Inv st.data.dmem) (hJ : ∀ q, J q → ¬ scratchRet m Sd q ∧ OffRt σ' T sc.tbs sc.off lines q) {Wr : BitVec 64 → Prop}
    (hW : SameOutside st.data.dmem (eff ⟨0, job.tasks, 0⟩ st.data.dmem) Wr) (hb : b ∈ own) (hn : b ∉ hold) (hWb : ∀ q, Wr q → InRange b.1 b.2 q) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ (st'.data.dmem.get? it).isSome ∧
      (∀ q, Mine S rw own m0 q → ¬ scratch m Sd q → st'.data.dmem.get? q = (eff ⟨0, job.tasks, 0⟩ st.data.dmem).get? q) ∧
      ∃ σ1 l1', ∀ u, Twin it st'.data u → Hold' hold d0 l1' (depth m0) own σ1 u ∧ FrSame m0 [] m.dmem u.dmem ∧ ∀ b' ∈ own, b' ≠ b → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q) st := by
  have hd := H.depth
  have hr := H.rsp
  have hS' : Sd + (depth m0 + 8) ≤ S := by omega
  refine (P.kept.lone H V hT hS tw h1 hsp hpc hdi hsi hdx h0' hInv hJ hW fun q hq ↦ .inr (.inr ⟨b, hb, hWb q hq⟩)).mono fun st' ⟨e1, e2, e3, e4, σ1, l1', e5⟩ ↦
    ⟨e1, e2, e3, fun q hq hs ↦ e4 q hs (P.kept.mine H (by omega) hq).2.1, σ1, l1', fun u hu ↦ ?_⟩
  obtain ⟨k1, hsame⟩ := e5 u hu
  have f1 : FrSame m0 [] m.dmem u.dmem := fun i hi _ ↦ by
    have hv : (gf m0 i).toNat = (rspOf m0).toNat - depth m0 + i := H.gf_nat (by omega)
    refine hsame _ fun hx ↦ hx.elim (fun hx ↦ P.kept.stk_keep_disp H hS' (by omega) (by omega) hx) fun hx ↦ P.kept.own_stk H hb (hWb _ hx) (H.slot_stk (by omega))
  have keep : ∀ b' ∈ own, b' ≠ b → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q := fun b' hb' hne q hq ↦ hsame q fun hx ↦
    hx.elim (P.kept.own_keep_disp H hS' hb' hq) fun hx ↦ hne (own_eq P.kept hb' hb hq (hWb q hx))
  refine ⟨⟨k1, ?_, P.frame.into f1 (by unfold within; rfl), P.sub, P.same.trans fun b' hb' q hq ↦ keep b' (P.sub b' hb') (fun e ↦ hn (e ▸ hb')) q hq, fun q hq ↦ (hsame q fun hx ↦ ?_).trans (P.written q hq)⟩, f1, keep⟩
  · exact ((hu.regs _).trans ((e2 .rbp rfl).trans (tw.regs _).symm)).trans P.rbp
  · exact hx.elim (rw_keep_disp H P.kept hS' hq) fun hx ↦ P.kept.own_rw H hb (hWb q hx) hq

end

end ProverAsm.Bus.X64.Products.Build

#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.site
#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.lone
