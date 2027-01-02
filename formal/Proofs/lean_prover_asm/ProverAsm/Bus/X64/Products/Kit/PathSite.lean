module

public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Kit.Site
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Heavy

/-!
# A dispatch inlined in a stretch

`Path.site`: the stretch goes on after a dispatch (`SiteTo`) whose claims write one block that the stretch does not hold: the frame is as before but for the words that the site writes, and the blocks `hold`, the
transcript, RBP and R13 are as they were.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products.RowText ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Runtime.X64.DispSite
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- The frame's ranges that the site writes. -/
@[expose] public def siteRanges (C : SiteC) : List (Nat × Nat) := C.frW.map fun s ↦ (s.1, s.1 + s.2)

public section

variable [Host] {rt : Runtime} {k S Sd : Nat} {σ σ' σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 m s u : MachineData}
  {ps : BitVec 64} {t : PsArgs} {L : List (Nat × Nat)} {hold : List (BitVec 64 × Nat)} {h0 : MachineData} {lines lines1 : Nat → BitVec 64 × Nat} {l1 l2 : List (BitVec 64 × Nat)} {pv : VecHdr}
  {sp : Sponge} {bytes : List UInt8} {st : MachineState} {C : SiteC}

local notation "Path'" => Path rt S σ T pool wp tb cell sc blocks W m0 ps t

/-- **A byte of the caller's regions across a dispatch.** -/
theorem rw_keep_disp {f : Nat} {own : List (BitVec 64 × Nat)} {q : BitVec 64} (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) (hSr : Sd + f ≤ S)
    (hq : InRegions rw q) : ¬ DispatchMem Sd σ' pool wp T { sc with lines := lines } m q := fun hx ↦ by
  rcases h.disp_back hx with hx | hx | hx
  · have h1 := H.rsp
    have h2 := (h.callee_stk H hSr).mp hx
    exact H.stk_blocks (H.stkR.mpr (by omega)) (inl_reg hq)
  · exact (h.back hx).elim (H.rw_rt hq).2 (H.rw_blocks hq)
  · exact (H.poolByte (h.disp_pool hx)).2.2 (inl_reg hq)

/-- **The stretch after a dispatch.** `m` is the state before the store that sets `IN_TASK`, `s` the one at the site's start, `st` the site's end and `u` the state after the clear. The claims write the block `b`. -/
theorem Path.site (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hps : PsIn rw ps t) (hop : ∀ b ∈ openBlocks t.heap, b ∈ σ.live) (P : Path' L hold h0 lines (depth m0) l1 l2 σ' pv sp bytes m)
    (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 C.vt) (hC : C.Ok) (hT : 2 ≤ T) (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hN : C.N = 3072) (hbp : (Reg64.rbp, RV.kept) ∈ C.regs) (h13 : (Reg64.r13, RV.kept) ∈ C.regs)
    (hs : TaskStep (tb + addrOf inTaskDtpoffLabel) m s) (hsr : reg s .rbp = reg m .rbp ∧ reg s .r13 = reg m .r13) {J : BitVec 64 → Prop} {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    {Wr : BitVec 64 → Prop} (E : SiteTo C k rt T pool wp cell { sc with lines := lines } (gf m0 0) Sd lines σ' J End Wr s σ1 lines1 st) (hu : TaskStep (tb + addrOf inTaskDtpoffLabel) st.data u)
    (hz : WordAt u.dmem (tb + addrOf inTaskDtpoffLabel) 1 0) (hsp : rspOf u = rspOf st.data) (hdf : u.df = false) (hur : reg u .rbp = reg st.data .rbp ∧ reg u .r13 = reg st.data .r13) {b : BitVec 64 × Nat}
    (hb : b ∈ l1 ++ l2) (hn : b ∉ hold) (hW : ∀ q, Wr q → InRange b.1 b.2 q) (hL : within (siteRanges C) L = true) :
    Path' L hold h0 lines1 (depth m0) l1 l2 σ1 pv sp bytes u ∧ FrSame m0 (siteRanges C) m.dmem u.dmem ∧
      ∀ b' ∈ l1 ++ pv.block 1 ++ l2, b' ≠ b → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q := by
  have hd := H.depth
  have hr := H.rsp
  have mid : ∀ x ∈ l1 ++ l2, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ (List.mem_append.mp hx).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have hbm := mid b hb
  obtain ⟨k1, hsame⟩ := P.kept.site H V hC hT hS hN hs E hu hz hsp hdf fun q hq ↦ .inr (.inr ⟨b, hbm, hW q hq⟩)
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
    · exact P.kept.own_stk H hbm (hW _ hx) (H.slot_stk (by omega))
    · have h2 : x.1 + x.2 ≤ C.N := (hC.frW x hx).1
      have e : (gf m0 0 + BitVec.ofNat 64 x.1).toNat = (gf m0 0).toNat + x.1 := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e]; omega), e, hv, hg] at hin
      have := hr' _ (List.mem_map_of_mem hx)
      simp only at this
      omega
  have own : ∀ b' ∈ l1 ++ pv.block 1 ++ l2, b' ≠ b → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q := fun b' hb' hne q hq ↦ hsame q fun hx ↦ by
    rcases hx with hx | hx | hx
    · exact P.kept.own_keep_disp H hS hb' hq hx
    · exact hne (own_eq P.kept hb' hbm hq (hW q hx))
    · exact P.kept.own_stk H hb' hq (frame_stk q hx)
  have hnd := own_nodup P.kept
  have pc : ∀ x ∈ pv.block 1, x ≠ b := fun x hx e ↦ by
    have h1 := List.nodup_append.mp hnd
    have h2 := List.nodup_append.mp h1.1
    exact (List.mem_append.mp hb).elim (fun h ↦ h2.2.2 b h x hx e.symm) fun h ↦ h1.2.2 x (List.mem_append_right _ hx) b h e
  have pin : ∀ x ∈ pv.block 1, x ∈ l1 ++ pv.block 1 ++ l2 := fun x hx ↦ List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨⟨k1, ?_, ?_, P.frame.into f1 hL, P.sub, P.own.trans fun b' hb' q hq ↦ own b' (P.mem hb') (fun e ↦ hn (e ▸ hb')) q hq, ?_⟩, f1, own⟩
  · exact (hur.1.trans ((E.regs _ hbp).trans hsr.1)).trans P.rbp
  · exact (hur.2.trans ((E.regs _ h13).trans hsr.2)).trans P.r13
  refine ProverAsm.Bus.X64.Products.Frame.TranscriptIn.keep P.tr (fun q ⟨r, hr, hq⟩ ↦ ?_) fun c hc ↦ (ps_split hc).elim (fun hc ↦ k1.own.live c (pin c hc)) fun hc ↦ open_live H hps hop k1 c hc
  rcases ps_blocks hps hr with hr | hr
  · refine hsame q fun hx ↦ ?_
    rcases hx with hx | hx | hx
    · exact rw_keep_disp H P.kept hS ⟨r, hr, hq⟩ hx
    · exact P.kept.own_rw H hbm (hW q hx) ⟨r, hr, hq⟩
    · exact H.stk_blocks (frame_stk q hx) (inl_reg ⟨r, hr, hq⟩)
  · exact own r (pin r hr) (pc r hr) q hq

end

end ProverAsm.Bus.X64.Products.Kit

#guard_axioms ProverAsm.Bus.X64.Products.Kit.Path.site
