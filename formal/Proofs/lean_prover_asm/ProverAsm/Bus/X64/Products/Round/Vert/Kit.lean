module

public import ProverAsm.Bus.X64.Products.Build.HoldSite
public import ProverAsm.Bus.X64.Products.Kit.RustHeap
public import ProverAsm.Bus.X64.Products.Defs
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Runtime.OpenSat
import ProverAsm.Heavy

/-!
# The vertical fold: more calls of a stretch that uses R13

- `Hold.memalign`, `Hold.rust_alloc`, `Hold.rust_realloc`: the allocator's calls.
- `Hold.closure`: a closure with its result in the frame, which also writes the blocks `bs`.
- `Hold.sites`, `Hold.lones`: `Hold.site` and `Hold.lone` for claims that write the blocks `bs`.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.Products.Build ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Runtime.X64.DispSite

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S Sd Sr n : Nat} {σ σ' σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)} {m0 : MachineData}
  {lines lines1 : Nat → BitVec 64 × Nat} {own hold bs : List (BitVec 64 × Nat)} {L L1 : List (Nat × Nat)} {d0 : DataMem} {f f' k : Nat} {m m' s u : MachineData} {s0 st : MachineState} {C : SiteC} {vt : Label} {R : MachineState → Prop}

local notation "Hold'" => Hold rt S σ T pool wp tb cell sc blocks rw W m0 L
local notation "it" => tb + addrOf inTaskDtpoffLabel

section
variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **`posix_memalign(out, 2 ^ i, n)`**, its result's word at `o` of the frame: a refusal, or a block more. -/
theorem _root_.ProverAsm.Bus.X64.Products.Build.Hold.memalign (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + 3184 ≤ S) (P : Hold' hold d0 lines (depth m0 + 8) own σ' st.data) (hpc : st.pc = Kraken.label! "posix_memalign") {o i : Nat}
    (hdi : reg st.data .rdi = gf m0 o) (ho : o + 8 ≤ 3072) (hsi : (reg st.data .rsi).toNat = 2 ^ i) (hi : 3 ≤ i) (hdx : (reg st.data .rdx).toNat = n) (h0 : 0 < n) (hL : within [(o, o + 8)] L = true) (hs : Reaches s0 st)
    (null : ∀ st' σ'', (reg st'.data .rax).setWidth 32 ≠ 0 → Host.refuses → Hold' hold d0 lines (depth m0) own σ'' st'.data → After m0 rw s0 st "posix_memalign" [] own st' → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'' (q : BitVec 64), (reg st'.data .rax).setWidth 32 = 0 → q.toNat % 2 ^ i = 0 → FW m0 st'.data o q.toNat → Hold' hold d0 lines (depth m0) ((q, n) :: own) σ'' st'.data →
      After m0 rw s0 st "posix_memalign" [(o, o + 8)] own st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  memalign_step H hpm hSr P.kept hpc hdi ho hsi hi hdx h0 hs (fun st' σ'' hx hr hk ha ↦ null st' σ'' hx hr (P.after hk ha (by unfold within; rfl) P.sub P.sub) ha)
    fun st' σ'' q hx hq hw hk ha ↦ cont st' σ'' q hx hq hw (P.after hk ha hL P.sub fun b hb ↦ List.mem_cons_of_mem _ (P.sub b hb)) ha

/-- **`__rust_alloc(n, 8)`**: a refusal, or a block more. -/
theorem _root_.ProverAsm.Bus.X64.Products.Build.Hold.rust_alloc (hmal : RustAllocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (P : Hold' hold d0 lines (depth m0 + 8) own σ' st.data) (hpc : st.pc = Kraken.label! rustAllocLabel)
    (hdi : (reg st.data .rdi).toNat = n) (hsi : (reg st.data .rsi).toNat = 8) (h0 : 0 < n) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' own', (reg st'.data .rax = 0 ∧ own' = own ∧ Host.refuses ∨ reg st'.data .rax ≠ 0 ∧ (reg st'.data .rax).toNat % 8 = 0 ∧ own' = (reg st'.data .rax, n) :: own) → Hold' hold d0 lines (depth m0) own' σ'' st'.data →
      After m0 rw s0 st rustAllocLabel [] own st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine rust_alloc_step H hmal hSr P.kept hpc hdi hsi h0 hs fun st' σ'' own' hc hk ha ↦ cont st' σ'' own' hc (P.after hk ha (by unfold within; rfl) P.sub fun b hb ↦ ?_) ha
  rcases hc with ⟨-, rfl, -⟩ | ⟨-, -, rfl⟩
  · exact P.sub b hb
  · exact List.mem_cons_of_mem _ (P.sub b hb)

/-- **`__rust_realloc`** of the first block, `c`, to `n` bytes: a refusal, or a block in its place that has its first bytes. -/
theorem _root_.ProverAsm.Bus.X64.Products.Build.Hold.rust_realloc (hre : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) {c : BitVec 64 × Nat} (P : Hold' hold d0 lines (depth m0 + 8) (c :: own) σ' st.data) (hc : c ∉ hold)
    (hpc : st.pc = Kraken.label! rustReallocLabel) (hdi : reg st.data .rdi = c.1) (hsi : (reg st.data .rsi).toNat = c.2) (hdx : (reg st.data .rdx).toNat = 8) (hcx : (reg st.data .rcx).toNat = n) (h0 : 0 < n) (hs : Reaches s0 st)
    (null : ∀ st' σ'', reg st'.data .rax = 0 → Host.refuses → Hold' hold d0 lines (depth m0) (c :: own) σ'' st'.data → After m0 rw s0 st rustReallocLabel [] (c :: own) st' → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'', reg st'.data .rax ≠ 0 → (reg st'.data .rax).toNat % 8 = 0 → BytesAt st'.data.dmem (reg st'.data .rax) (NativeRustcX64.bytesOf st.data.dmem c.1 (min c.2 n)) →
      Hold' hold d0 lines (depth m0) ((reg st'.data .rax, n) :: own) σ'' st'.data → After m0 rw s0 st rustReallocLabel [] own st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hnd := List.nodup_cons.mp (own_nodup P.kept)
  have hsub : ∀ x ∈ own, x ∈ (c :: own).filter (· ∉ [c]) := fun x hx ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hx, decide_eq_true fun hx' ↦ hnd.1 (List.mem_singleton.mp hx' ▸ hx)⟩
  have hh : ∀ b ∈ hold, b ∈ own := fun b hb ↦ (List.mem_cons.mp (P.sub b hb)).resolve_left fun e ↦ hc (e ▸ hb)
  refine rust_realloc_step H hre hSr P.kept (b := c) List.mem_cons_self hpc hdi hsi hdx hcx h0 hs (fun st' σ'' hx hr hk ha ↦ null st' σ'' hx hr (P.after hk ha (by unfold within; rfl) P.sub P.sub) ha) fun st' σ'' hx hal hb hk ha ↦ ?_
  have hnd2 := List.nodup_cons.mp (own_nodup hk)
  have k2 := hk.sub (own' := (reg st'.data .rax, n) :: own) (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun h ↦ List.mem_cons_of_mem _ (hsub b h)) (List.nodup_cons.mpr ⟨fun h ↦ hnd2.1 (hsub _ h), hnd.2⟩)
  have ha' : After m0 rw s0 st rustReallocLabel [] own st' := { ha with blocks := ha.blocks.sub hsub }
  exact cont st' σ'' hx hal hb (P.after k2 ha' (by unfold within; rfl) hh fun b hb ↦ List.mem_cons_of_mem _ (hh b hb)) ha'

/-- **A closure** with its result, `n` bytes, at `o` of the frame, whose other outputs are in the blocks `bs`. -/
theorem _root_.ProverAsm.Bus.X64.Products.Build.Hold.closure {l : Label} {P0 : MachineData → Prop} {Q0 : MachineData → DataMem → Prop} {outs : List (BitVec 64 × Nat)} {o : Nat} (hSr : Sr + 3184 ≤ S)
    (P : Hold' hold d0 lines (depth m0 + 8) own σ' st.data) (hspec : Spec (Kraken.label! l) P0 fun m m' ↦ TaskPost Sr outs (Q0 m) m m') (hpc : st.pc = Kraken.label! l) (hP : RtPre rt Sr σ' st.data → CallRule st.data → P0 st.data)
    (ho : o + n ≤ 3072) (hout : ∀ q, InRegions outs q → InRange (gf m0 o) n q ∨ ∃ b ∈ bs, InRange b.1 b.2 q) (hb : ∀ b ∈ bs, b ∈ own) (hn : ∀ b ∈ bs, b ∉ hold) (hL : within [(o, o + n)] L = true) (hs : Reaches s0 st)
    (cont : ∀ st', Q0 st.data st'.data.dmem → Hold' hold d0 lines (depth m0) own σ' st'.data → After m0 rw s0 st l [(o, o + n)] (own.filter (· ∉ bs)) st' →
      (∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ InRegions outs q → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  refine pure_step H hspec hSr P.kept hpc hP hs (X := InRegions outs) (V := fun _ ↦ False) (kp := own.filter (· ∉ bs)) (L := [(o, o + n)]) (fun b hb ↦ (List.mem_filter.mp hb).1)
    (fun m' ⟨h1, h2, h3, _⟩ ↦ ⟨h2, fun q hq ↦ h3 q fun hx ↦ hq hx.symm, h1⟩) (fun q hq ↦ ?_) fun st' hq hk ha hk2 ↦ ?_
  · rcases hout q hq with hq | ⟨b, h1, h2⟩
    · obtain ⟨i, hi, e, h3, h4⟩ := gf_in hq ho
      exact .inl ⟨i, hi, e, _, List.mem_singleton_self _, h3, h4⟩
    · exact .inr (.inr ⟨b, hb b h1, fun h ↦ by simpa [h1] using (List.mem_filter.mp h).2, h2⟩)
  · exact cont st' hq.2.2.2 (P.after hk ha hL (fun b hb ↦ List.mem_filter.mpr ⟨P.sub b hb, decide_eq_true fun h ↦ hn b h hb⟩) P.sub) ha hk2

end

/-- **The stretch after a dispatch.** `m` is the state before the store that sets `IN_TASK`, `s` the one at the site's start, `st` the site's end and `u` the state after the clear. The claims write the blocks `bs`. -/
theorem _root_.ProverAsm.Bus.X64.Products.Build.Hold.sites (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (P : Hold' hold d0 lines (depth m0) own σ' m)
    (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 C.vt) (hC : C.Ok) (hT : 2 ≤ T) (hS : Sd + drainFrame + 8 + depth m0 ≤ S) (hN : C.N = 3072) (hbp : (Reg64.rbp, RV.kept) ∈ C.regs)
    (hs : TaskStep it m s) (hsr : reg s .rbp = reg m .rbp) {J : BitVec 64 → Prop} {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    {Wr : BitVec 64 → Prop} (E : SiteTo C k rt T pool wp cell { sc with lines := lines } (gf m0 0) Sd lines σ' J End Wr s σ1 lines1 st) (hu : TaskStep it st.data u)
    (hz : WordAt u.dmem it 1 0) (hsp : rspOf u = rspOf st.data) (hdf : u.df = false) (hur : reg u .rbp = reg st.data .rbp)
    (hb : ∀ b ∈ bs, b ∈ own) (hn : ∀ b ∈ bs, b ∉ hold) (hW : ∀ q, Wr q → ∃ b ∈ bs, InRange b.1 b.2 q) (hL : within (siteRanges C) L = true) :
    Hold' hold d0 lines1 (depth m0) own σ1 u ∧ FrSame m0 (siteRanges C) m.dmem u.dmem ∧ ∀ b' ∈ own, b' ∉ bs → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q := by
  have hd := H.depth
  have hr := H.rsp
  obtain ⟨k1, hsame⟩ := P.kept.site H V hC hT hS hN hs E hu hz hsp hdf fun q hq ↦ let ⟨b, h1, h2⟩ := hW q hq; .inr (.inr ⟨b, hb b h1, h2⟩)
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
    · obtain ⟨b, h1, h2⟩ := hW _ hx
      exact P.kept.own_stk H (hb b h1) h2 (H.slot_stk (by omega))
    · have h2 : x.1 + x.2 ≤ C.N := (hC.frW x hx).1
      have e : (gf m0 0 + BitVec.ofNat 64 x.1).toNat = (gf m0 0).toNat + x.1 := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [e]; omega), e, hv, hg] at hin
      have := hr' _ (List.mem_map_of_mem hx)
      simp only at this
      omega
  have keep : ∀ b' ∈ own, b' ∉ bs → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q := fun b' hb' hne q hq ↦ hsame q fun hx ↦ by
    rcases hx with hx | hx | hx
    · exact P.kept.own_keep_disp H hS hb' hq hx
    · obtain ⟨b, h1, h2⟩ := hW q hx
      exact hne (own_eq P.kept hb' (hb b h1) hq h2 ▸ h1)
    · exact P.kept.own_stk H hb' hq (frame_stk q hx)
  refine ⟨⟨k1, (hur.trans ((E.regs _ hbp).trans hsr)).trans P.rbp, P.frame.into f1 hL, P.sub, P.same.trans fun b' hb' q hq ↦ keep b' (P.sub b' hb') (fun e ↦ hn b' e hb') q hq, fun q hq ↦ (hsame q fun hx ↦ ?_).trans (P.written q hq)⟩, f1, keep⟩
  rcases hx with hx | hx | hx
  · exact rw_keep_disp H P.kept hS hq hx
  · obtain ⟨b, h1, h2⟩ := hW q hx
    exact P.kept.own_rw H (hb b h1) h2 hq
  · exact H.stk_blocks (frame_stk q hx) (inl_reg hq)

set_option maxHeartbeats 1000000 in
/-- **The stretch over a trampoline's call by the one thread.** `m` is the twin of the state `st` at the call; the claims write the blocks `bs`. -/
theorem _root_.ProverAsm.Bus.X64.Products.Build.Hold.lones (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (P : Hold' hold d0 lines (depth m0 + 8) own σ' m)
    (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 vt) (hT : T = 1) (hS : Sd + 3184 ≤ S) (tw : Twin it st.data m) (h1 : (st.data.dmem.get? it).isSome) {job : Job} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {eff : Claim → DataMem → DataMem} (hsp : JobSpecTo (fun _ ↦ False) rt Sd T sc.tbs sc.off job cell Inv J (fun _ _ ↦ True) eff Eq (fun _ ↦ [])) (hpc : st.pc = job.entry) (hdi : reg st.data .rdi = job.data)
    (hsi : (reg st.data .rsi).toNat = 0) (hdx : (reg st.data .rdx).toNat = job.tasks) (h0' : 0 < job.tasks) (hInv : Inv st.data.dmem) (hJ : ∀ q, J q → ¬ scratchRet m Sd q ∧ OffRt σ' T sc.tbs sc.off lines q) {Wr : BitVec 64 → Prop}
    (hW : SameOutside st.data.dmem (eff ⟨0, job.tasks, 0⟩ st.data.dmem) Wr) (hb : ∀ b ∈ bs, b ∈ own) (hn : ∀ b ∈ bs, b ∉ hold) (hWb : ∀ q, Wr q → ∃ b ∈ bs, InRange b.1 b.2 q) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf st.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) ∧ (st'.data.dmem.get? it).isSome ∧
      (∀ q, Mine S rw own m0 q → ¬ scratch m Sd q → st'.data.dmem.get? q = (eff ⟨0, job.tasks, 0⟩ st.data.dmem).get? q) ∧
      ∃ σ1 l1', ∀ u, Twin it st'.data u → Hold' hold d0 l1' (depth m0) own σ1 u ∧ FrSame m0 [] m.dmem u.dmem ∧ ∀ b' ∈ own, b' ∉ bs → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q) st := by
  have hd := H.depth
  have hr := H.rsp
  have hS' : Sd + (depth m0 + 8) ≤ S := by omega
  refine (P.kept.lone H V hT hS tw h1 hsp hpc hdi hsi hdx h0' hInv hJ hW fun q hq ↦ let ⟨b, h1, h2⟩ := hWb q hq; .inr (.inr ⟨b, hb b h1, h2⟩)).mono fun st' ⟨e1, e2, e3, e4, σ1, l1', e5⟩ ↦
    ⟨e1, e2, e3, fun q hq hs ↦ e4 q hs (P.kept.mine H (by omega) hq).2.1, σ1, l1', fun u hu ↦ ?_⟩
  obtain ⟨k1, hsame⟩ := e5 u hu
  have f1 : FrSame m0 [] m.dmem u.dmem := fun i hi _ ↦ by
    have hv : (gf m0 i).toNat = (rspOf m0).toNat - depth m0 + i := H.gf_nat (by omega)
    refine hsame _ fun hx ↦ hx.elim (fun hx ↦ P.kept.stk_keep_disp H hS' (by omega) (by omega) hx) fun hx ↦ let ⟨b, h1, h2⟩ := hWb _ hx; P.kept.own_stk H (hb b h1) h2 (H.slot_stk (by omega))
  have keep : ∀ b' ∈ own, b' ∉ bs → ∀ q, InRange b'.1 b'.2 q → u.dmem.get? q = m.dmem.get? q := fun b' hb' hne q hq ↦ hsame q fun hx ↦
    hx.elim (P.kept.own_keep_disp H hS' hb' hq) fun hx ↦ let ⟨b, h1, h2⟩ := hWb q hx; hne (own_eq P.kept hb' (hb b h1) hq h2 ▸ h1)
  refine ⟨⟨k1, ?_, P.frame.into f1 (by unfold within; rfl), P.sub, P.same.trans fun b' hb' q hq ↦ keep b' (P.sub b' hb') (fun e ↦ hn b' e hb') q hq, fun q hq ↦ (hsame q fun hx ↦ ?_).trans (P.written q hq)⟩, f1, keep⟩
  · exact ((hu.regs _).trans ((e2 .rbp rfl).trans (tw.regs _).symm)).trans P.rbp
  · exact hx.elim (rw_keep_disp H P.kept hS' hq) fun hx ↦ let ⟨b, h1, h2⟩ := hWb q hx; P.kept.own_rw H (hb b h1) h2 hq

end

end ProverAsm.Bus.X64.Products.Vert

#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.memalign
#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.rust_alloc
#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.rust_realloc
#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.closure
#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.sites
#guard_axioms ProverAsm.Bus.X64.Products.Build.Hold.lones
