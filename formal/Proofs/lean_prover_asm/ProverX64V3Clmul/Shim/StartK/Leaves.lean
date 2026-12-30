module

public import ProverX64V3Clmul.Shim.StartK.Steps
import ProverX64V3Clmul.Shim.ProgramNew.Kit.Rt
import ProverX64V3Clmul.Shim.ProgramNew.Kit

/-!
# What `start` leaves for the calls after it

`leaves_of`: `StartLeaves` at a return, from the runtime's state there with `LiveTab`, the statics (`StKept`) and the
hole. `liveTab_of` gives `LiveTab` before `Program::new`, where every static is as at the entry; `LiveTab.same` and
`LiveTab.gives` carry it over a leaf and over a call that gives blocks back.
-/

namespace ProverX64V3Clmul.Shim.StartK

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Statement.Build.X64 (gPowBlocks GPowTablesAt gPowTablesLabel)

public section

section
variable [Host] {c : SC}

/-- `TABLES` is one of the statics. -/
theorem tables_static : ProgramNew.tablesRegion ∈ staticsIn c.m0.dmem := List.mem_append_left _ tablesRegion_mem

/-- `TABLES`' buffers at the entry are among the statics. -/
theorem tabBlocks_static : ∀ r ∈ gPowBlocks c.m0.dmem, r ∈ staticsIn c.m0.dmem :=
  fun _ hr ↦ List.mem_append_right _ hr

/-- `TABLES`' bytes are none of the runtime's. -/
theorem tables_not_own (h : SHyp c) {σ : RtState} {d : DataMem} (hn : RtNow c.rc σ d) :
    ∀ i < 56, ¬ σ.own (addrOf gPowTablesLabel + BitVec.ofNat 64 i) :=
  fun _ hi ho ↦ (static_byte h tables_static hi).2.1 (hn.2.2.2 _ ho)

/-- **`LiveTab` before `Program::new`**: `TABLES` as at the entry. -/
theorem liveTab_of (h : SHyp c) {σ : RtState} {d : DataMem} (hn : RtNow c.rc σ d) {T : List HeapBlock} (hlf : LiveFrom c T σ)
    (hag : StKept c (staticsIn c.m0.dmem) d) : LiveTab c T d σ := by
  have hT : ∀ i < 56, d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦ hag.1 _ tables_static i hi
  have h0 : GPowTablesAt c.σ₀ c.m0.dmem := (h.statics.2.1 c.m0.dmem fun _ _ _ _ ↦ rfl).1
  refine ⟨⟨hlf.1, fun b hb ↦ (hlf.2 b hb).imp_right (And.imp_right (List.mem_append_left _))⟩, ?_, .inl hT, fun b hb ↦ .inl (ProgramNew.gPowBlocks_frame hT ▸ hb)⟩
  refine ProgramNew.Iv.GPowTablesAt.relive (ProgramNew.gPowTablesAt_frame h0 hT fun b hb i hi ↦
    hag.1 b (tabBlocks_static b hb) i hi) (tables_not_own h hn) fun b hb ↦ ?_
  rw [ProgramNew.gPowBlocks_frame hT] at hb
  exact hlf.1 b (ProgramNew.gPowBlocks_live h0 hb)

/-- **`LiveTab` in memory that keeps `TABLES`**, its 56 bytes and its buffers. -/
theorem LiveTab.same {σ : RtState} {T : List HeapBlock} {d d' : DataMem} (hl : LiveTab c T d σ)
    (hT : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ gPowBlocks d, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    LiveTab c T d' σ :=
  ⟨by rw [ProgramNew.gPowBlocks_frame hT]; exact hl.1, ProgramNew.gPowTablesAt_frame hl.2.1 hT hb, hl.2.2.1.trans (.inl hT), fun b hb' ↦
    hl.2.2.2 b (ProgramNew.gPowBlocks_frame hT ▸ hb')⟩

/-- **`LiveTab` across a call that gives back blocks**, none of `TABLES`' buffers, and keeps `TABLES`. -/
theorem LiveTab.gives (h : SHyp c) {σ σ' : RtState} {G T T' : List HeapBlock} {d d' : DataMem} (hl : LiveTab c T d σ)
    (hl1 : ∀ b ∈ σ'.live, b ∈ σ.live) (hl2 : ∀ b ∈ σ.live, b ∉ G → b ∈ σ'.live) (hG : ∀ b ∈ G, b ∉ c.σ₀.live)
    (hl3 : ∀ b ∈ G, b ∉ σ'.live) (hTT : ∀ b ∈ T, b ∈ G ∨ b ∈ T') (hGT : ∀ b ∈ G, b ∉ gPowBlocks d) (hn : RtNow c.rc σ' d')
    (hT : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ gPowBlocks d, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    LiveTab c T' d' σ' := by
  have hs := hl.same hT hb
  refine ⟨by
    rw [ProgramNew.gPowBlocks_frame hT]
    exact hl.1.gives hl1 hl2 hG hl3 fun b hb ↦ (List.mem_append.mp hb).elim
      (fun h ↦ (hTT b h).imp_right (List.mem_append_left _)) fun h ↦ .inr (List.mem_append_right _ h),
    ProgramNew.Iv.GPowTablesAt.relive hs.2.1 (tables_not_own h hn) fun b hb' ↦ ?_, hs.2.2.1,
    hs.2.2.2⟩
  rw [ProgramNew.gPowBlocks_frame hT] at hb'
  exact hl2 b (ProgramNew.gPowBlocks_live hl.2.1 hb') fun hg ↦ hGT b hg hb'

/-- **What `start` leaves at a return**, the runtime at `σ'` there: `TABLES` by `LiveTab`, its buffers at the entry and the
random statics by `StKept`; the blocks `T` that `start` still owns are none on a failure and the program's and the witness's on a success (`hT`);
on a success (`hok`) `TABLES` is built and none of its buffers is a block of the caller's. -/
theorem leaves_of (h : SHyp c) {σ' : RtState} {m' : MachineData} (hn : RtNow c.rc σ' m'.dmem)
    {T : List HeapBlock} (hl : LiveTab c T m'.dmem σ') (hst : StKept c (gPowBlocks c.m0.dmem) m'.dmem) (hhole : HoleKept c.m0 m')
    (hT : ∀ b ∈ T, fieldOf m'.dmem c.res 0 ≠ 2 ^ 64 - 1 ∧ b ∈ startBlocks m'.dmem c.res)
    (hok : fieldOf m'.dmem c.res 0 ≠ 2 ^ 64 - 1 → WordAt m'.dmem (ProgramNew.tablesRegion.1 + 48#64) 4 0 ∧
      ∀ b ∈ gPowBlocks m'.dmem, b ∉ startBlocks m'.dmem c.res) :
    StartLeaves (c.S + fsz) c.tb c.σ₀ σ' c.res c.m0 m' := by
  obtain ⟨⟨hk, hnew⟩, htab, hs, hfr⟩ := hl
  refine ⟨hk, fun b hb ↦ (hnew b hb).imp_right (And.imp_right fun h ↦ (List.mem_append.mp h).elim
    (fun h ↦ .inr (hT b h)) .inl), ⟨htab, fun h0 ↦ ?_, fun h3 ↦ ?_⟩, hok, hst.2.2.1, fun hd ↦ (hst.2.2.2.2 hd).2, hhole⟩
  · refine fun r hr i hi ↦ ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · rcases hs with hs | ⟨h3, -⟩
      · exact hs i hi
      · exact absurd (h3.2.symm.trans h0.2) (by decide)
    · exact hst.1 r hr i hi
  · rcases hs with hs | ⟨-, h0'⟩
    · exact .inl fun r hr i hi ↦ by
        obtain rfl := List.mem_singleton.mp hr
        exact hs i hi
    · refine .inr ⟨h0', fun b hb ↦ ?_⟩
      have hbl := ProgramNew.gPowBlocks_live htab hb
      -- `TABLES` had no buffer at the entry.
      have hb0 : b ∉ c.σ₀.live := (hfr b hb).resolve_left fun hb' ↦ by
        have hw : wordOf c.m0.dmem (addrOf gPowTablesLabel + 48#64) 4 ≠ 0 := by
          have := h3.2
          show wordOf c.m0.dmem (ProgramNew.tablesRegion.1 + 48#64) 4 ≠ 0
          rw [this]
          decide
        simp [gPowBlocks, hw] at hb'
      have hf := ((hnew b hbl).resolve_left hb0).1
      obtain ⟨hm, hnw, -⟩ := hn.2.1.2.2 b hbl
      exact ⟨hbl, hb0, hm, hnw, fun i hi ↦ ⟨(hf i hi).elim .inl fun h ↦ .inr (.inl h), hn.2.1.1 b hbl i hi,
        fun hx ↦ stack_not_fresh h ((stack_scratch h).mpr hx) (hf i hi)⟩⟩

omit [Host] in
/-- A failure's slot holds the niche: `leaves_of` asks nothing of it. -/
theorem StartRes.niche {o : List Bool} {s : Nat} {σ' : RtState} {d : DataMem}
    (hs : ProverAsm.Model.Shim.start c.hd c.ct o = .error s) (hr : StartRes c o σ' d) : fieldOf d c.res 0 = 2 ^ 64 - 1 := by
  unfold StartRes at hr
  rw [hs] at hr
  exact hr.1

end

end

end ProverX64V3Clmul.Shim.StartK
