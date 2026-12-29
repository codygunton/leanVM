module

public import ProverAsm.Contract.Prove.ColdStart
public import ProverAsm.Layout.X64.Build.PastL
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-!
# A process with no pool along the build, up to the pool's setup

- `ColdAt.later`: `ColdAt` at a later state, from the runtime there and the image's bytes, which keep their values but
for `IN_TASK` and the scratch's cell;
- `ColdAt.along`, `ColdAt.past`: the same from the build's own facts at a point before the setup (`Along`, `PastAt (some
n)`). The calls of the runtime between 118 and that point are in these facts;
- `setupStack_at`: the stack at the setup's call, one word below the frame.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)

open NativeRustcX64.Sym.Cfg (Unm)

set_option Elab.async false

@[expose] public section

/-- The image is off the stack below the frame and off the frame. -/
def ImageOffFrame [Kraken.Labels] (S : Nat) (tb : BitVec 64) (m : MachineData) : Prop :=
  RegionsApart (imageRegions proveImage tb) [(rspOf m - BitVec.ofNat 64 S, S + 2888)]

end

public section

private theorem cold_sub : coldObjs ⊆ setupObjs := by decide +kernel

private theorem cold_ne : ∀ o ∈ coldObjs, o ≠ .cell (inTaskDtpoffLabel, 1) ∧
    o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) := by decide +kernel

section
variable [Kraken.Labels] {rt : Runtime} {σ σ0 σ' : RtState} {tb pool wp cell : BitVec 64} {off n S : Nat}
    {line : BitVec 64 × Nat}
  {m m' m0 d : MachineData} {loc : BuildLoc} {a : BuildArgs}

/-- **`ColdAt` at a later state.** `him`: the image's bytes there; `hag`: their values, but for `IN_TASK` and the
scratch's cell. -/
theorem ColdAt.later {line' : BitVec 64 × Nat} (h : ColdAt proveImage rt σ tb off line m) (hl : ImageLink proveImage tb)
    (hrt : RtAt rt σ' m'.dmem) (hth : σ'.tls = σ.tls)
    (hh : HoleUnmapped m'.dmem) (hs : TlsScratch σ' 1 (fun _ ↦ tb) off (fun _ ↦ line') m'.dmem)
    (him : ∀ q, InRegions (imageRegions proveImage tb) q → (m'.dmem.get? q).isSome ∧ ¬ σ'.own q ∧
    ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q)
    (hag : ∀ q, InRegions (imageRegions proveImage tb) q → ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q →
      ¬ InRange (scratchCell tb off) scratchCellBytes q → m'.dmem.get? q = m.dmem.get? q) :
    ColdAt proveImage rt σ' tb off line' m' := by
  have hI := setup_sub_prove
  have hfix : ∀ r ∈ proveImage.fixed, ∀ q, InRange r.1 r.2 q → m'.dmem.get? q = m.dmem.get? q := fun r hr q hq ↦
    hag q ⟨r, fixed_region hr, hq⟩ (fun e ↦ obj_fixed hl (setupObj_in hI inTask_obj) hr hq e)
      fun e ↦ obj_fixed hl (setupObj_in hI scratch_obj) hr hq (by rwa [scratchCell_obj h.loader.scratch] at e)
  obtain ⟨v1, v2, v3, v4, v5⟩ := cold_values (tb := tb) (d := m.dmem) (d' := m'.dmem) fun o ho q hq ↦
    hag q ⟨_, Obj.region (setupObj_in hI (cold_sub ho)), hq⟩
      (fun e ↦ obj_disjoint hl (setupObj_in hI (cold_sub ho)) (setupObj_in hI inTask_obj) (cold_ne o ho).1 hq e)
      fun e ↦ obj_disjoint hl (setupObj_in hI (cold_sub ho)) (setupObj_in hI scratch_obj) (cold_ne o ho).2 hq (by
        rwa [scratchCell_obj h.loader.scratch] at e)
  exact {
    run := hrt
    once := v3 h.once
    std := v1 h.std
    worker := v5 h.worker
    threads := fun i hi ↦ by rw [hth]; exact h.threads i hi
    scratch := hs
    panic := v4 h.panic
    random := v2 h.random
    file := h.file.of_same hfix
    loader := h.loader.of_same hfix
    image := fun r hr ↦ ⟨fun i hi ↦ (him _ ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩).1, fun q hq ↦
        (him q ⟨r, hr, hq⟩).2⟩
    hole := hh }

omit [Kraken.Labels] in
theorem holeUnmapped_of (h : HoleUnmapped m.dmem) (hk : HoleKept m m') : HoleUnmapped m'.dmem := fun q hq ↦
    hk q hq (h q hq)

/-- A byte of the image is not on the stack below the frame and not in the frame. -/
theorem image_off_frame (hi : ImageOffFrame S tb m0) (hS8 : 8 ≤ S) (hS : S ≤ (rspOf m0).toNat) {q : BitVec 64}
    (hq : InRegions (imageRegions proveImage tb) q) :
    ¬ scratchRet m0 S q ∧ ¬ Fragment.InFrag m0 2888 q := by
  refine ⟨fun hx ↦ hi q hq ⟨_, List.mem_cons_self, ?_⟩, fun hx ↦ hi q hq ⟨_, List.mem_cons_self, ?_⟩⟩
  · unfold scratchRet at hx
    exact Nat.lt_of_lt_of_le hx (by omega)
  · unfold Fragment.InFrag Fragment.fragBase at hx
    unfold InRange at hx ⊢
    have h1 := (rspOf m0).isLt
    have h2 : (BitVec.ofNat 64 S).toNat = S := by rw [BitVec.toNat_ofNat]; omega
    have h3 : (8#64).toNat = 8 := rfl
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hx h2 h3 ⊢
    omega

/-- **`ColdAt` along the build's own code and the runtime's calls**, from 118. -/
theorem ColdAt.along (h : ColdAt proveImage rt σ0 tb off line m0) (hl : ImageLink proveImage tb)
    (hi : ImageOffFrame S tb m0) (hS : 8 ≤ S)
    (hp : BuildPreAt (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) : ColdAt proveImage rt σ tb off line d := by
  have key : ∀ q, InRegions (imageRegions proveImage tb) q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ∀ b ∈ σ0.live,
      ¬ InRange b.1 b.2 q :=
    fun q ⟨r, hr, hq⟩ ↦ ⟨BarFix.mapped (h.image r hr).1 hq, (h.image r hr).2 q hq⟩
  refine h.later hl hr.rt hr.threads.1 (holeUnmapped_of h.hole hr.hole) (hr.tls hp) (fun q hq ↦ ?_) fun q hq h1 _ ↦ ?_
  · obtain ⟨k1, k2, k3⟩ := key q hq
    exact ⟨hr.kept q k2 k1, fun ho ↦ (hr.own q ho).elim k2 fun hu ↦ unm_none hu k1, fun b hb hx ↦
      (em (b ∈ σ0.live)).elim (fun h0 ↦ k3 b h0 hx) fun h0 ↦ (hr.new b hb h0 q hx).elim k2 fun hu ↦ unm_none hu k1⟩
  · obtain ⟨k1, k2, -⟩ := key q hq
    have k4 := image_off_frame hi hS hp.rtPre.1.1 hq
    exact hr.fixed q k1 k2 k4.1 k4.2 h1

/-- **`ColdAt` at a later point of the build before the setup**, from 118. -/
theorem ColdAt.past (h : ColdAt proveImage rt σ0 tb off line m0) (hl : ImageLink proveImage tb) (hi : ImageOffFrame S tb
    m0) (hS : 8 ≤ S)
    (hp : BuildPreAt (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0)
    (hr : PastAt (some n) rt S σ0 1 pool wp cell (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0 σ d) :
    ColdAt proveImage rt σ tb off line d := by
  have hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → lineBlock line ∈ σ0.live := fun q hq ↦
    (h.scratch 0 Nat.one_pos).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq)
  have key : ∀ q, InRegions (imageRegions proveImage tb) q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ∀ b ∈ σ0.live,
      ¬ InRange b.1 b.2 q :=
    fun q ⟨r, hr, hq⟩ ↦ ⟨BarFix.mapped (h.image r hr).1 hq, (h.image r hr).2 q hq⟩
  have loose : ∀ q, InRegions (imageRegions proveImage tb) q → ¬ LooseA σ0 1 (coldScratch tb off line) a m0 q :=
      fun q hq hx ↦ by
    obtain ⟨k1, k2, k3⟩ := key q hq
    rcases hx with (hx | hx | ⟨i, -, hx⟩) | ⟨b, hb, hx⟩
    · exact k2 hx
    · rw [Option.isNone_iff_eq_none.mp hx] at k1; cases k1
    · exact k3 _ (hline q hx) hx
    · exact k3 b (taken_live hp hb) hx
  refine h.later hl hr.rt.1 hr.rt.2.2.2.2.2.2.2.1 (holeUnmapped_of h.hole hr.hole) hr.rt.2.2.1.tls (fun q hq ↦ ?_) fun q
      hq h1 h2 ↦ ?_
  · obtain ⟨k1, k2, k3⟩ := key q hq
    exact ⟨hr.kept q (loose q hq) k1, fun ho ↦ (hr.own q ho).elim k2 fun hu ↦ unm_none hu k1, fun b hb hx ↦
      (em (b ∈ σ0.live)).elim (fun h0 ↦ k3 b h0 hx) fun h0 ↦ loose q hq (hr.rt.2.2.2.2.2.1 b hb h0 q hx)⟩
  · obtain ⟨k1, k2, k3⟩ := key q hq
    have k4 := image_off_frame hi hS hp.rtPre.1.1 hq
    refine hr.same q fun hx ↦ ?_
    rcases hx with (hx | hx | hx | (hx | hx) | hx) | hx | hx
    · refine k4.1 ?_
      unfold ProverAsm.Runtime.scratch at hx
      unfold scratchRet
      exact Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)
    · exact k2 hx
    · rw [Option.isNone_iff_eq_none.mp hx] at k1; cases k1
    · exact absurd hx.1 (by decide)
    · exact absurd hx.1 (by decide)
    · rcases hx with ⟨i, -, hx | hx⟩ | hx | hx
      · exact h2 hx
      · exact k3 _ (hline q hx) hx
      · exact k2 hx
      · rw [Option.isNone_iff_eq_none.mp hx] at k1; cases k1
    · exact k4.2 hx
    · exact h1 hx

/-- **The setup's stack** at its call, one word below the frame, from the frame's facts at 118. `hown`: what the runtime
owns there. -/
theorem setupStack_at {Si : Nat} (hi : ImageOffFrame S tb m0)
    (hp : BuildPreAt (some n) rt S σ0 1 pool wp cell tb (coldScratch tb off line) proveBuildLoc a m0) (hSi : Si + 8 ≤ S)
    (hown : ∀ q, σ.own q → σ0.own q ∨ Unm m0 q) (hr : rspOf m = Fragment.fragBase m0) (hdf : m.df = false)
    (hmap : ∀ q, scratchRet m0 S q → (m.dmem.get? q).isSome) : SetupStack proveImage Si σ tb line m := by
  obtain ⟨hstk, -, -, hoff, -, hgot⟩ := hp.rtPre
  have h8 : 8 ≤ (rspOf m0).toNat := Nat.le_trans (by omega) hstk.1
  have e : (rspOf m).toNat = (rspOf m0).toNat - 8 := by
    rw [hr]
    unfold Fragment.fragBase
    bv_omega
  have sub : ∀ {q}, scratchRet m Si q → scratchRet m0 S q := fun hq ↦ Fragment.callee_scratchRet hstk hSi hr hq
  have h1 := hstk.1
  have h2 := hstk.2.1
  refine ⟨⟨by omega, by omega, fun i hi ↦ hmap _ (sub (ProverAsm.Runtime.inRange_add hi))⟩, fun q hq ↦
      ⟨fun ho ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩,
    fun l hl i hi hx ↦ hgot l hl i hi (sub hx), hdf, ?_⟩
  · exact (hown q ho).elim (hoff q (sub hq)) fun hu ↦ unm_none hu (BarFix.mapped hstk.2.2 (sub hq))
  · exact (image_off_frame hi (by omega) h1 hx).1 (sub hq)
  · exact hp.frame.2.2.2.2.2.2.1 q (sub hq) ⟨_, List.mem_flatMap.mpr ⟨0, List.mem_range.mpr Nat.one_pos,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, hx⟩
  · have := hp.2.1
    omega

end

end

#guard_axioms ColdAt.later
#guard_axioms ColdAt.along
#guard_axioms ColdAt.past
#guard_axioms setupStack_at

end ProverAsm.Contract.Prove.EntryImage
