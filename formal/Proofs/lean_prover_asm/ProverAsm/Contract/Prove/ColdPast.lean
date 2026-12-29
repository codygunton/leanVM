module

public import ProverAsm.Contract.Prove.ColdMoved
public import ProverAsm.Layout.X64.Build.PastL
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-!
# The build's own facts at the moved start

- `ColdAt.pastL`: `ColdAt` at a later point, from `PastLAt (some n)`, with the line there.
- `BeforeSetup.of_along`, `BeforeSetup.of_past`: what `Moved` asks of the build before the setup, from its facts at the
  test of `POOL` (`Along`, or `PastAt (some n)`). The setup's call state `m` differs from the test's state `d` in the 16
  bytes below the frame.
- `BeforeSetup.of_pastL`: the same from `PastLAt (some n)`, after the fragment gave back the blocks `fr`. `m` differs
from `d` on the stack and in `IN_TASK`.
- `Moved.along`: `Along` from the moved start to the state after the setup, with the real runtime `rt`. (`Along.past`
then gives `PastAt none`.)
- `Moved.fresh`: a block that the build got before the setup is still one that it got after the moved start.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open NativeRustcX64.Sym.Cfg (Unm)

set_option Elab.async false

public section

section
variable [Kraken.Labels] {rt rt₀ : Runtime} {σ0 σ σ' : RtState} {tb p wp pool wp0 cell : BitVec 64} {off n S Si : Nat}
    {line line0 : BitVec 64 × Nat}
    {gone fr : List (BitVec 64 × Nat)} {l : Nat → BitVec 64 × Nat}
  {m0 m d e : MachineData} {d' : DataMem} {q : BitVec 64} {a : BuildArgs}

omit [Kraken.Labels] in
/-- The 16 bytes below the frame are on the stack. -/
theorem below_stack (h16 : 16 ≤ S) (hS : S ≤ (rspOf m0).toNat) (hq : InRange (rspOf m0 - 16#64) 16 q) :
    scratchRet m0 S q := by
  have h1 := (rspOf m0).isLt
  have e1 := Fragment.sub_toNat (x := rspOf m0) (n := 16) (by omega)
  have e2 := Fragment.sub_toNat hS
  have hq : InRange (rspOf m0 - BitVec.ofNat 64 16) 16 q := hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1] at hq
  unfold scratchRet
  by_cases ht : (rspOf m0).toNat + 8 ≤ 2 ^ 64
  · rw [NativeRustcX64.Sym.inRange_iff (by rw [e2]; omega), e2]
    omega
  · unfold InRange
    rw [BitVec.toNat_sub, e2]
    omega

/-- **Before the first dispatch**, from `Along` at the test. -/
theorem BeforeSetup.of_along (hc : ColdAt proveImage rt σ tb off line m)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) (hk : Kept d.dmem m.dmem)
    (hs : SameOutside d.dmem m.dmem (InRange (rspOf m0 - 16#64) 16)) (h16 : 16 ≤ S) (hS : S ≤ (rspOf m0).toNat) :
    BeforeSetup rt S σ0 tb off [lineBlock line] line m0 σ m where
  cold := hc
  threads := hr.threads
  own q h := (hr.own q h).imp_right .inl
  live b hb := .inr (hr.live b hb)
  lineOld _ := List.mem_singleton_self _
  new b hb hn q hq := (hr.new b hb hn q hq).imp_right .inl
  kept q ho _ hm := hk q (hr.kept q ho hm)
  same q hm ho h1 hf ht _ _ := (hs q fun hx ↦ h1 (below_stack h16 hS hx)).trans (hr.fixed q hm ho h1 hf ht)

/-- **A loose byte of the build before the setup** is the runtime's at the start, not data memory then, or in the
start's line or a block given back. -/
theorem loose_cold (hx : LooseF σ0 1 (coldScratch tb off line0) fr m0 q) :
    σ0.own q ∨ Unm m0 q ∨ InRegions (lineBlock line0 :: fr) q := by
  rcases hx with (hx | hx | ⟨i, -, hx⟩) | ⟨b, hb, hx⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr ⟨_, List.mem_cons_self, hx⟩)
  · exact .inr (.inr ⟨b, List.mem_cons_of_mem _ hb, hx⟩)

/-- The start's line, if it has a byte, is live at the start. -/
theorem line_live0 (hc0 : ColdAt proveImage rt σ0 tb off line0 m0) (hq : InRange (lineBlock line0).1 (lineBlock line0).2
    q) : lineBlock line0 ∈ σ0.live :=
  (hc0.scratch 0 Nat.one_pos).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq)

/-- **`ColdAt` at a later point of the build before the setup**, with the line there. -/
theorem ColdAt.pastL (hc0 : ColdAt proveImage rt σ0 tb off line0 m0) (hl : ImageLink proveImage tb)
    (hi : ImageOffFrame S tb m0) (hS8 : 8 ≤ S)
    (h : BuildPreAt (some n) rt₀ S σ0 1 pool wp0 cell tb (coldScratch tb off line0) proveBuildLoc a m0)
    (hr : PastLAt (some n) rt S σ0 1 pool wp0 cell (coldScratch tb off line0) a (tb + addrOf inTaskDtpoffLabel) m0 l fr
      (fun _ ↦ False) σ d) : ColdAt proveImage rt σ tb off (l 0) d := by
  have key : ∀ q, InRegions (imageRegions proveImage tb) q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ∀ b ∈ σ0.live,
      ¬ InRange b.1 b.2 q :=
    fun q ⟨r, hr, hq⟩ ↦ ⟨BarFix.mapped (hc0.image r hr).1 hq, (hc0.image r hr).2 q hq⟩
  have loose : ∀ q, InRegions (imageRegions proveImage tb) q → ¬ LooseF σ0 1 (coldScratch tb off line0) fr m0 q :=
      fun q hq hx ↦ by
    obtain ⟨k1, k2, k3⟩ := key q hq
    rcases loose_cold hx with hx | hx | ⟨b, hb, hx⟩
    · exact k2 hx
    · exact unm_none hx k1
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact k3 _ (line_live0 hc0 hx) hx
      · exact k3 b (taken_live h (hr.sub b hb)) hx
  have ht : TlsScratch σ 1 (fun _ ↦ tb) off (fun _ ↦ l 0) d.dmem := tlsScratch_one.1 hr.rt.2.2.1.tls
  refine hc0.later hl hr.rt.1 hr.rt.2.2.2.2.2.2.2.1 (holeUnmapped_of hc0.hole hr.hole) ht (fun q hq ↦ ?_) fun q
      hq h1 h2 ↦ ?_
  · obtain ⟨k1, k2, k3⟩ := key q hq
    exact ⟨hr.kept q (loose q hq) k1, fun ho ↦ loose q hq (hr.own q ho), fun b hb hx ↦
      (em (b ∈ σ0.live)).elim (fun h0 ↦ k3 b h0 hx) fun h0 ↦ loose q hq (hr.new b hb h0 q hx)⟩
  · obtain ⟨k1, k2, k3⟩ := key q hq
    have k4 := image_off_frame hi hS8 h.rtPre.1.1 hq
    refine hr.same q fun hx ↦ ?_
    rcases hx with (hx | hx | hx | (hx | hx) | ⟨i, -, hx | hx⟩ | hx | hx) | hx | hx | hx | hx
    · refine k4.1 ?_
      unfold ProverAsm.Runtime.scratch at hx
      unfold scratchRet
      exact Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)
    · exact k2 hx
    · exact unm_none hx k1
    · exact absurd hx.1 (by decide)
    · exact absurd hx.1 (by decide)
    · exact h2 hx
    · exact k3 _ (line_live0 hc0 hx) hx
    · exact k2 hx
    · exact unm_none hx k1
    · exact k4.2 hx
    · exact h1 hx
    · exact loose q hq (.inr hx)
    · exact hx

/-- **Before the setup at a later dispatch**, after the fragment gave back the blocks `fr`, from `PastLAt (some n)`
before the call that sets the pool up. -/
theorem BeforeSetup.of_pastL (hc0 : ColdAt proveImage rt σ0 tb off line0 m0)
    (hc : ColdAt proveImage rt σ tb off (l 0) m)
    (h : BuildPreAt (some n) rt₀ S σ0 1 pool wp0 cell tb (coldScratch tb off line0) proveBuildLoc a m0)
    (hr : PastLAt (some n) rt S σ0 1 pool wp0 cell (coldScratch tb off line0) a (tb + addrOf inTaskDtpoffLabel) m0 l fr
      (fun _ ↦ False) σ d) (hk : Kept d.dmem m.dmem)
    (hs : SameOutside d.dmem m.dmem fun q ↦ scratchRet m0 S q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    BeforeSetup rt S σ0 tb off (lineBlock line0 :: fr) (l 0) m0 σ m := by
  have hla0 : LiveApart σ0 m0.dmem := hc0.run.2.1
  have hgl : ∀ {b q}, b ∈ lineBlock line0 :: fr → InRange b.1 b.2 q → b ∈ σ0.live := fun hb hq ↦
    (List.mem_cons.mp hb).elim (fun e ↦ e ▸ line_live0 hc0 (e ▸ hq)) fun hb ↦ taken_live h (hr.sub _ hb)
  exact {
    cold := hc
    threads := hr.rt.2.2.2.2.2.2.2
    own := fun q hq ↦ loose_cold (hr.own q hq)
    live := fun b hb ↦ (hr.live_or hb).elim (fun hx ↦ .inl (by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact List.mem_cons_self)) fun hx ↦ hx.imp_left (List.mem_cons_of_mem _)
    lineOld := fun hb ↦ by
      have hp := (hla0.2.2 _ hb).2.2.2.2.1
      have hq := inRange_self (a := (lineBlock (l 0)).1) hp
      rcases loose_cold (hr.lines 0 Nat.one_pos _ hq) with hx | hx | ⟨b, hb', hx⟩
      · obtain ⟨i, hi, he⟩ := range_offset hq
        exact absurd (he ▸ hx) (hla0.1 _ hb i hi)
      · exact (unm_none hx (live_isSome hla0 hb hq)).elim
      · exact live_eq hla0 hb (hgl hb' hx) hq hx ▸ hb'
    new := fun b hb hn q hq ↦ loose_cold (hr.new b hb hn q hq)
    kept := fun q ho hg hm ↦ hk q (hr.kept q (fun hx ↦ not_loose hm ho hg (loose_cold hx)) hm)
    same := fun q hm ho h1 hf ht hcell hg ↦ by
      refine (hs q fun hx ↦ hx.elim h1 ht).trans (hr.same q fun hx ↦ ?_)
      rcases hx with (hx | hx | hx | (hx | hx) | ⟨i, -, hx | hx⟩ | hx | hx) | hx | hx | hx | hx
      · refine h1 ?_
        unfold ProverAsm.Runtime.scratch at hx
        unfold scratchRet
        exact Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)
      · exact ho hx
      · exact unm_none hx hm
      · exact absurd hx.1 (by decide)
      · exact absurd hx.1 (by decide)
      · exact hcell hx
      · exact hg ⟨_, List.mem_cons_self, hx⟩
      · exact ho hx
      · exact unm_none hx hm
      · exact hf hx
      · exact ht hx
      · obtain ⟨b, hb, hx⟩ := hx
        exact hg ⟨b, List.mem_cons_of_mem _ hb, hx⟩
      · exact hx }

/-- **Before the setup at a later dispatch** that gave no block back, from `PastAt (some n)` at the test. -/
theorem BeforeSetup.of_past (hc0 : ColdAt proveImage rt σ0 tb off line m0) (hc : ColdAt proveImage rt σ tb off line m)
    (h : BuildPreAt (some n) rt₀ S σ0 1 pool wp0 cell tb (coldScratch tb off line) proveBuildLoc a m0)
    (hr : PastAt (some n) rt S σ0 1 pool wp0 cell (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0 σ d)
    (hk : Kept d.dmem m.dmem) (hs : SameOutside d.dmem m.dmem (InRange (rspOf m0 - 16#64) 16)) (h16 : 16 ≤ S)
    (hS : S ≤ (rspOf m0).toNat) : BeforeSetup rt S σ0 tb off [lineBlock line] line m0 σ m :=
  .of_pastL hc0 hc h (hr.toL h) hk fun q hq ↦ hs q fun hx ↦ hq (.inl (below_stack h16 hS hx))

/-- **`Along` from the moved start** to the state after the setup. -/
theorem Moved.along (B : BeforeSetup rt S σ0 tb off gone line m0 σ m) (su : SetUp proveImage rt Si σ σ' tb off line n p
    wp m e)
    (M : Moved σ0 tb off gone m0 e d') (hsi : ∀ q, scratchRet m Si q → scratchRet m0 S q) :
    Along rt S (movedRt σ0 σ σ' gone (lineBlock line)) (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d' } σ' e where
  rt := su.run
  own q hq := .inl (.inl hq)
  live b hb := (mem_movedRt.mp hb).1
  new b hb hn q hq := .inl (.inr ⟨b, Classical.byContradiction fun hx ↦ hn (mem_movedRt.mpr ⟨hb, hx⟩), hq⟩)
  threads := ⟨rfl, rfl⟩
  hole q hq _ := su.hole q hq
  kept q ho hm := by
    have hm : (d'.get? q).isSome := hm
    by_cases hn : WasNew σ0 tb off gone m0 q
    · rwa [M.new q hn] at hm
    · rw [M.old q hn] at hm
      have h0 : ¬ σ0.own q := fun h ↦ hn (.inl h)
      have hg : ¬ InRegions gone q := fun h ↦ hn (.inr (.inr (.inl (.inr h))))
      exact su.kept.kept q (B.kept q h0 hg hm) fun hx ↦ not_loose hm h0 hg (B.own q hx)
  fixed q _ _ h1 hf ht := (M.after B su hsi h1 hf ht).symm

/-- **A block that the build got before the setup** is one that it got after the moved start, if it is not the line at
the setup's call. -/
theorem Moved.fresh {b : BitVec 64 × Nat} (su : SetUp proveImage rt Si σ σ' tb off line n p wp m e)
    (h : FreshK σ0 σ m0 b d) (hne : b ≠ lineBlock line) :
    FreshK (movedRt σ0 σ σ' gone (lineBlock line)) σ' { m0 with dmem := d' } b e := by
  obtain ⟨h1, h2, -, h4, -⟩ := h
  have hl := su.kept.live b h1
  have hs : SinceStart σ0 σ gone (lineBlock line) b := ⟨h1, fun h ↦ absurd h h2, hne⟩
  exact ⟨hl, fun hx ↦ (mem_movedRt.mp hx).2 hs, (su.run.2.1.2.2 b hl).1, h4, fun i hi ↦ .inl (.inr ⟨b, hs,
    inRange_offset hi⟩)⟩

/-- **The bytes of such a block are as before the setup.** -/
theorem Moved.fresh_same {b : BitVec 64 × Nat} (B : BeforeSetup rt S σ0 tb off gone line m0 σ m)
    (su : SetUp proveImage rt Si σ σ' tb off line n p wp m e)
    (hstk : ∀ q, scratchRet m Si q → scratchRet m0 S q)
    (hm0 : ∀ q, scratchRet m0 S q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ InRegions gone q)
    (h1 : b ∈ σ.live) (h2 : b ∉ σ0.live) (hq : InRange b.1 b.2 q) : e.dmem.get? q = m.dmem.get? q := by
  have hla := B.cold.run.2.1
  refine su.kept.same q (live_isSome hla h1 hq) (fun ho ↦ ?_) (fun hx ↦ ?_) fun o ho hx ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact hla.1 b h1 i hi ho
  · obtain ⟨m1, o1, g1⟩ := hm0 q (hstk q hx)
    exact not_loose m1 o1 g1 (B.new b h1 h2 q hq)
  · have hs : o ∈ setupObjs := (by decide +kernel : Obj.static (poolLabel, 16) :: spawnObjs ⊆ setupObjs) ho
    exact ((B.cold.image _ (Obj.region (setupObj_in setup_sub_prove hs))).2 q hx).2 b h1 hq

end

end

#guard_axioms BeforeSetup.of_along
#guard_axioms BeforeSetup.of_past
#guard_axioms Moved.along
#guard_axioms Moved.fresh
#guard_axioms Moved.fresh_same

end ProverAsm.Contract.Prove.EntryImage
