module

public import ProverAsm.Contract.Prove.ColdMoved
public import ProverAsm.Layout.X64.Build.PastL
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-!
# The build's own facts at the moved start

- `BeforeSetup.of_along`, `BeforeSetup.of_past`: what `Moved` asks of the build before the setup, from its facts at the
test of `POOL` (`Along`, or
  `PastAt (some n)`). The setup's call state `m` differs from the test's state `d` in the 16 bytes below the frame.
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
    {line : BitVec 64 × Nat}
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
theorem BeforeSetup.of_along (hc0 : ColdAt proveImage rt σ0 tb off line m0) (hc : ColdAt proveImage rt σ tb off line m)
    (hr : Along rt S σ0 (tb + addrOf inTaskDtpoffLabel) m0 σ d) (hk : Kept d.dmem m.dmem)
    (hs : SameOutside d.dmem m.dmem (InRange (rspOf m0 - 16#64) 16)) (h16 : 16 ≤ S) (hS : S ≤ (rspOf m0).toNat) :
    BeforeSetup rt S σ0 tb off line m0 σ m where
  cold := hc
  threads := hr.threads
  own := hr.own
  live := hr.live
  lineLive := (hc0.scratch 0 Nat.one_pos).2.1
  new := hr.new
  kept q ho hm := hk q (hr.kept q ho hm)
  same q hm ho h1 hf ht _ _ := (hs q fun hx ↦ h1 (below_stack h16 hS hx)).trans (hr.fixed q hm ho h1 hf ht)

/-- **Before the setup at a later dispatch**, from `PastAt (some n)` at the test. -/
theorem BeforeSetup.of_past (hc0 : ColdAt proveImage rt σ0 tb off line m0) (hc : ColdAt proveImage rt σ tb off line m)
    (h : BuildPreAt (some n) rt₀ S σ0 1 pool wp0 cell tb (coldScratch tb off line) proveBuildLoc a m0)
    (hr : PastAt (some n) rt S σ0 1 pool wp0 cell (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0 σ d)
    (hk : Kept d.dmem m.dmem)
    (hs : SameOutside d.dmem m.dmem (InRange (rspOf m0 - 16#64) 16)) (h16 : 16 ≤ S) (hS : S ≤ (rspOf m0).toNat) :
    BeforeSetup rt S σ0 tb off line m0 σ m := by
  have hline : ∀ {q}, InRange (lineBlock line).1 (lineBlock line).2 q → lineBlock line ∈ σ0.live := fun hq ↦
    (hc0.scratch 0 Nat.one_pos).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hq)
  have hla : LiveApart σ d.dmem := hr.rt.1.2.1
  -- what may be loose is the runtime's, unmapped, or in a block that is live at both ends
  have loose : ∀ {q}, LooseA σ0 1 (coldScratch tb off line) a m0 q → σ0.own q ∨ Unm m0 q ∨ ∃ b ∈ σ0.live,
      InRange b.1 b.2 q := fun hx ↦ by
    rcases hx with (hx | hx | ⟨i, -, hx⟩) | ⟨b, hb, hx⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr ⟨_, hline hx, hx⟩)
    · exact .inr (.inr ⟨b, taken_live h hb, hx⟩)
  exact {
    cold := hc
    threads := hr.rt.2.2.2.2.2.2.2
    own := hr.own
    live := hr.live
    lineLive := (hc0.scratch 0 Nat.one_pos).2.1
    new := fun b hb hn q hq ↦ by
      rcases loose (hr.rt.2.2.2.2.2.1 b hb hn q hq) with hx | hx | ⟨c, hc', hx⟩
      · exact .inl hx
      · exact .inr hx
      · exact absurd (live_eq hla hb (hr.live c hc') hq hx ▸ hc') hn
    kept := fun q ho hm ↦ hk q (by
      by_cases hl : LooseA σ0 1 (coldScratch tb off line) a m0 q
      · rcases loose hl with hx | hx | ⟨c, hc', hx⟩
        · exact absurd hx ho
        · exact (unm_none hx hm).elim
        · exact live_isSome hla (hr.live c hc') hx
      · exact hr.kept q hl hm)
    same := fun q hm ho h1 hf ht hcell hln ↦ by
      refine (hs q fun hx ↦ h1 (below_stack h16 hS hx)).trans (hr.same q fun hx ↦ ?_)
      rcases hx with (hx | hx | hx | (hx | hx) | ⟨i, -, hx | hx⟩ | hx | hx) | hx | hx
      · refine h1 ?_
        unfold ProverAsm.Runtime.scratch at hx
        unfold scratchRet
        exact Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _)
      · exact ho hx
      · exact unm_none hx hm
      · exact absurd hx.1 (by decide)
      · exact absurd hx.1 (by decide)
      · exact hcell hx
      · exact hln hx
      · exact ho hx
      · exact unm_none hx hm
      · exact hf hx
      · exact ht hx }

/-- **`Along` from the moved start** to the state after the setup. -/
theorem Moved.along (B : BeforeSetup rt S σ0 tb off line m0 σ m) (su : SetUp proveImage rt Si σ σ' tb off line n p wp m
    e)
    (M : Moved σ0 tb off line m0 e d') (hsi : ∀ q, scratchRet m Si q → scratchRet m0 S q) :
    Along rt S (movedRt σ0 σ σ') (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d' } σ' e where
  rt := su.run
  own q hq := .inl (.inl hq)
  live b hb := (mem_movedRt.mp hb).1
  new b hb hn q hq := .inl (.inr (by
    have h1 : ¬ (b ∈ σ0.live ∨ b ∉ σ.live) := fun hx ↦ hn (mem_movedRt.mpr ⟨hb, hx⟩)
    exact ⟨b, Classical.byContradiction fun h2 ↦ h1 (.inr h2), fun h2 ↦ h1 (.inl h2), hq⟩))
  threads := ⟨rfl, rfl⟩
  hole q hq _ := su.hole q hq
  kept q ho hm := by
    have hm : (d'.get? q).isSome := hm
    by_cases hn : WasNew σ0 tb off line m0 q
    · rwa [M.new q hn] at hm
    · rw [M.old q hn] at hm
      have h0 : ¬ σ0.own q := fun h ↦ hn (.inl h)
      exact su.kept.kept q (B.kept q h0 hm) fun hx ↦ (B.own q hx).elim h0 fun hu ↦ unm_none hu hm
  fixed q _ _ h1 hf ht := (M.after B su hsi h1 hf ht).symm

/-- **A block that the build got before the setup** is one that it got after the moved start. -/
theorem Moved.fresh {b : BitVec 64 × Nat} (su : SetUp proveImage rt Si σ σ' tb off line n p wp m e)
    (h : FreshK σ0 σ m0 b d) :
    FreshK (movedRt σ0 σ σ') σ' { m0 with dmem := d' } b e := by
  obtain ⟨h1, h2, -, h4, -⟩ := h
  have hl := su.kept.live b h1
  exact ⟨hl, fun hx ↦ (mem_movedRt.mp hx).2.elim h2 fun h ↦ h h1, (su.run.2.1.2.2 b hl).1, h4, fun i hi ↦
      .inl (.inr ⟨b, h1, h2, inRange_offset hi⟩)⟩

/-- **The bytes of such a block are as before the setup.** -/
theorem Moved.fresh_same {b : BitVec 64 × Nat} (B : BeforeSetup rt S σ0 tb off line m0 σ m)
    (su : SetUp proveImage rt Si σ σ' tb off line n p wp m e)
    (hstk : ∀ q, scratchRet m Si q → scratchRet m0 S q) (hm0 : ∀ q, scratchRet m0 S q → (m0.dmem.get? q).isSome ∧
    ¬ σ0.own q)
    (h1 : b ∈ σ.live) (h2 : b ∉ σ0.live) (hq : InRange b.1 b.2 q) : e.dmem.get? q = m.dmem.get? q := by
  have hla := B.cold.run.2.1
  refine su.kept.same q (live_isSome hla h1 hq) (fun ho ↦ ?_) (fun hx ↦ ?_) fun o ho hx ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact hla.1 b h1 i hi ho
  · obtain ⟨m1, o1⟩ := hm0 q (hstk q hx)
    exact (B.new b h1 h2 q hq).elim o1 fun hu ↦ unm_none hu m1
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
