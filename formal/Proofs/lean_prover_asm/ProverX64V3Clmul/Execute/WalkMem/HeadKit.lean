module

public import ProverX64V3Clmul.Execute.WalkMem.Leaf

/-!
# `walk::<Mem>`'s loop head: a leaf that wrote the iteration's locals (x86-64)

The loop's head (`.LBB484_1` to `.LBB484_27`) writes the iteration's locals (the pc at `20`, `80`
and `432`, the step count at `1232`, `fp` at `48`, the program at `72`, the reduction constant at
`128`), which a handler's leaf must not (`frameFree`). `headFree` checks a leaf's writes against
the fixed locals and what `Held` reads only (`slotRanges`, `spillRanges`); `On.headLeaf` is
`On.leaf` for such a leaf: the loop's state kept and a `Step` from `s` to itself.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **A head's leaf's writes**: the frame is not read-only; each range of `lim` is in region `0`,
inside the frame, off `spillRanges` and `slotRanges`, or in the `Mem`'s hint name or pc
(`Ctx.memScratch`). -/
def headFree (ro : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  !ro.contains 0 && lim.all fun q ↦
    (q.1 == 0 && decide (q.2.2 ≤ frameBytes) &&
      (spillRanges ++ slotRanges).all fun r ↦ decide (q.2.2 ≤ r.1) || decide (r.1 + r.2 ≤ q.2.1)) ||
    (q.1 == 2 && (decide (744 ≤ q.2.1) && decide (q.2.2 ≤ 760) ||
      decide (764 ≤ q.2.1) && decide (q.2.2 ≤ 768)))

section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {m m' : MachineData}

/-- **A walk's leaf that wrote only the handler's spills**: from the loop's state `s` at `m` (the
walk's environment `c.env m ex ro ret`), a machine `m'` the leaf's state `S` describes, with RSP
`R` (`.ptr 0 8`), whose writes lie in `lim` (`writesWithin`), which `frameFree` checks, is at the
loop's state `s` again, has kept the locals, and the run is a step from `s` to itself. -/
theorem On.headLeaf (h : On c s L m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : headFree ro lim = true) :
    On c s L m' ∧ Step c s s [] m m' := by
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs := hm.sameOutside_within hwf hw
  have hnw := h.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  simp only [headFree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq, List.all_eq_true, List.mem_append, Bool.or_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨hro0, hall⟩ := hok
  have hb2 : (c.env m ex ro ret).regions[2]? = some (c.ma, memBytes) := rfl
  -- The frame and the `Mem` are apart.
  have hap : Apart (c.R - 8#64) frameBytes c.ma memBytes :=
    h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide) rfl rfl
  have hnwM : NoWrap c.ma memBytes := h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  -- A written byte is in the frame, in a range of `lim` that misses `rs`'s, or the hint name's
  -- and not the frame's.
  have hin : ∀ p, (∃ q ∈ lim, ∃ b sz, (c.env m ex ro ret).regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      (InRange (c.R - 8#64) frameBytes p ∧ ∀ r, r ∈ spillRanges ∨ r ∈ slotRanges →
        ¬ ((c.R - 8#64).toNat + r.1 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + r.1 + r.2)) ∨
      (c.memScratch p ∧ ¬ InRange (c.R - 8#64) frameBytes p) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rcases hall q hq with ⟨⟨hq0, hqF⟩, hmiss⟩ | ⟨hq2, ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩⟩
    · rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold NoWrap at hnw
      refine .inl ⟨by rw [inRange_iff hnw]; omega, fun r hr ⟨h3, h4⟩ ↦ ?_⟩
      have := hmiss r hr
      omega
    · rw [hq2, hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hn := name_range hnwM (p := p) (by omega) (by omega)
      have hpM : InRange c.ma memBytes p := by
        unfold NoWrap at hnwM
        rw [inRange_iff hnwM]
        have : memBytes = 768 := rfl
        omega
      exact .inr ⟨.inl hn, fun hf ↦ not_inRange_of_apart hap.symm hnwM hnw hpM hf⟩
    · rw [hq2, hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hM : memBytes = 768 := rfl
      have hnwM' := hnwM
      unfold NoWrap at hnwM'
      rw [hM] at hnwM'
      have h764 : (c.ma + 764#64).toNat = c.ma.toNat + 764 := by
        rw [BitVec.toNat_add, show (764#64).toNat = 764 from rfl, Nat.mod_eq_of_lt (by omega)]
      have hn : InRange (c.ma + 764#64) 4 p := by
        rw [inRange_iff (by rw [h764]; omega), h764]
        omega
      have hpM : InRange c.ma memBytes p := by
        unfold NoWrap at hnwM
        rw [inRange_iff hnwM, hM]
        omega
      exact .inr ⟨.inr hn, fun hf ↦ not_inRange_of_apart hap.symm hnwM hnw hpM hf⟩
  have hdf : m'.df = false := hm.df.trans h.df
  have hrs : rspOf m' = c.R := by
    have := hm.regs .rsp _ hrsp
    show m'.regs.get64 .rsp = c.R
    rw [this]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  -- A frame byte of a local or of what `Held` reads there is not written.
  have hspill : ∀ p : BitVec 64, (∃ r : Nat × Nat, (r ∈ spillRanges ∨ r ∈ slotRanges) ∧
      (c.R - 8#64).toNat + r.1 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + r.1 + r.2) →
      ¬ (∃ q ∈ lim, ∃ b sz, (c.env m ex ro ret).regions[q.1]? = some (b, sz) ∧
        b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) := by
    rintro p ⟨r, hr, hr'⟩ hw
    rcases hin p hw with ⟨-, hmiss⟩ | ⟨-, hnf⟩
    · exact hmiss r hr hr'
    · have hle : r.1 + r.2 ≤ frameBytes := by
        rcases hr with hr | hr
        · exact spillRanges_le r hr
        · exact slotRanges_le r hr
      have hnw' := hnw
      unfold NoWrap at hnw'
      exact hnf (by rw [inRange_iff hnw']; omega)
  have hW : ∀ p, (∃ q ∈ lim, ∃ b sz, (c.env m ex ro ret).regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p := fun p hp ↦
    (hin p hp).imp (·.1) (·.1)
  refine ⟨h.of_spills hrs hdf hk hs fun p hp ↦ ?_,
    Step.of_fixed h hk hs fun p hp ↦ c.frame_or_name (hW p hp)⟩
  · refine ⟨hW p hp, fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inl h1); exact hspill p ⟨r, .inl hr, hr'⟩ hp
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inl h1)); exact hspill p ⟨r, .inl hr, hr'⟩ hp
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inr h1)); exact hspill p ⟨r, .inl hr, hr'⟩ hp
    · obtain ⟨r, hr, hr'⟩ := slot_ranges hnw h1
      exact hspill p ⟨r, .inr hr, hr'⟩ hp


end

end

end ProverX64V3Clmul.Execute.WalkMem
