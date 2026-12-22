module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `walk::<Mem>`'s handlers: a walk's leaf that wrote only the frame (x86-64)

A handler's walk (`sym_walk` from `handlerS`, `On.handler_match`) reaches leaves whose writes lie
in byte ranges `lim` of the walk's regions (`writesWithin`). When every range is in the frame
(region `0`), off the locals (`localRanges`) and off what `Held` reads there (`fp` at `92`,
`next_free` at `956`, the rows at `1488`: `spillRanges`), a check on the leaf (`frameFree`), the
leaf's machine is still at the loop's state (`On`), the handler kept the locals (`KeepsLocals`) and
the run since the entry is a `Step` of the loop with no change of state: `On.leaf`.

- `Step.of_fixed`: writes inside the fixed regions are a `Step` from `s` to itself.
- `On.leaf`: the wrapper, from the leaf's `Match` and the two checks.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (tableNew)

@[expose] public section

/-- What `Held` reads in the frame, as ranges `(offset, bytes)` of region `0` (a slot `o` at
`o + 8`): `fp` (`92`, `u32`), `next_free` (`956`, `u32`), the `RowSet` (`1488`, 192 bytes). -/
def spillRanges : List (Nat × Nat) := [(100, 4), (964, 4), (1496, 192)]

/-- **A leaf's writes are a handler's spills**: the frame is not read-only; each range of `lim` is
in region `0`, inside the frame, and misses `spillRanges` and the locals (`localRanges hl`). -/
def frameFree (hl : Bool) (ro : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  !ro.contains 0 && lim.all fun q ↦ q.1 == 0 && decide (q.2.2 ≤ frameBytes) &&
    (spillRanges ++ localRanges hl).all fun r ↦ decide (q.2.2 ≤ r.1) || decide (r.1 + r.2 ≤ q.2.1)

section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {m m' : MachineData}

/-- **Writes inside the fixed regions are a step** of the loop from `s` to itself. -/
theorem Step.of_fixed (h : On c s L m) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → InRegions c.fixedRegs p) :
    Step c s s [] m m' := by
  have ht : tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  refine ⟨(h.frame_of_fixed hk hs hW).mono (fun p hp ↦ .inl (hW p hp)) (fun _ h ↦ h.elim),
    fun b ↦ ?_, fun b hb ↦ ?_, fun _ ↦ rfl, rfl, rfl, rfl, rfl⟩
  · simp only [ht, List.append_nil]
    constructor
    · intro hb
      by_cases hb' : b ∈ s.blocks
      · exact .inr hb'
      · exact .inl ⟨hb, hb'⟩
    · rintro (⟨hb, -⟩ | hb)
      · exact hb
      · exact (h.held.live b hb).1
  · simp only [ht, List.append_nil] at hb
    exact .inl hb

omit [Host] in
/-- A byte of the slot `o`'s `n` bytes is region `0`'s, at the offsets `[o + 8, o + 8 + n)`. -/
theorem slot_range (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat} (hle : o + 8 + n ≤ frameBytes)
    (hn : 0 < n) {p : BitVec 64} (h : InRange (c.slot o) n p) :
    (c.R - 8#64).toNat + (o + 8) ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (o + 8) + n := by
  have ha : c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by simpa using c.slot_add o 0
  have hF : frameBytes = 2696 := rfl
  unfold NoWrap at hnw
  rw [hF] at hnw hle
  have hta : (c.slot o).toNat = (c.R - 8#64).toNat + (o + 8) := by
    rw [ha, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := o + 8) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [inRange_iff (by rw [hta]; omega), hta] at h
  exact h

omit [Host] in
/-- A byte of `fp`, `next_free` or the rows is region `0`'s, in a range of `spillRanges`. -/
theorem spill_range (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64}
    (hp : InRange (c.slot 92) 4 p ∨ InRange (c.slot 956) 4 p ∨ InRange c.rows 192 p) :
    ∃ r ∈ spillRanges, (c.R - 8#64).toNat + r.1 ≤ p.toNat ∧
      p.toNat < (c.R - 8#64).toNat + r.1 + r.2 := by
  rcases hp with h | h | h
  · exact ⟨(100, 4), by simp [spillRanges], slot_range hnw (by decide) (by decide) h⟩
  · exact ⟨(964, 4), by simp [spillRanges], slot_range hnw (by decide) (by decide) h⟩
  · exact ⟨(1496, 192), by simp [spillRanges], slot_range (o := 1488) hnw (by decide) (by decide) h⟩

/-- **A walk's leaf that wrote only the handler's spills**: from the loop's state `s` at `m` (the
walk's environment `c.env m ex ro ret`), a machine `m'` the leaf's state `S` describes, with RSP
`R` (`.ptr 0 8`), whose writes lie in `lim` (`writesWithin`), which `frameFree` checks, is at the
loop's state `s` again, has kept the locals, and the run is a step from `s` to itself. -/
theorem On.leaf (h : On c s L m) {ex : List Region} {ro : List Nat}
    {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) {hl : Bool}
    (hok : frameFree hl ro lim = true) :
    On c s L m' ∧ KeepsLocals c hl m m' ∧ Step c s s [] m m' := by
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs := hm.sameOutside_within hwf hw
  have hnw := h.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  simp only [frameFree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq, List.all_eq_true, List.mem_append, Bool.or_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨hro0, hall⟩ := hok
  -- A written byte is in the frame, in a range of `lim` that misses `rs`'s.
  have hin : ∀ p, (∃ q ∈ lim, ∃ b sz, (c.env m ex ro ret).regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      InRange (c.R - 8#64) frameBytes p ∧ ∀ r, r ∈ spillRanges ∨ r ∈ localRanges hl →
        ¬ ((c.R - 8#64).toNat + r.1 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + r.1 + r.2) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    obtain ⟨⟨hq0, hqF⟩, hmiss⟩ := hall q hq
    rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    unfold NoWrap at hnw
    refine ⟨by rw [inRange_iff hnw]; omega, fun r hr ⟨h3, h4⟩ ↦ ?_⟩
    have := hmiss r hr
    omega
  have hdf : m'.df = false := hm.df.trans h.df
  have hrs : rspOf m' = c.R := by
    have := hm.regs .rsp _ hrsp
    show m'.regs.get64 .rsp = c.R
    rw [this]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  refine ⟨h.of_spills hrs hdf hk hs fun p hp ↦ ?_, ?_,
    Step.of_fixed h hk hs fun p hp ↦ c.frame_or_name (.inl (hin p hp).1)⟩
  · obtain ⟨hf, hmiss⟩ := hin p hp
    refine ⟨.inl hf, fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inl h1); exact hmiss r (.inl hr) hr'
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inl h1)); exact hmiss r (.inl hr) hr'
    · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inr h1)); exact hmiss r (.inl hr) hr'
    · obtain ⟨r, hr, hr'⟩ := local_range (hl := hl) hnw (.inl h1); exact hmiss r (.inr hr) hr'
  · intro p hp
    obtain ⟨r, hr, hr'⟩ := local_range hnw hp
    exact hs p fun hw ↦ (hin p hw).2 r (.inr hr) hr'

end

end

end ProverX64V3Clmul.Execute.WalkMem
