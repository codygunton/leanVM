module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# `walk::<Mem>`'s handlers: a walk's leaf that wrote only the frame (x86-64)

A handler's walk (`sym_walk` from `handlerS`, `On.handler_match`) reaches leaves whose writes lie
in byte ranges `lim` of the walk's regions (`writesWithin`). When every range is in the frame
(region `0`), off the locals (`localRanges`) and off what `Held` reads there (`fp` at `92`,
`next_free` at `956`, the rows at `1488`: `spillRanges`), or in the `Mem`'s hint name (region `2`,
bytes `744`–`760`, `Ctx.hintName`), a check on the leaf (`frameFree`), the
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
in region `0`, inside the frame, and misses `spillRanges` and the locals (`localRanges hl`), or is
in region `2` (the `Mem`) inside its hint name (bytes `744`–`760`). -/
def frameFree (hl : Bool) (ro : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  !ro.contains 0 && lim.all fun q ↦
    (q.1 == 0 && decide (q.2.2 ≤ frameBytes) &&
      (spillRanges ++ localRanges hl).all fun r ↦ decide (q.2.2 ≤ r.1) || decide (r.1 + r.2 ≤ q.2.1)) ||
    (q.1 == 2 && decide (744 ≤ q.2.1) && decide (q.2.2 ≤ 760))

/-- **A leaf's EDX is the pass's pc**, loaded from one of its two slots (`20`, `80`). -/
def dxOk (S : SState) : Bool :=
  S.reg .rdx == some (.load 0 28 4) || S.reg .rdx == some (.load 0 88 4)

/-- The spill ranges lie in the frame. -/
theorem spillRanges_le : ∀ r ∈ spillRanges, r.1 + r.2 ≤ frameBytes := by decide

/-- The fixed locals' ranges `(offset, bytes)` in region `0` at the loop's head (`slotBytes` with
no pc in place). -/
def headRanges : List (Nat × Nat) :=
  slotOffs.map (fun w ↦ (w.1 + 8, w.2)) ++
    [(1488, 4), (1364, 4), (1800, 8), (2120, 8), (2112, 8), (2640, 56)]

/-- The fixed locals' ranges `(offset, bytes)` in region `0` (`slotBytes`; `localRanges` without
the iteration's but the pc, which an op handler may reuse: the loop's head writes them again). -/
def slotRanges : List (Nat × Nat) := headRanges ++ [(28, 4), (88, 4)]

/-- The fixed locals' ranges at the loop's head lie in the frame. -/
theorem headRanges_le : ∀ r ∈ headRanges, r.1 + r.2 ≤ frameBytes := by decide

/-- The fixed locals' ranges lie in the frame. -/
theorem slotRanges_le : ∀ r ∈ slotRanges, r.1 + r.2 ≤ frameBytes := by decide

/-- **`frameFree` for an op handler's leaf**, which may write the iteration's locals: each range
of `lim` in region `0` misses `spillRanges` and the fixed locals (`slotRanges`) only. -/
def slotFree (ro : List Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  !ro.contains 0 && lim.all fun q ↦
    (q.1 == 0 && decide (q.2.2 ≤ frameBytes) &&
      (spillRanges ++ slotRanges).all fun r ↦ decide (q.2.2 ≤ r.1) || decide (r.1 + r.2 ≤ q.2.1)) ||
    (q.1 == 2 && decide (744 ≤ q.2.1) && decide (q.2.2 ≤ 760))

section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {m m' : MachineData}

/-- **Writes inside the fixed regions are a step** of the loop from `s` to itself. -/
theorem Step.of_fixed (h : On c s L m) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W) (hW : ∀ p, W p → InRegions c.fixedRegs p) :
    Step c s s [] m m' := by
  have ht : tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
  refine ⟨(h.frame_of_fixed hk hs hW).mono (fun p hp ↦ .inl (hW p hp)) (fun _ h ↦ h.elim),
    fun b ↦ ?_, fun b hb ↦ ?_, fun _ ↦ rfl, ⟨rfl, rfl, rfl, rfl⟩,
    fun h ↦ ⟨h, rfl⟩, fun _ hb ↦ absurd hb List.not_mem_nil⟩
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
/-- The fixed regions are not empty. -/
theorem Ctx.fixedRegs_pos (c : Ctx) : ∀ r ∈ c.fixedRegs, 0 < r.2 := by
  intro r hr
  simp only [Ctx.fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> dsimp only [Ctx.frameReg] <;> decide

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

omit [Host] in
/-- A byte of the `Mem`'s at offsets `[744, 760)` is the hint name's. -/
theorem name_range (hnw : NoWrap c.ma memBytes) {p : BitVec 64} (h1 : c.ma.toNat + 744 ≤ p.toNat)
    (h2 : p.toNat < c.ma.toNat + 760) : InRange c.hintName.1 c.hintName.2 p := by
  have hM : memBytes = 768 := rfl
  unfold NoWrap at hnw
  rw [hM] at hnw
  have hta : (c.ma + 744#64).toNat = c.ma.toNat + 744 := by
    rw [BitVec.toNat_add, show (744#64).toNat = 744 from rfl, Nat.mod_eq_of_lt (by omega)]
  show InRange (c.ma + 744#64) 16 p
  rw [inRange_iff (by rw [hta]; omega), hta]
  omega

omit [Host] in
/-- A byte of a fixed local is region `0`'s, in a range of `slotRanges`. -/
theorem slot_ranges (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64} (hp : slotBytes c p) :
    ∃ r ∈ slotRanges, (c.R - 8#64).toNat + r.1 ≤ p.toNat ∧
      p.toNat < (c.R - 8#64).toNat + r.1 + r.2 := by
  have hle : ∀ w ∈ slotOffs ++ pcOffs, w.1 + 8 + w.2 ≤ frameBytes ∧ 0 < w.2 := by decide
  rcases hp with ⟨w, hw, h⟩ | h | h | h | h | h | h
  · have hw' := c.slotOffs_sub hw
    refine ⟨(w.1 + 8, w.2), ?_, slot_range hnw (hle w hw').1 (hle w hw').2 h⟩
    rcases List.mem_append.mp hw' with hw' | hw'
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hw'))
    · simp only [pcOffs, List.mem_cons, List.not_mem_nil, or_false] at hw'
      rcases hw' with rfl | rfl <;> simp [slotRanges]
  all_goals exact ⟨(_, _), by simp [slotRanges, headRanges], slot_range hnw (by decide) (by decide) h⟩

omit [Host] in
/-- A byte of a fixed local at the loop's head is region `0`'s, in a range of `headRanges`. -/
theorem head_ranges (hpc : c.pc = none) (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64}
    (hp : slotBytes c p) :
    ∃ r ∈ headRanges, (c.R - 8#64).toNat + r.1 ≤ p.toNat ∧
      p.toNat < (c.R - 8#64).toNat + r.1 + r.2 := by
  have hle : ∀ w ∈ slotOffs, w.1 + 8 + w.2 ≤ frameBytes ∧ 0 < w.2 := by decide
  rcases hp with ⟨w, hw, h⟩ | h | h | h | h | h | h
  · have hw' : w ∈ slotOffs := by simpa [Ctx.slotOffs, hpc] using hw
    exact ⟨(w.1 + 8, w.2), List.mem_append_left _ (List.mem_map_of_mem hw'),
      slot_range hnw (hle w hw').1 (hle w hw').2 h⟩
  all_goals exact ⟨(_, _), by simp [headRanges], slot_range hnw (by decide) (by decide) h⟩

/-- The bytes a walk's leaf wrote, by its ranges `lim` of the environment's regions
(`Match.sameOutside_within`'s). -/
def limW (env : Env) (lim : List (Nat × Nat × Nat)) (p : BitVec 64) : Prop :=
  ∃ q ∈ lim, ∃ b sz, env.regions[q.1]? = some (b, sz) ∧ b.toNat + q.2.1 ≤ p.toNat ∧
    p.toNat < b.toNat + q.2.2

/-- **A handler's spills are safe**: a byte of a range of `lim` that `frameFree` passes is a frame
byte or the hint name's, none `Held` reads, none of the fixed locals; and none of the locals. -/
theorem On.spills_ok (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} {hl : Bool} (hok : frameFree hl ro lim = true) :
    ∀ p, limW (c.env m ex ro ret) lim p →
      ((InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
        ¬ HeldReads c s p ∧ ¬ slotBytes c p) ∧
      ¬ (slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p)) := by
  have hnw := h.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb2 : (c.env m ex ro ret).regions[2]? = some (c.ma, memBytes) := rfl
  simp only [frameFree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq, List.all_eq_true, List.mem_append, Bool.or_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨-, hall⟩ := hok
  have hap : Apart (c.R - 8#64) frameBytes c.ma memBytes :=
    h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide) rfl rfl
  have hnwM : NoWrap c.ma memBytes := h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  -- A written byte is in the frame, in a range of `lim` that misses the spills' and locals', or
  -- the hint name's and not the frame's.
  have hin : ∀ p, limW (c.env m ex ro ret) lim p →
      (InRange (c.R - 8#64) frameBytes p ∧ ∀ r, r ∈ spillRanges ∨ r ∈ localRanges hl →
        ¬ ((c.R - 8#64).toNat + r.1 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + r.1 + r.2)) ∨
      (InRange c.hintName.1 c.hintName.2 p ∧ ¬ InRange (c.R - 8#64) frameBytes p) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rcases hall q hq with ⟨⟨hq0, hqF⟩, hmiss⟩ | ⟨⟨hq2, hlo⟩, hhi⟩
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
      exact .inr ⟨hn, fun hf ↦ not_inRange_of_apart hap.symm hnwM hnw hpM hf⟩
  -- A frame byte of a local or of what `Held` reads there is not written.
  have hspill : ∀ p, limW (c.env m ex ro ret) lim p → ∀ r : Nat × Nat,
      (r ∈ spillRanges ∨ r ∈ localRanges hl) →
      ¬ ((c.R - 8#64).toNat + r.1 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + r.1 + r.2) := by
    intro p hw r hr hr'
    rcases hin p hw with ⟨-, hmiss⟩ | ⟨-, hnf⟩
    · exact hmiss r hr hr'
    · have hle : r.1 + r.2 ≤ frameBytes := by
        rcases hr with hr | hr
        · exact spillRanges_le r hr
        · exact localRanges_le hl r hr
      have hnw' := hnw
      unfold NoWrap at hnw'
      exact hnf (by rw [inRange_iff hnw']; omega)
  intro p hp
  have hW : InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p :=
    (hin p hp).imp (·.1) (fun h ↦ .inl h.1)
  have hloc : ¬ (slotBytes c p ∨ iterBytes c p ∨ (hl ∧ hintLoopBytes c p)) := fun hp' ↦ by
    obtain ⟨r, hr, hr'⟩ := local_range hnw hp'
    exact hspill p hp r (.inr hr) hr'
  refine ⟨⟨hW, h.not_heldReads hW (fun h1 ↦ ?_) (fun h1 ↦ ?_) (fun h1 ↦ ?_),
    fun h1 ↦ hloc (.inl h1)⟩, hloc⟩
  · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inl h1); exact hspill p hp r (.inl hr) hr'
  · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inl h1)); exact hspill p hp r (.inl hr) hr'
  · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inr h1)); exact hspill p hp r (.inl hr) hr'

/-- **An op handler's spills are safe** (`slotFree`): a byte of a range of `lim` is a frame byte
or the hint name's, none `Held` reads, none of the fixed locals. -/
theorem On.spills_okS (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {lim : List (Nat × Nat × Nat)} (hok : slotFree ro lim = true) :
    ∀ p, limW (c.env m ex ro ret) lim p →
      (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧ ¬ HeldReads c s p ∧
        ¬ slotBytes c p := by
  have hnw := h.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb2 : (c.env m ex ro ret).regions[2]? = some (c.ma, memBytes) := rfl
  simp only [slotFree, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_any_beq,
    List.any_eq_false, beq_iff_eq, List.all_eq_true, List.mem_append, Bool.or_eq_true,
    decide_eq_true_eq] at hok
  obtain ⟨-, hall⟩ := hok
  have hap : Apart (c.R - 8#64) frameBytes c.ma memBytes :=
    h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide) rfl rfl
  have hnwM : NoWrap c.ma memBytes := h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  -- A written byte is in the frame, off the spills' and fixed locals' ranges, or the hint name's.
  have hspill : ∀ p, limW (c.env m ex ro ret) lim p →
      (InRange (c.R - 8#64) frameBytes p ∨ InRange c.hintName.1 c.hintName.2 p) ∧
      ∀ r : Nat × Nat, (r ∈ spillRanges ∨ r ∈ slotRanges) →
        ¬ ((c.R - 8#64).toNat + r.1 ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + r.1 + r.2) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rcases hall q hq with ⟨⟨hq0, hqF⟩, hmiss⟩ | ⟨⟨hq2, hlo⟩, hhi⟩
    · rw [hq0, hb0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold NoWrap at hnw
      refine ⟨.inl (by rw [inRange_iff hnw]; omega), fun r hr ⟨h3, h4⟩ ↦ ?_⟩
      have := hmiss r hr
      omega
    · rw [hq2, hb2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hpM : InRange c.ma memBytes p := by
        have hnwM' := hnwM
        unfold NoWrap at hnwM'
        rw [inRange_iff hnwM']
        have : memBytes = 768 := rfl
        omega
      have hnf : ¬ InRange (c.R - 8#64) frameBytes p :=
        fun hf ↦ not_inRange_of_apart hap.symm hnwM hnw hpM hf
      refine ⟨.inr (name_range hnwM (by omega) (by omega)), fun r hr hr' ↦ hnf ?_⟩
      have hle : r.1 + r.2 ≤ frameBytes := by
        rcases hr with hr | hr
        · exact spillRanges_le r hr
        · exact slotRanges_le r hr
      have hnw' := hnw
      unfold NoWrap at hnw'
      rw [inRange_iff hnw']
      omega
  intro p hp
  obtain ⟨hW, hmiss⟩ := hspill p hp
  have hW' : InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p := hW.imp id (fun h ↦ .inl h)
  refine ⟨hW', h.not_heldReads hW' (fun h1 ↦ ?_) (fun h1 ↦ ?_) (fun h1 ↦ ?_), fun h1 ↦ ?_⟩
  · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inl h1); exact hmiss r (.inl hr) hr'
  · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inl h1)); exact hmiss r (.inl hr) hr'
  · obtain ⟨r, hr, hr'⟩ := spill_range hnw (.inr (.inr h1)); exact hmiss r (.inl hr) hr'
  · obtain ⟨r, hr, hr'⟩ := slot_ranges hnw h1; exact hmiss r (.inr hr) hr'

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
  have hs : SameOutside m.dmem m'.dmem (limW (c.env m ex ro ret) lim) :=
    hm.sameOutside_within hwf hw
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hok' := h.spills_ok (ex := ex) (ret := ret) hok
  have hdf : m'.df = false := hm.df.trans h.df
  have hrs : rspOf m' = c.R := by
    have := hm.regs .rsp _ hrsp
    show m'.regs.get64 .rsp = c.R
    rw [this]
    exact (eval_ptr hb0 8).trans (BitVec.sub_add_cancel _ _)
  exact ⟨h.of_frame hrs hdf hk hs fun p hp ↦ (hok' p hp).1,
    fun p hp ↦ hs p fun hw ↦ (hok' p hw).2 hp,
    Step.of_fixed h hk hs fun p hp ↦ c.frame_or_name (hok' p hp).1.1⟩

/-- **An environment whose extra regions are all read-only is well formed**: each mapped, not
wrapping and apart from the fixed regions (read-only regions may overlap). -/
theorem On.env_wf_ro (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hex : ∀ e ∈ ex, (Mapped m.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
      ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2)
    (hro : ∀ j < ex.length, 5 + j ∈ ro) : (c.env m ex ro ret).WFRo :=
  h.env_wf (fun e he ↦ (hex e he).1) (fun e he ↦ (hex e he).2) fun j j' _ _ _ hnro he he' ↦
    absurd (hro j (List.getElem?_eq_some_iff.mp he).1)
      (hnro.resolve_right (not_not.mpr (hro j' (List.getElem?_eq_some_iff.mp he').1)))

/-- **A step at another machine** of the same memory and RSP. -/
theorem Step.congr {eb : List Region} {s' : LS} {m1 m' : MachineData}
    (h : Step c s s' eb m m') (hd : m1.dmem = m.dmem) (hr : rspOf m1 = rspOf m) :
    Step c s s' eb m1 m' := by
  obtain ⟨hf, hl, hh, ht, hg, hmk, he⟩ := h
  refine ⟨?_, hl, fun b hb ↦ ?_, ht, hg, hmk, he⟩
  · unfold KeccakGkr.Frame at hf ⊢; rw [hd]; exact hf
  · rcases hh b hb with h | h
    · exact .inl h
    · right
      unfold Handed scratchRet at h ⊢
      rw [hd, hr]; exact h

omit [Host] in
/-- The locals kept from a machine of the same memory. -/
theorem KeepsLocals.congr {hl : Bool} {m1 m' : MachineData} (h : KeepsLocals c hl m m')
    (hd : m1.dmem = m.dmem) : KeepsLocals c hl m1 m' := fun p hp ↦ by rw [hd]; exact h p hp

/-- **A step, then writes inside the fixed regions**: still a step, to the same state. -/
theorem Step.then_fixed {eb : List Region} {s' : LS} {L' : Nat} {m1 m2 : MachineData}
    (h : Step c s s' eb m m1) (hon : On c s' L' m1) (hk : Kept m1.dmem m2.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside m1.dmem m2.dmem W)
    (hW : ∀ p, W p → InRegions c.fixedRegs p) : Step c s s' eb m m2 := by
  have hf2 := hon.frame_of_fixed hk hs hW
  refine ⟨(KeccakGkr.Frame.trans h.frame hf2).mono (fun p hp ↦ ?_) (fun p hp ↦ ?_), h.live,
    fun b hb ↦ ?_, h.table, h.g, h.mask, h.errNew⟩
  · rcases hp with hp | hp
    · exact hp
    · exact .inl (hW p hp)
  · rcases hp with hp | hp
    · exact hp
    · exact hp.elim
  · rcases h.handed b hb with h1 | h1
    · exact .inl h1
    · exact .inr ⟨fun i hi ↦ hk _ (h1.1 i hi), h1.2.1, h1.2.2⟩

end

end

end ProverX64V3Clmul.Execute.WalkMem
