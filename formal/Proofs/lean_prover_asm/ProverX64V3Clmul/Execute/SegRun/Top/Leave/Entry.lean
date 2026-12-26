module

public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Cut
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Hints.DlogUnique
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `segments::run` (x86-64): what its precondition gives for the whole call

- `Sofar.entry`: `Sofar` at the entry, nothing done yet;
- `Static c p`: a byte the precondition makes static at the entry (`Serial.St`: data memory, not the
  runtime's, off the stack, none of what the call writes, none of `TABLE`'s);
- `Sofar.static`: at any later cut such a byte is still none of the runtime's, in no block of the
  call's own and in none of the objects.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr TableMem tableNew DlogTableAt OffTable dlog_unique inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre segRunFrame segRunImageRegions)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (St image_static reads_static)
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-- **The call's entry**: `segments::run`'s precondition, and what the pool's environment reads is not
`TABLE`'s, nor is the plan's first word, which the call does not write either (`planHead_static`). -/
structure EntryPre [Host] (c : Ctx) : Prop extends
    SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 where
  tabReads : ∀ q, c.E.reads c.σ0 c.m0 q → ¬ TableMem c.tb0 q
  planOff : ∀ q, InRange c.pl 8 q → ¬ TableMem c.tb0 q ∧ ¬ WalkMem.WalkW c.m0 c.bl0 q

/-- **A byte static at the entry** (`Serial.St`) that no dispatch writes. -/
abbrev Static [Host] (c : Ctx) (p : BitVec 64) : Prop :=
  St c c.σ0 c.bl0 c.tb0 c.m0.dmem p ∧ ¬ c.E.writes c.σ0 c.m0 p

end

public section

variable [Host] {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
  {p : BitVec 64}

/-- What the call writes itself at the entry, its stack aside, is what the walk writes. -/
theorem walkW_of_wable (h : InRegions (objRegions c ++ c.bl0) p) : WalkMem.WalkW c.m0 c.bl0 p := h

/-- The call writes none of the plan's first word itself (`EntryPre.planOff`'s second half). -/
theorem planHead_static (hL : Layout c)
    (h : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hq : InRange c.pl 8 p) : ¬ WalkMem.WalkW c.m0 c.bl0 p := fun ⟨r, hr, hin⟩ ↦ by
  have h48 : InRange c.pl 48 p := Nat.lt_of_lt_of_le hq (by decide)
  have hpl : NoWrap c.pl 48 := hL.noWrap (c.pl, 48) (by simp [baseRegions])
  have off : ∀ {i : Nat} {r' : Region}, i ∈ wIdx → i ≠ 2 → r' ∈ objRegions c →
      (baseRegions c)[i]? = some r' → ¬ InRange r'.1 r'.2 p := fun hi hne hr' e h' ↦
    not_inRange_both (hL.apart _ 2 _ (c.pl, 48) hi hne e rfl) (hL.objs_noWrap _ hr') hpl h' h48
  rcases List.mem_append.mp hr with hr | hr
  · have hr' : r ∈ objRegions c := hr
    have hr2 := hr'
    simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr2
    rcases hr2 with rfl | rfl | rfl | rfl
    · exact off (i := 1) (by decide) (by decide) hr' rfl hin
    · exact off (i := 3) (by decide) (by decide) hr' rfl hin
    · exact off (i := 4) (by decide) (by decide) hr' rfl hin
    · exact off (i := 5) (by decide) (by decide) hr' rfl hin
  · exact (h.planHead p hq).2.1 ⟨r, hr, hin⟩

/-- The read-only image is static at the entry. -/
theorem image_static0 (hpre : EntryPre c) (hp : InRegions segRunImageRegions p) : Static c p :=
  ⟨image_static (d := c.m0.dmem) hpre.toSegRunPre hp, (hpre.poolOff.1 p hp).1⟩

/-- The shared reads are static at the entry. -/
theorem reads_static0 (hpre : EntryPre c) (hp : c.K.reads p) : Static c p :=
  ⟨reads_static (d := c.m0.dmem) hpre.toSegRunPre hp, fun hw ↦ (hpre.poolOff.2 p (.inl hw)).1 hp⟩

/-- The read-only bytes are static at the entry. -/
theorem roByte_static0 (hpre : EntryPre c) (hp : RoByte c p) : Static c p := by
  rcases hp with hp | hp | hp
  · exact image_static0 hpre hp
  · exact reads_static0 hpre hp
  · obtain ⟨h1, -, h3, h4⟩ := hpre.planHead p hp
    exact ⟨⟨⟨h1, h3⟩, h4, (hpre.planOff p hp).2, (hpre.planOff p hp).1⟩,
      fun hw ↦ (hpre.poolOff.2 p (.inl hw)).2.1 hp⟩

/-- **`Sofar` at the entry.** -/
theorem Sofar.entry (hpre : EntryPre c) : Sofar c c.σ0 c.bl0 c.tb0 c.m0.dmem := by
  have ht := hpre.table.1
  have hla := hpre.rt.2.2.1
  have hlv : ∀ b ∈ c.bl0, b ∈ c.σ0.live := fun b hb ↦ (hpre.live b hb).1
  have hmap : ∀ r ∈ objRegions c, Mapped c.m0.dmem r.1 r.2 := fun r hr ↦ by
    simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact hpre.res
    · exact hpre.objsMapped.1
    · exact hpre.objsMapped.2.1
    · exact hpre.objsMapped.2.2
  have hpos : ∀ r ∈ objRegions c, 0 < r.2 := fun r hr ↦ by
    simp only [objRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> exact Nat.succ_pos _
  have hstk : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) :=
    noWrap_below hpre.rt.1.1 hpre.rt.1.2.1
  have hsm : ∀ q, scratchRet c.m0 (c.S + segRunFrame) q → (c.m0.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := InRange.exists hq
    exact hpre.rt.1.2.2 i hi
  have htab : ∀ q, TableMem c.tb0 q → ¬ scratchRet c.m0 (c.S + segRunFrame) q := fun q hq hs ↦ by
    rcases hq with hq | ⟨g, hg, x, hx, hq⟩
    · exact not_inRange_both hpre.table.2.1 ht.2.1 hstk hq hs
    · exact not_inRange_both (hpre.table.2.2 g hg x hx) (hla.2.2 x (table_live ht hg hx)).2.1 hstk
        hq hs
  have hn : tableNew c.tb0 c.tb0 = [] := by cases c.tb0 <;> rfl
  -- a live block with no byte of `TABLE`'s is apart from it
  have offT : ∀ b ∈ c.σ0.live, (∀ q, InRange b.1 b.2 q → ¬ TableMem c.tb0 q) → OffTable c.tb0 [b] := by
    intro b hb hno r hr
    rw [List.mem_singleton] at hr
    subst hr
    have hp := (hla.2.2 r hb).2.2.2.2.1
    exact ⟨apart_of_inRange hp (by decide) fun q h1 h2 ↦ hno q h1 (.inl h2), fun g hg x hx ↦
      apart_of_inRange hp (hla.2.2 x (table_live ht hg hx)).2.2.2.2.1 fun q h1 h2 ↦
        hno q h1 (.inr ⟨g, hg, x, hx, h2⟩)⟩
  refine
    { inv := hpre.rt.2.1
      apart := hla
      same := fun _ _ ↦ rfl
      kept := fun _ h ↦ h
      got := hpre.rt.2.2.2.2.1
      next := ?_
      handed := fun _ hb ↦ .inl hb
      table := fun t h ↦ ?_
      tabStep := fun _ ↦ rfl
      hole := HoleKept.refl _
      stackLive := hpre.stackLive
      rtPre := hpre.rt
      fresh := fun b hb ↦ offT b (hlv b hb) fun q hin ↦
        (hpre.wOk q ⟨b, List.mem_append_right _ hb, hin⟩).2.2.2.2.1
      objsOff := fun r hr ↦ ?_
      objsLive := fun r hr x hx ↦ ?_
      reads := fun q hq ↦ ⟨(c.E.reads_own _ _ _ q hpre.pool hq).1, (hpre.poolReads q hq).2,
        (c.E.reads_own _ _ _ q hpre.pool hq).2⟩
      wOk := fun q hq ↦ ?_
      tabReads := hpre.tabReads
      tabLine := fun b hb ↦ offT b (c.E.needs_live _ _ _ _ hpre.pool (c.E.line_needs _ _ _ hb))
        fun q hin ↦ (hpre.poolOff.2 q (.inl (c.E.line_writes _ _ _ _ hb hin))).2.2
      tabSrc := fun b hb ↦ by rw [hn] at hb; cases hb
      image := fun q hq ↦ have ⟨hs, hw⟩ := roByte_static0 hpre hq
        ⟨⟨hs.1.1, hs.1.2, hs.2.1, hs.2.2.1, hw⟩, hs.2.2.2, rfl⟩
      roReads := fun q ⟨r, hr, hin⟩ ↦ (hpre.poolOff.1 q ⟨r, List.mem_append_right _ hr, hin⟩).2 }
  · rw [hn, List.append_nil]
    exact ProverX64V3Clmul.Execute.ExecOnce.DispatchEnv.Next.refl hpre.pool hlv fun b hb ↦
      ⟨hpre.poolNeeds b hb, fun q hq hin ↦
        (hpre.poolReads q hq).1 ⟨b, List.mem_append_right _ hb, hin⟩⟩
  · obtain rfl : t = c.tb0 := dlog_unique h ht fun _ _ ↦ rfl
    exact ⟨ht, fun _ ↦ rfl, fun g hg b hb ↦ (hla.2.2 b (table_live ht hg hb)).2.2.2.2.1⟩
  · exact apart_of_inRange (hpos r hr) (Nat.succ_pos _) fun q h1 h2 ↦
      (hpre.wOk q ⟨r, List.mem_append_left _ hr, h1⟩).2.1 h2
  · by_cases hb : x ∈ c.bl0
    · exact (List.pairwise_append.mp hpre.disj.2).2.2 r hr x hb
    · exact apart_of_inRange (hpos r hr) (hla.2.2 x hx).2.2.2.2.1 fun q h1 h2 ↦
        (hpre.wOk q ⟨r, List.mem_append_left _ hr, h1⟩).2.2.2.1 x hx hb h2
  · rcases hq with hq | hq
    · have hs := scratchRet_of_scratch hq
      exact ⟨hpre.rt.2.2.2.1 q hs, fun h ↦ htab q h hs, fun h ↦ (hpre.poolReads q h).2 hs,
        fun l hl i hi e ↦ hpre.rt.2.2.2.2.2 l hl i hi (e ▸ hs), hsm q hs⟩
    · obtain ⟨h1, -, -, -, h5, -⟩ := hpre.wOk q hq
      refine ⟨h1, h5, fun h ↦ (hpre.poolReads q h).1 hq, fun l hl i hi e ↦
        hpre.wGot l hl i hi (e ▸ hq), ?_⟩
      obtain ⟨r, hr, hin⟩ := hq
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      rcases List.mem_append.mp hr with hr | hr
      · exact hmap r hr i hi
      · exact (hpre.live r hr).2.1 i hi

/-- The plan's first word is static at the entry, off `TABLE`. -/
theorem plan_static0 (hpre : EntryPre c) (hp : InRange c.pl 8 p) (ht : ¬ TableMem c.tb0 p) :
    Good c.σ0 c.m0.dmem p ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) p ∧ ¬ InRegions c.bl0 p ∧
      ¬ TableMem c.tb0 p :=
  have ⟨h1, h2, h3, h4⟩ := hpre.planHead p hp
  ⟨⟨h1, h3⟩, h4, h2, ht⟩

/-- **A static byte at a later cut**: still data memory and none of the runtime's, in no block of the
call's own, off the stack and the objects. -/
theorem Sofar.static (h : Sofar c σ lv tb d) (hs : Static c p) :
    Good σ d p ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) p ∧ ¬ InRegions (objRegions c ++ lv) p := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4, -⟩, hw⟩ := hs
  have hb : ¬ InRegions c.bl0 p := fun ⟨b, hb, hin⟩ ↦ h4 ⟨b, List.mem_append_right _ hb, hin⟩
  refine ⟨⟨fun ho ↦ ?_, h.kept p h2⟩, h3, fun ⟨r, hr, hin⟩ ↦ ?_⟩
  · rcases h.own p ho with h' | h' | h' | ⟨b, h', hin⟩
    · exact h1 h'
    · exact isSome_isNone h2 h'
    · exact hb h'
    · exact hw (c.E.line_writes _ _ _ _ h' hin)
  · rcases List.mem_append.mp hr with hr | hr
    · exact h4 ⟨r, List.mem_append_left _ hr, hin⟩
    · exact h.lv_not_entry hr h1 hb h2 hw hin

/-- A static byte is none the call writes itself. -/
theorem Sofar.static_off (h : Sofar c σ lv tb d) (hs : Static c p) : ¬ Wable c lv p := fun hw ↦
  have ⟨_, h2, h3⟩ := Sofar.static h hs
  hw.elim (fun h' ↦ h2 (scratchRet_of_scratch h')) h3

/-- A byte static at the entry is none that new memory comes from. -/
theorem Static.not_src (h : Static c p) : ¬ c.E.Src c.σ0 c.m0 c.bl0 p :=
  Static0.not_src ⟨h.1.1.1, h.1.1.2, h.1.2.1, fun h' ↦ h.1.2.2.1 (walkW_of_wable h'), h.2⟩

/-- **`SegRunPre.poolOff` at every cut**: what the pool's environment reads or a dispatch writes is none of the
image's data, the shared reads, the plan's first word or `TABLE`'s memory. -/
theorem Sofar.poolOff (hpre : EntryPre c) (h : Sofar c σ lv tb d) (htb : DlogTableAt σ d tb) :
    (∀ q, InRegions segRunImageRegions q → ¬ c.E.writes σ (c.virt d) q ∧ ¬ c.E.reads σ (c.virt d) q) ∧
      ∀ q, c.E.writes σ (c.virt d) q ∨ c.E.reads σ (c.virt d) q →
        ¬ c.K.reads q ∧ ¬ InRange c.pl 8 q ∧ ¬ TableMem tb q := by
  refine ⟨fun q hq ↦ ⟨h.ro_writes (.inl hq), h.ro_reads (.inl hq) (hpre.poolOff.1 q hq).2⟩, fun q hq ↦
    ⟨fun hk ↦ ?_, fun hk ↦ ?_, hq.elim (h.tabWrites htb) (h.tabReads q)⟩⟩
  · exact hq.elim (h.ro_writes (.inr (.inl hk)))
      (h.ro_reads (.inr (.inl hk)) fun h0 ↦ (hpre.poolOff.2 q (.inr h0)).1 hk)
  · exact hq.elim (h.ro_writes (.inr (.inr hk)))
      (h.ro_reads (.inr (.inr hk)) fun h0 ↦ (hpre.poolOff.2 q (.inr h0)).2.1 hk)

/-- The read-only regions no dispatch writes are the image's. -/
theorem stat_image (hp : InRegions statRegions p) : InRegions segRunImageRegions p := by
  obtain ⟨r, hr, hin⟩ := hp
  refine ⟨r, ?_, hin⟩
  unfold statRegions at hr
  unfold segRunImageRegions
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (List.mem_append_right _ hr)
  · exact List.mem_append_right _ hr

end

#guard_axioms Sofar.entry
#guard_axioms Sofar.static

end ProverX64V3Clmul.Execute.SegRun.Top.Leave
