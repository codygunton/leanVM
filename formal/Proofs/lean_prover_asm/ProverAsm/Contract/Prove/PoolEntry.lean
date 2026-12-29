module

public import ProverAsm.Contract.Prove.ImageHere
public import ProverAsm.Runtime.BarFix
public import ProverX64V3Clmul.Trace.Append.Tasks
import ProverAsm.Heavy

/-!
# A dispatch's entry from the loaded image and the pool

`entryOk_of_image`: with the image in memory (`ImageHere`) and the pool between two dispatches (`PoolReady`,
`PoolPlaces`), the precondition of a dispatch inlined in a call with `S` bytes of stack (`EntryOk`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace.Append (InLive)

public section

variable [Kraken.Labels] {I : Image} {S T : Nat} {rt : Runtime} {σ : RtState} {p wp cell : BitVec 64} {sc : Scratches}
    {vt : BitVec 64} {m : MachineData}

omit [Kraken.Labels] in
/-- A line with a byte is not empty. -/
private theorem linePos' {b : BitVec 64 × Nat} {q : BitVec 64} (h : InRange (lineBlock b).1 (lineBlock b).2 q) :
    0 < b.2 :=
  Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at h

/-- **A dispatch's precondition from the image**, `PoolReady` and where the pool is. `pool`: the pool's memory and its
threads' own words are the program's, off
the call's stack; `scr`: so are the scratches; `hvt`: the slot `call` of the job's vtable. -/
theorem entryOk_of_image (K : ImageHere I S σ (sc.tbs 0) sc.off m) (hrt : RtPre rt S σ m) (ready : PoolReady σ T p wp
    cell sc m.dmem) (hT : 2 ≤ T)
    (places : PoolPlaces σ T p wp cell sc m.dmem)
    (pool : ∀ q, PoolMem p wp T m.dmem q ∨ LateOwn σ T sc.tbs q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧
    ¬ scratchRet m S q)
    (scr : ∀ q, InRegions (sc.regions T) q → ¬ scratchRet m S q) (hvt : ∀ q, InRange (vt + BitVec.ofNat 64 vtableCall) 8
    q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ¬ InRegions (sc.regions T) q) :
          EntryOk rt S σ T p wp cell sc [] vt m := by
  have ec : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := ready.1.2.2.2.2.1
  -- an object of the image, or a read-only byte of it
  let Obj' (q : BitVec 64) : Prop := ∃ o ∈ setupObjs, o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧
      InRange (o.at (sc.tbs 0)).1 (o.at (sc.tbs 0)).2 q
  have reg : ∀ {q}, Obj' q ∨ (∃ r ∈ I.fixed, InRange r.1 r.2 q) → ∃ r ∈ imageRegions I (sc.tbs 0), InRange r.1 r.2 q :=
      by
    rintro q (⟨o, ho, -, hq⟩ | ⟨r, hr, hq⟩)
    · exact ⟨_, Obj.region (setupObj_in K.sub ho), hq⟩
    · exact ⟨r, fixed_region hr, hq⟩
  have img : ∀ {q}, PoolProg (sc.tbs 0) cell q → Obj' q ∨ (∃ r ∈ I.fixed, InRange r.1 r.2 q) →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet m S q ∧
        ¬ InRegions (sc.regions T) q := fun {q} hp hq ↦ by
    obtain ⟨r, hr, hin⟩ := reg hq
    obtain ⟨k1, k2, k3, k4, k5⟩ := K.byte hr hin
    refine ⟨k1, k2, k3, k4, ?_⟩
    rintro ⟨r', hr', hin'⟩
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr' with rfl | hr'
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · have hs : InRange (Obj.at (sc.tbs 0) (.cell (scratchDtpoffLabel, scratchCellBytes))).1 scratchCellBytes q := by
          rw [← scratchCell_obj K.loader.scratch]
          exact hin'
        rcases hq with ⟨o, ho, hne, hq⟩ | ⟨r, hr, hq⟩
        · exact obj_disjoint K.link (setupObj_in K.sub ho) (setupObj_in K.sub scratch_obj) hne hq hs
        · exact obj_fixed K.link (setupObj_in K.sub scratch_obj) hr hq hs
      · exact places.cells i h0 hi q hin' hp
    · rw [List.mem_singleton.1 hr'] at hin'
      exact k5 _ ((ready.1.2.2.2.1 i hi).2.1 (linePos' hin')) hin'
  have stat : ∀ {q}, Statics q ∨ InRange cell 8 q → Obj' q := fun hq ↦ by
    rcases hq with hq | hq
    · obtain ⟨o, h1, h2, -, h3⟩ := ImageHere.static (tb := sc.tbs 0) hq
      exact ⟨o, h1, h2, h3⟩
    · rw [ec] at hq
      obtain ⟨o, h1, h2, -, h3⟩ := ImageHere.worker hq
      exact ⟨o, h1, h2, h3⟩
  have start : ∀ {q}, StartStatic q → Obj' q := fun hq ↦ by
    obtain ⟨o, h1, h2, -, h3⟩ := ImageHere.start (tb := sc.tbs 0) hq
    exact ⟨o, h1, h2, h3⟩
  have pstat : ∀ {q}, Statics q ∨ InRange cell 8 q → PoolProg (sc.tbs 0) cell q := fun hq ↦ by
    rcases hq with (hq | hq | hq) | hq
    · exact .inl (.inl hq)
    · exact .inl (.inr (.inl hq))
    · exact .inr (.inl hq)
    · exact .inl (.inr (.inr hq))
  have late : ∀ {q}, LateMem σ T sc.tbs q → LateOwn σ T sc.tbs q ∨ StartStatic q := fun hq ↦ lateMem_iff.1 hq
  have pb : ∀ {q}, PoolBytes σ T p wp cell sc.tbs m.dmem q → (Statics q ∨ InRange cell 8 q) ∨ PoolMem p wp T m.dmem q ∨
      LateMem σ T sc.tbs q := by
    rintro q ((hq | hq | hq | hq | hq) | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩)
    · exact .inr (.inl hq)
    · exact .inl (.inl (.inl hq))
    · exact .inl (.inl (.inr (.inl hq)))
    · exact .inl (.inr hq)
    · exact .inl (.inl (.inr (.inr hq)))
    · have e := ((ready.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2 ho
      exact .inr (.inr (.inl (.inl ⟨i, h0, hi, .inl (e ▸ hq)⟩)))
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact .inl (.inr (ec ▸ hq))
      · exact .inr (.inr (.inr ⟨i, h0, hi, hq⟩))
    · exact .inr (.inr (.inl hq))
  have pm : ∀ {q}, PoolMem p wp T m.dmem q ∨ LateMem σ T sc.tbs q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet m S q := fun hq ↦ by
    rcases hq with hq | hq
    · exact pool _ (.inl hq)
    · rcases late hq with hq | hq
      · exact pool _ (.inr hq)
      · obtain ⟨k1, k2, k3, k4, -⟩ := img (.inr (.inr (.inr (.inr hq)))) (.inl (start hq))
        exact ⟨k1, k2, k3, k4⟩
  -- a scratch has no byte of the pool or of what its threads write
  have scrOff : ∀ {q}, InRegions (sc.regions T) q →
      ¬ PoolMem p wp T m.dmem q ∧ ¬ LateMem σ T sc.tbs q := fun {q} hr ↦ by
    obtain ⟨hpl, hwl, htl, hrl⟩ := ready.1.2.2.2.2.2.2.1 hT
    have tls := ready.1.2.2.2.1
    have inl : ∀ {q}, PoolMem p wp T m.dmem q ∨ (∃ j, 0 < j ∧ j < T ∧ InRange (σ.thr j) threadBytes q) → InLive σ q :=
        by
      rintro q (⟨-, hq | hq | ⟨j, hj, ho, hq⟩⟩ | ⟨j, j0, hj, hq⟩)
      · exact ⟨_, hpl, hq⟩
      · exact ⟨_, hwl, hq⟩
      · exact ⟨_, (htl j hj ho).1, BarFix.sub hq (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^
          32 by decide)⟩
      · exact ⟨_, (hrl j j0 hj).1, hq⟩
    obtain ⟨r, hr', hin⟩ := hr
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.1 hr'
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr' with rfl | hr'
    · have nl : ¬ InLive σ q := fun ⟨b, hb, hq⟩ ↦ (tls i hi).2.2.2.2.2.2 q (.inl hin) b hb hq
      refine ⟨fun hq ↦ nl (inl (.inl hq)), fun hq ↦ ?_⟩
      rcases late hq with (⟨j, j0, hj, hq | ⟨s, hs, hq⟩⟩ | ⟨j, j0, hj, hq⟩) | hq
      · exact nl (inl (.inr ⟨j, j0, hj, hq⟩))
      · exact ((tls j hj).2.2.2.2.2.1 q (.inr ⟨j0, s, hs, hq⟩)).2.2 i hi hin
      · exact ((tls j hj).2.2.2.2.2.1 q (.inl hq)).2.2 i hi hin
      · exact (img (.inr (.inr (.inr (.inr hq)))) (.inl (start hq))).2.2.2.2 ⟨_, List.mem_flatMap.2
          ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hin⟩
    · rw [List.mem_singleton.1 hr'] at hin
      have hl := (tls i hi).2.1 (linePos' hin)
      obtain ⟨h1, h2⟩ := places.lines i hi q hin
      refine ⟨h1, fun hq ↦ ?_⟩
      rcases late hq with (⟨j, j0, hj, hq | ⟨s, hs, hq⟩⟩ | ⟨j, j0, hj, hq⟩) | hq
      · exact h2 j j0 hj hq
      · exact (tls j hj).2.2.2.2.2.2 q (.inr (.inr ⟨j0, s, hs, hq⟩)) _ hl hin
      · exact (tls j hj).2.2.2.2.2.2 q (.inr (.inl hq)) _ hl hin
      · exact (img (.inr (.inr (.inr (.inr hq)))) (.inl (start hq))).2.2.2.2 ⟨_, List.mem_flatMap.2
          ⟨i, List.mem_range.2 hi,
          List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩
  have bytes : ∀ q, PoolBytes σ T p wp cell sc.tbs m.dmem q →
      ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T ++ []) q := fun q hq ↦ by
    rw [List.append_nil]
    rcases pb hq with hq | hq
    · obtain ⟨-, k2, k3, k4, k5⟩ := img (pstat hq) (.inl (stat hq))
      exact ⟨k4, k2, k3, k5⟩
    · obtain ⟨-, k2, k3, k4⟩ := pm hq
      exact ⟨k4, k2, k3, fun hr ↦ hq.elim (scrOff hr).1 (scrOff hr).2⟩
  have rob : ∀ q, ThreadRo q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet m S q ∧
      ¬ InRegions (sc.regions T) q := fun q hq ↦
    img (.inr (.inr (.inr (.inl hq)))) (.inr (K.threadRo hq))
  exact
    { rt := hrt
      ready := ready
      shared := by
        refine ⟨fun q hq ↦ ?_, K.noWrap.1, K.noWrap.2.1, bytes, fun _ q hq ↦ ?_, fun _ ↦ ⟨fun q hq ↦ ?_, places.start,
            K.threadImage⟩⟩
        · have k := (ready.1.2.1 hT).statics q hq
          rintro (h' | h' | h' | h')
          · exact k.1 (.inl h')
          · exact k.1 (.inr (.inl h'))
          · exact k.1 (.inr (.inr h'))
          · exact k.2 h'
        · obtain ⟨-, k2, k3, k4, k5⟩ := rob q hq
          exact ⟨k4, k2, k3, k5, fun _ hr ↦ absurd hr List.not_mem_nil⟩
        · exact hq.elim (fun hq ↦ (pm (.inr (.inl hq))).1) fun hq ↦ (rob q hq).1
      scr := scr
      given := fun _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
      ro := fun _ _ _ ⟨_, hr, _⟩ ↦ absurd hr List.not_mem_nil
      vt := fun q hq ↦ by rw [List.append_nil]; exact hvt q hq }

end

#guard_axioms entryOk_of_image

end ProverAsm.Contract.Prove.EntryImage
