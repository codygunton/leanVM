module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadAlloc
public import ProverX64V3Clmul.Execute.SegRun.Top.Step

/-!
# `merge`'s head in `segments::run` (x86-64): what the head's leaf and call keep

From `cHead` to `cAllocA` the leaf writes only the frame's words `limH` and `__rust_alloc` only its
own stack (below `R - 8`) and the runtime's bytes. So:

- a safe byte (`Safe`) stays safe and unchanged across both steps (`Safe.step`);
- a frame byte at `R + t` off `limH`'s words (`AvH t`: not `128`, `168` or `240`'s eight) is
  unchanged (`FrameKeep`, from the leaf's `SameOutside` by `frame_notLim` and the call's
  `RtPost` by `alloc_frame`); its words stay (`frame_word`, `frame_agree`);
- an output's facts (`OutAt`, `KS.Heap`, `SegFixupsAt`) stay where memory agrees on the outputs'
  block, the output's blocks and the kit's read-only data and reads (`outAt_keep`, `heap_keep`,
  `fixups_keep`; `slot_in`: a slot's bytes are the outputs' block's).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt inRange_off inRange_off0)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverAsm.Commit.X64 (InRange.exists)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes runBytes segBytes OutAt OutHdrs)

open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)

open ProverAsm.Model.Segments (SegOut Segment RawTable Over)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv : List Region} {tb : Option GPowHdr}

/-- A good byte stays good across a step. -/
theorem good_step {d d' : DataMem} (hs : Step c σ d σ' d') {p : BitVec 64} (hg : Good σ d p) :
    Good σ' d' p :=
  ⟨fun ho ↦ (hs.own p ho).elim hg.1 (isSome_isNone hg.2), hs.kept p hg.1 hg.2⟩

/-- A safe byte stays safe across a step. -/
theorem Safe.step {d d' : DataMem} (hs : Step c σ d σ' d') {p : BitVec 64} (hp : Safe c σ d p) :
    Safe c σ' d' p :=
  ⟨good_step hs hp.1, hp.2⟩

/-- **The frame's bytes `limH` leaves alone**: `R + t` with `t` none of the words at `128`,
`168`, `240`. -/
@[expose] def AvH (t : Nat) : Prop :=
  (t < 128 ∨ 136 ≤ t) ∧ (t < 168 ∨ 176 ≤ t) ∧ (t < 240 ∨ 248 ≤ t)

/-- **A frame byte off `limH`'s words is not in `limH`**, region `0` at `R - 8`. -/
theorem frame_notLim {d : DataMem} (h : Sofar c σ lv tb d) {E : Env}
    (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) {t : Nat} (ht : t < 2448) (hav : AvH t) :
    ¬ InLim E limH (c.R + BitVec.ofNat 64 t) := by
  rintro ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨-, hR8, hR, hS, h4⟩ := h.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h4
  unfold AvH at hav
  have e : (c.R + BitVec.ofNat 64 t).toNat = c.R.toNat + t := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := t) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hq' : q.1 = 0 ∧ (q.2.2 ≤ t + 8 ∨ t + 8 < q.2.1) := by
    simp only [limH, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> dsimp only <;> omega
  obtain ⟨hq0, hq1⟩ := hq'
  rw [hq0, h0] at hb
  cases hb
  rw [hR8, e, hR] at h1 h2
  -- `2448 ≤ rsp` (`hS`, `hn`); no `2 ^ 64` for `omega`
  clear h4 e
  omega

/-- **The frame's bytes off `limH`'s words are unchanged** from `d` to `d'`. -/
@[expose] def FrameKeep (c : Ctx) (d d' : DataMem) : Prop :=
  ∀ t, t < 2448 → AvH t → d'.get? (c.R + BitVec.ofNat 64 t) = d.get? (c.R + BitVec.ofNat 64 t)

/-- A frame word off `limH`'s words stays. -/
theorem frame_word {d d' : DataMem} (hf : FrameKeep c d d') {o n v : Nat}
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) n v) (hon : o + n ≤ 2448)
    (hav : ∀ i < n, AvH (o + i)) : WordAt d' (c.R + BitVec.ofNat 64 o) n v :=
  WordAt.of_agree hw fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hf _ (by omega) (hav i hi)

/-- Frame bytes off `limH`'s words agree. -/
theorem frame_agree {d d' : DataMem} (hf : FrameKeep c d d') {o n : Nat} (hon : o + n ≤ 2448)
    (hav : ∀ i < n, AvH (o + i)) : SegWalk.AgreeAt d d' (c.R + BitVec.ofNat 64 o) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hf _ (by omega) (hav i hi)

/-- **The frame across `__rust_alloc`** from RSP `R - 8`: on the call's own stack, above the
callee's, so unchanged. -/
theorem alloc_frame (hL : Layout c) {m m' : MachineData} (h : Sofar c σ lv tb m.dmem)
    (hrsp : rspOf m = c.R - 8#64)
    (hpost : RtPost c.rt (c.S + WalkMem.walkFrame) σ σ' (fun _ ↦ False) m m') {p : BitVec 64}
    (hp : InRange (c.R - 8#64) 2456 p) : m'.dmem.get? p = m.dmem.get? p :=
  hpost.2.2.2.1 p fun hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact h.rtPre.2.2.2.1 p (h.frame_stack hp) hq
    · exact h.out_of_calleeScratch hL hrsp hq ⟨_, List.mem_cons_self, hp⟩
    · exact hq
    · have := h.stack_mapped (h.frame_stack hp)
      rw [Option.isNone_iff_eq_none.mp hq] at this
      cases this

/-- **The frame from `cHead` to `cAllocA`**: the leaf (`SameOutside` off `InLim E limH`) and the
call (`RtPost`, the frame kept: `alloc_frame`). -/
theorem frameKeep_head {d d1 d2 : DataMem} (h : Sofar c σ lv tb d) {E : Env}
    (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) (hsoL : SameOutside d d1 (InLim E limH))
    (hfr : ∀ p, InRange (c.R - 8#64) 2456 p → d2.get? p = d1.get? p) : FrameKeep c d d2 :=
  fun _ ht hav ↦ (hfr _ (h.frame_hi (inRange_off0 ht))).trans (hsoL _ (frame_notLim h h0 ht hav))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
