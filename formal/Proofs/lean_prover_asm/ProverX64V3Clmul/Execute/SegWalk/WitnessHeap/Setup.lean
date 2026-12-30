module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Contract
public import ProverX64V3Clmul.Execute.SegWalk.WitnessHeap.Walks
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Err
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WitnessHeap` handler (x86-64): the entry and the cell's error

- `gE`: the entry's ghosts, `WitnessStack.gE`'s with `ptr` at 33, `lo` at 34, `len` at 36;
  `GhH` what every cut before the pop knows of them;
- `entry_at`: the entry is at the cut `entry` (`WitnessStack.entry_atG`);
- `dirty_fw`, `exit_conds`: a cut before the loop (dirty `dirtyH`) writes in the frame what the
  handler does (`fw`);
- `oom_err`: `a ≥ MAX_CELLS`: `ExecError::new` from the entry, then the error exit 10079, the
  error's first 12 bytes in RAX and EDX.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessHeap

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells Run)
open FrameAddress (Out NoH frameBytes outOfMemoryTag niche_ne known_of_wordAt
  toNat_ofNat_of_wordAt)
open WitnessStack (Gh GhR P0 ghK blk rsH3 ExOk regions_ghx entry_atG hint_word bSym_eval
  rs_mapped lim_frame exDirty)

@[expose] public section

/-- **The entry's ghosts**: `WitnessStack.gE`'s, the hint's `ptr` at 33, `lo` at 34 and `len` at
36. -/
def gE [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (ptr lo len : Nat) (j : Nat) :
    BitVec 64 :=
  if j = 34 then BitVec.ofNat 64 lo else WitnessStack.gE c r sp ptr len j

/-- **The ghosts every cut before the pop keeps**: `WitnessStack.Gh`'s, `lo` at 34. -/
def GhH [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (ptr lo len : Nat)
    (g : Nat → BitVec 64) : Prop :=
  Gh c r sp ptr len g ∧ g 34 = BitVec.ofNat 64 lo

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {ptr lo len : Nat}

theorem gE_gh (H : HandlerPre c) : GhH c r sp ptr lo len (gE c r sp ptr lo len) :=
  ⟨(WitnessStack.gE_gh (r := r) (sp := sp) (base := ptr) (len := len) H).of_eq fun j hj ↦ by
    have : j ≠ 34 := by rintro rfl; simp [ghK] at hj
    simp only [gE, this, ↓reduceIte], rfl⟩

theorem gE_fixed (H : HandlerPre c) : Fixed c.m0 8 (gE c r sp ptr lo len) where
  regs x := by
    have : x.idx ≠ 34 := by cases x <;> decide
    simp only [gE, this, ↓reduceIte]
    exact (WitnessStack.gE_fixed (r := r) (sp := sp) (base := ptr) (len := len) H).regs x
  ret := (WitnessStack.gE_fixed (r := r) (sp := sp) (base := ptr) (len := len) H).ret
  base := (WitnessStack.gE_fixed (r := r) (sp := sp) (base := ptr) (len := len) H).base

/-- The kept ghosts across an edge whose new ghosts `σ` are none of them. -/
theorem GhH.over {g : Nat → BitVec 64} (hg : GhH c r sp ptr lo len g) {σ : List (Nat × Sym)}
    (hσ : ∀ j ∈ 34 :: ghK, σ.lookup j = none) {B : Cut2} {d : MachineData} :
    GhH c r sp ptr lo len (gOf σ (B.envAt k g d)) :=
  ⟨hg.1.over fun j hj ↦ hσ j (List.mem_cons_of_mem _ hj), by
    simp only [gOf, sv, hσ 34 List.mem_cons_self, Option.getD_none]
    exact hg.2⟩

theorem GhH.err {g : Nat → BitVec 64} (hg : GhH c r sp ptr lo len g) {B : Cut2}
    {d d' : MachineData} : GhH c r sp ptr lo len (gC [] [] errRes (B.envAt k g d) d') :=
  ⟨hg.1.err, (CellAddress.gC_err (by decide) (by decide)).trans hg.2⟩

/-- The numbers the code tests: `fp`, `ptr`, `lo`, `len`. -/
theorem nums (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q ptr lo len) :
    c.fp < 2 ^ 32 ∧ ptr < 2 ^ 32 ∧ lo < 2 ^ 32 ∧ len < 2 ^ 32 := by
  refine ⟨H.locals.fpLt, ?_, ?_, ?_⟩
  · have := FrameAddress.wordAt_lt hh.1; simpa using this
  · have := FrameAddress.wordAt_lt hh.2.1; simpa using this
  · have := FrameAddress.wordAt_lt hh.2.2; simpa using this

/-- **The entry is at the cut `entry`**, the ghosts `gE`. -/
theorem entry_at (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q ptr lo len) :
    At2 k c.m0 8 (Out c) NoH entry (P0 c r sp ptr len) (gE c r sp ptr lo len)
      ⟨c.m0, Host.addrOf (k + 582)⟩ := by
  have hg := gE_gh (r := r) (sp := sp) (ptr := ptr) (lo := lo) (len := len) H.toHandlerPre
  refine entry_atG H hg.1 (gE_fixed H.toHandlerPre) fun w hw ↦ ?_
  simp only [hintWords, WitnessStack.lenWord, List.mem_cons, List.not_mem_nil, or_false] at hw
  have L := H.locals
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, hint_word hh.1 hg.1.bs⟩
  · exact .inl ⟨rfl, hint_word hh.2.1 hg.2⟩
  · exact .inl ⟨rfl, hint_word hh.2.2 hg.1.len⟩
  · exact .inr ⟨rfl, known_of_wordAt (FrameAddress.frameW L.progW)
      (by show (gE c r sp ptr lo len 37).toNat = _; rw [hg.1.prog]
          exact toNat_ofNat_of_wordAt L.progW le_rfl)⟩
  · exact .inr ⟨rfl, known_of_wordAt (FrameAddress.frameW L.pcW)
      (by show (gE c r sp ptr lo len 38).toNat = _; rw [hg.1.pc]
          exact toNat_ofNat_of_wordAt L.pcW (by decide))⟩

/-! ## The frame's writes -/

/-- **A frame byte in a dirty range of `dirtyH` and `ex`'s is one the handler writes** (`fw`). -/
theorem dirty_fw (H : WitnessPre c rd r sp es) {B : Cut2} {ex : List (Nat × Nat)}
    (hrs : B.rs = rsH3 ++ ex) (hex : ExOk r c ex) (hd : B.dirty = dirtyH ++ exDirty ex)
    {g : Nat → BitVec 64} (hg : GhR c sp g) {d : MachineData} {p : BitVec 64}
    (h : InLim (B.envAt k g d) B.dirty p)
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) : fw c p := by
  by_contra hfw
  rw [hd] at h
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [regions_ghx (k := k) hrs hg] at hb
  have hnwF : NoWrap (c.R - 8#64) (frameBytes + 8) := H.frame.noWrap
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + (frameBytes + 8) :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  have hin : ∀ j n, 8 ≤ j → j + n ≤ frameBytes + 8 → (c.R - 8#64).toNat + j ≤ p.toNat →
      p.toNat < (c.R - 8#64).toNat + j + n → InRange (c.R + BitVec.ofNat 64 (j - 8)) n p := by
    intro j n hj hjn hlo hhi
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := j)
      (by unfold NoWrap at hnwF; omega)
    rw [FrameAddress.sub8_add _ _ hj] at e
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
    omega
  rcases List.mem_append.1 hq with hq | hq
  swap
  · -- the popped stream's 40 bytes, apart from the frame
    rcases hex with rfl | ⟨rfl, hsid⟩
    · simp [exDirty] at hq
    · simp only [exDirty, List.mapIdx_cons, List.mapIdx_nil, Nat.add_zero,
        List.mem_singleton] at hq
      subst hq
      simp only [List.map_cons, List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      rw [hg.bk] at h1 h2
      have hnwB : NoWrap (blk sp c.sid) 40 := (H.block hsid).noWrap
      have hpB : InRange (blk sp c.sid) 40 p := by
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnwB]; omega
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwB hnwF (H.block hsid).frame hpB hp
  simp only [dirtyH, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  rotate_right
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    have hnwS : NoWrap c.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
    have hpS : InRange c.sa segBytes p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; simp only [segBytes]; omega
    exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwS hnwF
      (H.frame.seg _ List.mem_cons_self).symm hpS hp
  all_goals
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
  · refine hfw (.inl (.inl (.inl ?_)))
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · exact hfw (.inl (.inl (.inr (.inl (hin 200 errBytes (by decide) (by decide) h1 h2)))))
  · exact hfw (.inl (.inl (.inr (.inr (hin 536 4 (by decide) (by decide) h1 (by omega))))))
  · exact hfw (.inr (.inl (hin 2392 72 (by decide) (by decide) h1 (by omega))))
  · exact hfw (.inr (.inr (hin 2680 72 (by decide) (by decide) h1 (by omega))))

/-- The handler's end at an exit cut over `rsH3 ++ ex`, its dirty ranges `dirtyH` and `ex`'s:
`ErrStep.err_out`'s side conditions. -/
theorem exit_conds (H : WitnessPre c rd r sp es) {B : Cut2} {ex : List (Nat × Nat)}
    (hrs : B.rs = rsH3 ++ ex) (hex : ExOk r c ex)
    (hd : B.dirty = dirtyH ++ exDirty ex) {g : Nat → BitVec 64} (hg : GhR c sp g)
    {d : MachineData} :
    (B.envAt k g d).regions[0]? = some (c.R - 8#64, frameBytes + 8) ∧
      (∀ p, InLim (B.envAt k g d) B.dirty p →
        InRange (frameReg c.R).1 (frameReg c.R).2 p → fw c p) :=
  ⟨by rw [regions_ghx hrs hg]; rfl, fun _ h hp ↦ dirty_fw H hrs hex hd hg h hp⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessHeap
