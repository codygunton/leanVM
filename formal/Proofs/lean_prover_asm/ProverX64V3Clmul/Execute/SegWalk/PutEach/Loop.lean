module

public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import Elf.X64.Sym.Run
import ProverX64V3Clmul.Execute.SegWalk.Glue
import ProverAsm.Model.Segments.Frame

/-!
# `walk::<Segment>`'s `putEachS` loops (x86-64)

Six hint handlers (`Log2Ceil` reads, `BitDecompose`, `BitDecomposeExp`, `WindowsExp`,
`DigitDecomposeExp`, `FieldLimbs` write) end in the model's `putEachS b n f`
(`ProverAsm/Model/Execute/Machine.lean`): `put (b + j) (f j)` for `j < n`, in order. The code
inlines `Segment::put` in a loop whose head is a cut of the handler. This module is what the six
share:

- `putEachSeg s b f j`: the segment's machine after the loop's first `j` writes;
  `putEachS_eq`: on a segment's machine `putEachS` never faults and is `putEachSeg … n`;
  `putEachSeg_succ`: one more write; `putEachSeg_own`: the own ranges stay;
- `PutStep c s1 b f j m`: a step of the machine from the handler's entry `c.m0` to `m`, to
  `putEachSeg s1 b f j`, where `s1` is the machine at the loop's entry;
- `PutStep.succ`: the loop's body, a step from the head's machine to one more write at the same
  RSP, is a step from the entry (`SegStep.trans`, the callees' stack the same);
- `loop`: the loop as a whole: from the head at `0`, each `j < n` reaching the head at `j + 1`
  (or the handler's end), and the head at `n` reaching the end, the loop reaches the end.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutEach

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Machine Fault)
open ProverAsm.Model.Execute.Machine (putS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The machine after the loop's first `j` writes** `put (b + i) (f i)`, `i < j`, from `s`. -/
def putEachSeg (s : SegMem GPow) (b : Nat) (f : Nat → E) (j : Nat) : SegMem GPow :=
  (List.range j).foldl (fun s i ↦ s.put (b + i) (f i)) s

/-- **At the loop's head after `j` writes**: the machine stepped from the handler's entry `c.m0`
to `putEachSeg s1 b f j` at `m`, its writes the handler's (`c.W`). -/
def PutStep [Kraken.Labels] (c : HCtx) (s1 : SegMem GPow) (b : Nat) (f : Nat → E) (j : Nat)
    (m : MachineData) : Prop :=
  ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h'
    (putEachSeg s1 b f j) tb' c.m0 m

end

public section

variable {s : SegMem GPow} {b : Nat} {f : Nat → E}

/-! ## The model -/

theorem putEachSeg_zero : putEachSeg s b f 0 = s := rfl

/-- One more write. -/
theorem putEachSeg_succ (j : Nat) :
    putEachSeg s b f (j + 1) = (putEachSeg s b f j).put (b + j) (f j) := by
  simp only [putEachSeg, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The writes keep the segment's own ranges. -/
theorem putEachSeg_own (j : Nat) : (putEachSeg s b f j).seg.own = s.seg.own := by
  induction j with
  | zero => rfl
  | succ j ih => rw [putEachSeg_succ, (SegMem.put_grows _ _ _).1, ih]

/-- A `forM` of writes on a segment's machine is their `foldl`: `put` never faults there. -/
theorem forM_put (l : List Nat) (s : SegMem GPow) :
    l.forM (fun j ↦ (putS (b + j) (f j) : ProverAsm.Model.Execute.MachineM (SegMem GPow) Unit)) s =
      .ok ((), l.foldl (fun s i ↦ s.put (b + i) (f i)) s) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => exact ih _

/-- A hint's read on a segment's machine is `observe`'s word. -/
theorem getS_seg (c : Nat) (s : SegMem GPow) :
    Machine.getS (M := SegMem GPow) c s = .ok ((s.observe c).1.word, (s.observe c).2) := rfl

/-- A write on a segment's machine is `SegMem.put`; it never faults. -/
theorem putS_seg (c : Nat) (v : E) (s : SegMem GPow) :
    putS (M := SegMem GPow) c v s = .ok ((), s.put c v) := rfl

/-- **`putEachS` on a segment's machine** is `putEachSeg`. -/
theorem putEachS_eq (n : Nat) :
    ProverAsm.Model.Execute.putEachS (M := SegMem GPow) b n f s = .ok ((), putEachSeg s b f n) :=
  forM_put _ s

/-! ## The steps -/

variable [Kraken.Labels] {c : HCtx} {s1 : SegMem GPow} {j : Nat} {m m' : MachineData}

/-- **One more write** at the loop's head: a step from the head's machine `m` (RSP `c.R`, as at the
entry) to `putEachSeg s1 b f j`'s `put (b + j) (f j)` at `m'`, with the handler's writes, follows
the step to the head. -/
theorem PutStep.succ (H : HandlerPre c) (hown : s1.seg.own = c.s.seg.own)
    (hj : PutStep c s1 b f j m) (hrsp : rspOf m = c.R)
    (hput : ∀ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W
        σ' h' (putEachSeg s1 b f j) tb' c.m0 m →
      ∃ σ'' h'' tb'', SegStep c.rt (c.S + 8) σ' c.sa h' (putEachSeg s1 b f j) c.pg c.pgt c.ga c.n
        c.gh tb' c.W σ'' h'' ((putEachSeg s1 b f j).put (b + j) (f j)) tb'' m m') :
    PutStep c s1 b f (j + 1) m' := by
  obtain ⟨σ', h', tb', hs⟩ := hj
  obtain ⟨σ'', h'', tb'', hs2⟩ := hput σ' h' tb' hs
  have hsr : rspOf m = rspOf c.m0 := hrsp.trans H.rsp.symm
  refine ⟨σ'', h'', tb'', ?_⟩
  rw [putEachSeg_succ]
  refine (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs hs2 ((putEachSeg_own j).trans hown)
    fun p hp hn ↦ absurd (by unfold scratchRet at hp ⊢; rwa [hsr]) hn).mono fun p hp ↦ ?_
  rcases hp with hp | hp <;> exact hp

omit [Kraken.Labels] in
/-- **A loop of `n` iterations** from its head: `P j st` at the head after `j` iterations; each
iteration `j < n` reaches the head at `j + 1` or `Q`; the head at `n` reaches `Q`. -/
theorem loop [Host] {n : Nat} (P : Nat → MachineState → Prop) {Q : MachineState → Prop}
    (body : ∀ j < n, ∀ st, P j st →
      Eventually (step1 Host.exe) (fun st' ↦ P (j + 1) st' ∨ Q st') st)
    (done : ∀ st, P n st → Eventually (step1 Host.exe) Q st) {st : MachineState} (h : P 0 st) :
    Eventually (step1 Host.exe) Q st := by
  refine NativeRustcX64.Sym.loop (n := n + 1) (fun i st ↦ ∃ j ≤ n, i = n + 1 - j ∧ P j st)
    (fun i st ⟨j, hj, hi, hP⟩ ↦ ?_) ⟨0, Nat.zero_le _, rfl, h⟩
  rcases Nat.lt_or_ge j n with hlt | hge
  · refine (body j hlt st hP).mono fun st' h' ↦ ?_
    rcases h' with h' | h'
    · exact .inr ⟨n + 1 - (j + 1), by omega, j + 1, hlt, rfl, h'⟩
    · exact .inl h'
  · obtain rfl : j = n := by omega
    exact (done st hP).mono fun _ h' ↦ .inl h'

end

end ProverX64V3Clmul.Execute.SegWalk.PutEach
