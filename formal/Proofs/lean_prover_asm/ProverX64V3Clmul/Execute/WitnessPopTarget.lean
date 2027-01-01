import ProverX64V3Clmul.Execute.WalkRows
import ProverX64V3Clmul.Execute.WalkCuts
import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.HeapHint
import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.StackHint

/-!
# C6.12, the observation: the pop comes before the destination's writes

`WitnessPopCuts`: from the entry of a witness hint's handler in either walk, its destination's check passed, every run comes to the call of `Stream::pop`, from there to the next instruction,
and from there to the handler's end. At both instructions the memory is the one before the hint's writes; at the second the cursor is moved just if the pop gave an entry.

The premises on the host are C6.11's (`Runtime.Witness.Joint.walkRows_joint`); no state at the handler is shown.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.End (ProgramRepr EntryTypes HeapBlock)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Runtime (AllocAbort FailStop)

/-- The witness's checked destination before the pop, including a heap pointer
lookup that may extend the power cache but may not write witness values. -/
def witnessDestination (m : Mem GPow) (r : Run) (h : RHint) : Option (Except Fault (Nat × Mem GPow)) :=
  match h with
  | .witnessStack _ o n => some ((runAt r.fp o n).map fun b ↦ (b, m))
  | .witnessHeap _ p o n => some (do
    let (b, m') ← heapBase m (← cellAt r.fp p)
    pure (← runAt b o n, m'))
  | _ => none

/-- The exact pop site and next instruction, measured from each call block.
The `Stream` at `a` has a 40-byte stride and its cursor is at byte 32; the
caller uses the `Result` in its own frame before the first destination write. -/
def PopAt [Host] (seg heap : Bool) (k : Nat) (R a : BitVec 64) (len : Nat)
    (before after : MachineState) : Prop :=
  let n := if seg then if heap then 101 else 149 else if heap then 109 else 157
  let delta := if seg then if heap then 9 else 10 else if heap then 8 else 9
  let slot := if seg then if heap then 2384 else 2312 else if heap then 2488 else 2416
  walkCut seg k n delta before ∧ walkCut seg k n (delta + 1) after ∧
  rspOf before.data = R ∧ rspOf after.data = R ∧
  reg before.data .rsi = a ∧ (reg before.data .rdx).toNat = len ∧
  reg before.data .rdi = R + BitVec.ofNat 64 slot

/-- Missing, exhausted and wrong-length entries keep the cursor; a successful
pop supplies the exact returned slice and consumes it while destination memory
is still unchanged by this call. -/
def PopObservation (a : BitVec 64) (stream : Stream) (len : Nat)
    (before after : MachineState) : Prop :=
  match stream.pop len with
  | .error f =>
    WordAt after.data.dmem (a + 32#64) 8 stream.next ∧
    WordAt after.data.dmem (reg before.data .rdi) 4 (SegWalk.faultTag f)
  | .ok (vs, next) =>
    WordAt after.data.dmem (a + 32#64) 8 next.next ∧
    WordAt after.data.dmem (reg before.data .rdi) 4 (2 ^ 32 - 1) ∧
    WordAt after.data.dmem (reg before.data .rdi + 16#64) 8 vs.length ∧
    ∃ p : BitVec 64, WordAt after.data.dmem (reg before.data .rdi + 8#64) 8 p.toNat ∧
      ∀ i (hi : i < vs.length), ProverX64V3Clmul.Execute.SegWalk.WordE after.data.dmem (p + BitVec.ofNat 64 (24 * i)) vs[i]

/-- Segment counterpart of the checked stack/heap destination. The heap read
can inspect/seed an overlay, so the intermediate segment need not be unchanged. -/
def witnessSegmentDestination (s : SegMem GPow) (r : Run) (h : RHint) :
    Option (Except Fault (Nat × SegMem GPow)) :=
  match h with
  | .witnessStack _ o n => some ((runAt r.fp o n).map fun b ↦ (b, s))
  | .witnessHeap _ p o n =>
    some ((do
      let a ← cellAt r.fp p
      let base ← heapBaseS a
      pure (← runAt base o n) : MachineM (SegMem GPow) Nat) s)
  | _ => none

/-- C6.12 Pop order, inside the two witness handlers, from the handler's entry (`HintPre`): the destination is checked before the pop and
memory is then not yet written; the pop leaves the cursor for a missing, exhausted or wrong-length entry and moves it otherwise; and from there the
handler ends as its contract says, with a serial conflict if the model has one. A segment's `put` reports no conflict.
**Not here:** that a serial conflict after the pop is reported with the cursor moved. It is a line of its own, `C6.12:ConflictAfterPop`: the conflict may
come from inside `Mem::spread`, whose contract names no place there.
**Not said: first arrival.** The contracts of the C library say nothing of the addresses that its code runs through. -/
def WitnessPopCuts [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : Prop :=
  (WalkLib rt S → ∀ k (w : WalkMem.Ctx) (s : WalkMem.LS) L i n hp sp h sid (st : MachineState) b m heap len stream,
    Placed ExecuteMem.code k → w.K = K → w.rt = rt → w.S = S → WalkMem.HintPre w s L i n hp sp h sid st.data → st.pc = Host.addrOf (k + WalkMem.jtTarget 0 (WalkMem.hintTag h)) →
    (if heap then ∃ name p lo, h = .witnessHeap name p lo len else ∃ name o, h = .witnessStack name o len) →
    witnessDestination s.mem s.r h = some (.ok (b, m)) → s.r.streams[sid]? = some stream →
    let a := s.hs.ptr + BitVec.ofNat 64 (40 * sid)
    let stop : MachineState → Prop := FailStop ((∃ f, runHint s.mem s.r h sid = .error f) ∧ w.Wide)
    Eventually (step1 Host.exe) (fun before ↦ stop before ∨
      ((∃ hm, WalkMem.MemFullAt before.data.dmem w.ma hm m) ∧
       Eventually (step1 Host.exe) (fun after ↦ stop after ∨
        (PopAt false heap k w.R a len before after ∧ PopObservation a stream len before after ∧ (∃ hm, WalkMem.MemFullAt after.data.dmem w.ma hm m) ∧
         Eventually (step1 Host.exe) (WalkMem.HintPost w k s L h sid st.data) after)) before)) st) ∧
  ∀ (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List E)) → Prop), OnClaims rt T fun E ↦
    ∀ k (w : SegWalk.Loop.Ctx) (s : SegWalk.Loop.LS) i n hp sp h sid (st : MachineState) b m heap len stream,
    Placed SegmentsSegment.code k → w.Is (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit E.rt T → SegWalk.Loop.HintPre w s i n hp sp h sid st.data →
    SegWalk.Loop.LoopIn E w s st.data → SegWalk.Room E s.mem (h.reads + 6) 64 → st.pc = Host.addrOf (k + SegWalk.Loop.hintEntry (WalkMem.hintTag h)) →
    (if heap then ∃ name p lo, h = .witnessHeap name p lo len else ∃ name o, h = .witnessStack name o len) →
    witnessSegmentDestination s.mem s.r h = some (.ok (b, m)) → s.r.streams[sid]? = some stream →
    let a := s.hs.ptr + BitVec.ofNat 64 (40 * sid)
    Eventually E.tr (fun before ↦ AllocAbort before ∨
      ((∃ σ hdr tb, SegWalk.SegHeld σ before.data.dmem w.sa hdr m w.pg w.pgt w.ga w.n w.gh tb) ∧
       Eventually E.tr (fun after ↦ AllocAbort after ∨
        (PopAt true heap k w.R a len before after ∧ PopObservation a stream len before after ∧
         (∃ σ hdr tb, SegWalk.SegHeld σ after.data.dmem w.sa hdr m w.pg w.pgt w.ga w.n w.gh tb) ∧
         Eventually E.tr (SegWalk.Loop.HintPost E w k s h sid st.data) after)) before)) st

/-! ## The model: the destination and the pop -/

theorem popStream_of {streams : Array Stream} {sid len : Nat} {x : Stream} (h : streams[sid]? = some x) :
    popStream streams sid len = match x.pop len with
      | .error f => .error f
      | .ok (vs, next) => .ok (vs, streams.set! sid next) := by
  unfold popStream
  rw [h]
  simp only [bind, Except.bind]
  rcases x.pop len with _ | ⟨_, _⟩ <;> rfl

theorem runAt_inv {a o n b : Nat} (h : runAt a o n = .ok b) : a + o + n ≤ maxCells ∧ b = a + o := by
  unfold runAt at h
  split at h
  · next hle => exact ⟨hle, (Except.ok.inj h).symm⟩
  · cases h

theorem cellAt_inv {a o b : Nat} (h : cellAt a o = .ok b) : a + o < maxCells ∧ b = a + o := by
  obtain ⟨h1, h2⟩ := runAt_inv h
  exact ⟨by omega, h2⟩

theorem dest_stack {m m' : Mem GPow} {r : Run} {name : String} {o n b : Nat} (h : witnessDestination m r (.witnessStack name o n) = some (.ok (b, m'))) :
    r.fp + o + n ≤ maxCells ∧ b = r.fp + o ∧ m' = m := by
  have h := Option.some.inj h
  rcases hr : runAt r.fp o n with e | c
  · rw [hr] at h; cases h
  · rw [hr] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨(runAt_inv hr).1, (runAt_inv hr).2, rfl⟩

theorem dest_heap {m m' : Mem GPow} {r : Run} {name : String} {p o n b : Nat} (h : witnessDestination m r (.witnessHeap name p o n) = some (.ok (b, m'))) :
    r.fp + p < maxCells ∧ ∃ kk, heapBase m (r.fp + p) = .ok (kk, m') ∧ kk + o + n ≤ maxCells ∧ b = kk + o := by
  have h := Option.some.inj h
  rcases hc : cellAt r.fp p with e | c
  · rw [hc] at h; cases h
  obtain ⟨hlt, rfl⟩ := cellAt_inv hc
  rcases hb : heapBase m (r.fp + p) with e | ⟨kk, y⟩
  · simp only [hc, hb, bind, Except.bind] at h; cases h
  rcases hr : runAt kk o n with e | c
  · simp only [hc, hb, hr, bind, Except.bind] at h; cases h
  simp only [hc, hb, hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hlt, kk, rfl, (runAt_inv hr).1, (runAt_inv hr).2⟩

theorem seg_dest_stack {m m' : SegMem GPow} {r : Run} {name : String} {o n b : Nat} (h : witnessSegmentDestination m r (.witnessStack name o n) = some (.ok (b, m'))) :
    r.fp + o + n ≤ maxCells ∧ b = r.fp + o ∧ m' = m := by
  have h := Option.some.inj h
  rcases hr : runAt r.fp o n with e | c
  · rw [hr] at h; cases h
  · rw [hr] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    exact ⟨(runAt_inv hr).1, (runAt_inv hr).2, rfl⟩

theorem seg_dest_heap {m m' : SegMem GPow} {r : Run} {name : String} {p o n b : Nat} (h : witnessSegmentDestination m r (.witnessHeap name p o n) = some (.ok (b, m'))) :
    r.fp + p < maxCells ∧ ∃ kk, heapBaseS (M := SegMem GPow) (r.fp + p) m = .ok (kk, m') ∧ kk + o + n ≤ maxCells ∧ b = kk + o := by
  have h := Option.some.inj h
  rcases hc : cellAt r.fp p with e | c
  · rw [hc] at h; cases h
  obtain ⟨hlt, rfl⟩ := cellAt_inv hc
  rw [hc] at h
  rcases hb : heapBaseS (M := SegMem GPow) (r.fp + p) m with e | ⟨kk, y⟩
  · simp only [bind, StateT.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, pure, Except.pure, hb] at h; cases h
  rcases hr : runAt kk o n with e | c
  · simp only [bind, StateT.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, pure, Except.pure, hb, hr] at h; cases h
  simp only [bind, StateT.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, pure, Except.pure, StateT.pure, hb, hr, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hlt, kk, rfl, (runAt_inv hr).1, (runAt_inv hr).2⟩

theorem mem_at {k n delta i : Nat} [Host] {st : MachineState} (h : ExecuteMem.code[i]? = some (.label (walkBlock false n))) (hl : i + delta < ExecuteMem.code.length)
    (hpc : st.pc = Host.addrOf (k + (i + delta))) : walkCut false k n delta st := ⟨i, h, hl, by rw [hpc, Nat.add_assoc]⟩

theorem seg_at {k n delta i : Nat} [Host] {st : MachineState} (h : SegmentsSegment.code[i]? = some (.label (walkBlock true n))) (hl : i + delta < SegmentsSegment.code.length)
    (hpc : st.pc = Host.addrOf (k + (i + delta))) : walkCut true k n delta st := ⟨i, h, hl, by rw [hpc, Nat.add_assoc]⟩

/-! ## The serial walk -/

open ProverX64V3Clmul.Execute.WalkMem.E2.Witness in
/-- From the pop's walk's start to the call, past it, and to the hint's end; `iC`, `iR`: the call and the next instruction. -/
theorem serial_pop [Host] {k : Nat} (hp : Placed ExecuteMem.code k) {w : WalkMem.Ctx} {s s1 : WalkMem.LS} {L i n : Nat} {hp' sp : BitVec 64} {h : RHint} {sid : Nat} {m : MachineData}
    (C : WalkMem.WalkMemCallees w.rt w.S) {i0 iC iR iE iH iX oo off : Nat} {P : WalkMem.E2.PutCode} (WP : PopWalk i0 iC iR oo off) (WR : PoppedWalk iR iE iH oo) (WL : LoopWalks iH iX P)
    (WE : FaultWalk iE oo) (hoF : oo + 8 + 72 ≤ WalkMem.frameBytes) (ho24 : WalkMem.frameFree true [] [(0, oo + 8, oo + 8 + 24)] = true)
    (hoo : WalkMem.frameFree true [] [(0, oo + 8, oo + 8 + 72)] = true) (h248 : 248 ≤ oo) (hoff : off + 4 ≤ 40) (H : WalkMem.HintPre w s L i n hp' sp h sid m) {b len : Nat}
    {st0 : MachineState} (h0 : PopReady w k L i0 s s1 m b st0) (hlenF : WordAt m.dmem (WalkMem.hintAt hp' i + BitVec.ofNat 64 off) 4 len) (hb : b + len ≤ maxCells)
    (hr : s1.r = s.r) (hh : s1.hs = s.hs) {x : Stream} (hx : s.r.streams[sid]? = some x)
    (hrun : runHint s.mem s.r h sid = match popStream s.r.streams sid len with
      | .error e => .error e
      | .ok (vs, streams) => (putRun s1.mem b vs).map (·, { s.r with streams })) :
    Eventually (step1 Host.exe) (fun before ↦ AtPop w k L iC oo s s1 m b sid len before ∧
      Eventually (step1 Host.exe) (fun after ↦ FailStop ((∃ f, runHint s.mem s.r h sid = .error f) ∧ w.Wide) after ∨
        (after.pc = Host.addrOf (k + iR) ∧ rspOf after.data = w.R ∧ PopObservation (s.hs.ptr + BitVec.ofNat 64 (40 * sid)) x len before after ∧
          (∃ hm, WalkMem.MemFullAt after.data.dmem w.ma hm s1.mem) ∧ Eventually (step1 Host.exe) (WalkMem.HintPost w k s L h sid m) after)) before) st0 := by
  obtain ⟨hsid, hxi⟩ := Array.getElem?_eq_some_iff.mp hx
  have hsid1 : sid < s1.r.streams.size := by rw [hr]; exact hsid
  refine (pop_before hp WP hoff H h0 hlenF hsid1).mono fun before hB ↦ ⟨hB, ?_⟩
  have hpx := popStream_of (len := len) hx
  rcases hpop : x.pop len with f | ⟨vs, next⟩
  · rw [hpop] at hpx
    have hps : popStream s1.r.streams sid len = .error f := by rw [hr]; exact hpx
    have hrunE : runHint s.mem s.r h sid = .error f := by rw [hrun, hpx]
    refine (pop_fail_ret hp C.popFail WP hoF hoo H.on hB hsid1 hps).mono fun after hA ↦ ?_
    rcases hA with hA | ⟨s2, ef, hA⟩
    · exact .inl (hA.with ⟨_, hrunE⟩)
    have hsid2 : sid < s2.r.streams.size := by rw [hA.run]; exact hsid1
    have hst := ((hA.on.held.taken.2.1 sid hsid2).1).next
    rw [hA.streams, hh] at hst
    refine .inr ⟨hA.pc, hA.on.rsp, ?_, ⟨_, hA.mem ▸ hA.on.held.mem⟩, failed_run hp C.execErrorNew WR WE hoF h248 H.on hA (SegWalk.faultTag_pop hpop) hrunE⟩
    unfold PopObservation
    rw [hpop]
    refine ⟨?_, by rw [hB.rdi]; exact hA.tag⟩
    have hn : s2.r.streams[sid].next = x.next := by
      have : s2.r.streams[sid]? = some x := by rw [hA.run, hr]; exact hx
      rw [(Array.getElem?_eq_some_iff.mp this).2]
    exact hn ▸ hst
  · rw [hpop] at hpx
    have hps : popStream s1.r.streams sid len = .ok (vs, s.r.streams.set! sid next) := by rw [hr]; exact hpx
    obtain ⟨_, _, -, -, -, hlenv, -⟩ := WalkMem.E2.popStream_ok hps
    have hrunO : runHint s.mem s.r h sid = (putRun s1.mem b vs).map (·, { s1.r with streams := s.r.streams.set! sid next }) := by rw [hrun, hpx, hr]
    refine (pop_ret hp C.pop C.popStack WP (by omega) ho24 H.on hB hps).mono fun after hA ↦ ?_
    rcases hA with hA | ⟨s2, ptr, hA⟩
    · exact .inl (.inl hA)
    have hs2 : s2.r.streams = s.r.streams.set! sid next := by rw [hA.run]
    have hsid2 : sid < s2.r.streams.size := by rw [hs2]; simpa using hsid
    have hst := ((hA.on.held.taken.2.1 sid hsid2).1).next
    rw [hA.streams, hh] at hst
    refine .inr ⟨hA.pc, hA.on.rsp, ?_, ⟨_, hA.mem ▸ hA.on.held.mem⟩, popped_run hp C.memGrow C.memConflict C.memSpread WR WL H.on hA (by omega) hrunO⟩
    unfold PopObservation
    rw [hpop, hB.rdi]
    have hn : s2.r.streams[sid].next = next.next := by
      have : s2.r.streams[sid]? = some next := by rw [hs2]; simp [hsid]
      rw [(Array.getElem?_eq_some_iff.mp this).2]
    exact ⟨hn ▸ hst, hA.ok, hA.len, ptr, hA.ptrAt, hA.vals.val⟩

open ProverX64V3Clmul.Execute.WalkMem.E2.Witness in
theorem serial_cuts [Host] {rt : Runtime} {S : Nat} (Hl : WalkLib rt S) (k : Nat) (w : WalkMem.Ctx) (s : WalkMem.LS) (L i n : Nat) (hp sp : BitVec 64) (h : RHint) (sid : Nat) (st : MachineState)
    (b : Nat) (m : Mem GPow) (heap : Bool) (len : Nat) (stream : Stream) (hpl : Placed ExecuteMem.code k) (hrt : w.rt = rt) (hS : w.S = S) (H : WalkMem.HintPre w s L i n hp sp h sid st.data)
    (hpc : st.pc = Host.addrOf (k + WalkMem.jtTarget 0 (WalkMem.hintTag h)))
    (hh : if heap then ∃ name p lo, h = .witnessHeap name p lo len else ∃ name o, h = .witnessStack name o len)
    (hd : witnessDestination s.mem s.r h = some (.ok (b, m))) (hx : s.r.streams[sid]? = some stream) :
    Eventually (step1 Host.exe) (fun before ↦ FailStop ((∃ f, runHint s.mem s.r h sid = .error f) ∧ w.Wide) before ∨
      ((∃ hm, WalkMem.MemFullAt before.data.dmem w.ma hm m) ∧
       Eventually (step1 Host.exe) (fun after ↦ FailStop ((∃ f, runHint s.mem s.r h sid = .error f) ∧ w.Wide) after ∨
        (PopAt false heap k w.R (s.hs.ptr + BitVec.ofNat 64 (40 * sid)) len before after ∧ PopObservation (s.hs.ptr + BitVec.ofNat 64 (40 * sid)) stream len before after ∧
         (∃ hm, WalkMem.MemFullAt after.data.dmem w.ma hm m) ∧ Eventually (step1 Host.exe) (WalkMem.HintPost w k s L h sid st.data) after)) before)) st := by
  have C := Hl.callees
  subst hrt hS
  cases heap with
  | false =>
    obtain ⟨name, o, rfl⟩ := hh
    obtain ⟨hle, rfl, rfl⟩ := dest_stack hd
    have hst : (⟨st.data, Host.addrOf (k + 928)⟩ : MachineState) = st := by rw [show Host.addrOf (k + 928) = st.pc from hpc.symm]
    have R := entry_step hpl H
    rw [hst] at R
    refine R.bind fun st0 hA ↦ ?_
    obtain ⟨-, -, -, -, -, -, -, hpc0⟩ := id hA
    rcases hpc0 with ⟨hpc0, -⟩ | ⟨-, hgt⟩
    swap
    · exact absurd hle (by omega)
    refine (serial_pop hpl C popW poppedW loopW faultW (by decide) (by decide) (by decide) (by decide) (by decide) H (hA.ready H hpc0) H.hint.1.2 hle rfl rfl hx
      (by rw [WalkMem.E2.runHint_witnessStack, WalkMem.E2.if_pos_eq' hle]; rfl)).mono fun before ⟨hB, hR⟩ ↦ .inr ⟨⟨_, hB.on.held.mem⟩, hR.mono fun after hA ↦ hA.imp_right ?_⟩
    rintro ⟨hpc', hrsp, hO, hM, hE⟩
    exact ⟨⟨mem_at (i := 946) (by decide +kernel) (by decide +kernel) hB.pc, mem_at (i := 946) (by decide +kernel) (by decide +kernel) hpc', hB.on.rsp, hrsp, hB.rsi, hB.rdx, hB.rdi⟩, hO, hM, hE⟩
  | true =>
    obtain ⟨name, p, o, rfl⟩ := hh
    obtain ⟨hlt, kk, hhb, hle, rfl⟩ := dest_heap hd
    have hst : (⟨st.data, Host.addrOf (k + 628)⟩ : MachineState) = st := by rw [show Host.addrOf (k + 628) = st.pc from hpc.symm]
    rw [← hst]
    refine heap_to hpl C.execErrorNew C.memHeapBase H (fun _ h ↦ .inl h) (fun hno ↦ absurd ⟨hlt, kk, m, hhb, hle⟩ hno) fun kk' y s1 st0 _ hhb' _ hy ⟨hr, hhs⟩ h0 ↦ ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hhb.symm.trans hhb'))
    refine (serial_pop hpl C popH poppedH loopH faultH (by decide) (by decide) (by decide) (by decide) (by decide) H h0 H.hint.1.2.2 hle hr hhs hx
      (by rw [WalkMem.E2.runHint_witnessHeap, WalkMem.E2.if_pos_eq' hlt, hhb]; simp only [hle, ↓reduceIte, hy]; rfl)).mono
      fun before ⟨hB, hR⟩ ↦ .inr ⟨⟨_, hy ▸ hB.on.held.mem⟩, hR.mono fun after hA ↦ hA.imp_right ?_⟩
    rintro ⟨hpc', hrsp, hO, hM, hE⟩
    exact ⟨⟨mem_at (i := 671) (by decide +kernel) (by decide +kernel) hB.pc, mem_at (i := 671) (by decide +kernel) (by decide +kernel) hpc', hB.on.rsp, hrsp, hhs ▸ hB.rsi, hB.rdx, hB.rdi⟩, hO, hy ▸ hM, hE⟩

/-! ## The segment walk -/

/-- The observation at the two instructions, from the handler's facts. -/
theorem seg_obs [Host] {k iC iR ro : Nat} {c : SegWalk.HCtx} {r : Run} {sp : BitVec 64} {len : Nat} {s0 : SegMem GPow} {before after : MachineState} {x : Stream}
    (hB : SegWalk.WitnessStack.AtCall k iC ro c sp len s0 before) (hA : SegWalk.WitnessStack.AfterPop k iR ro c r sp len s0 after) (hx : r.streams[c.sid]? = some x) :
    PopObservation (sp + BitVec.ofNat 64 (40 * c.sid)) x len before after := by
  have hpx := popStream_of (len := len) hx
  have e : ∀ j : Nat, c.R + BitVec.ofNat 64 ro + BitVec.ofNat 64 j = c.R + BitVec.ofNat 64 (ro + j) := fun j ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold PopObservation
  rw [hB.rdi]
  rcases hpop : x.pop len with f | ⟨vs, next⟩
  · rw [hpop] at hpx
    rcases hA.res with ⟨f', x', hm, hx', hcur, htag⟩ | ⟨vs', str, x', hm, -⟩
    · obtain rfl : f = f' := Except.error.inj (hpx.symm.trans hm)
      obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
      exact ⟨hcur, htag⟩
    · cases hpx.symm.trans hm
  · rw [hpop] at hpx
    rcases hA.res with ⟨f', x', hm, -⟩ | ⟨vs', str, x', hm, hx', hcur, hok, hlen, ptr, hptr, hv⟩
    · cases hpx.symm.trans hm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hpx.symm.trans hm))
      have hi := (Array.getElem?_eq_some_iff.mp hx).1
      have : some next = some x' := by rw [← hx']; simp [hi]
      obtain rfl := Option.some.inj this
      exact ⟨hcur, hok, (e 16).symm ▸ hlen, ptr, (e 8).symm ▸ hptr, hv⟩

/-- The observation in the text's words, for a handler's context `c`; `HP`: the handler's end. -/
theorem seg_words [Host] {Q : RunCfg} {k : Nat} {c : SegWalk.HCtx} {r : Run} {sp : BitVec 64} {len : Nat} {s0 : SegMem GPow} {heap : Bool} {x : Stream} {PE HP : MachineState → Prop} {st0 : MachineState}
    {iC iR : Nat} (hx : r.streams[c.sid]? = some x)
    (hC : ∀ st : MachineState, st.pc = Host.addrOf (k + iC) → walkCut true k (if heap then 101 else 149) (if heap then 9 else 10) st)
    (hR : ∀ st : MachineState, st.pc = Host.addrOf (k + iR) → walkCut true k (if heap then 101 else 149) ((if heap then 9 else 10) + 1) st)
    (hEnd : ∀ st, PE st → Eventually Q.tr HP st)
    (h : Eventually Q.tr (fun before ↦ SegWalk.WitnessStack.AtCall k iC (if heap then 2384 else 2312) c sp len s0 before ∧
      Eventually Q.tr (fun after ↦ Q.Stp after ∨ (SegWalk.WitnessStack.AfterPop k iR (if heap then 2384 else 2312) c r sp len s0 after ∧ Eventually Q.tr PE after)) before) st0) :
    Eventually Q.tr (fun before ↦ Q.Stp before ∨
      ((∃ σ hdr tb, SegWalk.SegHeld σ before.data.dmem c.sa hdr s0 c.pg c.pgt c.ga c.n c.gh tb) ∧
       Eventually Q.tr (fun after ↦ Q.Stp after ∨
        (PopAt true heap k c.R (sp + BitVec.ofNat 64 (40 * c.sid)) len before after ∧ PopObservation (sp + BitVec.ofNat 64 (40 * c.sid)) x len before after ∧
         (∃ σ hdr tb, SegWalk.SegHeld σ after.data.dmem c.sa hdr s0 c.pg c.pgt c.ga c.n c.gh tb) ∧ Eventually Q.tr HP after)) before)) st0 :=
  h.monoR fun before ⟨hB, hN⟩ ↦ .inr ⟨hB.seg, hN.monoR fun after h ↦ h.imp_right fun ⟨hA, hE⟩ ↦
    ⟨⟨hC _ hB.pc, hR _ hA.pc, hB.rsp, hA.rsp, hB.rsi, hB.rdx, hB.rdi⟩, seg_obs hB hA hx, hA.seg, hE.bindR fun _ h ↦ hEnd _ h⟩⟩

theorem segment_cuts [Host] {Q : RunCfg} {T : Nat} (hE : Q.Ok) (hF : Q.Full) (C : SegWalk.HandlerCallees Q Q.rt (T - (SegWalk.Loop.walkFrame + 8)))
    (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List E)) → Prop) (k : Nat) (w : SegWalk.Loop.Ctx) (s : SegWalk.Loop.LS) (i n : Nat) (hp sp : BitVec 64) (h : RHint)
    (sid : Nat) (st : MachineState) (b : Nat) (m : SegMem GPow) (heap : Bool) (len : Nat) (stream : Stream) (hpl : Placed SegmentsSegment.code k)
    (hIs : w.Is (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit Q.rt T) (P : SegWalk.Loop.HintPre w s i n hp sp h sid st.data) (hL : SegWalk.Loop.LoopIn Q w s st.data)
    (hroom : SegWalk.Room Q s.mem (h.reads + 6) 64) (hpc : st.pc = Host.addrOf (k + SegWalk.Loop.hintEntry (WalkMem.hintTag h)))
    (hh : if heap then ∃ name p lo, h = .witnessHeap name p lo len else ∃ name o, h = .witnessStack name o len)
    (hd : witnessSegmentDestination s.mem s.r h = some (.ok (b, m))) (hx : s.r.streams[sid]? = some stream) :
    Eventually Q.tr (fun before ↦ Q.Stp before ∨
      ((∃ σ hdr tb, SegWalk.SegHeld σ before.data.dmem w.sa hdr m w.pg w.pgt w.ga w.n w.gh tb) ∧
       Eventually Q.tr (fun after ↦ Q.Stp after ∨
        (PopAt true heap k w.R (s.hs.ptr + BitVec.ofNat 64 (40 * sid)) len before after ∧ PopObservation (s.hs.ptr + BitVec.ofNat 64 (40 * sid)) stream len before after ∧
         (∃ σ hdr tb, SegWalk.SegHeld σ after.data.dmem w.sa hdr m w.pg w.pgt w.ga w.n w.gh tb) ∧
         Eventually Q.tr (SegWalk.Loop.HintPost Q w k s h sid st.data) after)) before)) st := by
  obtain ⟨-, -, hrt, hS⟩ := hIs
  have hw : w.hS = T - (SegWalk.Loop.walkFrame + 8) := hS ▸ rfl
  rw [← hrt, ← hw] at C
  have hOn : SegWalk.On Q k (w.hctx s (SegWalk.Loop.hintAddr hp i) sid st.data) := ⟨hpl, hE, hF, hL.hctx hroom _ _, hL.at P.hintReads.2⟩
  have hsid : sid < s.r.streams.size := (Array.getElem?_eq_some_iff.mp hx).1
  have hW := SegWalk.Loop.witness_on P hOn hL hsid
  have H := P.toWitness
  cases heap with
  | false =>
    obtain ⟨name, o, rfl⟩ := hh
    obtain ⟨hle, rfl, rfl⟩ := seg_dest_stack hd
    have hst : (⟨st.data, Host.addrOf (k + 886)⟩ : MachineState) = st := by rw [show Host.addrOf (k + 886) = st.pc from hpc.symm]
    have hHint : SegWalk.WitnessStack.HintAt st.data.dmem (SegWalk.Loop.hintAddr hp i) o len := w.LK.hintAt_witnessStack _ _ _ _ _ P.hint.2
    rw [← hst]
    refine SegWalk.WitnessStack.to_chk hW C.errNew H hHint (fun hgt ↦ absurd hgt (Nat.not_lt.2 hle)) (fun _ h ↦ .inl h) fun g st0 hl hA ↦ ?_
    have hcuts := SegWalk.WitnessStack.pop_cuts hW C.errNew C.over C.event C.spread C.pop C.popStack C.popFail H hsid SegWalk.WitnessStack.popCode SegWalk.WitnessStack.popCode_cut
      SegWalk.WitnessStack.loopCode rfl (.refl _) hW.hin.room hl (F := SegWalk.WitnessStack.fw _) (fun _ h ↦ h)
      (fun _ _ _ hsid hg h hp ↦ SegWalk.WitnessStack.dirty_fw H rfl (Or.inr ⟨rfl, hsid⟩) rfl hg h hp) hA
    exact seg_words (c := w.hctx s (SegWalk.Loop.hintAddr hp i) sid st.data) (heap := false) hx
      (fun _ h ↦ seg_at (i := 904) (by decide +kernel) (by decide +kernel) h) (fun _ h ↦ seg_at (i := 904) (by decide +kernel) (by decide +kernel) h)
      (fun _ h ↦ (SegWalk.WitnessStack.end_of_pop hW H h).bindR fun _ h ↦ SegWalk.WitnessStack.post_of_spec hE hpl P hL h) hcuts
  | true =>
    obtain ⟨name, p, o, rfl⟩ := hh
    obtain ⟨hlt, kk, hhb, hle, rfl⟩ := seg_dest_heap hd
    have hst : (⟨st.data, Host.addrOf (k + 582)⟩ : MachineState) = st := by rw [show Host.addrOf (k + 582) = st.pc from hpc.symm]
    have hHint : SegWalk.WitnessHeap.HintAt st.data.dmem (SegWalk.Loop.hintAddr hp i) p o len := w.LK.hintAt_witnessHeap _ _ _ _ _ _ P.hint.2
    have hroom1 : SegWalk.Room Q s.mem 2 1 := hroom.mono (Nat.le_trans (by decide : 2 ≤ 6) (Nat.le_add_left 6 _)) (by decide)
    rw [← hst]
    refine SegWalk.WitnessHeap.to_chk hW C.errNew hL.cache C.heapBase H hHint (fun hno ↦ absurd ⟨hlt, kk, m, hhb, hle⟩ hno) (fun _ h ↦ .inl h) fun g st0 kk' s1 hl _ hhb' hA ↦ ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hhb.symm.trans hhb'))
    have hcuts := SegWalk.WitnessStack.pop_cuts hW C.errNew C.over C.event C.spread C.pop C.popStack C.popFail H hsid SegWalk.WitnessHeap.popCode SegWalk.WitnessHeap.popCode_cut
      SegWalk.WitnessHeap.loopCode rfl (SegWalk.ObsKit.heapBase_ranges hhb) (hroom1.uses (n := 1) (r := 1) (j := 0) (SegWalk.heapBase_uses hhb)) hl (F := SegWalk.WitnessHeap.fw _) (fun _ h ↦ .inl h)
      (fun _ _ _ hsid hg h hp ↦ SegWalk.WitnessHeap.dirty_fw H rfl (Or.inr ⟨rfl, hsid⟩) rfl hg h hp) hA
    exact seg_words (c := w.hctx s (SegWalk.Loop.hintAddr hp i) sid st.data) (heap := true) hx
      (fun _ h ↦ seg_at (i := 626) (by decide +kernel) (by decide +kernel) h) (fun _ h ↦ seg_at (i := 626) (by decide +kernel) (by decide +kernel) h)
      (fun _ h ↦ SegWalk.WitnessHeap.post_of_spec hE hpl P hL (SegWalk.WitnessHeap.end_of_pop H hlt hhb h)) hcuts

theorem WitnessPopCuts_holds [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : WitnessPopCuts K rt S T := by
  refine ⟨fun H k w s L i n hp sp h sid st b m heap len stream hpl _ hrt hS hP hpc hh hd hx ↦ serial_cuts H k w s L i n hp sp h sid st b m heap len stream hpl hrt hS hP hpc hh hd hx,
    fun reads Ent F S0 tb R W Z m0 d0 h h1 h2 h3 h4 h5 k w s i n hp sp h' sid st b m heap len stream hpl hIs P hL hroom hpc hh hd hx ↦ ?_⟩
  obtain ⟨hE, hF, C⟩ := claimCallees F S0 tb R W Z m0 d0 h h1 h2 h3 h4 h5
  exact segment_cuts hE hF C reads Ent k w s i n hp sp h' sid st b m heap len stream hpl hIs P hL hroom hpc hh hd hx

#guard_axioms WitnessPopCuts_holds

end Deployment.C6.Target
