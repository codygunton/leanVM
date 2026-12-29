module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.OpLift
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Rows
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegWalk.Streams
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s hint handlers lifted to the loop (x86-64)

A hint handler's contract (`Handler.lean`) is stated at its own entry over `HCtx`; the loop asks
`HintOk` (`Inv.lean`) over the loop's state. This file turns the one into the other, for any hint
handler, as `OpLift.lean` does for the ops:

- `HintPre.toHandler`: the loop at a hint handler's entry (`HintPre`) gives the handler's
  precondition (`HandlerPre`) over `Ctx.hctx`, the handler's context there.
- `HintKeep`, `hintFw_free`: the frame's bytes the loop needs kept past a hint (an op's `KeepB`,
  the iteration's and the hint loop's locals, the rows' area), and a decidable check
  (`FwFreeIn hintKeepOffs`) that a handler's frame writes (`frameW`) miss them.
- `On.opStep_of`: a hint's run on the segment's machine (`SegStep`, or an error exit's `ErrOut`)
  is an opcode handler's run (`OpStep`) that keeps the rows' blocks, so that `On.of_opStep` lifts
  it; `On.rowsAt_of`: the rows' tables stay in place.
- `hint_postNF`: the handler's end in the model's terms (`HintOutNF`: the next hint with
  `HandlerNext` and `next_free` at `524`, an error exit with `ErrOut`, the error stored and the
  exit's registers, the next hint after a pop of stream `sid`, or a stop) gives `HintPost`, by
  `On.of_opStepW` (a pop's by `On.of_opStepT`, the taken streams' `Vec` by `TakenAt.popped`) and,
  at an error exit, `ExitOk`. The handler's frame writes may touch `next_free` (`HintKeepNF`: what
  the loop keeps but it), as the allocations' do.
- `hint_post`: the same for a handler that keeps `next_free` (`HintOut`, `HintOut.toNF`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome Frame)
open ProverAsm.Model.Execute (Run RHint Fault runHintS)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **The frame's bytes a hint handler leaves for the loop**: an op handler's (`KeepB`), the
iteration's locals, the hint loop's, the rows' area. -/
def HintKeep (c : Ctx) (p : BitVec 64) : Prop :=
  KeepB c p ∨ iterBytes c p ∨ hintLoopBytes c p ∨ rowsArea c.R p

/-- `HintKeep`'s ranges `(offset, bytes)` from `R`. -/
def hintKeepOffs : List (Nat × Nat) :=
  keepOffs ++ [(12, 4), (184, 8), (136, 4), (64, 8), (128, 8), (96, 8), (104, 8), (112, 8),
    (792, 8), (472, 8), (512, 8), (1152, 160), (1424, 32)]

/-- **`HintKeep` but `next_free`** (`524`): the bytes the loop keeps past a hint that writes
`next_free`. -/
def HintKeepNF (c : Ctx) (p : BitVec 64) : Prop :=
  slotBytes c p ∨ InRange (c.slot 124) 4 p ∨ InRange (c.slot 1384) 8 p ∨ iterBytes c p ∨
    hintLoopBytes c p ∨ rowsArea c.R p

/-- `HintKeepNF`'s ranges `(offset, bytes)` from `R`: `hintKeepOffs` but `(524, 4)`. -/
def hintKeepOffsNF : List (Nat × Nat) :=
  slotOffs ++ [(1392, 4), (1088, 4), (1840, 8), (1456, 8), (1832, 8), (2744, 56), (124, 4),
    (1384, 8), (12, 4), (184, 8), (136, 4), (64, 8), (128, 8), (96, 8), (104, 8), (112, 8),
    (792, 8), (472, 8), (512, 8), (1152, 160), (1424, 32)]

/-- **A hint handler's end in the model's terms, `next_free` written**: as `HintOut`, but at the
next hint, plain or after a pop, the run `r'`'s `next_free` is the word at `524`, not the old one;
`r'` keeps the rest of the run's state. -/
def HintOutNF [Host] (E : RunCfg) (k : Nat) (c : Ctx) (s : LS) (q : BitVec 64) (h : RHint) (sid : Nat)
    (m : MachineData) (fw : BitVec 64 → Prop) (kept : List Reg64) (exits : List Nat)
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 250) ∧ ∃ (r' : Run) (mem' : SegMem GPow),
      runHintS s.r h sid s.mem = .ok (r', mem') ∧
      HandlerNext (c.hctx s q sid m) fw kept mem' st.data ∧
      WordAt st.data.dmem (c.slot 524) 4 r'.nextFree ∧
      (r'.steps = s.r.steps ∧ r'.streams = s.r.streams ∧
        r'.bytecodeCount = s.r.bytecodeCount ∧ r'.fp = s.r.fp) ∧
      mem'.seg.rows = s.mem.seg.rows ∧ mem'.seg.pending = s.mem.seg.pending ∧
      mem'.seg.nbump = s.mem.seg.nbump) ∨
  (∃ e ∈ exits, st.pc = Host.addrOf (k + e) ∧ ∃ (f : Fault) (tag : Nat) (mem' : SegMem GPow),
      runHintS s.r h sid s.mem = .error f ∧
      ErrOut (c.hctx s q sid m) fw kept mem' (ErrStoredAt (c.hctx s q sid m) (errOff e) tag)
        st.data ∧
      ErrExitRegs (c.opc s m) e st.data ∧ mem'.seg.rows = s.mem.seg.rows) ∨
  (st.pc = Host.addrOf (k + 250) ∧ ∃ (r' : Run) (mem' : SegMem GPow),
      runHintS s.r h sid s.mem = .ok (r', mem') ∧
      HandlerEnd (c.hctx s q sid m) fw kept st.data ∧
      (∃ σ' h' tb', SegStep c.rt (c.hS + 8) s.σ c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb
        (fun p ↦ (c.hctx s q sid m).W p ∨
          InRange (s.hs.ptr + BitVec.ofNat 64 (40 * sid) + 32#64) 8 p) σ' h' mem' tb' m st.data) ∧
      sid < s.r.streams.size ∧
      (∀ i (hi : i < r'.streams.size),
        StreamAt st.data.dmem (s.hs.ptr + BitVec.ofNat 64 (40 * i)) (s.ent i) r'.streams[i]) ∧
      (∀ i (hi : i < r'.streams.size) (hi' : i < s.r.streams.size),
        r'.streams[i] = { s.r.streams[i] with next := r'.streams[i].next }) ∧
      WordAt st.data.dmem (c.slot 524) 4 r'.nextFree ∧
      (r'.steps = s.r.steps ∧ r'.streams.size = s.r.streams.size ∧
        r'.bytecodeCount = s.r.bytecodeCount ∧ r'.fp = s.r.fp) ∧
      mem'.seg.rows = s.mem.seg.rows ∧ mem'.seg.pending = s.mem.seg.pending ∧
      mem'.seg.nbump = s.mem.seg.nbump) ∨
  E.Stp st

/-- **A hint handler's end in the model's terms**, the hint `h` at `q` of stream `sid` run from
the loop's state `s` at `m`, the handler's frame writes `fw`, the registers it keeps `kept`, its
error exits `exits`: at the next hint (250) with `HandlerNext` to `mem'`, `runHintS` stepping to
`(r', mem')`, `r'` keeping `next_free`, the step count, the streams, the bytecode counts and `fp`,
the rows and the pending counts kept; at an error exit `e` with `ErrOut`, the error stored at
`errOff e` with its fault's tag, the registers the exit copies from (`ErrExitRegs`), the rows
kept and `runHintS` failing; at the next hint after a pop of the taken stream `sid` (a witness
hint): the handler's
end, a run on the segment's machine that may also write the stream's cursor (its 8 bytes at `32`),
the streams after in the taken streams' block (`StreamAt` at the loop's entries' slices `s.ent`),
each the old one but its cursor, `runHintS` stepping to `(r', mem')` as for the next hint but
for the streams, which keep their count; or a stop. -/
def HintOut [Host] (E : RunCfg) (k : Nat) (c : Ctx) (s : LS) (q : BitVec 64) (h : RHint) (sid : Nat)
    (m : MachineData) (fw : BitVec 64 → Prop) (kept : List Reg64) (exits : List Nat)
    (st : MachineState) : Prop :=
  (st.pc = Host.addrOf (k + 250) ∧ ∃ (r' : Run) (mem' : SegMem GPow),
      runHintS s.r h sid s.mem = .ok (r', mem') ∧
      HandlerNext (c.hctx s q sid m) fw kept mem' st.data ∧
      (r'.nextFree = s.r.nextFree ∧ r'.steps = s.r.steps ∧ r'.streams = s.r.streams ∧
        r'.bytecodeCount = s.r.bytecodeCount ∧ r'.fp = s.r.fp) ∧
      mem'.seg.rows = s.mem.seg.rows ∧ mem'.seg.pending = s.mem.seg.pending ∧
      mem'.seg.nbump = s.mem.seg.nbump) ∨
  (∃ e ∈ exits, st.pc = Host.addrOf (k + e) ∧ ∃ (f : Fault) (tag : Nat) (mem' : SegMem GPow),
      runHintS s.r h sid s.mem = .error f ∧
      ErrOut (c.hctx s q sid m) fw kept mem' (ErrStoredAt (c.hctx s q sid m) (errOff e) tag)
        st.data ∧
      ErrExitRegs (c.opc s m) e st.data ∧ mem'.seg.rows = s.mem.seg.rows) ∨
  (st.pc = Host.addrOf (k + 250) ∧ ∃ (r' : Run) (mem' : SegMem GPow),
      runHintS s.r h sid s.mem = .ok (r', mem') ∧
      HandlerEnd (c.hctx s q sid m) fw kept st.data ∧
      (∃ σ' h' tb', SegStep c.rt (c.hS + 8) s.σ c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb
        (fun p ↦ (c.hctx s q sid m).W p ∨
          InRange (s.hs.ptr + BitVec.ofNat 64 (40 * sid) + 32#64) 8 p) σ' h' mem' tb' m st.data) ∧
      sid < s.r.streams.size ∧
      (∀ i (hi : i < r'.streams.size),
        StreamAt st.data.dmem (s.hs.ptr + BitVec.ofNat 64 (40 * i)) (s.ent i) r'.streams[i]) ∧
      (∀ i (hi : i < r'.streams.size) (hi' : i < s.r.streams.size),
        r'.streams[i] = { s.r.streams[i] with next := r'.streams[i].next }) ∧
      (r'.nextFree = s.r.nextFree ∧ r'.steps = s.r.steps ∧
        r'.streams.size = s.r.streams.size ∧ r'.bytecodeCount = s.r.bytecodeCount ∧
        r'.fp = s.r.fp) ∧
      mem'.seg.rows = s.mem.seg.rows ∧ mem'.seg.pending = s.mem.seg.pending ∧
      mem'.seg.nbump = s.mem.seg.nbump) ∨
  E.Stp st

end

public section

theorem hintKeepOffs_ok :
    hintKeepOffs.all (fun r ↦ decide (r.1 + 8 + r.2 ≤ frameRegBytes) && decide (0 < r.2)) =
      true := by
  decide

/-- `HintKeepNF`'s ranges lie in the frame and miss `next_free`'s. -/
theorem hintKeepOffsNF_ok :
    hintKeepOffsNF.all (fun r ↦ decide (r.1 + 8 + r.2 ≤ frameRegBytes) && decide (0 < r.2)) =
      true ∧ FwFreeIn hintKeepOffsNF [(524, 4)] = true := by
  decide

section
variable [Kraken.Labels] {c : Ctx}

omit [Kraken.Labels] in
/-- A `HintKeep` byte is in one of `hintKeepOffs`' ranges. -/
theorem hintKeep_offs {p : BitVec 64} (h : HintKeep c p) :
    ∃ r ∈ hintKeepOffs, InRange (c.slot r.1) r.2 p := by
  have hm : ∀ {r : Nat × Nat}, r ∈ [(12, 4), (184, 8), (136, 4), (64, 8), (128, 8), (96, 8),
      (104, 8), (112, 8), (792, 8), (472, 8), (512, 8), (1152, 160), (1424, 32)] →
      r ∈ hintKeepOffs := List.mem_append_right _
  rcases h with h | (h | h | h | h | h | h | h) | (h | h | h | h) | (h | h)
  · obtain ⟨r, hr, hp⟩ := keepB_offs h
    exact ⟨r, List.mem_append_left _ hr, hp⟩
  · exact ⟨(12, 4), hm (by simp), h⟩
  · exact ⟨(184, 8), hm (by simp), h⟩
  · exact ⟨(136, 4), hm (by simp), h⟩
  · exact ⟨(64, 8), hm (by simp), h⟩
  · exact ⟨(128, 8), hm (by simp), h⟩
  · exact ⟨(96, 8), hm (by simp), h⟩
  · exact ⟨(104, 8), hm (by simp), h⟩
  · exact ⟨(112, 8), hm (by simp), h⟩
  · exact ⟨(792, 8), hm (by simp), h⟩
  · exact ⟨(472, 8), hm (by simp), h⟩
  · exact ⟨(512, 8), hm (by simp), h⟩
  · exact ⟨(1152, 160), hm (by simp), h⟩
  · exact ⟨(1424, 32), hm (by simp), h⟩

omit [Kraken.Labels] in
/-- A `HintKeepNF` byte is in one of `hintKeepOffsNF`' ranges. -/
theorem HintKeepNF.offs {p : BitVec 64} (h : HintKeepNF c p) :
    ∃ r ∈ hintKeepOffsNF, InRange (c.slot r.1) r.2 p := by
  have hm : ∀ {r : Nat × Nat}, r ∈ [(1392, 4), (1088, 4), (1840, 8), (1456, 8), (1832, 8),
      (2744, 56), (124, 4), (1384, 8), (12, 4), (184, 8), (136, 4), (64, 8), (128, 8), (96, 8),
      (104, 8), (112, 8), (792, 8), (472, 8), (512, 8), (1152, 160), (1424, 32)] →
      r ∈ hintKeepOffsNF := List.mem_append_right _
  rcases h with (⟨w, hw, h⟩ | h | h | h | h | h | h) | h | h | (h | h | h | h | h | h | h) |
    (h | h | h | h) | (h | h)
  · exact ⟨w, List.mem_append_left _ hw, h⟩
  · exact ⟨(1392, 4), hm (by simp), h⟩
  · exact ⟨(1088, 4), hm (by simp), h⟩
  · exact ⟨(1840, 8), hm (by simp), h⟩
  · exact ⟨(1456, 8), hm (by simp), h⟩
  · exact ⟨(1832, 8), hm (by simp), h⟩
  · exact ⟨(2744, 56), hm (by simp), h⟩
  · exact ⟨(124, 4), hm (by simp), h⟩
  · exact ⟨(1384, 8), hm (by simp), h⟩
  · exact ⟨(12, 4), hm (by simp), h⟩
  · exact ⟨(184, 8), hm (by simp), h⟩
  · exact ⟨(136, 4), hm (by simp), h⟩
  · exact ⟨(64, 8), hm (by simp), h⟩
  · exact ⟨(128, 8), hm (by simp), h⟩
  · exact ⟨(96, 8), hm (by simp), h⟩
  · exact ⟨(104, 8), hm (by simp), h⟩
  · exact ⟨(112, 8), hm (by simp), h⟩
  · exact ⟨(792, 8), hm (by simp), h⟩
  · exact ⟨(472, 8), hm (by simp), h⟩
  · exact ⟨(512, 8), hm (by simp), h⟩
  · exact ⟨(1152, 160), hm (by simp), h⟩
  · exact ⟨(1424, 32), hm (by simp), h⟩

omit [Kraken.Labels] in
/-- A `HintKeepNF` byte is a `HintKeep` byte. -/
theorem HintKeepNF.hintKeep {p : BitVec 64} (h : HintKeepNF c p) : HintKeep c p := by
  rcases h with h | h | h | h | h | h
  exacts [.inl (.inl h), .inl (.inr (.inl h)), .inl (.inr (.inr (.inr h))), .inr (.inl h),
    .inr (.inr (.inl h)), .inr (.inr (.inr h))]

omit [Kraken.Labels] in
/-- **A `HintKeepNF` byte is none of `next_free`'s.** -/
theorem HintKeepNF.not_nf (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64}
    (h : HintKeepNF c p) : ¬ InRange (c.slot 524) 4 p := fun h5 ↦ by
  obtain ⟨r, hr, hp⟩ := h.offs
  have hok := List.all_eq_true.1 hintKeepOffsNF_ok.1 r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact scratch_miss (q := (524, 4)) hintKeepOffsNF_ok.2 hnw hr hok.1 hok.2 hp
    List.mem_cons_self h5

omit [Kraken.Labels] in
/-- **A `HintKeep` byte is `next_free`'s or a `HintKeepNF` byte.** -/
theorem hintKeep_nf {p : BitVec 64} (h : HintKeep c p) :
    InRange (c.slot 524) 4 p ∨ HintKeepNF c p := by
  rcases h with (h | h | h | h) | h | h | h
  exacts [.inr (.inl h), .inr (.inr (.inl h)), .inl h, .inr (.inr (.inr (.inl h))),
    .inr (.inr (.inr (.inr (.inl h)))), .inr (.inr (.inr (.inr (.inr (.inl h))))),
    .inr (.inr (.inr (.inr (.inr (.inr h)))))]

omit [Kraken.Labels] in
/-- **A `HintKeep` byte is the frame's.** -/
theorem hintKeep_inFrame (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64}
    (h : HintKeep c p) : c.inFrame p := by
  obtain ⟨r, hr, hp⟩ := hintKeep_offs h
  have hok := List.all_eq_true.1 hintKeepOffs_ok r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨h1, h2⟩ := slot_range (c := c) hnw hok.1 hok.2 hp
  have hnw' := hnw
  unfold NoWrap at hnw'
  show InRange (c.R - 8#64) frameRegBytes p
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
  omega

omit [Kraken.Labels] in
/-- **Scratch that `FwFreeIn hintKeepOffs` passes misses `HintKeep`.** -/
theorem hintKeep_scratch {sc : List (Nat × Nat)} (hsc : FwFreeIn hintKeepOffs sc = true)
    (hnw : NoWrap (c.R - 8#64) frameRegBytes) {p : BitVec 64} (hk : HintKeep c p) :
    ∀ r ∈ sc, ¬ InRange (c.slot r.1) r.2 p := fun _ hq hw ↦ by
  obtain ⟨r, hr, hp⟩ := hintKeep_offs hk
  have hok := List.all_eq_true.1 hintKeepOffs_ok r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact scratch_miss hsc hnw hr hok.1 hok.2 hp hq hw

omit [Kraken.Labels] in
/-- **A hint handler's frame writes miss `HintKeep`**, given `FwFreeIn hintKeepOffs`. -/
theorem hintFw_free {oc : OpCtx} (hR : oc.R = c.R) {l : List (Nat × Nat)}
    (hl : FwFreeIn hintKeepOffs l = true) (hnw : NoWrap (c.R - 8#64) frameRegBytes)
    {p : BitVec 64} (hw : frameW oc l p) (hk : HintKeep c p) : False := by
  obtain ⟨r, hr, hp⟩ := hintKeep_offs hk
  have hok := List.all_eq_true.1 hintKeepOffs_ok r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  exact frameW_miss hR hl hnw hw hr hok.1 hok.2 hp

omit [Kraken.Labels] in
/-- **A hint handler's frame writes touch of `HintKeep` only `next_free`**, given
`FwFreeIn hintKeepOffsNF` (`hint_postNF`'s `hfw`). -/
theorem hintFwNF_free {oc : OpCtx} (hR : oc.R = c.R) {l : List (Nat × Nat)}
    (hl : FwFreeIn hintKeepOffsNF l = true) (hnw : NoWrap (c.R - 8#64) frameRegBytes)
    {p : BitVec 64} (hw : frameW oc l p) (hk : HintKeep c p) : InRange (c.slot 524) 4 p :=
  (hintKeep_nf hk).resolve_right fun hk' ↦ by
    obtain ⟨r, hr, hp⟩ := hk'.offs
    have hok := List.all_eq_true.1 hintKeepOffsNF_ok.1 r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact frameW_miss hR hl hnw hw hr hok.1 hok.2 hp

end

/-! ## The precondition -/

section
variable [Host] {c : Ctx} {s : LS} {m : MachineData} {i n : Nat} {hp sp : BitVec 64}
  {h : RHint} {sid : Nat}

/-- **The handler's precondition from the loop's**: at a hint handler's entry (`HintPre`), the
handler's `HandlerPre` over `Ctx.hctx`. The hint's 40 bytes are the shared reads (`HintPre`), so
none of the loop's own regions (`Held.reads`), none of the runtime's, `TABLE`'s or the callees'
stack (`Held.readsOk`). -/
theorem HintPre.toHandler (P : HintPre c s i n hp sp h sid m) :
    HandlerPre (c.hctx s (hintAddr hp i) sid m) := by
  have hn := P.on
  have H := hn.held
  obtain ⟨hqnw, hrd⟩ := P.hintReads
  have hro := fun j (hj : j < 40) ↦ H.readsOk _ (hrd j hj)
  have hq40 : (0 : Nat) < 40 := by decide
  -- A region of the loop's own is apart from the hint, which the shared reads hold.
  have own : ∀ r ∈ s.ownRegions c, NoWrap r.1 r.2 → 0 < r.2 →
      Apart (hintAddr hp i) 40 r.1 r.2 := fun r hr hrnw hrp ↦
    SegWalk.apart_of_bytes (x := (hintAddr hp i, 40)) hqnw hrnw hq40 hrp fun p hpq hpr ↦ by
      obtain ⟨j, hj, rfl⟩ := inRange_addr hpq
      exact H.reads _ ⟨r, hr, hpr⟩ (hrd j hj)
  have hnwW : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap hn.on.rt.1
    rwa [hn.rsp, c.win_eq] at this
  refine
    { toHCore := hn.hcore P.iter P.r10 P.ownPaged (hintAddr hp i) sid
      rdi := P.rdi
      hintW := P.w32
      sidR := P.r14
      hint := ⟨fun j hj ↦ (hro j hj).2.1, hqnw, ?_, ?_, ?_, ?_, ?_⟩ }
  · rintro p ⟨r, hr, hpr⟩
    rw [List.mem_singleton.1 hr] at hpr
    obtain ⟨j, hj, rfl⟩ := inRange_addr hpr
    exact (hro j hj).1
  · exact own _ (List.mem_append_left _ List.mem_cons_self)
      (hn.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
      (by show 0 < frameRegBytes; decide)
  · intro r hr
    change r ∈ (c.sa, segBytes) :: pageRegs c.pg c.n ++ s.h.blocks at hr
    -- the segment, a page or a segment's block: a region of the machine's and of the loop's own
    obtain ⟨hseg, hown, hpos⟩ : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g ∧
        r ∈ s.ownRegions c ∧ 0 < r.2 := by
      rcases List.mem_append.1 hr with hr | hr
      · rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨by simp [segRegions], by simp [LS.ownRegions],
            by show 0 < segBytes; decide⟩
        · refine ⟨by simp [segRegions, hr], by simp [LS.ownRegions, hr], ?_⟩
          simp only [pageRegs, List.mem_map] at hr
          obtain ⟨_, _, rfl⟩ := hr
          show 0 < cellBytes * pageCells
          decide
      · exact ⟨mem_segRegions hr, by simp [LS.ownRegions, hr], hn.on.held.pos r hr⟩
    exact own r hown (hn.on.held.disj.1 r hseg) hpos
  · intro r hr
    rw [List.mem_singleton.1 hr]
    have hT := hn.on.held.table
    refine ⟨SegWalk.apart_of_bytes (x := (hintAddr hp i, 40)) (b := (addrOf tableLabel, tableBytes))
      hqnw hT.2.1 hq40 (by show 0 < tableBytes; decide) fun p hpq hpt ↦ ?_,
      fun y hy b hb ↦ ?_⟩
    · obtain ⟨j, hj, rfl⟩ := inRange_addr hpq
      exact (hro j hj).2.2.1 (.inl hpt)
    · change s.tb = some y at hy
      rw [hy] at hT
      exact SegWalk.apart_of_bytes (x := (hintAddr hp i, 40)) (b := b) hqnw
        (hT.2.2.2.2.2.2.2.1 b hb).2.2 hq40 (tableBlocks_pos hT.2.2.2.2.2.1 b hb)
        fun p hpq hpb ↦ by
          obtain ⟨j, hj, rfl⟩ := inRange_addr hpq
          exact (hro j hj).2.2.1 (.inr ⟨y, hy, b, hb, hpb⟩)
  · exact SegWalk.apart_of_bytes (x := (hintAddr hp i, 40))
      (b := (c.R - 8#64 - BitVec.ofNat 64 c.hS, c.hS + 16)) hqnw hnwW hq40 (by omega)
      fun p hpq hps ↦ by
        obtain ⟨j, hj, rfl⟩ := inRange_addr hpq
        exact (hro j hj).2.2.2 (by rw [c.win_eq]; exact hps)

/-- **The loop's other copies of the program and the pc** at a hint handler's entry
(`HintLocals2`, over `Ctx.hctx`): the program among the fixed locals (`88`), the pc among the
iteration's (`12`). -/
theorem HintPre.locals2 (P : HintPre c s i n hp sp h sid m) :
    HintLocals2 m.dmem c.R c.ph.program.toNat s.r.pc :=
  ⟨P.on.slots.1 (88, 8, c.ph.program.toNat) (by simp [slotWords]), P.iter.1⟩

end

/-! ## A hint's run as an op's -/

section
variable [Kraken.Labels] {c : Ctx} {s : LS} {m m' : MachineData}

/-- **A row block's byte is in no block a run hands out** from the segment's blocks (nor in a
segment's block): the rows' bytes are mapped, none of the runtime's, apart from the segment's. -/
theorem On.row_not_handed (h : On c s m) {b : Region} (hb : b ∈ rowBlocks s.rs) {r : Region}
    {S : Nat} {σ' : RtState}
    (hr : r ∈ s.h.blocks ∨ Handed S s.σ σ' (InRegions s.h.blocks) m m' r.1 r.2) {p : BitVec 64}
    (hpb : InRange b.1 b.2 p) (hpr : InRange r.1 r.2 p) : False := by
  have H := h.held
  have hnwb : NoWrap b.1 b.2 := (H.rows.live b hb).2.2
  have hseg : ∀ z ∈ s.h.blocks, ¬ InRange z.1 z.2 p := fun z hz hpz ↦
    not_inRange_of_apart' hnwb (h.on.held.disj.1 z (mem_segRegions hz))
      (H.rowsSeg b hb z (mem_segRegions hz)) hpb hpz
  rcases hr with hr | hd
  · exact hseg r hr hpr
  · rcases (handed_byte hd hpr).1 with h1 | h1 | ⟨z, hz, hpz⟩
    · exact H.notOwned p ⟨b, List.mem_append_right _ (LS.rows_blocks hb), hpb⟩ h1
    · exact not_isNone_of_isSome (mapped_byte (H.rows.live b hb).2.1 hpb) h1
    · exact hseg z hz hpz

/-- A row block is none of the segment's blocks. -/
theorem On.row_not_seg (h : On c s m) {b : Region} (hb : b ∈ rowBlocks s.rs) :
    b ∉ s.h.blocks := fun hbh ↦
  h.row_not_handed (m' := m) (S := 0) (σ' := s.σ) hb (.inl hbh)
    (inRange_off0 (b := b.1) (rowBlocks_pos hb)) (inRange_off0 (rowBlocks_pos hb))

/-- **A hint's run as an op's** (`OpStep`): from the loop at `s`, a run on the segment's machine
(its frame, the machine held after, the blocks swapped, each new one handed out, the new tables'
empty groups old ones, the hole left alone) handing out the error's blocks `eb` (none of the
machine's or `TABLE`'s new ones) keeps the rows' blocks. -/
theorem On.opStep_of (h : On c s m) {W : BitVec 64 → Prop} {σ' : RtState} {h' : SegHdrs}
    {mem' : SegMem GPow} {tb' : Option GPowHdr} {eb : List Region}
    (hfr : Frame c.rt s.σ σ' (fun p ↦ SegW c.sa s.h s.mem.seg c.pg c.n p ∨ TableMem tb' p ∨ W p)
      (InRegions s.h.blocks) m m')
    (hH : SegHeld σ' m'.dmem c.sa h' mem' c.pg c.pgt c.ga c.n c.gh tb')
    (hg : mem'.mem.g = s.mem.mem.g) (ht : TableStep s.tb tb')
    (hls : LiveSwap s.σ σ' s.h.blocks (h'.blocks ++ tableNew s.tb tb' ++ eb))
    (hhd : ∀ b ∈ h'.blocks ++ eb,
      b ∈ s.h.blocks ∨ Handed (c.hS + 8) s.σ σ' (InRegions s.h.blocks) m m' b.1 b.2)
    (hth : ∀ b ∈ tableNew s.tb tb', Handed (c.hS + 8) s.σ σ' (InRegions s.h.blocks) m m' b.1 b.2)
    (hem : ∀ e ∈ emptyCtrls h', e ∈ emptyCtrls s.h)
    (hnot : ∀ b ∈ eb, b ∉ h'.blocks ++ tableNew s.tb tb') (hhk : HoleKept m m') :
    OpStep c.rt (c.hS + 8) s.σ c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb W (rowBlocks s.rs)
      σ' h' mem' tb' (rowBlocks s.rs ++ eb) m m' := by
  have H := h.held
  have hla' : LiveApart σ' m'.dmem := hfr.2.2.1
  have hrl : ∀ b ∈ rowBlocks s.rs, b ∈ s.σ.live := fun b hb ↦ (H.rows.live b hb).1
  -- The new blocks and `TABLE`'s: live after, not wrapping, not empty, handed or old.
  have hnew : ∀ r ∈ h'.blocks ++ tableNew s.tb tb', r ∈ σ'.live ∧ NoWrap r.1 r.2 ∧ 0 < r.2 ∧
      (r ∈ s.h.blocks ∨ Handed (c.hS + 8) s.σ σ' (InRegions s.h.blocks) m m' r.1 r.2) := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact ⟨(hH.live r hr).1, (hH.live r hr).2.2, hH.pos r hr,
        hhd r (List.mem_append_left _ hr)⟩
    · obtain ⟨-, x, hx, hrx⟩ := mem_tableNew hr
      have hT := hH.table
      rw [hx] at hT
      exact ⟨SegHeld.table_live (hx ▸ hH) hrx, (hT.2.2.2.2.2.2.2.1 r hrx).2.2,
        tableBlocks_pos hT.2.2.2.2.2.1 r hrx, .inr (hth r hr)⟩
  refine ⟨hfr.mono (fun _ hp ↦ hp.imp_right (Or.imp_right .inl)) fun _ hp ↦ .inl hp, hH, hg, ht,
    fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ (hth b hb).mono_gift fun _ h ↦ .inl h, hem,
    fun b hb r hr ↦ ?_, hhk⟩
  · -- the live blocks: the rows' kept
    rw [hls b]
    by_cases hr : b ∈ rowBlocks s.rs
    · exact iff_of_true (.inl ⟨hrl b hr, h.row_not_seg hr⟩)
        (.inr (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hr))))
    constructor
    · rintro (⟨h1, h2⟩ | hn)
      · exact .inl ⟨h1, fun hm ↦ (List.mem_append.1 hm).elim h2 hr⟩
      · refine .inr ?_
        simp only [List.mem_append] at hn ⊢
        rcases hn with (hn | hn) | hn
        · exact .inl (.inl hn)
        · exact .inr hn
        · exact .inl (.inr (.inr hn))
    · rintro (⟨h1, h2⟩ | hn)
      · exact .inl ⟨h1, fun hm ↦ h2 (List.mem_append_left _ hm)⟩
      · refine .inr ?_
        simp only [List.mem_append] at hn ⊢
        rcases hn with (hn | hn | hn) | hn
        · exact .inl (.inl hn)
        · exact absurd hn hr
        · exact .inr hn
        · exact .inl (.inr hn)
  · -- the new blocks: the machine's and the error's handed, the rows' old
    simp only [List.mem_append] at hb
    rcases hb with hb | hb | hb
    · exact (hhd b (List.mem_append_left _ hb)).imp (List.mem_append_left _)
        fun hd ↦ hd.mono_gift fun _ h ↦ .inl h
    · exact .inl (List.mem_append_right _ hb)
    · exact (hhd b (List.mem_append_right _ hb)).imp (List.mem_append_left _)
        fun hd ↦ hd.mono_gift fun _ h ↦ .inl h
  · -- apart from the new blocks: a row block by its bytes, an error's block as a live one
    obtain ⟨hrl', hrnw, hrp, hro⟩ := hnew r hr
    rcases List.mem_append.1 hb with hb | hb
    · exact SegWalk.apart_of_bytes (H.rows.live b hb).2.2 hrnw (rowBlocks_pos hb) hrp
        fun p hpb hpr ↦ h.row_not_handed hb hro hpb hpr
    · have hbl : b ∈ σ'.live := (hls b).2 (.inr (List.mem_append_right _ hb))
      exact pairwise_apart hla'.2.1 hbl hrl' fun e ↦ hnot b hb (e ▸ hr)

/-- **The rows' bytes stay** across a hint's run: its frame writes none of their blocks (none of the
runtime's, unmapped, the segment's, `TABLE`'s, the callees' stack or the frame, the taken streams'
block). -/
theorem On.rowByte_of (h : On c s m) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → scratchRet m (c.hS + 8) p ∨ c.inFrame p ∨ InRegions (s.hs.block 40) p)
    {σ' : RtState}
    {tb' : Option GPowHdr} {S : Nat}
    (hfr : Frame c.rt s.σ σ' (fun p ↦ SegW c.sa s.h s.mem.seg c.pg c.n p ∨ TableMem tb' p ∨ W p)
      (InRegions s.h.blocks) m m')
    (ht : TableStep s.tb tb')
    (hth : ∀ b ∈ tableNew s.tb tb', Handed S s.σ σ' (InRegions s.h.blocks) m m' b.1 b.2) :
    ∀ p, InRegions (rowBlocks s.rs) p → m'.dmem.get? p = m.dmem.get? p := by
  have H := h.held
  have hR := H.rows
  have hnwW : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap h.on.rt.1
    rwa [h.rsp, c.win_eq] at this
  rintro p ⟨b, hb, hpb⟩
  have hnwb : NoWrap b.1 b.2 := (hR.live b hb).2.2
  apply hfr.2.2.2.1 p
  rintro (ho | (hs | htm | hw) | hg | hn)
  · exact H.notOwned p ⟨b, List.mem_append_right _ (LS.rows_blocks hb), hpb⟩ ho
  · -- what a call on the segment writes is in the machine's regions
    obtain ⟨r, hr, hin⟩ : ∃ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g,
        InRange r.1 r.2 p := by
      rcases hs with hin | ⟨r, hr, hin⟩ | hin
      · exact ⟨_, List.mem_cons_self, hin⟩
      · exact ⟨r, mem_segRegions hr, hin⟩
      · exact ownCells_page h.on.held hin
    exact not_inRange_of_apart' hnwb (h.on.held.disj.1 r hr) (H.rowsSeg b hb r hr) hpb hin
  · rcases htm with hl | ⟨x, hx, z, hz, hpz⟩
    · exact not_inRange_of_apart' hnwb h.on.held.table.2.1 (H.rowsTable b hb).1 hpb hl
    · cases htb : s.tb with
      | some y =>
        have e : tb' = s.tb := ht (by rw [htb]; rfl)
        rw [htb, hx] at e
        cases e
        have hT := h.on.held.table
        rw [htb] at hT
        exact not_inRange_of_apart' hnwb (hT.2.2.2.2.2.2.2.1 z hz).2.2
          ((H.rowsTable b hb).2 x htb z hz) hpb hpz
      | none =>
        have hzn : z ∈ tableNew s.tb tb' := by rw [htb, hx]; exact hz
        exact h.row_not_handed hb (.inr (hth z hzn)) hpb hpz
  · rcases hW p hw with hw | hw | ⟨x, hx, hpx⟩
    · unfold scratchRet at hw
      rw [h.rsp, c.win_eq, show c.hS + 8 + 8 = c.hS + 16 by omega] at hw
      exact not_inRange_of_apart' hnwb hnwW
        (H.stack b (List.mem_append_left _ (LS.rows_blocks hb))) hpb hw
    · exact not_inRange_of_apart' hnwb (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
        (hR.frame b hb) hpb hw
    · -- a taken streams' block and a row block: two of the loop's blocks
      have hpwB : s.blocks.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
        H.disj.2.sublist (List.sublist_append_right _ _)
      have e : s.blocks = ((s.hs.block 40 ++ s.hc.block 4) ++ rowBlocks s.rs) ++ s.lb := rfl
      rw [e] at hpwB
      exact not_inRange_of_apart' (H.disj.1 x (List.mem_append_right _ (LS.hs_blocks hx))) hnwb
        ((List.pairwise_append.1 (List.pairwise_append.1 hpwB).1).2.2 x
          (List.mem_append_left _ hx) b hb) hpx hpb
  · obtain ⟨z, hz, hpz⟩ := hg
    exact h.row_not_handed (m' := m') (S := 0) (σ' := σ') hb (.inl hz) hpb hpz
  · exact not_isNone_of_isSome (mapped_byte (hR.live b hb).2.1 hpb) hn

/-- **The rows' tables stay in place** across a hint's run: its frame writes none of their
blocks (none of the runtime's, unmapped, the segment's, `TABLE`'s, the callees' stack or the
frame, the taken streams' block), the rows' area kept, the rows' counts the model's. -/
theorem On.rowsAt_of (h : On c s m) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → scratchRet m (c.hS + 8) p ∨ c.inFrame p ∨ InRegions (s.hs.block 40) p)
    {σ' : RtState}
    {tb' : Option GPowHdr} {mem' : SegMem GPow} {S : Nat}
    (hfr : Frame c.rt s.σ σ' (fun p ↦ SegW c.sa s.h s.mem.seg c.pg c.n p ∨ TableMem tb' p ∨ W p)
      (InRegions s.h.blocks) m m')
    (ht : TableStep s.tb tb')
    (hth : ∀ b ∈ tableNew s.tb tb', Handed S s.σ σ' (InRegions s.h.blocks) m m' b.1 b.2)
    (hlive : ∀ b ∈ rowBlocks s.rs, b ∈ σ'.live)
    (harea : ∀ p, rowsArea c.R p → m'.dmem.get? p = m.dmem.get? p)
    (hrows : mem'.seg.rows = s.mem.seg.rows) : RowsAt σ' m'.dmem c.R mem'.seg s.rs := by
  have H := h.held
  have hR := H.rows
  refine { hR.agree (d' := m'.dmem) (fun p hp ↦ ?_) hlive with
    counts := fun t ht' ↦ (hR.counts t ht').trans (by rw [hrows]) }
  rcases hp with hp | hp
  · exact harea p hp
  · exact h.rowByte_of hW hfr ht hth p hp

end

/-! ## A pop's streams -/

section
variable [Kraken.Labels] {c : Ctx} {s : LS} {d d' : DataMem}

omit [Kraken.Labels] in
/-- **The taken parts after a pop**: the streams after in the taken streams' block at `d'`, each
the old one but its cursor, their count kept; the bytecode counts kept; memory kept on the counts'
block and the shared reads (the entries' slices, `K.entries_frame`, which `K.entries_next` carries
to the new cursor) and on each stream's first 16 bytes (its name, `StreamNameIn`). -/
theorem TakenAt.popped (h : TakenAt c s d) {σ' : RtState} {mem' : SegMem GPow} {h' : SegHdrs}
    {tb' : Option GPowHdr} {rs' : Nat → RowTable} {r' : Run}
    (hsz : r'.streams.size = s.r.streams.size) (hcnt : r'.bytecodeCount = s.r.bytecodeCount)
    (hst : ∀ i (hi : i < r'.streams.size),
      StreamAt d' (s.hs.ptr + BitVec.ofNat 64 (40 * i)) (s.ent i) r'.streams[i])
    (hnx : ∀ i (hi : i < r'.streams.size) (hi' : i < s.r.streams.size),
      r'.streams[i] = { s.r.streams[i] with next := r'.streams[i].next })
    (hnm : ∀ i < s.r.streams.size, ∀ j < 16,
      d'.get? (s.hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j) =
        d.get? (s.hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j))
    (hag : ∀ p, InRegions (s.hc.block 4) p ∨ c.K.reads p → d'.get? p = d.get? p) :
    TakenAt c (s.afterOp σ' mem' r' h' tb' rs') d' := by
  obtain ⟨hsz0, hcap, hst0, hpc, hpl, hc0, hnm0⟩ := h
  refine ⟨by show r'.streams.size ≤ s.hs.cap.toNat; omega, hcap, fun i hi ↦ ⟨hst i hi, ?_⟩, hpc,
    hpl, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi1 : i < r'.streams.size := hi
    have hi' : i < s.r.streams.size := by omega
    have e : c.K.Entries d' (s.ent i) r'.streams[i] := by
      rw [hnx i hi1 hi']
      exact c.K.entries_next _ _ _ _
        (c.K.entries_frame _ _ _ _ (hst0 i hi').2 fun p hp ↦ hag p (.inr hp))
    exact e
  · have hi2 : i < s.pcs := hi
    have e : WordAt d' (s.hc.ptr + BitVec.ofNat 64 (4 * i)) 4 (r'.bytecodeCount i) := by
      rw [hcnt]
      exact (hc0 i hi2).of_agree fun j hj ↦
        hag _ (.inl (LoopEnv.VecHdr.inBlock (by omega) hj))
    exact e
  · have hi1 : i < r'.streams.size := hi
    exact ⟨(hnm0 i (by omega)).1.transfer (fun _ h ↦ h) (hnm i (by omega)), (hnm0 i (by omega)).2.keep (hnm i (by omega))⟩

end

/-- **An error exit's end with a weaker result.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.ErrOut.mono [Kraken.Labels] {c : HCtx}
    {fw : BitVec 64 → Prop} {kept : List Reg64} {s' : SegMem GPow}
    {R R' : List Region → MachineData → Prop} {m : MachineData} (h : ErrOut c fw kept s' R m)
    (hR : ∀ eb, R eb m → R' eb m) : ErrOut c fw kept s' R' m :=
  { h with
    err := let ⟨σ', h', tb', eb, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := h.err
      ⟨σ', h', tb', eb, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hR eb a11⟩ }

/-- **A byte of the frame stays data memory** over a hint's step on the segment's machine. -/
theorem On.frame_keptS [Kraken.Labels] {c : Ctx} {s : LS} {m m' : MachineData} (h : On c s m) {σ' : RtState} {W : BitVec 64 → Prop}
    (hf : Frame c.rt s.σ σ' W (InRegions s.h.blocks) m m') {p : BitVec 64} (hp : c.inFrame p) : (m'.dmem.get? p).isSome := by
  obtain ⟨h1, h2⟩ := h.held.frame_mapped hp
  exact hf.1 p (fun h' ↦ h'.elim h2 fun ⟨b, hb, hin⟩ ↦ h.held.frame_apart (.inl hb) hp hin) h1

/-! ## The end -/

variable [Host] {E : RunCfg} {k : Nat} {c : Ctx} {s : LS} {m : MachineData} {i n : Nat} {hp sp : BitVec 64}
  {h : RHint} {sid : Nat}

/-- **A handler's end that keeps `next_free`, in `HintOutNF`'s terms**: the frame writes missing
`HintKeep`, its bytes at `524` are the loop's, the run's `next_free`. -/
theorem HintOut.toNF (P : HintPre c s i n hp sp h sid m) {fw : BitVec 64 → Prop}
    {kept : List Reg64} (hfw : ∀ p, fw p → ¬ HintKeep c p) {exits : List Nat} {st : MachineState}
    (ho : HintOut E k c s (hintAddr hp i) h sid m fw kept exits st) :
    HintOutNF E k c s (hintAddr hp i) h sid m fw kept exits st := by
  have hn := P.on
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (hn.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have nf : ∀ {m' : MachineData} {r' : Run},
      HandlerEnd (c.hctx s (hintAddr hp i) sid m) fw kept m' → r'.nextFree = s.r.nextFree →
      WordAt m'.dmem (c.slot 524) 4 r'.nextFree := fun hE hnf ↦ by
    rw [hnf]
    refine hn.held.nextFree.of_agree fun j hj ↦ ?_
    have hk : HintKeep c (c.slot 524 + BitVec.ofNat 64 j) :=
      .inl (.inr (.inr (.inl (inRange_off0 hj))))
    exact hE.keep _ (hintKeep_inFrame hnw hk) fun hf ↦ hfw _ hf hk
  rcases ho with ⟨hpc, r', mem', hrun, hN, ⟨hnf, hst, hstr, hcnt, hfp'⟩, hrows, hpend, hnb⟩ |
    he | ⟨hpc, r', mem', hrun, hE, hstep, hsid, hstA, hnx, ⟨hnf, hst, hsz, hcnt, hfp'⟩, hrows,
      hpend, hnb⟩ | hs
  · exact .inl ⟨hpc, r', mem', hrun, hN, nf hN.toHandlerEnd hnf, ⟨hst, hstr, hcnt, hfp'⟩, hrows,
      hpend, hnb⟩
  · exact .inr (.inl he)
  · exact .inr (.inr (.inl ⟨hpc, r', mem', hrun, hE, hstep, hsid, hstA, hnx, nf hE hnf,
      ⟨hst, hsz, hcnt, hfp'⟩, hrows, hpend, hnb⟩))
  · exact .inr (.inr (.inr hs))

/-- **A hint handler's end lifted to the loop's** (`HintPost`), `next_free` written: the next hint
by `On.opStep_of` and `On.of_opStepW` (the run's `next_free` at `524`); an error exit by the same,
the run's state `s.r` with `next_free` the word the handler left at `524`, then `ExitOk` through
scratch `sc`; a stop. `kept` holds R15, the frame writes `fw` miss `HintKeep` but `next_free`'s
bytes, and `sc` misses `HintKeep`. -/
theorem hint_postNF (hR : E.Ok) (hI : LoopIn E c s m) (P : HintPre c s i n hp sp h sid m) {fw : BitVec 64 → Prop}
    {kept : List Reg64} (hr15 : Reg64.r15 ∈ kept)
    (hfw : ∀ p, fw p → HintKeep c p → InRange (c.slot 524) 4 p) {exits : List Nat}
    {sc : List (Nat × Nat)} (hsc : FwFreeIn hintKeepOffs sc = true)
    (hex : ∀ e ∈ exits, ExitOk E k e sc) {st : MachineState}
    (ho : HintOutNF E k c s (hintAddr hp i) h sid m fw kept exits st) :
    Eventually E.tr (HintPost E c k s h sid m) st := by
  have hn := P.on
  have H := hn.held
  have hnw : NoWrap (c.R - 8#64) frameRegBytes :=
    (hn.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  -- The frame's bytes the loop keeps but `next_free`, at an end of the handler.
  have keep : ∀ {m' : MachineData}, HandlerEnd (c.hctx s (hintAddr hp i) sid m) fw kept m' →
      ∀ p, HintKeepNF c p → m'.dmem.get? p = m.dmem.get? p :=
    fun hE p hp ↦ hE.keep p (hintKeep_inFrame hnw hp.hintKeep) fun hf ↦
      hp.not_nf hnw (hfw p hf hp.hintKeep)
  have sub : ∀ {p}, slotBytes c p ∨ InRange (c.slot 1384) 8 p → HintKeepNF c p :=
    fun hp ↦ hp.elim .inl fun hp ↦ .inr (.inr (.inl hp))
  have locals : ∀ {p}, slotBytes c p ∨ iterBytes c p ∨ (true = true ∧ hintLoopBytes c p) →
      HintKeepNF c p := fun hp ↦ by
    rcases hp with hp | hp | ⟨-, hp⟩
    exacts [.inl hp, .inr (.inr (.inr (.inl hp))), .inr (.inr (.inr (.inr (.inl hp))))]
  have rows : ∀ {p}, rowsArea c.R p → HintKeepNF c p :=
    fun hp ↦ .inr (.inr (.inr (.inr (.inr hp))))
  have hW : ∀ p, (c.hctx s (hintAddr hp i) sid m).W p → scratchRet m (c.hS + 8) p ∨ c.inFrame p :=
    fun _ hp ↦ hp
  have hfp : ∀ {m' : MachineData}, (∀ p, HintKeepNF c p → m'.dmem.get? p = m.dmem.get? p) →
      WordAt m'.dmem (c.slot 124) 4 s.r.fp := fun hk ↦
    H.fp.of_agree fun j hj ↦ hk _ (.inr (.inl (inRange_off0 hj)))
  have hW3 : ∀ {X : BitVec 64 → Prop}, (∀ p, X p → InRegions (s.hs.block 40) p) →
      ∀ p, (c.hctx s (hintAddr hp i) sid m).W p ∨ X p →
        scratchRet m (c.hS + 8) p ∨ c.inFrame p ∨ InRegions (s.hs.block 40) p :=
    fun hX p hp ↦ hp.elim (fun h ↦ (hW p h).imp_right .inl) fun hx ↦ .inr (.inr (hX p hx))
  rcases ho with ⟨hpc, r', mem', hrun, hN, hnf, ⟨hst, hstr, hcnt, hfp'⟩, hrows, hpend, hnb⟩ |
    ⟨e, he, hpc, f, tag, mem', hrun, hE, hregs, hrows⟩ |
    ⟨hpc, r', mem', hrun, hE, ⟨σ', h', tb', hstep⟩, hsid, hstA, hnx, hnf,
      ⟨hst, hsz, hcnt, hfp'⟩, hrows, hpend, hnb⟩ | hs
  · have hk := keep hN.toHandlerEnd
    obtain ⟨σ', h', tb', hstep⟩ := hN.step
    have hlive : ∀ b ∈ rowBlocks s.rs, b ∈ σ'.live := fun b hb ↦
      (hstep.live b).2 (.inl ⟨(H.rows.live b hb).1, hn.row_not_seg hb⟩)
    have hra := hn.rowsAt_of (fun p hp ↦ (hW p hp).imp_right .inl) hstep.frame hstep.table
      hstep.tableHanded hlive (fun p hp ↦ hk p (rows hp)) hrows
    have hos := hn.opStep_of (eb := []) hstep.frame hstep.held hstep.g hstep.table
      (by rw [List.append_nil]; exact hstep.live)
      (fun b hb ↦ hstep.handed b (by rw [List.append_nil] at hb; exact hb)) hstep.tableHanded
      hstep.empty (fun _ hb ↦ by cases hb) hstep.hole
    have hold := RowsOld.of_bytes H.rows.tables (hn.rowByte_of (fun p hp ↦ (hW p hp).imp_right .inl)
      hstep.frame hstep.table hstep.tableHanded)
    obtain ⟨hon, hstp, -⟩ := hn.of_opStepW hos hW hra (fun _ hb ↦ by cases hb) hN.rsp hN.df
      (hN.saved _ hr15) (fun p hp ↦ hk p (sub hp)) (r' := r') (by rw [hfp']; exact hfp hk) hnf
      ⟨hst, hstr, hcnt⟩
    exact .done _ (.inl ⟨fun p hp ↦ hk p (locals hp),
      .inl ⟨hpc, _, hon, hstp, hrun, rfl, ⟨hrows, hpend, hnb⟩, hold⟩⟩)
  · have hk := keep hE.toHandlerEnd
    obtain ⟨σ', h', tb', eb, hfr, hH, hg, ht, hls, hhd, hth, hem, hnot, hhk, herr, -⟩ := hE.err
    have hpos := ErrAt.pos herr
    have hlive : ∀ b ∈ rowBlocks s.rs, b ∈ σ'.live := fun b hb ↦
      (hls b).2 (.inl ⟨(H.rows.live b hb).1, hn.row_not_seg hb⟩)
    have hra := hn.rowsAt_of (fun p hp ↦ (hW p hp).imp_right .inl) hfr ht hth hlive
      (fun p hp ↦ hk p (rows hp)) hrows
    have hos := hn.opStep_of hfr hH hg.1 ht hls hhd hth hem hnot hhk
    -- `next_free`'s bytes stay data memory, whatever the handler left there: the run's state with
    -- that word.
    have hmap : Mapped m.dmem (c.slot 524) 4 := H.nextFree.1
    obtain ⟨v, hnf⟩ : ∃ v, WordAt st.data.dmem (c.slot 524) 4 v :=
      ⟨_, fun j hj ↦ hn.frame_keptS hfr (hintKeep_inFrame hnw (.inl (.inr (.inr (.inl (inRange_off0 hj)))))), rfl⟩
    obtain ⟨hon, hstp, hebK⟩ := hn.of_opStepW (r' := { s.r with nextFree := v }) hos hW hra hpos
      hE.rsp hE.df (hE.saved _ hr15) (fun p hp ↦ hk p (sub hp)) (hfp hk) hnf ⟨rfl, rfl, rfl⟩
    refine (hex e he c _ (c.opc s m) st eb (hI.fixed hR) rfl hon hpc herr hregs).monoR
      fun st' ⟨hpc', hon', hlift, herr', hfr'⟩ ↦ .inl ⟨fun p hp ↦ ?_,
        .inr ⟨hpc', _, eb, f, hon', hlift hstp, herr', fun b hb hin ↦ ?_, hrun, hg.2⟩⟩
    · rw [hfr' p (hintKeep_inFrame hnw (locals hp).hintKeep)
        (hintKeep_scratch hsc hnw (locals hp).hintKeep)]
      exact hk p (locals hp)
    · have h1 := hnot b hb
      have h2 := hebK b hb
      have h3 : b ∉ rowBlocks s.rs := fun hbr ↦
        hn.row_not_handed hbr (hhd b (List.mem_append_right _ hb))
          (inRange_off0 (b := b.1) (hpos b hb)) (inRange_off0 (hpos b hb))
      simp only [LS.afterOp, LS.blocks, List.mem_append, not_or] at hin h1 h2 h3
      tauto
  · -- a pop: the stream's cursor in the taken streams' block
    have hk := keep hE
    set X : BitVec 64 → Prop := InRange (s.hs.ptr + BitVec.ofNat 64 (40 * sid) + 32#64) 8
    have hic : sid < s.hs.cap.toNat := by
      have := H.taken.1
      omega
    have hX : ∀ p, X p → InRegions (s.hs.block 40) p := fun p hp ↦
      LoopEnv.VecHdr.inBlock_of (size := 40) hic
        (ProverX64V3Clmul.Hints.inRange_sub (o := 32) (by decide) hp)
    -- Each stream's name (its first 16 bytes) is off the popped stream's cursor.
    have hszc := H.taken.1
    have hcap0 : s.hs.cap ≠ 0#64 := fun h0 ↦ by simp [h0] at hic
    have hnwB : s.hs.ptr.toNat + 40 * s.hs.cap.toNat ≤ 2 ^ 64 :=
      H.disj.1 _ (List.mem_append_right _ (LS.hs_blocks
        (show (s.hs.ptr, 40 * s.hs.cap.toNat) ∈ s.hs.block 40 by simp [VecHdr.block, hcap0])))
    have hnX : ∀ {i j : Nat}, i < s.r.streams.size → j < 16 →
        ¬ X (s.hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j) := by
      intro i j hi hj hx
      have e1 : (s.hs.ptr + BitVec.ofNat 64 (40 * i)).toNat = s.hs.ptr.toNat + 40 * i :=
        ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
      have e3 : (s.hs.ptr + BitVec.ofNat 64 (40 * sid)).toNat = s.hs.ptr.toNat + 40 * sid :=
        ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
      have e4 : (s.hs.ptr + BitVec.ofNat 64 (40 * sid) + 32#64).toNat =
          (s.hs.ptr + BitVec.ofNat 64 (40 * sid)).toNat + 32 :=
        ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by rw [e3]; omega)
      exact not_inRange_of_apart' (by unfold NoWrap; rw [e1]; omega)
        (by unfold NoWrap; rw [e4, e3]; omega) (by unfold Apart; rw [e1, e4, e3]; omega)
        (ProverX64V3Clmul.Hints.inRange_off0 (n := 16) hj) hx
    have hlive : ∀ b ∈ rowBlocks s.rs, b ∈ σ'.live := fun b hb ↦
      (hstep.live b).2 (.inl ⟨(H.rows.live b hb).1, hn.row_not_seg hb⟩)
    have hra := hn.rowsAt_of (hW3 hX) hstep.frame hstep.table hstep.tableHanded hlive
      (fun p hp ↦ hk p (rows hp)) hrows
    have hos := hn.opStep_of (eb := []) hstep.frame hstep.held hstep.g hstep.table
      (by rw [List.append_nil]; exact hstep.live)
      (fun b hb ↦ hstep.handed b (by rw [List.append_nil] at hb; exact hb)) hstep.tableHanded
      hstep.empty (fun _ hb ↦ by cases hb) hstep.hole
    have hold := RowsOld.of_bytes H.rows.tables (hn.rowByte_of (hW3 hX) hstep.frame hstep.table
      hstep.tableHanded)
    obtain ⟨hon, hstp, -⟩ := hn.of_opStepT hX hos
      (fun p hp ↦ hp.elim (fun h ↦ (hW p h).imp_right .inl) fun hx ↦ .inr (.inr hx)) hra
      (fun _ hb ↦ by cases hb) hE.rsp hE.df (hE.saved _ hr15) (fun p hp ↦ hk p (sub hp))
      (r' := r') (by rw [hfp']; exact hfp hk) hnf ⟨hst, hsz⟩ fun hag ↦
        H.taken.popped hsz hcnt hstA hnx
          (fun i hi j hj ↦ hag _ (.inl ⟨LoopEnv.VecHdr.inBlock_of (size := 40) (by omega)
            (ProverX64V3Clmul.Hints.inRange_off0 (show j < 40 by omega)), hnX hi hj⟩))
          fun p hp ↦ hag p (hp.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h))
    exact .done _ (.inl ⟨fun p hp ↦ hk p (locals hp),
      .inl ⟨hpc, _, hon, hstp, hrun, rfl, ⟨hrows, hpend, hnb⟩, hold⟩⟩)
  · exact .done _ (.inr hs)

/-- **A hint handler's end lifted to the loop's** (`HintPost`), `next_free` kept: `hint_postNF`
through `HintOut.toNF`. `kept` holds R15, the frame writes `fw` and `sc` miss `HintKeep`. -/
theorem hint_post (hR : E.Ok) (hI : LoopIn E c s m) (P : HintPre c s i n hp sp h sid m) {fw : BitVec 64 → Prop} {kept : List Reg64}
    (hr15 : Reg64.r15 ∈ kept) (hfw : ∀ p, fw p → ¬ HintKeep c p) {exits : List Nat}
    {sc : List (Nat × Nat)} (hsc : FwFreeIn hintKeepOffs sc = true)
    (hex : ∀ e ∈ exits, ExitOk E k e sc) {st : MachineState}
    (ho : HintOut E k c s (hintAddr hp i) h sid m fw kept exits st) :
    Eventually E.tr (HintPost E c k s h sid m) st :=
  hint_postNF hR hI P hr15 (fun p hf hk ↦ (hfw p hf hk).elim) hsc hex (ho.toNF P hfw)

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.HintPre.toHandler
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.HintPre.locals2
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.On.opStep_of
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.On.rowsAt_of
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.TakenAt.popped
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.hint_postNF
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.hint_post

end ProverX64V3Clmul.Execute.SegWalk.Loop
