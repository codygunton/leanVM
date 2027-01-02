module

public import ProverAsm.Witness.CallerCall
public import ProverAsm.Contract.Prove.PublishCut
public import ProverX64V3Clmul.Runtime.Witness.Joint.WarmState
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Model.Segments.RunRecords
import ProverAsm.Runtime.LibcWitness.DispatchRoom
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Witness.ColdLibHolds
import ProverAsm.Runtime.X64.PoolInit.Library
import ProverX64V3Clmul.Runtime.Join
import ProverX64V3Clmul.Shim.ProgramOf
import ProverAsm.Heavy

/-!
# A state at the entry of `prove_execution` with a pool of two threads (x86-64)

**`entry_two`**: `AtProveExecution` (`Contract/Prove/ProveToOod.lean`) holds, with each of its clauses, and `ProveModel` with it, on each host with the facts of `CallerCall.lean`. So do the rows' premises
on the state at `prove_execution`'s entry, for the C entry's layout of the program and for a Rust caller's. **`entry_premises`**: on `ColdLib.host2` they hold together with the placed code, the
linked file, and the library's contracts, where a worker has `68848` bytes of stack more than the library's budget.

- The call of `cpu::prove` is `CallerCall.lean`'s state `mQ`: after an earlier call of the prover, two threads, worker `1` not started, `TABLES` built, the program in its heap blocks.
- The state `mX` is at the call of `prove_execution` in the frame of `cpu::prove`: the run at `88` of the frame, the lanes' `Vec` at `384`, and one more block of the library, the buffer of the bytecode's counts.
- The run `run0` is the one of `EmptyRun.lean`: no step, no row, no page, no lanes, two cells of memory that are `0`.

**What it does not show**: that a run of the prover comes to this state. The state is built, not reached; the return address and the saved words of the frame are not those of the code. `C` is a model whose
`execute_with` always gives `run0`: nothing here says that the code of `execute_with` gives it. A run of the code allocates a page of memory for a cell that it touches, and here is none.
-/

namespace ProverAsm.Witness.ExecutionEntry

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End ProverAsm.Model.Orch
open ProverAsm.Model.End.Repr (CallShape callRepr callerShape shimShape)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out w z)
open ProverAsm.Witness.LayoutBuild (trace0 length_ws usz_ws wordOf_ws vecEmpty wordAt_z rowsBlocks_nil inRange_bound)
open ProverAsm.Witness.EntryLoaded (wInput wProg nat_ofNat nat_add)
open ProverAsm.Witness.EntryProve (HostFacts tbP)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.FirstCall (stackX)
open ProverAsm.Witness.LaterCall (σL dL InWindows)
open ProverAsm.Witness.CallerProgram ProverAsm.Witness.CallerCall ProverAsm.Witness.ColdFill ProverAsm.Witness.EmptyRun
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts)
open ProverX64V3Clmul.Shim (StartProgram)
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

-- the layout is a variable
attribute [-instance] ProverAsm.Model.End.Repr.shimShape

/-- The buffer of the bytecode's counts: one `u32`, the library's next block. -/
local notation "bcP" => (0x101008D0 : Nat)

/-- The frame of `cpu::prove` at the call: RSP at the callee's entry. -/
local notation "fr" => (0x3FFFFC08 : Nat)

/-- The run's 296 bytes. -/
local notation "exP" => (0x3FFFFC60 : Nat)

/-- The lanes' `Vec`. -/
local notation "laP" => (0x3FFFFD88 : Nat)

@[expose] public section

/-! ## The run -/

/-- **The run with no step.** -/
def run0 (Block : Type) : Execution (EntryTypes RunTrace Block) where
  mem := ⟨fun _ ↦ .unwritten, 0, 2⟩
  cycles := 0
  memUsed := 0
  unconstrainedReads := []
  trace := ⟨trace0, #[0], 1⟩

/-- Its heap: no page, no read. -/
def ptrs0 : RunPtrs := ⟨fun _ ↦ 0, 8, 0, 4, 0⟩

/-- No lanes. -/
def lanes0 : Blocks := ⟨[]⟩

/-! ## The memory -/

/-- The run's words. -/
def execX : List Nat := [0, 8, 0, 2, 0, 4, 0] ++ (List.replicate 6 [0, 8, 0, 0]).flatten ++ [1, bcP, 1, 1, 0, 0]

/-- The count's buffer, the run, the lanes' `Vec`. -/
def entsX : List Ent := [(BitVec.ofNat 64 bcP, 4, z 4), (BitVec.ofNat 64 exP, 296, execX.flatMap w), (BitVec.ofNat 64 laP, 24, ([0, 8, 0] : List Nat).flatMap w)]

/-- The memory over the heap's `d`. Irreducible, so that no check evaluates its bytes. -/
@[irreducible] def dX (d : DataMem) : DataMem := storeAll d entsX

/-- **The state at the call of `prove_execution`.** RDI, RSI, R8, R9: as at the call of `cpu::prove`; RDX: the run; RCX: the lanes. -/
def mX (d : DataMem) : MachineData where
  regs := { rsp := 0x3FFFFC08, rdi := 0x28000500, rsi := 0x28000400, rdx := 0x3FFFFC60, rcx := 0x3FFFFD88, r8 := 0x28000640, r9 := 1 }
  dmem := dX d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

/-- The entry of Prove that the records name: the call of `cpu::prove` itself, with the library's budget `B`. -/
noncomputable def bX [Host] [End] (ws : List Nat) (G C : Label → Nat) (B : Nat) : ProverX64V3Clmul.Shim.Ctx := ⟨0, mQ ws G C, wrt B, stackX, σQ, 0, 0⟩

end

public section

/-! ## The model -/

/-- **The run is the one of the input's program**, with the memory of the public input and no step. -/
theorem known0 {Block : Type} {program : ProverAsm.Model.Shim.Program} (hp : StartProgram wInput program) : RunKnownAt wProg img0 #[] (run0 Block) program lanes0 := by
  have h := ((ProverX64V3Clmul.Shim.startProgram_iff CallInput.valid_input).1 hp).2.prog
  change program.decoded.prog.map ProverAsm.Model.Execute.Op.toIsa = [LeanVM.Semantics.LeanIsaProgram.instructions wProg ⟨0, by decide⟩] at h
  obtain ⟨op, hop, ho⟩ : ∃ op, program.decoded.prog = [op] ∧ op.toIsa = LeanVM.Semantics.LeanIsaProgram.instructions wProg ⟨0, by decide⟩ := by
    cases hq : program.decoded.prog with
    | nil => rw [hq] at h; cases h
    | cons op l =>
      rw [hq] at h
      obtain ⟨h1, h2⟩ := List.cons.inj h
      exact ⟨op, by rw [List.map_eq_nil_iff.1 h2], h1⟩
  have hpr : ∀ g buf cap L inputs, (argsOf (run0 Block) g program lanes0 buf cap L inputs).prog = #[op.toTables] := fun _ _ _ _ _ ↦ by
    show (program.decoded.prog.map _).toArray = _
    rw [hop]
    rfl
  refine fun g buf cap L inputs ↦ ⟨rows_of_empty ?_ rfl rfl rfl rfl (by rw [hpr]; rfl) fun n hn ↦ ?_, rfl, fun i hi ↦ ?_⟩
  · show imageOf (run0 Block).mem = _
    unfold imageOf
    simp [run0]
  · obtain rfl : n = 0 := by omega
    rw [hpr]
    show op.toTables.toIns = _
    rw [ProverAsm.Model.Execute.toTables_toIns, ho]
    rfl
  · have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    exact (by decide : 0 < 1)

/-- **The model's facts hold for each `C` whose `execute_with` gives the run.** -/
theorem model0 {Block : Type} {C : Callees (EntryTypes RunTrace Block)} (hC : ∀ p h i, C.executeWith p h i = (.ok (run0 Block), lanes0))
    (ho : ∀ x p, OnceRuns C (oneRun (run0 Block) lanes0) x p) : ProveModel C (oneRun (run0 Block) lanes0) wInput := by
  have key : ∀ program e ks, StartProgram wInput program → C.executeWith program program.decoded.witness (wInput.input.word0, wInput.input.word1) = (.ok e, ks) →
      e = run0 Block ∧ ks = lanes0 ∧ program.decoded.prog.map ProverAsm.Model.Execute.Op.toIsa = [LeanVM.Semantics.LeanIsaProgram.instructions wProg ⟨0, by decide⟩] := fun program e ks hp he ↦ by
    rw [hC] at he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact ⟨(Except.ok.inj h1).symm, h2.symm, ((ProverX64V3Clmul.Shim.startProgram_iff CallInput.valid_input).1 hp).2.prog⟩
  refine ⟨ho wInput, fun program e ks hp he ↦ ?_, fun program e ks hp he g buf cap L inputs ↦ ?_⟩
  · obtain ⟨rfl, rfl, -⟩ := key program e ks hp he
    exact ⟨wProg, 1, img0, #[], known0 hp⟩
  · obtain ⟨rfl, rfl, h⟩ := key program e ks hp he
    have hl : program.decoded.prog.length = 1 := by have := congrArg List.length h; simpa using this
    show max (max 0 ((program.decoded.prog.map _).toArray.size)) 1 < 2 ^ 60
    rw [List.size_toArray, List.length_map, hl]
    decide

/-! ## The heap -/

-- other modules have instances of `Labels` too
attribute [local instance high] instLabelsOfHost

section
variable [Host] [End] {ws : List Nat} {G C : Label → Nat} {B : Nat} {q : BitVec 64} {σ : RtState} {d : DataMem} {L : CallShape} {bl : List HeapBlock}

/-- **The runtime's state after one more block**, over that of the call of `cpu::prove`. -/
abbrev OneMore (ws : List Nat) (G C : Label → Nat) (σ : RtState) (d : DataMem) : Prop := Granted σQ σ (dQ ws 0x101008C0 G C) d (nexts 0x101008C0 [4]) (blocksAt 0x101008C0 [4])

theorem one_more (hF : HostFacts G C) : ∃ σ d, OneMore ws G C σ d := by
  obtain ⟨h1, h2, h3⟩ := heapQ (ws := ws) hF
  exact granted [4] σQ _ _ h1 h2 h3 (by decide) (by decide)

omit [Host] [End] in
theorem ownQ (h : σQ.own q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := (Two.own2 (LaterCall.own_sub (own_subQ h))).1

omit [Host] [End] in
/-- None of these bytes is the runtime's. -/
theorem free_ownQ (h : q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat ∨
    ((0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000380) ∧ ¬ (0x10000300 ≤ q.toNat ∧ q.toNat < 0x10000310) ∧ ¬ (0x10000340 ≤ q.toNat ∧ q.toNat < 0x10000350)) ∨
    (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428)) : ¬ σQ.own q := fun ho ↦ WarmState.free_own h (own_subQ ho)

omit [Host] [End] in
theorem entsX_at : ∀ e ∈ entsX, e.2.2.length = e.2.1 ∧ ((e.1 = BitVec.ofNat 64 bcP ∧ e.2.1 = 4) ∨ (exP ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x3FFFFDA0)) := by
  intro e he
  simp only [entsX, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨List.length_replicate .., .inl ⟨rfl, rfl⟩⟩
  · exact ⟨by rw [length_ws]; decide, .inr (by decide)⟩
  · exact ⟨by rw [length_ws]; decide, .inr (by decide)⟩

omit [Host] [End] in
theorem layOkX : LayOk (entsX.map fun e ↦ (e.1, e.2.1)) := by
  show LayOk [(BitVec.ofNat 64 bcP, 4), (BitVec.ofNat 64 exP, 296), (BitVec.ofNat 64 laP, 24)]
  decide

omit [Host] [End] in
theorem holdX {e : Ent} (he : e ∈ entsX) : HoldsAt (dX d) e.1 e.2.2 := by
  unfold dX
  exact holdsAt_storeAll entsX _ (fun e he ↦ (entsX_at e he).1) layOkX e he

omit [Host] [End] in
theorem outX (h1 : ¬ InRange (BitVec.ofNat 64 bcP) 4 q) (h2 : q.toNat < exP ∨ 0x3FFFFDA0 ≤ q.toNat) : (dX d).get? q = d.get? q := by
  unfold dX
  refine get?_storeAll_out q entsX _ fun e he i hi e' ↦ ?_
  obtain ⟨hl, h⟩ := entsX_at e he
  rw [hl] at hi
  have hin : InRange e.1 e.2.1 q := e' ▸ ProverAsm.Runtime.inRange_add hi
  rcases h with ⟨h3, h4⟩ | h
  · rw [h3, h4] at hin
    exact h1 hin
  · have := inRange_bound rfl hin (by omega)
    omega

omit [Host] [End] in
theorem keptX : Kept d (dX d) := fun q hq ↦ by
  by_cases h1 : ∃ e ∈ entsX, InRange e.1 e.2.1 q
  · obtain ⟨e, he, hq⟩ := h1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [holdX he i (by rw [(entsX_at e he).1]; exact hi)]
    rfl
  · unfold dX
    rw [get?_storeAll_out q entsX _ fun e he i hi e' ↦ h1 ⟨e, he, e' ▸ ProverAsm.Runtime.inRange_add (by rwa [(entsX_at e he).1] at hi)⟩]
    exact hq

omit [Host] [End] in
theorem x_bc : HoldsAt (dX d) (BitVec.ofNat 64 bcP) (z 4) := holdX (e := (BitVec.ofNat 64 bcP, 4, z 4)) (List.mem_of_getElem? (i := 0) rfl)
omit [Host] [End] in
theorem x_ex : HoldsAt (dX d) (BitVec.ofNat 64 exP) (execX.flatMap w) := holdX (e := (BitVec.ofNat 64 exP, 296, execX.flatMap w)) (List.mem_of_getElem? (i := 1) rfl)
omit [Host] [End] in
theorem x_la : HoldsAt (dX d) (BitVec.ofNat 64 laP) (([0, 8, 0] : List Nat).flatMap w) :=
  holdX (e := (BitVec.ofNat 64 laP, 24, ([0, 8, 0] : List Nat).flatMap w)) (List.mem_of_getElem? (i := 2) rfl)

/-! ## The stack and the objects -/

omit [Host] [End] in
/-- The callee's stack, by address. -/
theorem stackMx (h : scratchRet (mX d) (stackX - 1024) q) : 0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x3FFFFC10 := by
  unfold scratchRet at h
  rw [show rspOf (mX d) = 0x3FFFFC08#64 from rfl, show 0x3FFFFC08#64 - BitVec.ofNat 64 (stackX - 1024) = BitVec.ofNat 64 0x3FFE0008 by decide, show stackX - 1024 + 8 = 0x1FC08 by decide] at h
  have := rgN h (by decide)
  omega

omit [Host] [End] in
/-- The five objects, by address. -/
theorem objMx {o : BitVec 64 × Nat} (ho : o ∈ [(reg (mX d) .rdi, 296), (reg (mX d) .rsi, 216), (reg (mX d) .rdx, 296), (reg (mX d) .rcx, 24), (reg (mX d) .r8, 48)]) (h : InRange o.1 o.2 q) :
    (0x28000400 ≤ q.toNat ∧ q.toNat < 0x28000670) ∨ (exP ≤ q.toNat ∧ q.toNat < 0x3FFFFDA0) := by
  have ho : o ∈ [((BitVec.ofNat 64 0x28000500, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 0x28000400, 216), (BitVec.ofNat 64 exP, 296), (BitVec.ofNat 64 laP, 24), (BitVec.ofNat 64 0x28000640, 48)] := ho
  have hb := (by decide : ∀ o ∈ [((BitVec.ofNat 64 0x28000500, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 0x28000400, 216), (BitVec.ofNat 64 exP, 296), (BitVec.ofNat 64 laP, 24), (BitVec.ofNat 64 0x28000640, 48)],
    (0x28000400 ≤ o.1.toNat ∧ o.1.toNat + o.2 ≤ 0x28000670) ∨ (exP ≤ o.1.toNat ∧ o.1.toNat + o.2 ≤ 0x3FFFFDA0)) o ho
  have := inRange_bound rfl h (by omega)
  omega

section
variable (H : OneMore ws G C σ d)
include H

theorem liveX {b : BitVec 64 × Nat} : b ∈ σ.live ↔ b = (BitVec.ofNat 64 bcP, 4) ∨ b ∈ σQ.live := by
  rw [H.live b]
  show b ∈ [(BitVec.ofNat 64 (0x101008C0 + 16), 4)] ∨ _ ↔ _
  rw [List.mem_singleton]

theorem bc_own (h : InRange (BitVec.ofNat 64 bcP) 4 q) : σQ.own q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists h
  exact H.from' (BitVec.ofNat 64 bcP, 4) (List.mem_singleton.2 rfl) i hi

omit [Host] [End] H in
theorem bc_at (h : InRange (BitVec.ofNat 64 bcP) 4 q) : bcP ≤ q.toNat ∧ q.toNat < 0x101008D4 := by
  have := rgN h (by decide)
  omega

theorem live_atX {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (h : InRange b.1 b.2 q) : 0x10000080 ≤ q.toNat ∧ q.toNat < 0x101008D4 := by
  rcases (liveX H).1 hb with rfl | hb
  · have := bc_at h
    omega
  · have := live_atQ hb h
    omega

/-- **Off the runtime's bytes and the frame's the memory is that of the call of `cpu::prove`.** -/
theorem sameX (h1 : ¬ σQ.own q) (h2 : q.toNat < exP ∨ 0x3FFFFDA0 ≤ q.toNat) : (dX d).get? q = (dQ ws 0x101008C0 G C).get? q :=
  (outX (fun h ↦ h1 (bc_own H h)) h2).trans (H.same q h1)

theorem keptQ : Kept (dQ ws 0x101008C0 G C) (dX d) := fun q hq ↦ keptX q (H.kept q hq)

theorem someX (h : q.toNat < 0x40001000) : ((dX d).get? q).isSome := keptQ H q (dQ_some h)

/-- **Off those and what the caller wrote it is that of the later call.** -/
theorem oldX (h1 : ¬ σQ.own q) (h2 : q.toNat < exP ∨ 0x3FFFFDA0 ≤ q.toNat) (h3 : ¬ (0x10000000 ≤ q.toNat ∧ q.toNat < 0x10000008)) (h4 : ¬ (0x10100750 ≤ q.toNat ∧ q.toNat < 0x101008C0))
    (h5 : ¬ (0x28000400 ≤ q.toNat ∧ q.toNat < 0x28000670)) : (dX d).get? q = (dL G C).get? q :=
  (sameX H h1 h2).trans (dQ_old h3 (by unfold newHeap; omega) (by unfold progAt; omega))

theorem ownX_same (h : σ.own q) : (dX d).get? q = d.get? q := by
  have h1 := ownQ (H.own q h)
  refine outX (fun hq ↦ ?_) (by omega)
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact H.apart.1 _ ((liveX H).2 (.inl rfl)) i hi h

theorem liveApartX : LiveApart σ (dX d) := ⟨H.apart.1, H.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ keptX _ ((H.apart.2.2 b hb).1 i hi), (H.apart.2.2 b hb).2⟩⟩

theorem rtX (hF : HostFacts G C) : RtPre (wrt B) (stackX - 1024) σ (mX d) := by
  refine ⟨⟨show stackX - 1024 ≤ 0x3FFFFC08 by decide, show 0x3FFFFC08 + 8 ≤ 2 ^ 64 by decide, fun i hi ↦ ?_⟩, ⟨_, H.inv.frame fun p hp ↦ ownX_same H hp⟩, liveApartX H, fun q hq ho ↦ ?_,
    ⟨fun l hl ↦ ⟨(H.got.1 l hl).1.of_agree fun i hi ↦ outX (fun hx ↦ ?_) (.inl ?_), (H.got.1 l hl).2⟩, H.got.2⟩, fun l hl i hi hs ↦ ?_⟩
  · have := stackMx (d := d) (ProverAsm.Runtime.inRange_add hi)
    exact someX H (by omega)
  · have := stackMx hq
    have := ownQ (H.own q ho)
    omega
  · have := bc_at hx
    have := slot_low hF hl hi
    omega
  · have := slot_low hF hl hi
    omega
  · have := stackMx hs
    have := slot_low hF hl hi
    omega

/-! ## The run in memory -/

omit [Host] [End] H in
theorem runAtX {Block : Type} : RunAt (dX d) (BitVec.ofNat 64 exP) (run0 Block) ptrs0 := by
  have hex := x_ex (d := d)
  have row : ∀ {α : Type} (size : Nat) (rowAt : DataMem → BitVec 64 → α → Prop) (b : BitVec 64) (k : Nat) (_ : k + 3 < execX.length) (_ : b = BitVec.ofNat 64 exP + BitVec.ofNat 64 (8 * k))
      (_ : execX[k] = 0) (_ : execX[k + 1] = 8) (_ : execX[k + 2] = 0) (_ : execX[k + 3] = 0), RowsBody size rowAt (dX d) b #[] := fun size rowAt b k hk hb h0 h1 h2 h3 ↦
    ⟨usz_ws hex (k + 3) 0 hk (ProverAsm.Witness.LayoutBuild.addr_step hb 3) h3 (by decide), 8, 0, vecEmpty hex k (by omega) hb h0 h1 h2, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  exact {
    pagesCap := usz_ws hex 0 _ (by decide) (by decide) (by decide) (by decide)
    pagesBuf := usz_ws hex 1 _ (by decide) (by decide) (by decide) (by decide)
    np := usz_ws hex 2 0 (by decide) (by decide) (by decide) (by decide)
    npLe := Nat.le_refl _
    cap63 := by decide
    bufOk := (by unfold NoWrap; decide : (8 : BitVec 64) ≠ 0 ∧ (8 : BitVec 64).toNat % 8 = 0 ∧ NoWrap 8 (8 * 0))
    memLen := usz_ws hex 3 2 (by decide) (by decide) (by decide) (by decide)
    page := fun p hp ↦ absurd hp (Nat.not_lt_zero _)
    urCap := usz_ws hex 4 _ (by decide) (by decide) (by decide) (by decide)
    urBuf := usz_ws hex 5 _ (by decide) (by decide) (by decide) (by decide)
    urLen := usz_ws hex 6 0 (by decide) (by decide) (by decide) (by decide)
    urLe := Nat.le_refl _
    reads := fun i hi ↦ absurd hi (Nat.not_lt_zero _)
    trace := ⟨row _ _ _ 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), row _ _ _ 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      row _ _ _ 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), row _ _ _ 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      row _ _ _ 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), row _ _ _ 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      ⟨BitVec.ofNat 64 bcP, ⟨1, usz_ws hex 31 _ (by decide) (by decide) (by decide) (by decide), usz_ws hex 32 _ (by decide) (by decide) (by decide) (by decide),
        usz_ws hex 33 1 (by decide) (by decide) (by decide) (by decide), Nat.le_refl _, by decide, by decide, by decide⟩, fun i hi ↦ by
          have hi : i < 1 := hi
          obtain rfl : i = 0 := by omega
          exact wordAt_z x_bc 0 4 (by decide) (by decide)⟩,
      usz_ws hex 34 1 (by decide) (by decide) (by decide) (by decide)⟩
    cycles := usz_ws hex 35 0 (by decide) (by decide) (by decide) (by decide)
    memUsed := usz_ws hex 36 0 (by decide) (by decide) (by decide) (by decide) }

omit [Host] [End] H in
theorem blocksX {Block : Type} : runBlocks (dX d) (BitVec.ofNat 64 exP) (run0 Block) ptrs0 = [(BitVec.ofNat 64 bcP, 4)] := by
  have e := fun k (hk : k < execX.length) (b : BitVec 64) (hb : b = BitVec.ofNat 64 exP + BitVec.ofNat 64 (8 * k)) ↦
    wordOf_ws (n := execX[k]) (x_ex (d := d)) k hk hb rfl ((by decide : ∀ x ∈ execX, x < 2 ^ 64) _ (List.getElem_mem hk))
  have h0 : ptrs0.blocks (run0 Block).mem.pages = [] := rfl
  rw [runBlocks, h0, List.nil_append, traceBlocks,
    rowsBlocks_nil ((e 7 (by decide) _ (by decide)).trans rfl) ((e 9 (by decide) _ (by decide)).trans rfl),
    rowsBlocks_nil ((e 11 (by decide) _ (by decide)).trans rfl) ((e 13 (by decide) _ (by decide)).trans rfl),
    rowsBlocks_nil ((e 15 (by decide) _ (by decide)).trans rfl) ((e 17 (by decide) _ (by decide)).trans rfl),
    rowsBlocks_nil ((e 19 (by decide) _ (by decide)).trans rfl) ((e 21 (by decide) _ (by decide)).trans rfl),
    rowsBlocks_nil ((e 23 (by decide) _ (by decide)).trans rfl) ((e 25 (by decide) _ (by decide)).trans rfl),
    rowsBlocks_nil ((e 27 (by decide) _ (by decide)).trans rfl) ((e 29 (by decide) _ (by decide)).trans rfl),
    ownedBlock, e 31 (by decide) _ (by decide), e 32 (by decide) _ (by decide)]
  rfl

omit [Host] [End] H in
theorem execAtX {Block : Type} : (runRepr Block).execAt (dX d) (BitVec.ofNat 64 exP) (run0 Block) [(BitVec.ofNat 64 bcP, 4)] :=
  ⟨ptrs0, runAtX, blocksX.symm, List.pairwise_singleton _ _⟩

omit [Host] [End] H in
theorem lanesAtX {Block : Type} : (runRepr Block).vecAt (dX d) (BitVec.ofNat 64 laP) lanes0 [] := by
  have f : ∀ k (hk : k < 3), fieldOf (dX d) (BitVec.ofNat 64 laP) k = ([0, 8, 0] : List Nat)[k] := fun k hk ↦
    wordOf_ws (x_la (d := d)) k _ hk rfl rfl ((by decide : ∀ x ∈ ([0, 8, 0] : List Nat), x < 2 ^ 64) _ (List.getElem_mem hk))
  rw [ExecRepr.vecAt, f 0 (by decide), f 1 (by decide), f 2 (by decide)]
  exact ⟨Nat.le_refl _, (by decide : 200 * 0 < 2 ^ 63), ⟨rfl, (by decide : BitVec.ofNat 64 8 ≠ 0), (by decide : (BitVec.ofNat 64 8).toNat % 8 = 0), fun x hx ↦ absurd hx (Nat.not_lt_zero _)⟩, rfl⟩

/-! ## The precondition -/

theorem progX (hP : Shaped L ws bl) (hF : HostFacts G C) : (@callRepr L).programAt (dX d) (BitVec.ofNat 64 progAt) wProgram bl := by
  refine ProgramRepr.programAt_copy (hP.prog _ (has_program (bp := 0x101008C0) (G := G) (C := C))) (fun i hi ↦ ?_) fun b hb i hi ↦ ?_
  · have e : (BitVec.ofNat 64 progAt + BitVec.ofNat 64 i).toNat = 0x28000400 + i := nat_add (A := 0x28000400) (by omega)
    exact sameX H (free_ownQ (by omega)) (.inl (by omega))
  · obtain ⟨-, hn, -⟩ := heapQ (ws := ws) hF
    have hl := live_blocks (hP.sub b hb)
    have := (hn.2.2 b hl).2.2.2.1
    have hq := block_at (hP.sub b hb) (ProverAsm.Runtime.inRange_add (a := b.1) hi)
    exact sameX H (hn.1 b hl i hi) (.inl (by omega))

theorem preX {Block : Type} (hP : Shaped L ws bl) (hF : HostFacts G C) :
    ProveExecutionFreedPre (@callRepr L) (runRepr Block) (wrt B) (stackX - 1024) σ wInput wProgram bl (run0 Block) lanes0 [(BitVec.ofNat 64 bcP, 4)] [] wInput.rho (mX d) := by
  have hpre := preQ (ws := ws) (G := G) (C := C) hP hF B
  have hblk : ∀ b ∈ bl ++ [(BitVec.ofNat 64 bcP, 4)] ++ [], b ∈ σ.live := fun b hb ↦ by
    rw [List.append_nil] at hb
    exact (List.mem_append.1 hb).elim (fun hb ↦ (liveX H).2 (.inr (live_blocks (hP.sub b hb)))) fun hb ↦ (liveX H).2 (.inl (List.mem_singleton.1 hb))
  refine ⟨⟨rtX H hF, ⟨(by decide : (0x3FFFFC08#64).toNat % 16 = 8), rfl⟩, progX H hP hF, execAtX, lanesAtX, hblk, fun b hb i hi hs ↦ ?_, fun j hj ↦ ?_, rfl, CallInput.rate_ok.1, CallInput.rate_ok.2, fun o ho ↦ ?_⟩, ?_, ?_, fun b hb i hi o ho hx ↦ ?_, ?_⟩
  · have := live_atX H (hblk b hb) (ProverAsm.Runtime.inRange_add (a := b.1) (Nat.lt_of_lt_of_le hi (Nat.le_refl _)))
    have := stackMx hs
    omega
  · have h := hpre.2.2.2.2.2.2.2.2.1 j hj
    refine (wordOf_congr fun i hi ↦ ?_).trans h
    have e : (BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat = 0x28000640 + (8 * j + i) := by
      rw [add_ofNat_add, nat_add (by omega)]
    exact sameX H (q := BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) (free_ownQ (by omega)) (.inl (by omega))
  · have hb := (by unfold NoWrap; decide : ∀ o ∈ [((BitVec.ofNat 64 0x28000500, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 0x28000400, 216), (BitVec.ofNat 64 exP, 296), (BitVec.ofNat 64 laP, 24),
      (BitVec.ofNat 64 0x28000640, 48)], NoWrap o.1 o.2) o ho
    refine ⟨fun i hi ↦ ?_, hb, fun i hi ↦ ⟨fun hw ↦ ?_, fun hs ↦ ?_⟩⟩
    all_goals have h1 := objMx ho (ProverAsm.Runtime.inRange_add (a := o.1) hi)
    · exact someX H (by omega)
    · have := ownQ (H.own _ hw)
      omega
    · have := stackMx hs
      omega
  · show [((BitVec.ofNat 64 exP, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 laP, 24), (BitVec.ofNat 64 0x28000500, 296)].Pairwise _
    unfold Apart
    decide
  · intro o ho
    have h : o ∈ [((BitVec.ofNat 64 exP, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 laP, 24), (BitVec.ofNat 64 0x28000500, 296)] := ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact got_objects hF (by decide) (by decide)
  · rw [List.append_nil] at hb
    obtain rfl := List.mem_singleton.1 hb
    have h1 := bc_at (ProverAsm.Runtime.inRange_add (a := BitVec.ofNat 64 bcP) hi)
    dsimp only at hx ⊢
    have h2 := objMx (d := d) (o := o) (by
      have h : o ∈ [((BitVec.ofNat 64 exP, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 laP, 24), (BitVec.ofNat 64 0x28000500, 296)] := ho
      show o ∈ [((BitVec.ofNat 64 0x28000500, 296) : BitVec 64 × Nat), (BitVec.ofNat 64 0x28000400, 216), (BitVec.ofNat 64 exP, 296), (BitVec.ofNat 64 laP, 24), (BitVec.ofNat 64 0x28000640, 48)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
      tauto) hx
    omega
  · exact List.nodup_singleton _

/-! ## The shared memory -/

theorem held_atX (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) (h : HeldMem σ (sharedQ G C) q) : HeldMem σQ (sharedQ G C) q := by
  rcases h with h | ⟨b, hb, hm, hq⟩
  · exact .inl h
  · rcases (liveX H).1 hb with rfl | hb
    · obtain ⟨p, hp, hin⟩ := hm
      have := shared_at hF hT hX hp
      have := bc_at hin
      omega
    · exact .inr ⟨b, hb, hm, hq⟩

theorem shared_same (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) (h : sharedQ G C q) : (dX d).get? q = (dQ ws 0x101008C0 G C).get? q := by
  have h1 := shared_at hF hT hX h
  have h2 := ((readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σQ (mQ ws G C)).Sh.off (sharedStateQ hF hT hX) q h).2.1
  exact sameX H h2 (by omega)

theorem sharedStateX (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) :
    (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σQ (mQ ws G C)).Sh.At σ (dX d) (sharedQ G C) := by
  have h0 := sharedStateQ (ws := ws) hF hT hX
  refine (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σQ (mQ ws G C)).Sh.step h0 H.threads (liveApartX H) (fun p hp ↦ shared_same H hF hT hX hp)
    (fun p hp ho ↦ ((readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σQ (mQ ws G C)).Sh.off h0 p hp).2.1 (H.own p ho)) (fun b hb _ ↦ (liveX H).2 (.inr hb)) fun b hb ↦ ?_
  rcases (liveX H).1 hb with rfl | hb
  · refine .inr fun ⟨p, hp, hin⟩ ↦ ?_
    have := shared_at hF hT hX hp
    have := bc_at hin
    omega
  · exact .inl hb

/-- The bytes that the run from the call of `cpu::prove` may write. -/
abbrev zoneX (ws : List Nat) (G C : Label → Nat) (p : BitVec 64) : Prop := callMine stackX (mQ ws G C) p ∨ HeldMem σQ (sharedQ G C) p

omit H in
/-- The callee's stack and the frame are the call's own stack. -/
theorem stack_zone (h : 0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010) : scratchRet (mQ ws G C) stackX q := by
  unfold scratchRet
  rw [show rspOf (mQ ws G C) = 0x40000008#64 from rfl, show 0x40000008#64 - BitVec.ofNat 64 stackX = BitVec.ofNat 64 0x3FFE0008 by decide, show stackX + 8 = 0x20008 by decide]
  exact rgN' (by omega) (by decide)

theorem segX : RunSeg (zoneX ws G C) σQ (mQ ws G C) σ (mX d) where
  own q h := .inl (H.own q h)
  live b hb q hq := by
    rcases (liveX H).1 hb with rfl | hb
    · exact .inl (bc_own H hq)
    · exact .inr (.inr ⟨b, hb, hq⟩)
  gone q h := by
    refine .inr (.inl ?_)
    by_contra hc
    have hs : ((dQ ws 0x101008C0 G C).get? q).isSome := by
      have hc : ¬ ((dQ ws 0x101008C0 G C).get? q).isNone := hc
      cases hv : (dQ ws 0x101008C0 G C).get? q with
      | none => rw [hv] at hc; exact absurd rfl hc
      | some _ => rfl
    have h1 := keptQ H q hs
    have h : ((dX d).get? q).isNone := h
    cases hv : (dX d).get? q with
    | none => rw [hv] at h1; cases h1
    | some _ => rw [hv] at h; cases h
  same q h := by
    have h1 : ¬ σQ.own q := fun ho ↦ h (.inl ho)
    refine sameX H h1 ?_
    by_contra hc
    exact h (.inr (.inr (.inr (.inl (.inl (stack_zone (by omega)))))))
  hole p hp h := by
    have hp : 2 ^ 62 ≤ p.toNat := hp.1
    show ((dX d).get? p).isNone
    rw [sameX H (free_ownQ (by omega)) (.inr (by omega))]
    exact h

omit H in
theorem obj_zone {o : BitVec 64 × Nat} (ho : o ∈ [(reg (mX d) .rdi, 296), (reg (mX d) .rsi, 216), (reg (mX d) .rdx, 296), (reg (mX d) .rcx, 24), (reg (mX d) .r8, 48)]) (h : InRange o.1 o.2 q) :
    zoneX ws G C q := by
  have h1 := objMx ho h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact .inl (.inr ⟨(0x28000500#64, 296), List.mem_cons_self, h⟩)
  · exact .inl (.inr ⟨(0x28000400#64, 216), List.mem_cons_of_mem _ List.mem_cons_self, h⟩)
  · have := rgN (A := exP) (n := 296) h (by decide)
    exact .inl (.inl (stack_zone (by omega)))
  · have := rgN (A := laP) (n := 24) h (by decide)
    exact .inl (.inl (stack_zone (by omega)))
  · exact .inl (.inr ⟨(0x28000640#64, 48), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩)

theorem entryX {Block : Type} (hP : Shaped L ws bl) (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) :
    @SharedEntry _ _ _ L (runRepr Block) (wrt B) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σQ (mQ ws G C) (zoneX ws G C) σQ (mQ ws G C) (stackX - 1024) σ (sharedQ G C) wInput
      wProgram bl (run0 Block) lanes0 [(BitVec.ofNat 64 bcP, 4)] [] wInput.rho (mX d) := by
  have objs : ∀ {o : BitVec 64 × Nat}, o ∈ [(reg (mX d) .rdi, 296), (reg (mX d) .rdx, 296), (reg (mX d) .rcx, 24)] ∨ o ∈ [(reg (mX d) .rsi, 216), (reg (mX d) .r8, 48)] →
      o ∈ [(reg (mX d) .rdi, 296), (reg (mX d) .rsi, 216), (reg (mX d) .rdx, 296), (reg (mX d) .rcx, 24), (reg (mX d) .r8, 48)] := fun {o} h ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto
  refine ⟨preX H hP hF, ⟨sharedStateX H hF hT hX, fun p hp ↦ ?_⟩, fun b hb ↦ ?_, ⟨segX H, fun q hq ↦ ?_⟩, fun q ⟨o, ho, hq⟩ ↦ .inl (.inr (.inr (.inr (obj_zone (objs (.inr ho)) hq)))), fun q hq ↦ .inr (.inr (.inr (.inr (held_atX H hF hT hX hq))))⟩
  · have h := held_atQ hF hT hX (held_atX H hF hT hX hp)
    exact ⟨fun hs ↦ by have := stackMx hs; omega, fun o ho hx ↦ by have := objMx ho hx; omega⟩
  · rw [List.append_nil] at hb
    rcases List.mem_append.1 hb with hb | hb
    · exact blocks_off hF hT hX (hP.sub b hb)
    · obtain rfl := List.mem_singleton.1 hb
      intro ⟨p, hp, hin⟩
      have := shared_at hF hT hX hp
      have := bc_at hin
      omega
  · rcases hq with hq | ⟨o, ho, hq⟩
    · have := stackMx hq
      exact .inr (.inr (.inr (.inl (.inl (stack_zone (by omega))))))
    · exact .inr (.inr (.inr (obj_zone (objs (.inl ho)) hq)))

/-! ## The pool and the image -/

/-- A static, a word of the pool and a thread's word are as at the later call. -/
theorem farX (h : (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨
    ((0x10000080 ≤ q.toNat ∧ q.toNat < 0x10000380) ∧ ¬ (0x10000300 ≤ q.toNat ∧ q.toNat < 0x10000310) ∧ ¬ (0x10000340 ≤ q.toNat ∧ q.toNat < 0x10000350)) ∨
    (0x10000390 ≤ q.toNat ∧ q.toNat < 0x10000428) ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0)) : (dX d).get? q = (dL G C).get? q :=
  oldX H (free_ownQ (by omega)) (by omega) (by omega) (by omega) (by omega)

omit H in
theorem heapArr : ∀ q, InRange wE (workerBytes * 2) q → (dT G C).get? q = (dL G C).get? q := fun q hq ↦ by
  have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
  exact dT_heap (by omega)

theorem readyX (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σ 2 pE wE cellW (scW C) (dX d) := by
  refine PoolReady.of_agree_lines (LaterCall.poolL hF hT) ⟨H.threads.1.trans rfl, H.threads.2.trans rfl⟩ (liveApartX H) (fun i hi q hq ↦ someX H ?_) (fun q hq _ ↦ farX H ?_)
    (fun _ _ _ h ↦ (liveX H).2 (.inr (live_oldQ h))) (fun _ h _ ↦ (liveX H).2 (.inr (live_oldQ h))) (fun q _ h ↦ .inl (own_subQ (H.own q h))) (fun b hb ↦ ?_) fun q ⟨i, _, hi, hx⟩ ↦ farX H ?_
  · have := word_at hT hi hq
    omega
  · rcases hq with hq | ⟨i, hi, h⟩
    · have hq : DispatchReads pE wE 2 cellW (dT G C) q := hq.imp_left (ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ q hq ↦ (heapArr (G := G) (C := C) q hq).symm) q).mp
      have := work_low hF hT (.inl hq)
      omega
    · have := regs_low hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩
      omega
  · rcases (liveX H).1 hb with rfl | hb
    · refine .inr fun i hi q hq hx ↦ ?_
      have := WarmState.tls_at hT hi hq
      have := bc_at hx
      omega
    · rcases live_casesQ hb with hb | hb
      · refine .inr fun i hi q hq hx ↦ ?_
        have := WarmState.tls_at hT hi hq
        have := block_at hb hx
        omega
      · exact .inl hb
  · have := word_at hT hi (.inl hx)
    omega

theorem topoX (hF : HostFacts G C) (hT : ThreadFacts C) : TopologyAt 2 (dX d) := (readyX H hF hT).1.1

theorem builtX (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) (hl : ProverAsm.Contract.Prove.PlacedCode.ListPlaced) (hP : Shaped L ws bl) : TablesBuilt (dX d) := by
  refine (wordOf_congr fun i hi ↦ ?_).trans (programCallQ hP hF hT hX hl 0).tables
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
  have := static_low hF two_statics.2.1 (q := addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i)) (ProverAsm.Runtime.inRange_add (by show 48 + i < 56; omega))
  exact sameX H (free_ownQ (by omega)) (.inl (by omega))

omit [End] H in
/-- A byte of the image, by address. -/
theorem imgX (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ imageList tbP) (hq : InRange r.1 r.2 q) :
    q.toNat < 4744 ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := WarmState.img_at hF hr hq

theorem imageX (hP : Shaped L ws bl) (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) :
    CallImage proveImageAll σ tbP (C scratchDtpoffLabel) (stackX - 1024) 0 (fun _ ↦ False) 0 0 (mX d) := by
  have I := (sharedCallQ (ws := ws) hP hF hT hX).image
  have same : ∀ {r q}, r ∈ imageList tbP → InRange r.1 r.2 q → (dX d).get? q = (dQ ws 0x101008C0 G C).get? q := fun hr hq ↦ by
    have := imgX hF hr hq
    exact sameX H (free_ownQ (by omega)) (by omega)
  have off : ∀ r ∈ imageList tbP, Mapped (dX d) r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ (stackX - 1024) 0 (fun _ ↦ False) 0 0 (mX d) q := fun r hr ↦ by
    refine ⟨fun i hi ↦ someX H (by have := imgX hF hr (ProverAsm.Runtime.inRange_add hi); omega), fun q hq ↦ ?_⟩
    have h1 := imgX hF hr hq
    refine ⟨fun ho ↦ by have := ownQ (H.own q ho); omega, fun b hb hx ↦ by have := live_atX H hb hx; omega, ?_⟩
    rintro (hc | hc | hc | hc)
    · exact hc
    · have hc : InRange (0x28000400#64) 32 q := hc
      have := rgN (A := 0x28000400) (n := 32) hc (by decide)
      omega
    · exact absurd hc (Nat.not_lt_zero _)
    · have := stackMx hc
      omega
  exact {
    link := I.link
    file := I.file.of_same fun r hr q hq ↦ same (List.mem_append_left _ (List.mem_append_left _ hr)) hq
    loader := I.loader.of_same fun r hr q hq ↦ same (List.mem_append_left _ (List.mem_append_left _ hr)) hq
    held := {
      held := fun r hr ↦ off r (List.mem_append_left _ hr)
      cells := fun r hr ↦ off r (List.mem_append_right _ hr)
      cellsNoWrap := I.held.cellsNoWrap
      cellsGot := I.held.cellsGot
      cellsOff := I.held.cellsOff
      cellsApart := I.held.cellsApart } }

theorem poolX (hP : Shaped L ws bl) (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) :
    WarmBaseAt none σ (mX d) tbP (C scratchDtpoffLabel) (stackX - 1024) 0 (fun _ ↦ False) 0 0 2 pE wE cellW (scW C) where
  image := imageX H hP hF hT hX
  poolReady := readyX H hF hT
  tbs := rfl
  offEq := rfl
  inTask := (show ProverAsm.Runtime.WordAt (dT G C) (tbP + addrOf inTaskDtpoffLabel) 1 0 from (entryT (B := 0) (S := 0) hF hT (by decide)).inTask).of_agree fun i hi ↦ by
    have h := localC hF proveImageAll_statics.inTask (ProverAsm.Runtime.inRange_add (a := tbP + addrOf inTaskDtpoffLabel) hi)
    have h2 := (hF.cell _ proveImageAll_statics.inTask).2
    dsimp only at h h2
    exact (farX H (by omega)).trans (dT_block hF (by omega)).symm
  hole p hp := by
    have hp : 2 ^ 62 ≤ p.toNat := hp.1
    show ((dX d).get? p).isNone
    rw [sameX H (free_ownQ (by omega)) (.inr (by omega)), dQ_get, ite_eq_right (by omega)]
    rfl
  cells := (WriterStart.baseK (S := 0) hF hT (by decide)).cells
  threads := (WriterStart.baseK (S := 0) hF hT (by decide)).threads

/-- **`AtProveExecution` holds at this state.** -/
theorem entry_of_more {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} (hC : ∀ p h i, C₀.executeWith p h i = (.ok (run0 Block), lanes0)) (hP : Shaped L ws bl) (hF : HostFacts G C)
    (hT : ThreadFacts C) (hX : InWindows) (hl : ProverAsm.Contract.Prove.PlacedCode.ListPlaced) {Hm : DataMem → BitVec 64 → Prop} (hH : Hm (dQ ws 0x101008C0 G C) = sharedQ G C) :
    @AtProveExecution L _ Block C₀ (bX ws G C B) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) Hm wInput σQ wProgram bl (mQ ws G C) σ (run0 Block) lanes0
      [(BitVec.ofNat 64 bcP, 4)] [] (mX d) none 2 pE wE (scW C) := by
  have P := programCallQ (ws := ws) hP hF hT hX hl B
  have hmade : StartProgram wInput wProgram := (ProverX64V3Clmul.Shim.startProgram_iff CallInput.valid_input).2 ⟨spelled, program_of⟩
  have e := preX (Block := Block) (B := B) H hP hF
  obtain ⟨C₁, hC₁, ho₁⟩ := callees_one (Block := Block) (run0 Block) lanes0
  obtain ⟨prog, κ, img, steps, hk⟩ := (model0 hC₁ ho₁).known wProgram (run0 Block) lanes0 hmade (hC₁ _ _ _)
  refine {
    prove := {
      made := hmade
      pre := P.pre
      shared := by
        show SharedCall _ _ _ _ _ _ (Hm (dQ ws 0x101008C0 G C)) _ _ _ _ _
        rw [hH]
        exact P.shared
      places := {
        progRes := P.apart.res
        pubRes := P.apart.pubRes
        pubProg := P.apart.pub
        progGot := got_objects hF (A := 0x28000400) (by decide) (by decide)
        pubGot := P.apart.pubGot
        live := fun b hb q hq ↦ by
          have h1 := live_atQ hb hq
          refine ⟨fun h ↦ by have := stack_atQ h; omega, fun h ↦ ?_, fun h ↦ ?_⟩
          · have := object_at (ws := ws) (G := G) (C := C) (o := (0x28000400#64, 216)) (List.mem_cons_of_mem _ List.mem_cons_self) h
            omega
          · have := object_at (ws := ws) (G := G) (C := C) (o := (0x28000640#64, 48)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
            omega } }
    ran := hC _ _ _
    entry := ⟨sharedQ G C, ?_⟩
    call := {
      known := ⟨2, topoX H hF hT⟩
      fresh := fun b hb hm ↦ ?_
      rsp := (by decide : (0x3FFFFC08#64 : BitVec 64) = 0x40000008#64 - BitVec.ofNat 64 1024)
      res := rfl
      prog := rfl
      pub := rfl
      exec := (by decide : (0x3FFFFC60#64 : BitVec 64) = 0x40000008#64 - BitVec.ofNat 64 1024 + BitVec.ofNat 64 88)
      lanes := (by decide : (0x3FFFFD88#64 : BitVec 64) = 0x40000008#64 - BitVec.ofNat 64 1024 + BitVec.ofNat 64 384) }
    tables := builtX H hF hT hX hl hP
    sizes := runSizes_of hk (progX H hP hF) (fun b hb ↦ by
      obtain ⟨-, h, -⟩ := heapQ (ws := ws) (G := G) (C := C) hF
      exact (h.2.2 b (live_blocks (hP.sub b hb))).2.1) execAtX
    pool := poolX H hP hF hT hX
    given := trivial }
  · show SharedEntry _ _ _ _ _ _ _ (fun p ↦ callMine stackX (mQ ws G C) p ∨ HeldMem σQ (Hm (dQ ws 0x101008C0 G C)) p) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [hH]
    exact entryX H hP hF hT hX
  · rw [List.append_nil] at hm
    obtain rfl := List.mem_singleton.1 hm
    have h1 := block_at (hP.sub _ hb) (ProverAsm.Runtime.inRange_self (a := BitVec.ofNat 64 bcP) (by decide))
    have h2 : (BitVec.ofNat 64 bcP).toNat = bcP := by decide
    omega

end

/-- The memory that the records' runs share at the call, with `TABLES`' buffers: it is the one of the call's state. -/
theorem callMem_eq (hF : HostFacts G C) : callMem tbP (LaterCall.memL G C) none (dQ ws 0x101008C0 G C) = sharedQ G C := by
  have hb : gPowBlocks (dQ ws 0x101008C0 G C) = LaterCall.bufs := (gPowBlocks_same fun i hi ↦ static_wordQ hF two_statics.2.1 hi).trans (LaterCall.blocksL hF)
  funext q
  apply propext
  unfold callMem sharedQ sharedMem withTables
  rw [hb]
  unfold LaterCall.memL
  tauto

/-- **The premises on the state at the entry of `prove_execution` hold together**, with a pool of two threads, for each layout `L` of the program that the memory with the first words `ws` holds; the shared memory is
`callMem` of the process's. -/
theorem entry_two (Block : Type) (hP : Shaped L ws bl) (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) (hl : ProverAsm.Contract.Prove.PlacedCode.ListPlaced) :
    ∃ (C₀ : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (σ : RtState) (ebl : List HeapBlock) (mx : MachineData), ProveModel C₀ Rel wInput ∧
      @AtProveExecution L _ Block C₀ (bX ws G C B) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) (callMem tbP (LaterCall.memL G C) none) wInput σQ wProgram bl (mQ ws G C) σ
        (run0 Block) lanes0 ebl [] mx none 2 pE wE (scW C) := by
  obtain ⟨C₀, hC, ho⟩ := callees_one (Block := Block) (run0 Block) lanes0
  obtain ⟨σ, d, H⟩ := one_more (ws := ws) (G := G) (C := C) hF
  exact ⟨C₀, _, σ, _, mX d, model0 hC ho, entry_of_more H hC hP hF hT hX hl (callMem_eq hF)⟩

end

/-! ## On the host -/

section
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced RunCode runCode)
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.PlaceCells ProverAsm.Witness.EntryProve

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The library's contracts with a worker's stack of `68848` bytes above the budget.** -/
theorem library_wide (off : Nat) : RuntimeContracts (wrt 1312) (wrt 1312).budget (1312 + 68848) tbP (tbP + addrOf workerIdDtpoffLabel) off := by
  obtain ⟨k, hp⟩ := cold_placed
  exact (ProverAsm.Runtime.LibcWitness.Threads.cold_contracts_at hp current2 topology_wrap2 pool_ne2 (Sl := 0) (lib := 0) (Sc := 416) (B := 1312) (Sw := 1312 + 68848) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun rt hb ↦ by unfold ProverAsm.Runtime.Spawn.StackLeft ProverAsm.Runtime.Spawn.threadStack; omega) off).2.1

/-- **All premises of a row that starts at the entry of `prove_execution` hold together**: the placed code, the linked file, the library and the stacks, the model, and the state, with a pool of two threads. -/
theorem entry_premises (Block : Type) {L : CallShape} {ws : List Nat} {bl : List HeapBlock} (hP : Shaped L ws bl) :
    ∃ (C₀ : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (Sw So cd : Nat)
      (σ0 σ : RtState) (m mx : MachineData) (ebl kbl : List HeapBlock) (pool wp : BitVec 64) (sc : Scratches),
      RunCode cd ∧ ListPlaced ∧ MorePlaced ∧ ProveLink ∧ (∃ szs secs sp sq sv, LayoutSecs szs secs sp sq sv) ∧
      ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off ∧ b.rt.budget + 68848 ≤ Sw ∧ ProveModel C₀ Rel wInput ∧
      @AtProveExecution L _ Block C₀ b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M none) wInput σ0 wProgram bl m σ (run0 Block) lanes0 ebl kbl mx none 2 pool wp sc := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, cd, Sw, P, -⟩ := call_premises hP
  have hR := library_wide (PlaceCells.startOf Place.All.cellsAt scratchDtpoffLabel)
  obtain ⟨C₀, Rel, σ, ebl, mx, h1, h2⟩ := entry_two (B := 1312) Block hP hostFacts2 ColdFill.threads2 (fun l hl ↦ windows2 l hl) list2
  exact ⟨C₀, Rel, _, tbP, _, _, 1312 + 68848, 0, cd, σQ, σ, _, mx, ebl, [], pE, wE, _, runCode P.list P.more P.execution, P.list, P.more,
    { P.link with claim := claim_wrap hostFacts2, gPow := LaterCall.vtable_wrap hostFacts2, high := fun _ ↦ EntryProve.fixed_high hostFacts2 }, P.secs,
    { contracts := hR, df := .of_contracts dfKept2 hR, build := (by decide : 1312 + 128448 ≤ stackX), layout := (by decide : 2 * 1312 + 9936 ≤ stackX), once := (by decide : 0 + 1696 ≤ stackX),
      worker := (by decide : 1312 + 51888 ≤ 1312 + 68848) }, Nat.le_refl _, h1, h2⟩

end

end

#guard_axioms entry_two
#guard_axioms entry_premises

end ProverAsm.Witness.ExecutionEntry
