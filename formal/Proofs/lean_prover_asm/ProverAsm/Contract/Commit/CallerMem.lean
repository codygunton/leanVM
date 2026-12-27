module

public import Bridge.ProverAsm.Statement.Commit.X64
import ProverAsm.Heavy

/-!
# What `transform` needs of its caller's memory

`transform` reads some bytes after it has written elsewhere, called the runtime, or run a dispatch: its stack argument,
the dispatcher's `IN_TASK` byte, and read-only data of the image. So these bytes must be off all that the call may
write. `TransformPre` does not say this.

- `CallerByte`: a byte that is data memory at the entry and off all that the call may write but the result.
- `callerRo`: the read-only data: the two `tls_index`es, the jump table of the gathered pass's closure, and the `call`
  slots of `transform`'s vtables.
- `CallerMem`: these facts for the stack argument, for `IN_TASK`'s byte and for `callerRo`, the contents of the
read-only
  data, and three facts on the arguments: the lanes fit a tile of 4096 words, the message's pointer and the window's are
  not null.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The jump table of `GatheredPass::run`'s closure, on its source's tag. -/
def passTable : Label := ".LJTI627_0"

/-- Its targets. -/
def passArms : List Label := [".LRunClosure0_20", ".LRunClosure0_56", ".LRunClosure0_55", ".LRunClosure0_20"]

section
variable [Kraken.Labels]

/-- **That jump table in the memory `d`**: its word `i` is the distance of the target `i` from the table. -/
def PassTableAt (d : DataMem) : Prop :=
  NoWrap (addrOf passTable) 16 ∧ ∀ i (h : i < passArms.length), ∃ v,
    WordAt d (addrOf passTable + BitVec.ofNat 64 (4 * i)) 4 v ∧
      (BitVec.ofNat 32 v).signExtend 64 + addrOf passTable = addrOf passArms[i]

/-- **The byte `q` is data memory at the entry `m`, and off all that `transform` may write** but the result: the
runtime's memory, the runtime's GOT slots, the stack, the workers' scratches, the source's record, the window, the pool
and what its threads write. -/
structure CallerByte (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs)
    (m : MachineData) (q : BitVec 64) : Prop where
  mapped : (m.dmem.get? q).isSome
  own : ¬ σ.own q
  got : GotApart q 1
  stack : ¬ scratchRet m S q
  scr : ¬ InRegions (sc.regions T) q
  source : ¬ InRange (reg m .r8) 32 q
  window : ¬ InRange a.w (8 * (a.windowRows * a.numNtts)) q
  pool : ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q)

/-- **The read-only data that `transform` reads after a call or a dispatch**: the `tls_index`es of `IN_TASK` and of
`SCRATCH`, the jump table of the gathered pass's closure, and the `call` slots of its vtables. -/
def callerRo : List (BitVec 64 × Nat) :=
  [(addrOf inTaskTlsIndexLabel, 16), (addrOf scratchTlsIndexLabel, 16), (addrOf passTable, 16)] ++
    transformVtables.map fun v => (addrOf v.1 + BitVec.ofNat 64 vtableCall, 8)

/-- **What `transform` needs of its caller's memory** at its entry `m`, `it` the dispatcher's `IN_TASK` byte:

- `arg`: the stack argument is off all that the call may write, the result too (`argSource`, `argResult`);
- `inTask`, `itArg`, `itArgs`, `itRo`: so is `IN_TASK`'s byte, and it is in none of the arguments' regions, in no table,
and none of the words that a worker's start only reads;
- `ro`: so is each byte of `callerRo`, and it is not `IN_TASK`'s;
- `inTaskIndex`, `scratchIndex`, `table`: the contents of this data;
- `record`: the window's record is data memory, its padding with it;
- `lanes`, `msgNe`, `winNe`: the bound on the lanes, and the two pointers that are not null;
- `dtpoff`, `cxa`: `SCRATCH`'s linked offset, and `__cxa_thread_atexit_impl` is linked. -/
structure CallerMem (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs)
    (it : BitVec 64) (m : MachineData) : Prop where
  arg : ∀ q, InRange (off (rspOf m) 8) 8 q → CallerByte S σ T pool wp cell sc a m q
  argSource : Apart (off (rspOf m) 8) 8 (reg m .r8) 32
  argResult : Apart (off (rspOf m) 8) 8 (reg m .rdi) 48
  inTask : CallerByte S σ T pool wp cell sc a m it
  itArg : ¬ InRange (off (rspOf m) 8) 8 it
  itArgs : ∀ ev tb, NttAt m.dmem (reg m .rsi) ev tb a.N →
    ¬ InRegions (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ ProverAsm.Statement.tableRegions transformTables) it
  itRo : 2 ≤ T → ¬ ThreadRo it
  ro : ∀ r ∈ callerRo, ∀ q, InRange r.1 r.2 q → CallerByte S σ T pool wp cell sc a m q ∧ q ≠ it
  inTaskIndex : ProverAsm.Statement.TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel)
  scratchIndex : ProverAsm.Statement.TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel)
  table : PassTableAt m.dmem
  record : Mapped m.dmem a.win windowBytes
  lanes : a.numNtts ≤ 4096
  msgNe : a.msgPtr ≠ 0
  winNe : a.w ≠ 0
  dtpoff : ScratchDtpoff sc.off
  cxa : CxaThreadAtexitLinked

end

end

public section

section
variable [Kraken.Labels]

theorem inTaskIndex_ro : (addrOf inTaskTlsIndexLabel, 16) ∈ callerRo :=
  List.mem_append_left _ List.mem_cons_self

theorem scratchIndex_ro : (addrOf scratchTlsIndexLabel, 16) ∈ callerRo :=
  List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem passTable_ro : (addrOf passTable, 16) ∈ callerRo :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem vtable_ro {v : Label × Label} (hv : v ∈ transformVtables) :
    (addrOf v.1 + BitVec.ofNat 64 vtableCall, 8) ∈ callerRo :=
  List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩)

/-- The regions of `callerRo`, one by one. -/
theorem callerRo_cases {P : BitVec 64 × Nat → Prop} (h1 : P (addrOf inTaskTlsIndexLabel, 16))
    (h2 : P (addrOf scratchTlsIndexLabel, 16)) (h3 : P (addrOf passTable, 16))
    (h4 : ∀ v ∈ transformVtables, P (addrOf v.1 + BitVec.ofNat 64 vtableCall, 8)) : ∀ r ∈ callerRo, P r := by
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    exact h4 v hv

end

end

#guard_axioms callerRo_cases

end ProverAsm.Contract.Commit
