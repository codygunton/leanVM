module

public import ProverAsm.Contract.Commit.TransformAt

/-!
# What `commit_keeping`'s start must meet beyond `CommitPre`

`CommitEntry loc jt` holds the two facts of `commit_keeping`'s start that its proof needs and `CommitPre` does not
state: the message is not at address `0`, and the jump table `jt` of `transform`'s gathered passes is in place. The
gathered passes' closure reads the message's pointer as the tag of an `Option` and jumps through that table.

`commit_keeping` is proved at the starts that meet it (`CommitSpecAt (CommitEntry loc jt)`,
`Commit/X64/Keep/Run.lean`). The trusted `CommitSpec` has no proof: nothing derives it. Each field is an obligation of
the fragment's caller, `cpu::prove_execution`, and none may become a premise of an end theorem.
-/

namespace ProverAsm.Contract.Commit

open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open NativeRustcX64 LeanVM.Parameters

@[expose] public section

section
variable [Kraken.Labels]

/-- The regions `commit_keeping`'s start keeps apart from its read-only tables: the message, the result's fields, the
vtables, the round constants, the claims' `call_mut` slot, `IN_TASK`'s byte and the `tls_index`es (`CommitPre`'s first
list in `RegionsRo`). -/
abbrev commitRw (loc : CommitLoc) (sc : Scratches) (msg : List K) (m : MachineData) : List (BitVec 64 × Nat) :=
  (loc.msg m, 8 * msg.length) :: loc.results m ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize), claimOnceSlot] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]

/-- **The read-only table `jt` in place at `commit_keeping`'s start** `m`, with `S` bytes of stack: what `CommitPre`
states of `commitTables`, of `jt`. Its bytes are at its label, aligned (`bytes`); it is off the stack, none of the
runtime's, apart from the GOT slots and from the regions the fragment writes or reads (`regions`, `frame`, `scratch`);
no call writes it (`rodata`); and it holds no byte a dispatch reads or writes (`shared`). -/
structure TableInPlace (loc : CommitLoc) (jt : Label × List UInt8) (cell : BitVec 64) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp : BitVec 64) (sc : Scratches) (msg : List K) (m : MachineData) : Prop where
  bytes : TablesAt m S [jt]
  regions : RegionsRo σ m S (commitRw loc sc msg m) (tableRegions [jt])
  frame : RegionsApart (loc.frame m) (tableRegions [jt])
  scratch : ScratchPre T sc (tableRegions [jt])
  rodata : RodataSafe σ pool wp T m.dmem (tableRegions [jt])
  shared : ∀ p, DispatchReads pool wp T cell m.dmem p → ¬ InRegions (tableRegions [jt]) p

/-- **`commit_keeping`'s start beyond `CommitPre`**, with `S` bytes of stack, `jt` the jump table of `transform`'s
gathered passes. The producers, at the start of the fragment in `cpu::prove_execution` (directive `3267`):
- `msgNz`: the message is the stacked witness `witness.q`, a `Vec` whose buffer's pointer is at `1832(%rsp)`. Its
  block is live there, and a live block is not at address `0` (`LiveMapped`);
- `table`: the program's image places `.LJTI627_0` in read-only data, as it does `commitTables`. The image's list of
  tables must hold it. -/
structure CommitEntry (loc : CommitLoc) (jt : Label × List UInt8) (cell : BitVec 64) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp : BitVec 64) (sc : Scratches) (msg : List K) (m : MachineData) : Prop where
  msgNz : loc.msg m ≠ 0
  table : TableInPlace loc jt cell S σ T pool wp sc msg m

end

end

end ProverAsm.Contract.Commit
