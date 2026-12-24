module

public import ProverAsm.Contract.Layout.Build

/-!
# A run's bytes, with its unconstrained reads

`Contract.Layout.ExecAt` is the layout of `cpu::Execution` (296 bytes) that `build` reads, with no
unconstrained read: its `Vec<u32>` at `32` empty. `ExecAtUr` is the same layout with that `Vec`
holding the reads `ur`, as `execute_once` leaves it and `prove_execution` moves it into
`ProveError::UnconstrainedReads`. `execAtUr_nil`: with no read, it is `ExecAt`.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Contract.Layout

@[expose] public section

/-- **The execution at `e` holds the arguments `a` and the unconstrained reads `ur`**: `ExecAt`'s
layout, the reads' `Vec<u32>` at `32` (capacity `a.urCap`, buffer `a.urBuf`) of length
`ur.length`, entry `i` the `u32` `ur[i]`. -/
def ExecAtUr (d : DataMem) (e : BitVec 64) (a : BuildArgs) (ur : List Nat) : Prop :=
  CellsAt d e a.mem a.pages a.pagesBuf ∧ UsizeAt d e a.pagesCap ∧
    UsizeAt d (off e 32) a.urCap ∧ UsizeAt d (off e 40) a.urBuf.toNat ∧
    UsizeAt d (off e 48) ur.length ∧ (∀ i (h : i < ur.length), U32At d (off a.urBuf (4 * i)) ur[i]) ∧
    TraceAt d (off e 56) a.trace a.bytecodeCount a.counts ∧ UsizeAt d (off e 280) a.cycles ∧
    UsizeAt d (off e 288) a.memUsed

/-- **The heap blocks the execution at `e` owns**, its arguments `a`: the memory's pages and their
`Vec`'s buffer, the unconstrained reads' buffer (`BuildArgs.taken` but the steps'), and the
trace's (`traceBlocks`). -/
def execBlocks (d : DataMem) (e : BitVec 64) (a : BuildArgs) : List (BitVec 64 × Nat) :=
  (List.range a.mem.pages.size).map (fun p ↦ (a.pages p, 32 * 2 ^ 16)) ++
    (if a.pagesCap = 0 then [] else [(a.pagesBuf, 8 * a.pagesCap)]) ++
    (if a.urCap = 0 then [] else [(a.urBuf, 4 * a.urCap)]) ++ traceBlocks d (off e 56)

/-- `build`'s powers of `g` cover `counts`. -/
theorem counts_le_span (a : BuildArgs) : a.counts ≤ a.run.span := by
  simp only [BuildArgs.run, ProverAsm.Model.Witness.Columns.Run.span]
  omega

/-- **`count_lt_span`** (`BuildPre`'s `CountsBelowSpan`): cell counts below `counts` are below
`build`'s span. -/
theorem count_lt_span {a : BuildArgs} (h : ∀ i < a.mem.len, (a.mem.cell i).count < a.counts) :
    ∀ i < a.mem.len, (a.mem.cell i).count < a.run.span :=
  fun i hi ↦ Nat.lt_of_lt_of_le (h i hi) (counts_le_span a)

/-- With no unconstrained read, `ExecAtUr` is `ExecAt`. -/
theorem execAtUr_nil {d : DataMem} {e : BitVec 64} {a : BuildArgs} :
    ExecAtUr d e a [] ↔ ExecAt d e a := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, -, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, h7, h8, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h7, h8, h9⟩
    exact ⟨h1, h2, h3, h4, h5, fun i h ↦ absurd h (Nat.not_lt_zero i), h7, h8, h9⟩

end

end ProverAsm.Contract.Prove
