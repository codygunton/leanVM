module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Entry
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort.Model

/-!
# `drift::sort`'s loop invariant

`v` holds the words `W` before the scan, then the rest `R`, together a permutation of `xs`. `W` is
the runs on the stack, bottom first, then the previous run (`RunsAt`). The stack is in the frame
(`StackAt`): the runs' encodings at `240 + 8 i`, their depths at `174 + i`. The depths are at most
`64` and strictly increase above the bottom (`DepthsOk`), so the stack has at most `66` entries
(`DepthsOk.length_le`).

`PHd`: the facts at a run's creation (`hd`).
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir

@[expose] public section

/-- The run stack in the frame at `b`: the encodings `rs` at `b + 240 + 8 i`, the depths `ds` at
`b + 174 + i`. -/
def StackAt (d : DataMem) (b : BitVec 64) (rs ds : List Nat) : Prop :=
  ds.length = rs.length ∧ ∀ i (h : i < rs.length), UsizeAt d (off b (240 + 8 * i)) rs[i] ∧
    BytesAt d (off b (174 + i)) [UInt8.ofNat (ds.getD i 0)]

/-- The depths on the stack: at most `64`, strictly increasing above the bottom. -/
def DepthsOk (ds : List Nat) : Prop := (∀ x ∈ ds, x ≤ 64) ∧ (ds.drop 1).Pairwise (· < ·)

/-- **The loop's state**: `v` holds `W ++ R`, a permutation of `xs`; `W` is the runs `rs` on the
stack, then the run `prev`; the stack in the frame, its depths `ds`. -/
def Loop (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (W R rs ds : List Nat) (prev : Nat)
    (d : DataMem) : Prop :=
  UsizesAt d (reg m0 .rdi) (W ++ R) ∧ (W ++ R).Perm xs ∧
    RunsAt sizes (reg m0 .rcx).toNat eager (rs ++ [prev]) W ∧
    StackAt d (rspOf m0 - BitVec.ofNat 64 816) rs ds ∧ DepthsOk ds

/-- The good run's length (ghost 27): from `1` to the scratch's length. -/
def MgOk (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  1 ≤ (g 27).toNat ∧ (g 27).toNat ≤ (reg m0 .rcx).toNat

/-- **The facts at `hd`**, a run's creation: the closure, the good run's length; the loop's state,
the scan (ghost 23) at `W`'s end, the rest (24) `R`'s length and not zero, the previous run (25),
the stack's length (26). -/
def PHd [Kraken.Labels] (m0 : MachineData) (sizes xs : List Nat) (eager : Bool) (c : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Clo m0 c g ∧ MgOk m0 g ∧ ∃ W R rs ds, Loop m0 sizes xs eager W R rs ds (g 25).toNat d.dmem ∧
    (g 23).toNat = W.length ∧ (g 24).toNat = R.length ∧ 0 < R.length ∧ (g 26).toNat = rs.length

/-- **At most `66` entries**: the depths above the bottom are strictly increasing values at most
`64`. -/
theorem DepthsOk.length_le {ds : List Nat} (h : DepthsOk ds) : ds.length ≤ 66 := by
  have := length_le_of_lt (lo := 0) (B := 64) h.2 fun x hx => ⟨Nat.zero_le _, h.1 x (List.mem_of_mem_drop hx)⟩
  rw [List.length_drop] at this
  omega

/-- The empty stack. -/
theorem stackAt_nil (d : DataMem) (b : BitVec 64) : StackAt d b [] [] :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem depthsOk_nil : DepthsOk [] := ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩

/-- **A cut's facts with a ghost set** that the cut's regions do not use, its own facts kept. -/
theorem pq_setG [Kraken.Labels] {rt : Runtime} {σ : RtState} {S : Nat} {m0 : MachineData} {B : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d : MachineData} {j : Nat}
    {x : BitVec 64} (hrs : ∀ p ∈ B.rs, p.1 ≠ j) (hQ : Q g d → Q (setG g j x) d)
    (h : Pq rt σ S m0 B Q g d) : Pq rt σ S m0 B Q (setG g j x) d := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, fun r b n hr => h3 r b n (by rwa [regions_setG hrs] at hr),
    fun r r2 b b2 n n2 hne hr hr2 hb hb2 => h4 r r2 b b2 n n2 hne hr hr2 (by rwa [regions_setG hrs] at hb)
      (by rwa [regions_setG hrs] at hb2), hQ h5⟩

/-- `Clo` with a ghost from `21` on set. -/
theorem Clo.setG [Kraken.Labels] {m0 : MachineData} {c : BitVec 64} {g : Nat → BitVec 64} {j : Nat}
    {x : BitVec 64} (hj : 21 ≤ j) (h : Clo m0 c g) : Clo m0 c (setG g j x) := by
  obtain ⟨h18, h19, h20⟩ := h
  exact ⟨(setG_ne (by omega)).trans h18, (setG_ne (by omega)).trans h19, (setG_ne (by omega)).trans h20⟩

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.DriftSort
