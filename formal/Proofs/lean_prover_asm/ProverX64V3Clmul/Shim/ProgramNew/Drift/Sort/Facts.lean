module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Model
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.Cuts
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Kit.Call
public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Contract

/-!
# `drift::sort`'s loop invariant

`drift::sort` is a sort of the slice with a scratch (`Kit`), its frame the 784 bytes below the
return address; it reads no other memory (`pre_base`, `rm = []`).

The slice holds the entries `W` before the scan, then the rest `R`, together a permutation of `xs`.
`W` is the runs on the stack, bottom first, then the previous run (`RunsAt`). The stack is in the
frame (`StackAt`): the runs' encodings at `208 + 8 i`, their depths at `142 + i`. The depths are at
most `64` and strictly increase above the bottom (`DepthsOk`), so the stack has at most `66` entries
(`DepthsOk.length_le`). The bottom run is the empty sorted one (encoded `1`), the first previous run.

`PHd`: the facts at a run's creation (`hd`). `Next`: the next run's entries follow `W`; the facts at
its depth (`PDp`), the push (`PPs`) and the merge loop's head (`PMh`). A walk that writes no byte of
the stack keeps it (`stackAt_leaf`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open Kit (Base)

set_option Elab.async false

@[expose] public section

/-- The function's outer memory. -/
abbrev Out (σ : RtState) (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop := Kit.Out F σ S m0 a

/-- A cut whose frame is its first region, 792 bytes, its dirty range the 784 below the return
address. -/
abbrev FrameCut (c : Cut2) : Prop := Kit.FrameCut F c

/-- A cut's facts. -/
abbrev Pq [Kraken.Labels] (rt : Runtime) (σ : RtState) (S : Nat) (m0 : MachineData) (B : Cut2)
    (Q : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Kit.Pq F rt σ S m0 B Q g d

/-- **`drift::sort`'s precondition as a sort with a scratch**, reading nothing else. -/
theorem pre_base [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
    {m0 : MachineData} (hpre : DriftPre rt S σ eager xs m0) : Base rt S σ xs [] m0 := by
  obtain ⟨hrt, hdf, hv, hn, -, -, hms, -, -, -, hreg, hend⟩ := hpre
  exact ⟨hrt, hv, hn, hms, fun x hx => absurd hx List.not_mem_nil, hreg, hdf, hend⟩

/-! ## The run stack -/

/-- The run stack in the frame at `b`: the encodings `rs` at `b + 208 + 8 i`, the depths `ds` at
`b + 142 + i`. -/
def StackAt (d : DataMem) (b : BitVec 64) (rs ds : List Nat) : Prop :=
  ds.length = rs.length ∧ ∀ i (h : i < rs.length), UsizeAt d (off b (208 + 8 * i)) rs[i] ∧
    BytesAt d (off b (142 + i)) [UInt8.ofNat (ds.getD i 0)]

/-- The depths on the stack: at most `64`, strictly increasing above the bottom. -/
def DepthsOk (ds : List Nat) : Prop := (∀ x ∈ ds, x ≤ 64) ∧ (ds.drop 1).Pairwise (· < ·)

/-- **At most `66` entries**: the depths above the bottom are strictly increasing values at most
`64`. -/
theorem DepthsOk.length_le {ds : List Nat} (h : DepthsOk ds) : ds.length ≤ 66 := by
  have := ProverAsm.Model.Sort.Drift.length_le_of_lt (lo := 0) (B := 64) h.2
    fun x hx => ⟨Nat.zero_le _, h.1 x (List.mem_of_mem_drop hx)⟩
  rw [List.length_drop] at this
  omega

theorem stackAt_nil (d : DataMem) (b : BitVec 64) : StackAt d b [] [] :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem depthsOk_nil : DepthsOk [] := ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩

/-- The stack where its bytes are as before. -/
theorem stackAt_of_eq {d d' : DataMem} {b : BitVec 64} {rs ds : List Nat} (h : StackAt d b rs ds)
    (hle : rs.length ≤ 66)
    (he : ∀ o, 142 ≤ o → o < 736 → d'.get? (b + BitVec.ofNat 64 o) = d.get? (b + BitVec.ofNat 64 o)) :
    StackAt d' b rs ds := by
  refine ⟨h.1, fun i hi => ⟨⟨(h.2 i hi).1.1, fun t ht => ?_⟩, fun t ht => ?_⟩⟩
  · rw [NativeRustc.length_wordBytes] at ht
    rw [off, addr_add, he _ (by omega) (by omega), ← addr_add]
    exact (h.2 i hi).1.2 t (by rw [NativeRustc.length_wordBytes]; exact ht)
  · simp only [List.length_singleton] at ht
    rw [off, addr_add, he _ (by omega) (by omega), ← addr_add]
    exact (h.2 i hi).2 t (by simpa using ht)

/-- **The stack after a leaf** that writes none of its bytes (`StackKept`). -/
theorem stackAt_leaf [Kraken.Labels] {env : Env} {Sy : SState} {m : MachineData} (hm : Match env Sy m)
    {b : BitVec 64} (hb : env.regions[0]? = some (b, 792)) (hs : StackKept Sy = true) {rs ds : List Nat}
    (h : StackAt env.mem0 b rs ds) (hd : DepthsOk ds) : StackAt m.dmem b rs ds :=
  stackAt_of_eq h (by rw [← h.1]; exact hd.length_le) fun o h1 h2 => by
    rw [hm.mem 0 b 792 hb o (by omega)]
    have hn := List.all_eq_true.mp hs (o - 142) (List.mem_range.mpr (by omega))
    rw [show 142 + (o - 142) = o by omega] at hn
    unfold memByte
    rw [Option.isNone_iff_eq_none.mp hn]

/-! ## The loop -/

/-- **The loop's state**: the slice holds `W ++ R`, a permutation of `xs`; `W` is the runs `rs` on
the stack, then the run `prev`, the bottom one `1`; the stack in the frame, its depths `ds`. -/
def Loop (m0 : MachineData) (xs : List Ent) (eager : Bool) (W R : List Ent) (rs ds : List Nat) (prev : Nat)
    (d : DataMem) : Prop :=
  ElemsAt EntAt 32 d (reg m0 .rdi) (W ++ R) ∧ (W ++ R).Perm xs ∧
    RunsAt (reg m0 .rcx).toNat eager (rs ++ [prev]) W ∧ (rs ++ [prev]).head? = some 1 ∧
    StackAt d (rspOf m0 - BitVec.ofNat 64 F) rs ds ∧ DepthsOk ds

/-- The good run's length (ghost 27): from `1` to the scratch's length. -/
def MgOk (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  1 ≤ (g 27).toNat ∧ (g 27).toNat ≤ (reg m0 .rcx).toNat

/-- **The facts at `hd`**, a run's creation: the good run's length; the loop's state, the scan
(ghost 23) at `W`'s end, the rest (24) `R`'s length and not zero, the previous run (25), the stack's
length (26). -/
def PHd (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ ∃ W R rs ds, Loop m0 xs eager W R rs ds (g 25).toNat d.dmem ∧
    (g 23).toNat = W.length ∧ (g 24).toNat = R.length ∧ 0 < R.length ∧ (g 26).toNat = rs.length

/-- **The next run** (ghost 33, its entries `N`) after the previous one (25): the slice holds
`W ++ N ++ R`; `N` is empty only at the end; the scan (23) at `W`'s end, the stack's length (26);
`Q` of `N` and the depths. -/
def Next (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : DataMem)
    (Q : List Ent → List Nat → Prop) : Prop :=
  ∃ W N R rs ds, Loop m0 xs eager W (N ++ R) rs ds (g 25).toNat d ∧
    RunOk (reg m0 .rcx).toNat eager (g 33).toNat N ∧ (N = [] → R = []) ∧
    (g 23).toNat = W.length ∧ (g 26).toNat = rs.length ∧ Q N ds

/-- **The facts at `dp`**, the next run's depth: the next run is not empty. -/
def PDp (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ Next m0 xs eager g d.dmem fun N _ => 0 < N.length

/-- **The facts at `ps`**, the push: the depth (ghost 49) at most `64`, `0` past the last run, above
the top's when the stack has two entries or more. -/
def PPs (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ Next m0 xs eager g d.dmem fun N ds =>
    (N = [] → (g 49).toNat = 0) ∧ (ds.length < 2 ∨ ds.getLastD 0 < (g 49).toNat)

/-- **The facts at `mh`**, the merge loop's head: the depth at most `64`, `0` past the last run, two
entries or more. -/
def PMh (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧
    Next m0 xs eager g d.dmem fun N ds => (N = [] → (g 49).toNat = 0) ∧ 2 ≤ ds.length

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
