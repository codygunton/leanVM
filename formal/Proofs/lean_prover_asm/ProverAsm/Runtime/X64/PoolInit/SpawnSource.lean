module

public import ProverAsm.Runtime.X64.PoolInit.TurnPool
import ProverAsm.Heavy

/-!
# Where a stop of the thread loop comes from: the refusal of this run's own call (C12.18)

A checked trace from the closure's entry to `.L…_130` or `.L…_135` cannot have the returns of `pthread_create` and of
`pthread_attr_setstacksize` inside it, as the library is outside the program
(`ProverX64V3Clmul.Runtime.StopSource.not_observedGotReturn`). So the statement is on one turn of the
loop, in the contracts' form: its ends are the named ends of `TurnEnd`, and an end at `.L…_130`
(directive `675`, no thread was made) or at `.L…_135` (directive `700`, the rounded stack size was refused too) is
one that a possible run reaches from the failing call it names, `RefusedFrom`: the call of `pthread_create` that
returns to `491`, or the second call of `pthread_attr_setstacksize` that returns to `482`, with an error number
in EAX.

The size that the second call asks for is the first one rounded up to `sysconf`'s page size (`ask_size`, `round_le`):
it is a premise of the library's contract (`SpawnLibc`, in `H`), not derived here. The other ends are at other
addresses (`hd`, `h675700`): layout facts of the pinned image.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
  ProverAsm.Runtime.Spawn

@[expose] public section

/-- **The ends of a turn, with the cause of the refusals at `675` and `700`**: a `TurnEnd`; and at `675` (`.L…_130`) a
possible run comes from a call of `pthread_create` that returns to `491` and gives an error number, and at `700`
(`.L…_135`) from the second call of `pthread_attr_setstacksize` (returning to `482`) that gives one. -/
def SpawnEndBy [Host] (k : Nat) (W : MachineState → Prop) (st : MachineState) : Prop :=
  TurnEnd k W st ∧
    (st.pc = Host.addrOf (k + 675) →
      ∃ c, RefusedFrom "pthread_create" (Host.addrOf (k + 491)) c st) ∧
    (st.pc = Host.addrOf (k + 700) →
      ∃ c, RefusedFrom "pthread_attr_setstacksize" (Host.addrOf (k + 482)) c st)

end

public section

variable [Host] {rt : Runtime} {Sc S0 k : Nat} {tb : BitVec 64} {off : Nat} {A : Attrs} {K : PthreadKeys}
  {Sw lib : Nat} {W : MachineState → Prop}

/-- **`.L…_130` is directive `675` and `.L…_135` is directive `700`** of the closure. -/
theorem spawn_labels (hp : NativeRustcX64.Placed ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k) :
    Kraken.label! ".LParallelPoolClosure02_130" = Host.addrOf (k + 675) ∧
      Kraken.label! ".LParallelPoolClosure02_135" = Host.addrOf (k + 700) :=
  ⟨hp.label (j := 675) (by decide +kernel), hp.label (j := 700) (by decide +kernel)⟩

/-- **One turn of the thread loop ends at a named end, and a stop at `.L…_130` or
`.L…_135` comes from the refusal of this run's own call** (`SpawnEndBy`). -/
theorem spawnBranchSourceBy (hp : LoopPlaced k) (H : SpawnExternal rt Sc S0 off A K Sw lib W)
    (hS : S0 + 400 ≤ Sc) (hS' : 416 ≤ Sc)
    (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec rt S0) (hcxa : CxaThreadAtexitSpec rt S0)
    (hln : CxaThreadAtexitLinked)
    (hd : ∀ st : MachineState, (AllocStop st ∨ (W st ∨ LibAbort st) ∨ st.pc = Kraken.label! idExhaustedLabel ∨
        ∃ j ∈ [646, 657, 694], st.pc = Host.addrOf (k + j)) →
      st.pc ≠ Host.addrOf (k + 675) ∧ st.pc ≠ Host.addrOf (k + 700))
    (h675700 : Host.addrOf (k + 675) ≠ Host.addrOf (k + 700)) :
    SpawnTurnOr rt Sc off k tb (SpawnEndBy k W) := by
  refine spawnTurn_by hp H
    (fun st h ↦ ⟨.inl h, fun h' ↦ absurd h' (hd st (.inl h)).1, fun h' ↦ absurd h' (hd st (.inl h)).2⟩)
    (fun st h ↦ ⟨.inr (.inr (.inl h)), fun h' ↦ absurd h' (hd st (.inr (.inl (.inl h)))).1,
      fun h' ↦ absurd h' (hd st (.inr (.inl (.inl h)))).2⟩)
    (fun c h1 h2 ↦ .inl fun st h ↦ ⟨.inr (.inr (.inr ⟨c, h1, h2, h⟩)), fun h' ↦ absurd h' (hd st (.inr (.inl (.inr h.1)))).1,
      fun h' ↦ absurd h' (hd st (.inr (.inl (.inr h.1)))).2⟩)
    { ids := fun st h _ _ _ ↦ .done _ ⟨.inr (.inl (.inr h)),
        fun h' ↦ absurd h' (hd st (.inr (.inr (.inl h)))).1,
        fun h' ↦ absurd h' (hd st (.inr (.inr (.inl h)))).2⟩
      sites := fun j hj st h _ ↦ .done _ ⟨.inr (.inl (.inl ⟨j, by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega, h⟩)),
        fun h' ↦ absurd h' (hd st (.inr (.inr (.inr ⟨j, hj, h⟩)))).1,
        fun h' ↦ absurd h' (hd st (.inr (.inr (.inr ⟨j, hj, h⟩)))).2⟩
      thread := fun _ _ _ _ _ _ _ _ _ ↦
        ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ st h _ _ _ _ ⟨c, _, hr⟩ ↦ .done _
            ⟨.inr (.inl (.inl ⟨700, by simp, h⟩)), fun h' ↦ absurd (h'.symm.trans h) h675700,
              fun _ ↦ ⟨c, hr⟩⟩,
          fun _ _ _ _ _ _ _ _ _ _ _ _ _ st h _ _ _ _ ⟨c, _, hr⟩ ↦ .done _
            ⟨.inr (.inl (.inl ⟨675, by simp, h⟩)), fun _ ↦ ⟨c, hr⟩,
              fun h' ↦ absurd (h'.symm.trans h) h675700.symm⟩⟩ }
    hS hS' hmal hre hmc hcxa hln

end

#guard_axioms spawn_labels
#guard_axioms spawnBranchSourceBy

end ProverAsm.Runtime.X64.PoolInit
