module

public import ProverAsm.Commit.X64.Keep.RunStable
public import ProverAsm.Contract.Commit.TransformOnce
import ProverAsm.Heavy

/-!
# What the commitment asks of its sink

- `WinRealizedOnce Bad`: the sink's code realizes the claims' steps on a window (`SinkStepsRealizedOnce`), for the calls
  whose stacks are off `Bad`. The steps are those of the model with the opener (`runLab`).
- `KeepSink`: this for each pin, context, place of the model's flags and window, with the contract of one call
  (`SinkSpec`). `keep_start` (`Keep/PubStart.lean`) has it as its premise on the sink's code. `keepSink_placed`
  (`Keep/SinkCallees.lean`) proves it.

`transform`'s contract is not needed to state or to prove these facts.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {eff : Nat → List K → DataMem → DataMem}
  {Pre : Nat → List K → DataMem → Prop}

theorem merkleJob_eff : (merkleJob p base units uptr N cut lh tabs Arena Free eff Pre).eff = eff := rfl

theorem merkleJob_same :
    (merkleJob p base units uptr N cut lh tabs Arena Free eff Pre).Same = MerkleSame p Arena Free := rfl

end

section
variable [Host]

/-- **The sink's code realizes the published claims' steps on the window `w`** of `2^P.b`, the initializer's call
split, for the calls whose stacks are off `Bad` (`SinkStepsRealizedOnce`, in the laid out program, with `Ss` bytes of
stack, synchronizing through some aligned words `L` and some `Once` words `W`, its writes off
`dispatchRo`). The job is `readJobP` with the model's
flags at `a`, its bytes `readJ`, its heap `readHeap`. The claims' steps are `runLab`. The code stops only in `Stp`. -/
def WinRealizedOnceTo (Stp : MachineState → Prop) (Bad : BitVec 64 → Prop) (rt : Runtime) (Ss : Nat)
    (P : Place) (cx : Ctx) (a : BitVec 64) (w : Nat) : Prop :=
  ∃ (L : DataMem → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop), (∀ d, AlignedWords (L d)) ∧
    SinkStepsRealizedOnceTo Stp Bad (dispatchRo P.T) Host.exe rt Ss P.sink (P.readJobP cx a)
      P.readJ P.readHeap P.T (2 ^ (cx.sh.h - cx.sh.b - P.b))
      (P.firstRow w) cx.sh.b
      (blockRows P.N P.rate P.rw cx.sh.b P.lane)
      L W (runLab cx P a w) runL0 (P.readPReady cx a w)
      (MerkleSame P.hdr P.Arena P.Free)

/-- `WinRealizedOnceTo` with each stop entry as a stop. -/
abbrev WinRealizedOnce := WinRealizedOnceTo AtStop

theorem WinRealizedOnceTo.mono {Stp Stp' : MachineState → Prop} (hs : ∀ st, Stp st → Stp' st) {Bad : BitVec 64 → Prop}
    {rt : Runtime} {Ss : Nat} {P : Place}
    {cx : Ctx} {a : BitVec 64} {w : Nat}
    (h : WinRealizedOnceTo Stp Bad rt Ss P cx a w) :
    WinRealizedOnceTo Stp' Bad rt Ss P cx a w :=
  let ⟨L, W, h1, h2⟩ := h
  ⟨L, W, h1, h2.mono hs⟩

end

end

end ProverAsm.Commit.X64.Keep
