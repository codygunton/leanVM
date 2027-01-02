module

public import ProverAsm.Commit.X64.Keep.PlaceJob
public import ProverAsm.Commit.X64.Keep.RunLin
public import ProverAsm.Commit.X64.Keep.SinkGoal
import ProverAsm.Heavy

/-!
# The published job's windows are admissible, the initializer's call split

- `merkleP_sinkAdmissibleOnce`: `SinkAdmissibleOnce Bad` from the sink's code. `Linearizable` and `ReadySteps` are the
  published model's (`Linearizable.run`, `ReadySteps.run`).
- `admissibleOnce_args`: the same with the arguments that the steps read given by equations.
- `runWinAdmissible`: the window's claims are admissible off `Bad`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64}

/-- **The published job's calls on the window are admissible off `Bad`** (`SinkAdmissibleOnce`), from the sink's code
for the calls whose stacks are off `Bad`. -/
theorem merkleP_sinkAdmissibleOnce [Host] {Stp : MachineState → Prop} {Bad Ro : BitVec 64 → Prop} {T : Nat} {aT : TransformArgs}
    {first0 wt : Nat} {blk : Nat → List K} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (hL : MerkleInst.Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hkT : aT.blockLog T = cx.sh.b) (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b)
    (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt) (hw : wt ∣ first0) {exe : Executable} {rt : Runtime}
    {Ss : Nat} {L : DataMem → List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} (hLa : ∀ d, AlignedWords (L d))
    (hreal : SinkStepsRealizedOnceTo Stp Bad Ro exe rt Ss aT.sink (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePreP cx p base uptr N cut Arena Free wt blk)) J H T wt
      aT.firstRow cx.sh.b (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane) L W
      (fun c ↦ (runLabels cx p base uptr N cut Arena (fun _ ↦ a) first0 c).map (RunStep.fn p)) runL0
      ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePreP cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows cx.sh.b
          (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane))
      (MerkleSame p Arena Free)) :
    SinkAdmissibleOnceTo Stp Bad Ro exe rt Ss T aT (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePreP cx p base uptr N cut Arena Free wt blk)) J H := by
  unfold SinkAdmissibleOnceTo
  dsimp only
  rw [hkT, hwt]
  exact ⟨RLoc, fun c ↦ (runLabels cx p base uptr N cut Arena (fun _ ↦ a) first0 c).map (RunStep.fn p), runL0, L, W,
    Linearizable.run (pubLinearizable hL hF hfa hfirst hwt hw0 hw T),
    ReadySteps.run (pubReadySteps hL hF hfa hN hfirst hwt hw0 hw), hLa, hreal⟩

/-- `merkleP_sinkAdmissibleOnce` with the arguments of `transform` that the steps read (`aT`'s size, layer, width and
sink) given by equations. An instance then needs no unfolding of `aT` in the types of the steps. -/
theorem admissibleOnce_args [Host] {Stp : MachineState → Prop} {Bad Ro : BitVec 64 → Prop} {T : Nat} {aT : TransformArgs} {hN hs hw : Nat}
    {sink : Sink} {first0 wt : Nat} {blk : Nat → List K} {J : BitVec 64 → Prop}
    {H : DataMem → List (BitVec 64 × Nat)}
    (eN : aT.N = hN) (eS : aT.start = hs) (eW : aT.numNtts = hw) (eK : aT.sink = sink)
    (hL : MerkleInst.Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hNN : N = 2 ^ cx.sh.h) (hkT : aT.blockLog T = cx.sh.b) (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b)
    (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt) (hwd : wt ∣ first0) {exe : Executable} {rt : Runtime}
    {Ss : Nat} {L : DataMem → List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} (hLa : ∀ d, AlignedWords (L d))
    (hreal : SinkStepsRealizedOnceTo Stp Bad Ro exe rt Ss sink (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePreP cx p base uptr N cut Arena Free wt blk)) J H T wt
      aT.firstRow cx.sh.b (blockRows hN hs hw cx.sh.b aT.lane) L W
      (fun c ↦ (runLabels cx p base uptr N cut Arena (fun _ ↦ a) first0 c).map (RunStep.fn p)) runL0
      ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
        (MerklePreP cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows cx.sh.b
          (blockRows hN hs hw cx.sh.b aT.lane))
      (MerkleSame p Arena Free)) :
    SinkAdmissibleOnceTo Stp Bad Ro exe rt Ss T aT (merkleJob p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a) (MerklePreP cx p base uptr N cut Arena Free wt blk)) J H := by
  subst eN eS eW eK
  exact merkleP_sinkAdmissibleOnce hL hF hfa hNN hkT hfirst hwt hw0 hwd hLa hreal

end

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss : Nat} {P : Place} {lanes : Nat} {cx : Ctx} {a : BitVec 64}

/-- **The published job's calls on the window `w` are admissible off `Bad`**, for arguments `aT` of `transform` at that window, from the sink's code there. -/
theorem runWinAdmissible {Bad : BitVec 64 → Prop} (h : P.Ok) (hcx : P.CtxOk cx lanes)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i)) {w : Nat} {aT : TransformArgs} (hA : P.ArgsOk w aT)
    (hSR : WinRealizedOnceTo Stp Bad rt Ss P cx a w) :
    SinkAdmissibleOnceTo Stp Bad (dispatchRo P.T) Host.exe rt Ss P.T aT (P.readJobP cx a) P.readJ P.readHeap := by
  have hN : 2 ^ P.N = 2 ^ cx.sh.h := by rw [hcx.hh]
  obtain ⟨hfirst, hwt⟩ := win_rows h hcx w
  have hw0 : 0 < 2 ^ (cx.sh.h - cx.sh.b - P.b) := Nat.two_pow_pos _
  have hwd : 2 ^ (cx.sh.h - cx.sh.b - P.b) ∣ 2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1) := Nat.dvd_mul_right _ _
  obtain ⟨L, W, hLa, hr⟩ := hSR
  rw [← hA.first, ← hA.lane, Place.readPReady, ← hA.first, ← hA.rows, ← hA.lane] at hr
  exact admissibleOnce_args hA.N hA.start hA.numNtts hA.sink h.layout h.free hfa hN (hA.block.trans hcx.hb.symm) (hA.first.trans hfirst)
    (by rw [hA.rows]; exact hwt) hw0 hwd hLa hr

end

end

#guard_axioms merkleP_sinkAdmissibleOnce
#guard_axioms admissibleOnce_args
#guard_axioms runWinAdmissible

end ProverAsm.Commit.X64.Keep
