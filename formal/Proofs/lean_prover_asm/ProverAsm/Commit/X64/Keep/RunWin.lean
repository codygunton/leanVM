module

public import ProverAsm.Commit.X64.Keep.PubReady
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
theorem merkleP_sinkAdmissibleOnce [Kraken.Labels] {Stp : MachineState → Prop} {Bad Ro : BitVec 64 → Prop} {T : Nat} {aT : TransformArgs}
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
theorem admissibleOnce_args [Kraken.Labels] {Stp : MachineState → Prop} {Bad Ro : BitVec 64 → Prop} {T : Nat} {aT : TransformArgs} {hN hs hw : Nat}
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
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx} {a : BitVec 64}

/-- **The published job's calls on the window `w` are admissible off `Bad`**, from the sink's code there. -/
theorem runWinAdmissible {Bad : BitVec 64 → Prop} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hS : 8 ≤ S) {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) {w : Nat}
    (hSR : WinRealizedOnceTo Stp Bad rt Ss σ0 T sc lanes m0 msg cx pin a w) :
    SinkAdmissibleOnceTo Stp Bad (dispatchRo T) Host.exe rt Ss T (keepArgs m0 msg pin.b w pin.buf)
      (readJobP cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin) (readHeap lanes m0 pin) := by
  have hL := layout_of_pin h hS hps
  have hF : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q →
      ¬ keepFree T sc q := fun q hq ↦ ((inv_of_pin h hS hps).1 q (.inr (.inr (.inr (.inl hq))))).2.1
  have hN : 2 ^ codeLogOf m0 = 2 ^ cx.sh.h := by rw [hcx.hh]
  have hk := win_blockLog (pin := pin) hcx w
  obtain ⟨hfirst, hwt⟩ := win_rows h hps hcx w
  have hw0 : 0 < 2 ^ (cx.sh.h - cx.sh.b - pin.b) := Nat.two_pow_pos _
  have hwd : 2 ^ (cx.sh.h - cx.sh.b - pin.b) ∣ 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) := Nat.dvd_mul_right _ _
  obtain ⟨L, W, hLa, hr⟩ := hSR
  exact admissibleOnce_args (Bad := Bad) (Ro := dispatchRo T) (cx := cx) (p := frameAt m0 1344) (base := pin.np)
    (units := pin.up)
    (uptr := fun j => pin.ups.getD j 0) (N := 2 ^ codeLogOf m0) (cut := (builder0 lanes m0).cut)
    (lh := (builder0 lanes m0).leaves) (tabs := readTabs m0) (Arena := keepArena σ0 T sc lanes m0 pin)
    (Free := keepFree T sc) (a := a) (T := T) (aT := keepArgs m0 msg pin.b w pin.buf) (hN := codeLogOf m0)
    (hs := proveCommitLoc.rate m0) (hw := rwOf m0) (sink := keepSink m0)
    (first0 := 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) (wt := 2 ^ (cx.sh.h - cx.sh.b - pin.b))
    (blk := keepBlk T m0 msg) (J := readJ m0 lanes pin) (H := readHeap lanes m0 pin) (exe := Host.exe) (rt := rt)
    (Ss := Ss) (L := L) (W := W) rfl rfl rfl rfl hL hF hfa hN hk hfirst hwt hw0 hwd hLa hr

end

end

#guard_axioms merkleP_sinkAdmissibleOnce
#guard_axioms admissibleOnce_args
#guard_axioms runWinAdmissible

end ProverAsm.Commit.X64.Keep
