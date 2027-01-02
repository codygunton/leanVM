module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailAt267
public import ProverX64V3Clmul.KeccakGkr.Prove.TailCallees
public import ProverX64V3Clmul.KeccakGkr.Prove.TailModel

/-!
# The model's run at a step of `Witness::prove`'s layer loop

- `Layered c pl i cl sp pf`: `i` layers of the model, from the first claim valued, give the claim `cl` and the transcript `sp`, `pf`.
  From it a caller reads what each layer needs of its claim and of the transcript (their lengths), which the loop does not know;
- `Whole`: that, and the script left to run completes the model's `prove`;
- `ScratchSized`: the sizes of the scratch's two buffers.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier LeanVM.Protocol.Compile
open ProverAsm.Statement.Transcript (observed)

@[expose] public section

variable [Kraken.Labels]

/-- **The layers run so far**: from the first claim valued and the transcript with the committed value sent, `i` layers of the
model give the claim `cl` and the transcript `sp`, `pf`. -/
inductive Layered (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim) :
    Nat → LeanVM.Protocol.Verifier.KeccakClaim → Sponge → List UInt8 → Prop
  | first : Layered c pl 0 (claim0M c) (observed (sp1 c) (cvM c)) (c.pf ++ (cvM c).toBytes)
  | next {i : Nat} {cl cl' : LeanVM.Protocol.Verifier.KeccakClaim} {sp sp' : Sponge} {pf pf' : List UInt8} (h : Layered c pl i cl sp pf)
      (hi : i < c.w.shape.depth) (hl : drive (pl c.w i cl) sp pf = some (cl', sp', pf')) : Layered c pl (i + 1) cl' sp' pf'

/-- **The sizes of the scratch's two buffers** (`Scratch::new`), in words: the table's `2 ^ (y_vars - 4)` rows of `4800` and half as
many again, the two padding rows of each slot; the table's address is a multiple of 8. -/
def ScratchSized (c : Call) (tb pb : BitVec 64 × Nat) : Prop :=
  tb.2 = 2 ^ (ptLen c - 4) * 4800 + 2 ^ (ptLen c - 4) * 4800 / 2 ∧ pb.2 = 4800 * 2 ^ segN c ∧ tb.1.toNat % 8 = 0

/-- **The model's script at step `i`**, at the claim `cl`: the layers left, then `open` of the model's `eq` and `AtInstance`, complete
the model's `prove` (`cont`); the layers run so far led here (`runs`). -/
structure Whole (c : Call)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim)
    (a : OpenMoved) (i : Nat) (cl : LeanVM.Protocol.Verifier.KeccakClaim) (sp : Sponge)
    (pf : List UInt8) : Prop where
  eq : a.eq = eqM c
  ai : a.ai = atM c
  runs : Layered c pl i cl sp pf
  cont : Cont (pl c.w) (fun cl ↦ ProverAsm.Model.KeccakGkr.«open» (shM c) c.committed cl a.eq a.ai)
    (c.w.prove pl c.committed c.output) c.sp c.pf c.w.shape.depth i cl sp pf

end

end ProverX64V3Clmul.KeccakGkr.Prove
