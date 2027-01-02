module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Loop
public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Alone
import ProverAsm.Heavy

/-!
# The loop that binds the challenge, whole (3499 to 4697)

`bind_tables`: `bind_loop` with the fold of a large table proved.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

/-- **The loop over the tables.** Its only ends are 4697 and a refused allocation of the slots. -/
public theorem bind_tables [Host] {c : TCall} {k ke i r Sm Sd Sr Sf : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}
    (he : Entry c) (hp : Placed tableCode k) (hpf : Placed ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code ke) (hms : SmallMsg c.rt Sm) (hSm : Sm + 3840 + 128 ≤ c.S) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hSd : foldStack c ≤ Sd)
    (hS : Sd + drainFrame + 3840 + 120 ≤ c.S) (L : LoneLib c.rt (c.sc.tbs 0)) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) (hfr : FreeSpec c.rt Sf) (hSf : Sf + 3840 + 112 ≤ c.S) (hhu : HoleUnmapped c.m0.dmem) :
    Stretch k 3499 (BindCut c r i σ' lines P d rk sp bytes pv) (At k 4697 fun m ↦ ∃ σ'' lines', BoundCut c r σ'' lines' P d rk sp bytes pv m) :=
  bind_loop he hp hms hSm (by unfold foldStack foldFrame at hSd; omega) (large_fold he hp hpf hd hSd hS hpm hSr hfr hSf hhu (fold_alone he hp hpf L hSd hhu hS))

#guard_axioms bind_tables

end ProverAsm.Bus.X64.Table.Prove.Bind
