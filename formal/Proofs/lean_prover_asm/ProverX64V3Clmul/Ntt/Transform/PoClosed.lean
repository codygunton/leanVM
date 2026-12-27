module

public import ProverX64V3Clmul.Ntt.GatheredRun.Closed
public import ProverX64V3Clmul.Ntt.Transform.PoGathered
import ProverAsm.Heavy

/-!
# `transform`'s first gathered pass on the pool, from the placed code

`Call.PoolAt.gathered_placed` is `Call.PoolAt.gathered` with the code below the pass's closure placed (`NumPlaced`) in
place of `LoopCalls`. A thread's stack has the runtime's budget and 2384 bytes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.GatheredRun

set_option Elab.async false

public section

/-- **`transform`'s first gathered pass on the pool**, from directive 619 to the end of the wait, from the placed code.
-/
theorem Call.PoolAt.gathered_placed [Host] {k kg kr ka kf kf' kl k0 k1 k2 kt : Nat} {c : Call} {Sc S : Nat}
    {it : BitVec 64} (P : NumPlaced kf' kl k0 k1 k2 kt) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k)
    (hkg : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code kg)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hSc : Sc + 624 ≤ c.S)
    (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (ht : c.ScratchTls it)
    (hS : S + drainFrame + 624 ≤ c.S) (hroom : c.rt.budget + 2384 ≤ S)
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) (hmsg : c.a.msgPtr ≠ 0#64) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ ev tb stream σ m,
      NttAt c.m0.dmem (reg c.m0 .rsi) ev tb c.a.N ∧ c.runInv ev tb stream s.data.dmem ∧
        c.Gathered it k S ev tb stream σ s.data.dmem m st) s :=
  Call.PoolAt.gathered hk hkg hkr hka hkf hp hit harg hSc hsh hs hin ht hS (by omega) hroom hd
    (P.loopCalls hkg (Nat.le_refl _)) hmsg hA

end

#guard_axioms Call.PoolAt.gathered_placed

end ProverX64V3Clmul.Ntt.Transform
