module

public import ProverX64V3Clmul.Execute.ExecOnce.DispInit
public import ProverX64V3Clmul.Runtime.DispKit.TopoInit
public meta import ProverX64V3Clmul.Execute.ExecOnce.Disp
public meta import ProverX64V3Clmul.Runtime.DispKit.TopoInit

/-!
# `execute_once` (x86-64): the head of `Plan::new`'s dispatch with `TOPOLOGY` not initialized

`Plan::new`'s dispatch is the first code of a process that reads `TOPOLOGY`: `start` reaches neither
`OnceLock<Topology>::initialize` nor `POOL`'s setup before it calls `execute_with`. On the first call of a process the test
of `TOPOLOGY`'s `Once` word (249) goes to the slow path (3066): the initializer's call (3067, back at 3068) and the jump to
the test's join (252, `.LBB475_37`).

- `Disp.dTopo`, `Disp.dTopoC`, `Disp.dTopoB`, `Disp.dRest`: the walks from the head to the slow path, to the call, from its
  return to the join, and from the join to the inline path or `POOL`'s test, with their checks;
- `eo_topo`: from `tlsC` to a stop or the ends of the path with `TOPOLOGY` initialized (`AtInlU`, `AtPoolU`), against the
  head's data after the initializer (`TopoHead`), where `TOPOLOGY` holds the `T` threads that it detected.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoH eoRs lvOf dCuts)

set_option Elab.async false

namespace Disp

@[expose] public section

/-- The registers the walks through the initializer keep: those the head's walk names, and R15 (the
events' count), which the task test after the join reads. -/
def topoKr : List Reg64 := [.rbx, .rbp, .r13, .r14, .r15]

/-- Fewer than two threads, as `eoH` tests it (`HeadCode.cT`): `TOPOLOGY`'s counts sum below `2`. -/
def cT : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))

sym_walk dTopo := run code jt [3060, 3066, 252] 244 eoK.headS
sym_walk dTopoC := run code jt [252] 3066 (callS 2912)
sym_walk dTopoB := run code jt [252] 3068 (callS 2912)
sym_walk dRest := run code jt (dCuts [371, 259]) 252 (restS eoK)

end

public section

/-- The head: to the slow path, or a leaf that `IN_TASK` clear or `TOPOLOGY` not initialized refutes. -/
theorem ok_dTopo : leavesOk (topoGood eoK topoKr 3066) topoBad
    (lvOf (run code jt [3060, 3066, 252] 244 eoK.headS)) = true := by
  rw [dTopo]; decide +kernel

/-- The slow path: the initializer's call. -/
theorem ok_dTopoC : coldOk topologyInitLabel topoKr 3068
    (lvOf (run code jt [252] 3066 (callS 2912))) = true := by
  rw [dTopoC]; decide +kernel

/-- The initializer's return: the jump to the join. -/
theorem ok_dTopoB : jmpOk 252 topoKr (lvOf (run code jt [252] 3068 (callS 2912))) = true := by
  rw [dTopoB]; decide +kernel

/-- The rest of the head from the join: `eoH`'s tests. -/
theorem ok_dRest : leavesOk (restGood eoK topoKr 259 cN cT) []
    (lvOf (run code jt (dCuts [371, 259]) 252 (restS eoK))) = true := by
  rw [dRest]; decide +kernel

theorem ok_topoKr : topoKrOk eoK eoRs topoKr = true := by decide

end

end Disp

@[expose] public section

/-- The pool's parameters with the `T` threads the initializer detected. -/
abbrev withT (X : DispPool) (T : Nat) : DispPool := { X with T := T }

end

public section

variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat}

/-- **`Plan::new`'s dispatch's head from `tlsC` with `TOPOLOGY` not initialized**: through the
initializer, to a stop in `Stp` or, against the head's data `d1` after it (`TopoHead`, `T` threads
detected), the inline path's head or `POOL`'s test (259), as `head_stepU` reaches them with `TOPOLOGY`
initialized. -/
theorem eo_topo (hp : Placed code k) (he2 : Entry2 c nc hs ctrl N) {tb : BitVec 64} {X : DispPool}
    (hit : TlsIt X tb) {Stp : MachineState → Prop} {St : Nat} (hSt : St + 8 ≤ c.S)
    {Rd : RtState → MachineData → Prop} {G : BitVec 64 → Prop} (hinit : TopoInitIn Stp rt St Rd G)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    {σc : RtState} {line : BitVec 64 × Nat} (hT : HeadInvT eoK (eoCtx rt c X) σc line G st.data)
    (hRd : ∀ m : MachineData, Kept st.data.dmem m.dmem →
      SameOutside st.data.dmem m.dmem (fun q ↦ eoK.Stk (eoCtx rt c X) q ∨ q = X.it) →
      rspOf m = (eoCtx rt c X).base + 8#64 → Rd σc m) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ σ1 T d1,
      TopoHead eoK (eoCtx rt c X) σc line G st.data σ1 T d1 ∧
      (AtInlU eoK k (eoCtx rt c (withT X T)) eoRs d1 st' ∨
        AtPoolU eoK eoRs k (eoCtx rt c (withT X T)) 259 ((hs.length + 1023) / 1024) d1 st')) st := by
  obtain ⟨r1, r2, -, -, r5, -, -, r8⟩ := eo_headRegs he2 hit hA rfl rfl fun _ _ => rfl
  exact topo_step eoH hp (lA := lvOf (run code jt [3060, 3066, 252] 244 eoK.headS))
    (lB := lvOf (run code jt [252] 3066 (callS 2912)))
    (lC := lvOf (run code jt [252] 3068 (callS 2912)))
    (lD := lvOf (run code jt (dCuts [371, 259]) 252 (restS eoK)))
    (Disp.dTopo.trans (by rw [Disp.dTopo]; rfl)) Disp.ok_dTopo
    (Disp.dTopoC.trans (by rw [Disp.dTopoC]; rfl)) Disp.ok_dTopoC
    (Disp.dTopoB.trans (by rw [Disp.dTopoB]; rfl)) Disp.ok_dTopoB
    (Disp.dRest.trans (by rw [Disp.dRest]; rfl)) Disp.ok_dRest
    Disp.ok_topoKr eoD.okSl eoD.okHs hSt hinit
    (fun env henv => by
      show CmpOp.apply .ult .W64 (env.regs .r15) (BitVec.ofNat 64 1025) = _
      rw [henv .r15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))]
      exact r8 Disp.cN rfl)
    hT ⟨hA.pc, r1, r2, r5⟩ hRd

end

#guard_axioms eo_topo

end ProverX64V3Clmul.Execute.ExecOnce
