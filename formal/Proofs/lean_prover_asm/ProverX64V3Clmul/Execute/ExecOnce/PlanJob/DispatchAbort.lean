module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceCallees
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Join
public import ProverX64V3Clmul.Execute.ExecOnce.SeedStops
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# `Plan::new`'s dispatch does not stop at `resume_unwind` (x86-64)

The claims stop only at a failed allocation (`once_claim`), and that set of stops may be a dispatch's (`allocAbort_ok`).

- `plan_ready_abort`: with the runtime set up, on the caller's thread or through the pool: 381, or a failed allocation.
- `plan_381_abort`: with the setups, from 244. The other stops are inside a setup.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Topo
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement.Commit.X64 (Scratches)
open ProverX64V3Clmul.DispKit (SetupStopIn)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Runtime (AllocAbort)

public section

variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat} {tb cell : BitVec 64} {off T n Sd : Nat}
  {σs : RtState} {ms : MachineData} {r r1 : RtState} {H H1 M Hq : BitVec 64 → Prop} {g : Nat → BitVec 64} {st s : MachineState} {d1 : MachineData} {t : Option GPowHdr}
  {p wp : BitVec 64} {sc : Scratches} {bl : List Region} {R : BitVec 64 → Prop}

/-- **The dispatch with the runtime set up** (371 or the lock, to 381) stops only at a failed allocation. `hs1`: the two places where `plan_enter` ends. -/
theorem plan_ready_abort (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hS : 8 ≤ c.S) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (E : Entered rt c tb off (readyVocab tb cell off σs ms) r H st.data r1 H1 d1 T)
    (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data)
    (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N)) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c)
    (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget + 656 ≤ Sd) (hd : DrainSpecMachine rt Sd cell off) (hL : LoneLib rt tb) (hcode : OnceCode)
    (hs1 : (s.pc = Host.addrOf (k + 371) ∧ HeadS c tb d1 s.data) ∨
      ∃ p wp sc M t, AtLock k c tb cell off σs ms ((hs.length + 1023) / 1024) T r1 H1 d1 p wp sc M t s) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocAbort st' ∨
      At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st') s :=
  plan_ready hp' he he2 hS hA R0 E hHq hrt hk hH hM hG hro hvt hSd (by omega) allocAbort_ok hd hL (once_claim hcode hbud fun _ h ↦ h) hs1

/-- **`Plan::new`'s dispatch** (244 to 381) ends at 381 or at one of these stops of its run: a failed allocation, or a stop inside one of the two setups. The claims add no
`resume_unwind`. -/
theorem plan_381_abort (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data)
    (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N)) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c)
    (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget + 656 ≤ Sd) (hd : DrainSpecMachine rt Sd cell off) (hL : LoneLib rt tb) (hcode : OnceCode) :
    Eventually (step1 Host.exe) (fun st' ↦ At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st' ∨ AllocAbort st' ∨
      SetupStopIn rt tb off st st') st :=
  abort_stops fun _ hset ha ↦ plan_381 hp' he he2 hvn hdk hset ha hSt hSp htopo hpool hA R0 hHq hrt hk hH hM hG hro hvt hSd (by omega) allocAbort_ok hd hL
    (once_claim hcode hbud fun _ h ↦ h)

end

#guard_axioms plan_ready_abort
#guard_axioms plan_381_abort

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
