module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Join
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.ReadyEnter
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch, the setups' stops only for a run that starts with no pool

**`plan_381_start_of`**: with `PoolOf W`, from 244 to 381.

**`plan_381_start`**: `plan_381` with `StartStops`: `plan_enter_start`, then `plan_ready`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region)
open ProverX64V3Clmul.DispKit (PoolEndsOf)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK)
open ProverAsm.Model.Execute (RHint)

public section

variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat} {tb cell : BitVec 64} {off Sd : Nat}
  {σs : RtState} {ms : MachineData} {r : RtState} {H Hq : BitVec 64 → Prop} {g : Nat → BitVec 64} {st : MachineState} {bl : List Region} {R : BitVec 64 → Prop}

/-- **`plan_381_start_at` with the address of the pool**: the pool at 381 is in `W`, if so is the one at 244, if there is one (`hW`: and a new one). -/
theorem plan_381_start_of {W : BitVec 64 → Prop} {Stp : MachineState → Prop} (hW : PoolUninit ms.dmem → PoolEndsOf W Stp rt tb off) (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    {Al Cs : MachineState → Prop} {w : DataMem} (hset : StartStopsAt Al Stp rt tb off ms w) (hw : TopoCold st.data.dmem → TopoCold w) (hcs : ∀ st, Cs st → Stp st)
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data)
    (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N)) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c)
    (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk Cs) (hd : DrainSpecMachine rt Sd cell off)
    (hL : LoneLib rt tb) (hcl : ∀ tb', ClosFns rt Sd tb' Cs) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st' ∧ (PoolOf W st.data.dmem → PoolOf W st'.data.dmem)) st := by
  refine (plan_enter_start_of hW hset hw hp' he he2 hvn hdk hSt hSp htopo hpool hA R0).bind fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨r1, H1, d1, T, E, go, h1⟩
  · exact .done _ (.inl h1)
  · exact (plan_ready_pool hp' he he2 (by omega) hA R0 E hHq hrt hk hH hM hG hro hvt hSd hbud hst hd hL hcl h1).mono fun _ h ↦ h.imp (hcs _) fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ (go h).step h2⟩

/-- **`plan_381_start` for the stops of a call in the memory `w`** (`StartStopsAt`; `hw` as in `plan_enter_start_at`). -/
theorem plan_381_start_at (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    {Al Stp Cs : MachineState → Prop} {w : DataMem} (hset : StartStopsAt Al Stp rt tb off ms w) (hw : TopoCold st.data.dmem → TopoCold w) (hcs : ∀ st, Cs st → Stp st)
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data)
    (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N)) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c)
    (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk Cs) (hd : DrainSpecMachine rt Sd cell off)
    (hL : LoneLib rt tb) (hcl : ∀ tb', ClosFns rt Sd tb' Cs) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st') st :=
  (plan_381_start_of (W := fun _ ↦ True) (fun hu ↦ ⟨fun hS hs hc ↦ ((hset.pool hu).run hS hs hc).of_true⟩) hp' he he2 hvn hdk hset hw hcs hSt hSp htopo hpool hA R0 hHq hrt hk hH hM hG hro hvt hSd hbud hst hd hL hcl).mono fun _ h ↦ h.imp_right And.left

/-- **`Plan::new`'s dispatch** (244 to 381): a stop of a claim, or of a setup if the run started with no pool. -/
theorem plan_381_start (hp' : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hvn : NoWrap (addrOf eoK.vt) (vtableCall + 8)) {St Sp : Nat} (hdk : ProverX64V3Clmul.DispKit.SetupsDf rt St Sp tb off)
    {Al Stp Cs : MachineState → Prop} (hset : StartStops Al Stp rt tb off ms) (hcs : ∀ st, Cs st → Stp st)
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (R0 : RealAt rt c tb off (readyVocab tb cell off σs ms).Sh r H st.data.dmem) (hHq : ∀ q, H q → Hq q) (hrt : c.fr.RtNow (plainView r Hq) (eoBlks g hs bl) st.data) (hk : c.fr.Keeps st.data)
    (hH : EoHints c nc hs ctrl N (hintPtr c ctrl N)) (hM : HintMapAt R c.m0.dmem c.prog hs ctrl N) (hG : EoGot c nc hs (hintPtr c ctrl N)) (hro : EoPlanRo c)
    (hvt : EoVt c) (hSd : Sd + drainFrame ≤ c.S) (hbud : rt.budget ≤ Sd + drainFrame) (hst : StopsOk Cs) (hd : DrainSpecMachine rt Sd cell off)
    (hL : LoneLib rt tb) (hcl : ∀ tb', ClosFns rt Sd tb' Cs) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      At381 k rt c tb off (readyVocab tb cell off σs ms) (eoPlan c g hs.length) (eoLists nc hs) R r H st.data st') st :=
  plan_381_start_at hp' he he2 hvn hdk (hset.atMem _) id hcs hSt hSp htopo hpool hA R0 hHq hrt hk hH hM hG hro hvt hSd hbud hst hd hL hcl

end

#guard_axioms plan_381_start_of
#guard_axioms plan_381_start

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
