module

public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Isa.ResultResult
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure0
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Shim
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
public import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
public import Bridge.ProverX64V3Clmul.Code.Runtime.CStringFromVec
public import Bridge.ProverX64V3Clmul.Code.Runtime.SpawnHooksDrop
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadNew
public import Bridge.ProverX64V3Clmul.Code.Std.ArcDropSlow
public import Bridge.ProverX64V3Clmul.Code.Std.ArcDropSlow2
public import Bridge.ProverX64V3Clmul.Code.Std.CellUnsafeCell
public import Bridge.ProverX64V3Clmul.Code.Std.GetOrInitClosure0
public import Bridge.ProverX64V3Clmul.Code.Std.LifecyclePacket
public import Bridge.ProverX64V3Clmul.Code.Std.PoisonPoisonError2
public import Bridge.ProverX64V3Clmul.Code.Std.ResultResult
public import Bridge.ProverX64V3Clmul.Code.Std.ResultResult2
public import ProverAsm.Runtime.X64.Spawn.ClaimStackOk
import ProverAsm.Heavy

namespace ProverAsm.Runtime.X64.Spawn

open Kraken.X64

@[expose] public section

/-- The code of each function of `chainTable` and `offTable` that the inventory has. -/
def chainCode : List (String × Program) := [
  (ProverX64V3Clmul.Pool.ParallelDrain.entryLabel, ProverX64V3Clmul.Pool.ParallelDrain.code),
  (ProverX64V3Clmul.Pool.Closure0Closure1Shim.entryLabel, ProverX64V3Clmul.Pool.Closure0Closure1Shim.code),
  (ProverX64V3Clmul.Pool.Closure0Closure1Closure12.entryLabel, ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code),
  (ProverX64V3Clmul.Isa.ResultResult.entryLabel, ProverX64V3Clmul.Isa.ResultResult.code),
  (ProverX64V3Clmul.Std.ArcDropSlow.entryLabel, ProverX64V3Clmul.Std.ArcDropSlow.code),
  (ProverX64V3Clmul.Runtime.CStringFromVec.entryLabel, ProverX64V3Clmul.Runtime.CStringFromVec.code),
  (ProverX64V3Clmul.Std.ResultResult.entryLabel, ProverX64V3Clmul.Std.ResultResult.code),
  (ProverX64V3Clmul.Std.CellUnsafeCell.entryLabel, ProverX64V3Clmul.Std.CellUnsafeCell.code),
  (ProverX64V3Clmul.Std.ArcDropSlow2.entryLabel, ProverX64V3Clmul.Std.ArcDropSlow2.code),
  (ProverX64V3Clmul.Std.PoisonPoisonError2.entryLabel, ProverX64V3Clmul.Std.PoisonPoisonError2.code),
  (ProverX64V3Clmul.Runtime.ThreadNew.entryLabel, ProverX64V3Clmul.Runtime.ThreadNew.code),
  (ProverX64V3Clmul.Pool.Closure0Closure1Closure0.entryLabel, ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code),
  (ProverX64V3Clmul.Runtime.SpawnHooksDrop.entryLabel, ProverX64V3Clmul.Runtime.SpawnHooksDrop.code),
  (ProverX64V3Clmul.Std.GetOrInitClosure0.entryLabel, ProverX64V3Clmul.Std.GetOrInitClosure0.code),
  (ProverX64V3Clmul.Std.LifecyclePacket.entryLabel, ProverX64V3Clmul.Std.LifecyclePacket.code),
  (ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.entryLabel, ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code),
  (ProverX64V3Clmul.Pool.TopologyTopologyClosure0.entryLabel, ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code),
  (ProverX64V3Clmul.Std.ResultResult2.entryLabel, ProverX64V3Clmul.Std.ResultResult2.code),
  (ProverX64V3Clmul.Isa.OnceCall.entryLabel, ProverX64V3Clmul.Isa.OnceCall.code)]

/-- The functions of `offTable` that the inventory has not (their callees are not checked: a premise). -/
def offOutside : List String := [
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc3vec3VecINtNtBG_5boxed3BoxDINtNtNtB4_3ops8function6FnOnceuEp6OutputuNtNtB4_6marker4SendEL_EEECs8ZKwes1zzDd_3std",
  "_RNvXNtNtCs8ZKwes1zzDd_3std6thread9functionsNtB2_10PanicGuardNtNtNtCskADBYZwJmSU_4core3ops4drop4Drop4drop",
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDINtNtNtB4_3ops8function6FnOnceuEp6OutputuNtNtB4_6marker4SendEL_EECs8ZKwes1zzDd_3std",
  "_RNvNtNtCs8ZKwes1zzDd_3std6thread7current12init_current",
  "_RNvMNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local3key4racyNtB2_7LazyKey9lazy_init",
  "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors10linux_like8register",
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtB4_6option6OptionINtNtB4_4cell4CellNtNtNtCs8ZKwes1zzDd_3std6thread9spawnhook10SpawnHooksEEEB1l_",
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueSINtNtCsgFX3jaOk65H_5alloc5boxed3BoxDINtNtNtB4_3ops8function6FnOnceuEp6OutputuNtNtB4_6marker4SendEL_EECs8ZKwes1zzDd_3std",
  "_RNCNvNtNtNtNtCs8ZKwes1zzDd_3std3sys12thread_local11destructors4list8register0Bb_",
  "_RNvMNtNtNtNtCs8ZKwes1zzDd_3std3sys4sync5mutex5futexNtB2_5Mutex14lock_contended",
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecTOhFUKCBN_EuENtNtCs8ZKwes1zzDd_3std5alloc6SystemE8grow_oneB13_",
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_11RawVecInnerNtNtCs8ZKwes1zzDd_3std5alloc6SystemE11finish_growBW_",
  "_RNvMsn_NtCsgFX3jaOk65H_5alloc4syncINtB5_3ArcNtNtNtCs8ZKwes1zzDd_3std6thread6thread5InnerNtNtBM_5alloc6SystemE9drop_slowBM_",
  "_RNvMsn_NtCsgFX3jaOk65H_5alloc4syncINtB5_3ArcNtNtNtCs8ZKwes1zzDd_3std6thread9spawnhook9SpawnHookE9drop_slowBM_",
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtNtCsgFX3jaOk65H_5alloc3vec9into_iter8IntoIterINtNtBI_5boxed3BoxDINtNtNtB4_3ops8function6FnOnceuEp6OutputuNtNtB4_6marker4SendEL_EEECs8ZKwes1zzDd_3std",
  "_RNvMs5_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_11RawVecInnerNtNtCs8ZKwes1zzDd_3std5alloc6SystemE14grow_amortizedBW_",
  "_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new9exhausted"]

/-- A function of the chain from the worker's start closure to `drain`: its frame, and each direct callee is on the chain, off it, or a
stop; `c` is at least its frame plus the chain callee's, and at `drain` at least `drain`'s own frame. -/
def chainOk (e : String × Nat) : Bool :=
  match chainCode.lookup e.1 with
  | none => false
  | some c =>
    (e.1 != drainLabel || ownFrame c ≤ e.2) &&
      (callKinds c).all fun k ↦ match k with
        | .direct g =>
          stopLabels.contains g || offTable.contains g ||
            match chainTable.find? (·.1 == g) with
            | some (_, cg) => ownFrame c + cg ≤ e.2
            | none => false
        | _ => true

/-- A function off the chain: its direct callees are off the chain too, or stops. -/
def offOk (l : String) : Bool :=
  match chainCode.lookup l with
  | none => offOutside.contains l
  | some c =>
    (callKinds c).all fun k ↦ match k with
      | .direct g => stopLabels.contains g || offTable.contains g
      | _ => true

/-- **No function between the worker's start closure and `drain` but the chain's**: each function of the chain calls only the
chain, functions that never reach `drain`, and stops; `drain` is not among those. -/
theorem chain_ok : chainTable.all chainOk = true ∧ offTable.all offOk = true ∧ offTable.contains drainLabel = false := by
  decide +kernel


end

#guard_axioms chain_ok

end ProverAsm.Runtime.X64.Spawn
