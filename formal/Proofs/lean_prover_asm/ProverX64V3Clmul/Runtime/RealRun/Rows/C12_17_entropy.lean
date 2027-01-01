module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverAsm.Runtime.X64.Hrk.Contract
public import ProverX64V3Clmul.Runtime.RealRun.Rows.C12
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Isa.ErrorError
public import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Bridge.ProverX64V3Clmul.Code.Runtime.DeviceInit
public import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
public import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted

/-!
# C12.17:entropy: 

`Deployment.C12.Target.entropyReturnFrame`. The entry of `hashmap_random_keys`.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `S0 : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `e : BitVec 64`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `V : Seen`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kn : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kd : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `ko : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `ki : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kc : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `r : ℕ → MachineState`: the execution, a ghost: the record has one of its states, `m`
- `p : ℕ`: the place of the stop in `r`: not counted in the record
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `m : MachineData`: the state at the stop

What the theorem claims: at some place `j ≥ p` the call has returned (`BackFrom`, `LeafPost`), or the execution is at one of three named ends (`EntropyAt`, `EntropyEndless`, `EntropyBlocked`). No premise is in it.

-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC12_17_entropy : Row :=
  let c_f := symOf (ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code)
  let s_f := c_f
  { id := "C12.17:entropy", thm := "Deployment.C12.Target.entropyReturnFrame", work := ["C12.17"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      .notChecked "le" "free: the stacks of the model (S, S0): chosen, no run fixes them",
      placedPremise "Placed" (ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Isa.ErrorError.code),
      placedPremise "Placed#3" (ProverX64V3Clmul.Runtime.DeviceInit.code),
      placedPremise "Placed#4" (ProverX64V3Clmul.Runtime.FileOpenC.code),
      placedPremise "Placed#5" (ProverX64V3Clmul.Runtime.IsInterrupted.code),
      placedPremise "Placed#6" (ProverX64V3Clmul.Isa.OnceCall.code),
      .notChecked "Trace" "free: r, the execution: a record has states of one run, not all of it",
      .notChecked "HrkCallsOn.errno" "a contract over all states",
      .notChecked "HrkCallsOn.getrandom" "free: r and V: a contract for each call in the execution",
      .notChecked "HrkCallsOn.syscall" "free: r and V: a contract for each call in the execution",
      .notChecked "HrkCallsOn.read" "free: r and V: a contract for each call in the execution",
      .notChecked "HrkCallsOn.open64" "free: r and V: a contract for each call in the execution",
      .notChecked "eq_r" "free: r and p: the stop is the function's entry, so m is a state of the run at this place",
      rtPreOne s_f "LeafPre.RtPre",
      dfK s_f "LeafPre.df",
      .notChecked "LeafPre.RandomInit" "open: RandomInit S σ m, the statics, slots and constants that the function reads",
      .notChecked "LeafPre.forall" "open: ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2",
      atHost s_f "PathMaskAt" (fun h s ↦ letI : Host := h; bytesB s (Kraken.label! ".LCPI1124_0").toBitVec ProverAsm.Runtime.Hrk.pathMask) (fun _ _ ↦ "the 16 bytes at .LCPI1124_0"),
{ codeAt (symOf (ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code)) s_f with name := "+ the code of placement 1 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Isa.ErrorError.code)) s_f with name := "+ the code of placement 2 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Runtime.DeviceInit.code)) s_f with name := "+ the code of placement 3 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Runtime.FileOpenC.code)) s_f with name := "+ the code of placement 4 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Runtime.IsInterrupted.code)) s_f with name := "+ the code of placement 5 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Isa.OnceCall.code)) s_f with name := "+ the code of placement 6 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
