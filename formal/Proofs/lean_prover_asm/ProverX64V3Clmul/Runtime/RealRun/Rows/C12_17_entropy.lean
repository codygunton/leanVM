module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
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
- `R : Retries rt`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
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
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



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
      .notChecked "HrkLibc.errno" "a contract over all states",
      .notChecked "HrkLibc.getrandom" "a contract over all states",
      .notChecked "HrkLibc.syscall" "a contract over all states",
      .notChecked "HrkLibc.read" "a contract over all states",
      .notChecked "HrkLibc.open64" "a contract over all states",
      atStop s_f "pre.RtPre.StackOk" (fun s ↦ stackB s (libStackW2)) fun s ↦ s!"rsp {s.reg .rsp}",
      .notChecked "pre.RtPre.Inv" "open: rt.Inv σ m.dmem",
      .notChecked "pre.RtPre.LiveApart" "open: LiveApart σ m.dmem",
      .notChecked "pre.RtPre.forall" "open: ∀ (p : BitVec 64), scratchRet m S p → ¬σ.own p",
      .notChecked "pre.RtPre.GotSlots" "open: GotSlots σ m.dmem",
      .notChecked "pre.RtPre.GotOffStack" "open: GotOffStack m S",
      dfK s_f "pre.df",
      .notChecked "pre.RandomInit.RandomStatics" "open: RandomStatics m.dmem",
      .notChecked "pre.RandomInit.WordAt" "open: WordAt m.dmem ((label! hrkDeviceVtable).toBitVec + 32#64) 8 (label! hr",
      .notChecked "pre.RandomInit.WordAt#2" "open: WordAt m.dmem ((label! hrkOsTable).toBitVec + 16#64) 8 (label! hrkIsIn",
      .notChecked "pre.RandomInit.forall" "open: ∀ l ∈ hrkLibcSyms, SlotBound m l",
      .notChecked "pre.RandomInit.WeakSlot" "open: WeakSlot m \"getrandom\"",
      .notChecked "pre.RandomInit.Pairwise" "open: Pairwise (fun r r' => Apart r.1 r.2 r'.1 r'.2) hrkWrites",
      .notChecked "pre.RandomInit.forall#2" "open: ∀ w ∈ hrkWrites, ∀ r ∈ hrkReads, Apart w.1 w.2 r.1 r.2",
      .notChecked "pre.RandomInit.forall#3" "open: ∀ r ∈ hrkRegions, NoWrap r.1 r.2 ∧ ∀ i < r.2, ¬scratchRet m S (r.1 + o",
      .notChecked "pre.RandomInit.HrkImage" "open: HrkImage m",
      .notChecked "pre.forall" "open: ∀ r ∈ hrkWrites, Mapped m.dmem r.1 r.2",
{ codeAt (symOf (ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code)) s_f with name := "+ the code of placement 1 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Isa.ErrorError.code)) s_f with name := "+ the code of placement 2 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Runtime.DeviceInit.code)) s_f with name := "+ the code of placement 3 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Runtime.FileOpenC.code)) s_f with name := "+ the code of placement 4 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Runtime.IsInterrupted.code)) s_f with name := "+ the code of placement 5 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Isa.OnceCall.code)) s_f with name := "+ the code of placement 6 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
