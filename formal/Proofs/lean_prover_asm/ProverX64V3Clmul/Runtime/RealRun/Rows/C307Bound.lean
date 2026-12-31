module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir

/-!
# C307Bound

`Deployment.C3.C307ReserveBound`. `do_reserve_and_handle`'s entry on a byte vector: the stop `entry` is the first arrival.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kf : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `Sr : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `h : VecHdr`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `m : MachineData`: the state at the stop (`Stop.data`)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (step1 exe) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ReservePostFor 1 1 rt S σ h m st.data ∨ AllocStop st) { data := m, pc := label! reserveSym }

`h`: the vector's header read from the memory at RDI (`rawVecAtB`, not written yet).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

def rowC307Bound : Row :=
  let c_r := symOf (ProverX64V3Clmul.Runtime.ReserveFiatShamir.code)
  let s_r := c_r
  { id := "C307Bound", thm := "Deployment.C3.C307ReserveBound", work := ["C3.07"]
    stops := [{ id := s_r, sym := some c_r }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Runtime.ReserveFiatShamir.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code),
      .notChecked "MallocSpec" "a contract over all states",
      .notChecked "ReallocSpec" "a contract over all states",
      .notChecked "le" "Sr is a stack size of the model: chosen by the row",
      dfK s_r "ReservePreFor.df",
      rtPreK s_r "ReservePreFor.RtPre",
      .notChecked "ReservePreFor.RawVecAt" "no check yet: RawVecAt m.dmem (reg m rdi) h",
      .notChecked "ReservePreFor.le" "no check yet: (reg m rsi).toNat ≤ h.cap.toNat",
      .notChecked "ReservePreFor.BlocksLive" "no check yet: BlocksLive σ m.dmem (h.block 1)",
      .notChecked "ReservePreFor.forall" "vacuous: the layout arguments are not asked (layoutArgs = false)",
      .notChecked "ReservePreFor.Disjoint" "no check yet: Disjoint ((reg m rdi, 16) :: stackRegion m S :: h.block 1)",
      notOwnedK s_r "ReservePreFor.NotOwned" (fun s ↦ s.reg .rdi) 16,
      gotApartK s_r "ReservePreFor.GotApart" (fun s ↦ s.reg .rdi) 16,
      .notChecked "lt" "no check yet: max 8 (max (2 * h.cap.toNat) ((reg m rsi).toNat + (reg m rdx).toNat)) ",
codeAt c_r s_r] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
