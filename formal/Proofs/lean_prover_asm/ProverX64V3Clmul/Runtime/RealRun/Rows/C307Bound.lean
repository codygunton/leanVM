module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir

/-!
# C3.07:bound: 

`Deployment.C3.C307ReserveBound`. `do_reserve_and_handle`'s entry on a byte vector: the stop `entry` is the first arrival.

The variables, and how each is read from the record:

- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2 + 80` (`Sr + 80 ≤ S` with `Sr = libStackW2`, a choice)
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

/-- `S`: `Sr + 80` for `Sr = libStackW2`, the stack that `malloc` and `realloc` are given. -/
def c307S : Nat := libStackW2 + 80

def rowC307Bound : Row :=
  let c_r := symOf (ProverX64V3Clmul.Runtime.ReserveFiatShamir.code)
  let s_r := c_r
  { id := "C3.07:bound", thm := "Deployment.C3.C307ReserveBound", work := ["C3.07"]
    stops := [{ id := s_r, sym := some c_r }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Runtime.ReserveFiatShamir.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code),
      .notChecked "MallocSpec" "a contract over all states",
      .notChecked "ReallocSpec" "a contract over all states",
      atStop s_r "le" (fun _ ↦ decide (libStackW2 + 80 ≤ c307S)) argsText s!"Sr = {libStackW2}, S = {c307S}",
      dfK s_r "ReservePreFor.CallRule",
      { rspK s_r "" 8 with name := "+ the calling rule's RSP ≡ 8 (mod 16), in CallRule's docstring, not yet its text" },
      rtPreK s_r "ReservePreFor.RtPre" 0 c307S,
      rawVecK s_r "ReservePreFor.RawVecAt",
      rawVecLeK s_r "ReservePreFor.le",
      rawVecBlocksK s_r "ReservePreFor.BlocksLive" 1,
      .notChecked "ReservePreFor.forall" "vacuous: the layout arguments are not asked (layoutArgs = false)",
      rawVecDisjointK s_r "ReservePreFor.Disjoint" c307S 1,
      notOwnedK s_r "ReservePreFor.NotOwned" (fun s ↦ s.reg .rdi) 16,
      gotApartK s_r "ReservePreFor.GotApart" (fun s ↦ s.reg .rdi) 16,
      reserveLtK s_r "lt",
codeAt c_r s_r] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
