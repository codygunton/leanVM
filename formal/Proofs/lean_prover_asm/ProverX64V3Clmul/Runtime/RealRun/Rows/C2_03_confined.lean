module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# C2.03:confined: 

`Deployment.C2.Target.hash_many_specIn`. The entry of `hash_many_from_state_uninit` (the confined contract).

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kf : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `m : MachineData`: the state at the stop (`Stop.data`)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (step0In exe rt (hashManyRd S m) (hashManyWr S m)) (RetOf (HashManyPost S) m) { data := m, pc := label! hashManySym }


-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

def rowC2_03_confined : Row :=
  let c_f := symOf (ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code)
  let s_f := c_f
  { id := "C2.03:confined", thm := "Deployment.C2.Target.hash_many_specIn", work := ["C2.03"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Keccak.Keccak256KeccakF.code),
      .notChecked "le" "free: the stacks of the model (S, rt.budget): chosen, no run fixes them",
      callRuleK s_f "HashManyPre.DataRule",
      .notChecked "+ the second part of DataRule: rt.DataOk" "free: rt.DataOk, the fixed bytes of the C library that the runtime's invariant names (rt is free)",
      atStop s_f "HashManyPre.StackOk" (fun s ↦ stackB s ((hashManyStack libStackW2))) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "HashManyPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s ((hashManyStack libStackW2)) hashManyTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "HashManyPre.eq_hMod" (fun s ↦ decide ((s.reg .r9).toNat % 32 = 0)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "HashManyPre.lt" (fun s ↦ decide ((s.reg .r9).toNat < 2 ^ 63)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "HashManyPre.toNat" (fun s ↦ decide ((s.reg .rsi).toNat = (s.reg .r9).toNat / 32 * (s.reg .rdx).toNat)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "HashManyPre.BufAt" (fun s ↦ bufAtB s ((hashManyStack libStackW2)) ((s.reg .rdi)) ((s.reg .rsi).toNat)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "HashManyPre.BufAt#2" (fun s ↦ bufAtB s ((hashManyStack libStackW2)) ((s.reg .rcx)) (200)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "HashManyPre.BufAt#3" (fun s ↦ bufAtB s ((hashManyStack libStackW2)) ((s.reg .r8)) ((s.reg .r9).toNat)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "HashManyPre.Apart" (fun s ↦ apartB ((s.reg .r8)) ((s.reg .r9).toNat) ((s.reg .rdi)) ((s.reg .rsi).toNat)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "HashManyPre.Apart#2" (fun s ↦ apartB ((s.reg .r8)) ((s.reg .r9).toNat) ((s.reg .rcx)) (200)) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "HashManyPre.ApartTables" (fun h s ↦ letI : Host := h; apartTablesB ((s.reg .r8)) ((s.reg .r9).toNat) hashManyTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      gotAtK s_f "HashManyPre.GotAt" ((hashManyStack libStackW2)) (fun s ↦ [((s.reg .r8), (s.reg .r9).toNat)]) ["memcpy"],
{ codeAt (symOf (ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code)) s_f with name := "+ the code of placement 1 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Keccak.Keccak256KeccakF.code)) s_f with name := "+ the code of placement 2 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
