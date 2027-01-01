module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash
public import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF
public import Bridge.ProverX64V3Clmul.Code.Keccak.LanesHashManyFromStateUninit
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# C2.04: 

`Deployment.C2.Target.leaf_hash_specIn_placed`. The entry of `LeafHasher::hash` (the confined contract).

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `km : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `kf : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `m : MachineData`: the state at the stop (`Stop.data`)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):

- claim Eventually (step0In exe rt (leafHashRd S m) (leafHashWr S m)) (RetOf (LeafHashPost S) m) { data := m, pc := label! leafHashSym }


-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

def rowC2_04 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Commit.LeafHasherHash.code)
  let s_f := c_f
  { id := "C2.04", thm := "Deployment.C2.Target.leaf_hash_specIn_placed", work := ["C2.04"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Commit.LeafHasherHash.code),
      placedPremise "Placed#2" (ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code),
      placedPremise "Placed#3" (ProverX64V3Clmul.Keccak.Keccak256KeccakF.code),
      .notChecked "le" "free: the stacks of the model (S, rt.budget): chosen, no run fixes them",
      callRuleK s_f "LeafHashPre.DataRule",
      .notChecked "+ the second part of DataRule: rt.DataOk" "free: rt.DataOk, the fixed bytes of the C library that the runtime's invariant names (rt is free)",
      libcApartK s_f fun s ↦ [(s.reg .rsp - BitVec.ofNat 64 (leafHashStack libStackW2), leafHashStack libStackW2 + 8), (s.reg .rcx, 32 * (s.reg .r8).toNat)],
      atStop s_f "LeafHashPre.StackOk" (fun s ↦ stackB s ((leafHashStack libStackW2))) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "LeafHashPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s ((leafHashStack libStackW2)) hashManyTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      leafHasherK s_f "LeafHashPre.exists",
      atStop s_f "LeafHashPre.lt" (fun s ↦ decide ((s.reg .rdx).toNat < 2 ^ 63)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "LeafHashPre.lt#2" (fun s ↦ decide (32 * (s.reg .r8).toNat < 2 ^ 63)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "LeafHashPre.BufAt" (fun s ↦ bufAtB s ((leafHashStack libStackW2)) ((s.reg .rdi)) (224)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "LeafHashPre.BufAt#2" (fun s ↦ bufAtB s ((leafHashStack libStackW2)) ((s.reg .rsi)) ((s.reg .rdx).toNat)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "LeafHashPre.BufAt#3" (fun s ↦ bufAtB s ((leafHashStack libStackW2)) ((s.reg .rcx)) ((32 * (s.reg .r8).toNat))) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "LeafHashPre.Apart" (fun s ↦ apartB ((s.reg .rcx)) ((32 * (s.reg .r8).toNat)) ((s.reg .rdi)) (224)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "LeafHashPre.Apart#2" (fun s ↦ apartB ((s.reg .rcx)) ((32 * (s.reg .r8).toNat)) ((s.reg .rsi)) ((s.reg .rdx).toNat)) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "LeafHashPre.ApartTables" (fun h s ↦ letI : Host := h; apartTablesB ((s.reg .rcx)) ((32 * (s.reg .r8).toNat)) hashManyTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      gotAtK s_f "LeafHashPre.GotAt" (leafHashStack libStackW2) (fun s ↦ [(s.reg .rcx, 32 * (s.reg .r8).toNat)]) ["memset", "memcpy"],
{ codeAt (symOf (ProverX64V3Clmul.Commit.LeafHasherHash.code)) s_f with name := "+ the code of placement 1 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code)) s_f with name := "+ the code of placement 2 in memory" },
{ codeAt (symOf (ProverX64V3Clmul.Keccak.Keccak256KeccakF.code)) s_f with name := "+ the code of placement 3 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
