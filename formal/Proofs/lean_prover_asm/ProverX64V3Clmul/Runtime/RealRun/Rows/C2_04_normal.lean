module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Commit.LeafHasherHash
public import Bridge.ProverAsm.Statement.Keccak.Contracts

/-!
# C2.04:normal: 

`Deployment.C2.Target.leaf_hash_correct`. The entry of `LeafHasher::hash` (the normal-return contract).

The variables, and how each is read from the record:

- `k : Nat`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`
- `S : Nat`: the stack of `RtPre`: `libStackW2` (the row has no other value)

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Keccak

@[expose] public section

def rowC2_04_normal : Row :=
  let c_f := symOf (ProverX64V3Clmul.Commit.LeafHasherHash.code)
  let s_f := c_f
  { id := "C2.04:normal", thm := "Deployment.C2.Target.leaf_hash_correct", work := ["C2.04"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Commit.LeafHasherHash.code),
      .notChecked "LeafHashCallees.HashManySpec" "a contract over all states",
      .notChecked "LeafHashCallees.MemsetSpec" "a contract over all states",
      .notChecked "LeafHashCallees.MemcpySpec" "a contract over all states",
      callRuleK s_f "pre.LeafHashPre.DataRule.CallRule",
      .notChecked "pre.LeafHashPre.DataRule.DataOk" "free: rt.DataOk, the fixed bytes of the C library that the runtime's invariant names (rt is free)",
      libcApartK s_f fun s ↦ [(s.reg .rsp - BitVec.ofNat 64 (leafHashStack libStackW2), leafHashStack libStackW2 + 8), (s.reg .rcx, 32 * (s.reg .r8).toNat)],
      atStop s_f "pre.LeafHashPre.StackOk" (fun s ↦ stackB s ((leafHashStack libStackW2))) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "pre.LeafHashPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s ((leafHashStack libStackW2)) hashManyTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      leafHasherK s_f "pre.LeafHashPre.exists",
      atStop s_f "pre.LeafHashPre.lt" (fun s ↦ decide ((s.reg .rdx).toNat < 2 ^ 63)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.LeafHashPre.lt#2" (fun s ↦ decide (32 * (s.reg .r8).toNat < 2 ^ 63)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.LeafHashPre.BufAt" (fun s ↦ bufAtB s ((leafHashStack libStackW2)) ((s.reg .rdi)) (224)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.LeafHashPre.BufAt#2" (fun s ↦ bufAtB s ((leafHashStack libStackW2)) ((s.reg .rsi)) ((s.reg .rdx).toNat)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.LeafHashPre.BufAt#3" (fun s ↦ bufAtB s ((leafHashStack libStackW2)) ((s.reg .rcx)) ((32 * (s.reg .r8).toNat))) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.LeafHashPre.Apart" (fun s ↦ apartB ((s.reg .rcx)) ((32 * (s.reg .r8).toNat)) ((s.reg .rdi)) (224)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.LeafHashPre.Apart#2" (fun s ↦ apartB ((s.reg .rcx)) ((32 * (s.reg .r8).toNat)) ((s.reg .rsi)) ((s.reg .rdx).toNat)) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "pre.LeafHashPre.ApartTables" (fun h s ↦ letI : Host := h; apartTablesB ((s.reg .rcx)) ((32 * (s.reg .r8).toNat)) hashManyTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      gotAtK s_f "pre.LeafHashPre.GotAt" ((leafHashStack libStackW2)) (fun s ↦ [((s.reg .rcx), 32 * (s.reg .r8).toNat)]) ["memset", "memcpy"],
{ codeAt (symOf (ProverX64V3Clmul.Commit.LeafHasherHash.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
