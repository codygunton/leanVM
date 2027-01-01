module

public import ProverX64V3Clmul.Runtime.RealRun.RowKit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Port
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Standard
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# C4.01: 

`Deployment.C4.Target.C401`. The entry of `AdditiveNttF64::standard`.

The variables, and how each is read from the record:

- `k : ℕ`: the directive where the code is placed on the record's host (`placeOf`)
- `rt : Runtime`: the model's runtime: no value; `rt.Inv` is a free predicate
- `S : ℕ`: the stack of `RtPre`: `libStackW2` (the row has no other value)
- `Sc : ℕ`: a stack size of the model: chosen by the row, not read from the record
- `σ : RtState`: the runtime's state at the stop, as `Stop.σ` chooses it (`rtPreB` prints it)
- `dim : ℕ`: a ghost of the theorem: no value chosen by the row; its premises are `not checked`

What the theorem claims; look for a premise that hides in it (an existence, a disjunction):



-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

def rowC4_01 : Row :=
  let c_f := symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code)
  let s_f := c_f
  { id := "C4.01", thm := "Deployment.C4.Target.C401", work := ["C4.01"]
    stops := [{ id := s_f, sym := some c_f }]
    premises := [
      placedPremise "Placed" (ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code),
      .notChecked "le" "free: the stacks of the model (S, Sc): chosen, no run fixes them",
      .notChecked "le#2" "free: the stacks of the model (Sc, invStack): chosen, no run fixes them",
      .notChecked "MallocSpec" "a contract over all states",
      .notChecked "MemcpySpec" "a contract over all states",
      .notChecked "MemsetSpec" "a contract over all states",
      .notChecked "Spec" "a contract over all states",
      .notChecked "FreeSpec" "a contract over all states",
      dfK s_f "pre.StandardPre.df",
      atStop s_f "pre.StandardPre.eq_hMod" (fun s ↦ decide ((s.reg .rsp).toNat % 16 = 8)) fun s ↦ s!"rsp {s.reg .rsp}",
      rtPreK s_f "pre.StandardPre.RtPre",
      atStop s_f "pre.StandardPre.Mapped" (fun s ↦ mappedAtB s ((s.reg .rdi)) (nttBytes)) fun s ↦ s!"rsp {s.reg .rsp}",
      atHost s_f "pre.StandardPre.TablesAt" (fun h s ↦ letI : Host := h; tablesAtB s (libStackW2) standardTables) fun _ s ↦ s!"rsp {s.reg .rsp}",
      regionsRoK s_f "pre.StandardPre.RegionsRo" (libStackW2) (fun _ s ↦ [(s.reg .rdi, nttBytes)]) (fun h _ ↦ letI : Host := h; tableRegions standardTables),
      atStop s_f "pre.StandardPre.toNat" (fun _ ↦ true) (fun s ↦ s!"rsp {s.reg .rsp}") "chosen: dim := (reg m rsi).toNat",
      atStop s_f "pre.StandardPre.le" (fun s ↦ decide (1 ≤ (s.reg .rsi).toNat)) fun s ↦ s!"rsp {s.reg .rsp}",
      atStop s_f "pre.StandardPre.le#2" (fun s ↦ decide ((s.reg .rsi).toNat ≤ 63)) fun s ↦ s!"rsp {s.reg .rsp}",
{ codeAt (symOf (ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code)) s_f with name := "+ the code of placement 1 in memory" }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
