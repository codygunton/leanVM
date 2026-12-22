module

public import ProverX64V3Clmul.DropGlue.VecVec.Spec
public import Bridge.ProverX64V3Clmul.Code.Execute.TraceRowsRows
public import ProverAsm.Heavy

/-!
# `drop_glue::<Rows<Drow>>` meets `RowsDropSpec` (x86-64)

`core::ptr::drop_glue::<cpu::trace::Rows<Drow>>`, ingested as `Execute.TraceRowsRows`, is the code of
`drop_glue::<Vec<Vec<T>>>` (`VecVec.vv1`): a `Rows` is `{ chunks: Vec<Vec<T>>, len }` and its drop drops
the chunks alone. The assembly of `.Lfunc_begin543` keeps the `Rows` in R14 and the chunks' buffer in
RBX (`movq %rdi, %r14`, `movq 8(%rdi), %rbx`, `movq %rbx, %rdi`), reads the 24 bytes of `chunks` at `0`
(`cmpq $0, (%r14)`, `8(%rdi)`, `16(%rdi)`), and its labels are `.LBB543_2`, `_4`, `_5`, `_6`. So it is a
`VecVec.Sh` with one row (`rows`), and `VecVec.drop_spec_one` gives the contract.
-/

namespace ProverX64V3Clmul.DropGlue.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop ProverX64V3Clmul.DropGlue.VecVec
open ProverX64V3Clmul.Execute.TraceRowsRows (code entryLabel label_2 label_4 label_5 label_6)

@[expose] public section

/-- `drop_glue::<Rows<Drow>>` as a drop of one `Vec<Vec<T>>`, the `Rows` in R14 (`swap`). -/
def rows : Sh where
  K := 1
  size := 24
  code := code
  entry := entryLabel
  labs _ := (label_2, label_4, label_5, label_6)
  swap := true

end

public section

theorem rows_row0 : rows.RowChk 0 := by and_intros <;> decide +kernel
theorem rows_ends : rows.EndChk := by and_intros <;> decide +kernel

theorem rows_ok : rows.Ok where
  pos := by decide
  fits := by decide
  rows | 0, _ => rows_row0 | _ + 1, h => by change _ < 1 at h; omega
  outers _ h := by change _ < 1 at h; omega
  ends := rows_ends

/-- **`RowsDropSpec`'s condition is satisfiable**: `VecOk` holds of memory reading `0` everywhere. -/
theorem rowsOk_empty (a : BitVec 64) : VecOk (∅ : DataMem) a := vecOk_empty a

/-- **`drop_glue::<Rows<Drow>>` meets `RowsDropSpec`**, placed at `k`, using `free`'s contract with
`Sf ≤ S - 48` bytes of stack. -/
theorem rowsDrop_spec [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} (hp : Placed code k) (hdk : DfKept)
    (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : RowsDropSpec rt S :=
  drop_spec_one (sh := rows) rows_ok rfl hp hdk hfree hS

end

#guard_axioms rowsDrop_spec

end ProverX64V3Clmul.DropGlue.Rows
