module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Inner
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Inner
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Prods
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Prods
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract
public meta import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Contract

/-!
# `Round::add` outside its inner loop: the walks' start states (x86-64)

- `enS` (`0`): the pushes, the frame; `srS` (`12`): the sources stored, the lengths and the sources' pairs
  checked, `memset`'s arguments; `bcS0` (`232`): the bases and the broadcast constants.
- `ohS` (`257`): the outer loop's head, a run's row bases; `olS` (`653`): its latch.
- `cbS` (`660`): the accumulators' words combined, `to_poly(eq)` by the 24 basis tables.
- `mlS` (`1011`): the eight products added into the sums, the return.

The frame is region 0 (`4736` bytes from RSP), but in `enS`, `srS` it is eight bytes longer below, for the call's
return address.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.KeccakGkr.RoundAdd

@[expose] public section

/-- `-32`. -/
abbrev maskS : Nat := 18446744073709551584

/-- RSP after the alignment and `subq $4064`. -/
def enFr : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit maskS)) (.lit 4064)

/-- At the entry: region 0 the pushes and the return address, region 1 the frame with a return slot. -/
def enS : SState := init [56, 4744] [(.rsp, .ptr 0 48)] [] [] [(enFr, 1, 680)]

/-- `S` with the words `ws` known in region `r`. -/
def withW (r : Nat) (ws : List (Nat × Nat)) (S : SState) : SState :=
  ws.foldl (fun S w ↦ S.withKnownBytes r w.1 8 (.lit w.2)) S

/-- The `Round`'s and the rows' lengths. -/
def rdLens : List (Nat × Nat) := [(40, 14400), (64, 4800)]
def rowLens : List (Nat × Nat) := [(8, 4800), (24, 4800), (40, 4800), (56, 4800)]
def srcKnown (i : Nat) : List (Nat × Nat) := (List.range 4).map fun w ↦ (8 * w, (srcWords.getD i []).getD w 0)

/-- At `12`: the frame, the `Round` (RDI), the rows' slices (RDX), the twelve constants, `memset`'s GOT
slot. -/
def srS : SState :=
  (List.range 12).foldl (fun S i ↦ withW (3 + i) (srcKnown i) S) (withW 2 rowLens (withW 1 rdLens
    ((initRo (List.range' 1 15) ([4744, 80, 64] ++ List.replicate 12 32 ++ [8])
      [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0), (.rdx, .ptr 2 0)]
      ((List.range 12).map fun i ↦ (srcLabels.getD i "", 3 + i))
      ((List.range 12).map fun i ↦ alignFact (3 + i) 32)
      [(.label ("memset" ++ "@GOTPCREL"), 15, 0)]).withKnownBytes 15 0 8 (.label "memset"))))

/-- At `232`: the frame, the field (RBX), the rows' slices (R15). -/
def bcS0 : SState :=
  initRo [1, 2] [frameLocals, 96, 64] [(.rsp, .ptr 0 0), (.rbx, .ptr 1 0), (.r15, .ptr 2 0)] [] [alignFact 0 32]

/-- At `257`: the sources' offset RCX below `385`. -/
def ohS : SState := init [frameLocals] [(.rsp, .ptr 0 0)] [] [(.reg .rcx, 385)]

/-- At `653`. -/
def olS : SState := init [frameLocals] [(.rsp, .ptr 0 0)]

/-- At `660`: the frame, the field, its tables, `eq`. -/
def cbS : SState :=
  let S := (List.range 24).foldl (fun S j ↦ S.withBound (ebI j) 766)
    (initRo [1, 2, 3] [frameLocals, 96, 147456, 24] [(.rsp, .ptr 0 0)] [] [alignFact 0 32, alignFact 0 16])
  (((S.withKnownBytes 0 24 8 (.ptr 1 0)).withKnownBytes 0 32 8 (.ptr 3 0)).withKnownBytes 1 8 8 (.ptr 2 0)).withKnownBytes
    1 16 8 (.lit 24)

/-- At `1011`: the frame, the sums (RSI), the pushes (RBP); the weight's words in the vector registers. -/
def mlS : SState :=
  { initRo [0, 2] [frameLocals, 576, 56] [(.rsp, .ptr 0 0), (.rsi, .ptr 1 0), (.rax, .lit 0), (.rbp, .ptr 2 40)] with
    vregs := [(.mm0, [.var 0, .var 1]), (.mm1, [.var 1, .var 1]), (.mm2, [.var 2]), (.mm3, [])] }

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
