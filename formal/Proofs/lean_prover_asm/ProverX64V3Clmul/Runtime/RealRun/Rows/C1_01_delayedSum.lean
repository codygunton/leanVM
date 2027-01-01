module

public import ProverX64V3Clmul.Runtime.RealRun.RowLoop
public import ProverAsm.Contract.Commit.MleEvalPar
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval

/-!
# C1.01:delayedSum

`Deployment.C1.Target.delayedSum`: `dot_step` and `row_end`, the two turns of `mle_eval`'s row loop that sum without reducing and then reduce (`MleEval/RowLoop.lean`). From the loop's entry `m1` with `RowPre`, a state `DotAt h c`
goes to `DotAt h (c + 1)` or `AtFold h`, and a state `AtFold h` to `AtL21 (h + 1)` or `AtL24`. The row checks the premises on the states of the loop.

**The stops** (the checks are in `RowLoop.lean`); from `m1` on to the last of them the other threads stand still (`alone`), as another worker may be in its own call of `mle_eval`, and the contract is of one thread's steps:

- `m1`: the first arrival at directive 85 of `mle_eval` (`L21`, row 0): the loop's entry.
- `dot`: the second arrival at directive 92 after `m1`, on the same thread: a `DotAt h c` state.
- `fold`: the first arrival at directive 129 after `m1`, on the same thread: `AtFold 0`.
- `next`: the second one, `AtFold 1` if the call has two rows or more. **With one row (`R = 1`, as in the trace `plain`) it is an arrival of the next call of `mle_eval`**, whose `X` is another one, and the row does
  not take it as a state of this loop.

The variables:

- `k : ℕ`: where `mle_eval` is placed (the host's); the row prints it.
- `X : RowCtx`: read from the registers at `m1` (`rowCtxOf`): `buf = rax`, `tp = r12`, `wp = rsi - 160`, `P = r14`, `W8 = rdx / 64`, `R = r15 / r14`.
- `m1`: the state at `m1`. `h`, `c`: read from the registers at the arrival: `h = rcx`, `c = r10 / 64`. `st`: the state at the arrival, without
  the kernel's own writes since `m1` (`Rseq.lean`): in the trace `recursion` the kernel moves the thread to another processor between `m1` and `fold`.

What the theorem claims: the two conclusions `Eventually …` are in the theorem; they are not checked.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Commit.MleEvalPar

@[expose] public section

/-- How the later stops are recorded, for the answer. -/
def still : String := "recorded with the other threads standing still from m1 on (alone)"

/-- A check on two stops: the entry `a` and a later one `b`, where the kernel's own writes between them are no failure (`Stop.offRseq`). -/
def at2 (name a b : String) (f : Host → Stop → Stop → Bool) (values : Host → Stop → Stop → String) : Premise :=
  { name, stops := [a, b], check := fun c ↦ c.at a fun s1 ↦ c.at b fun s ↦ c.onHost fun h ↦
      s.offRseq s1 fun s ↦ if f h s1 s then (.holds, still) else (.fails (values h s1 s), still) }

/-- The registers of the loop, for the failure text. -/
def rowRegs (s : Stop) : String :=
  s!"rax {s.reg .rax} rcx {s.reg .rcx} rdx {s.reg .rdx} rsi {s.reg .rsi} r8 {s.reg .r8} r9 {s.reg .r9} r10 {s.reg .r10} r12 {s.reg .r12} r14 {s.reg .r14} r15 {s.reg .r15}"

def rowC1_01_delayedSum : Row :=
  let code := ProverX64V3Clmul.Field.MultilinearMleEval.code
  let m1 := s!"{mleEvalLabel}@85"; let dot := s!"{mleEvalLabel}@92=<{m1}"; let fold := s!"{mleEvalLabel}@129=<{m1}"
  let next := s!"{mleEvalLabel}@129:2=<{m1}"
  let pre := fun (k : String) ↦ atStop m1 k rowPreB rowRegs
  { id := "C1.01:delayedSum"
    thm := "Deployment.C1.Target.delayedSum"
    work := ["C1.01:delayedSum"]
    stops := [{ id := m1, sym := some mleEvalLabel, directive := some 85 },
      { id := dot, sym := some mleEvalLabel, directive := some 92, nth := 2, after := some m1, sameThread := true, alone := true },
      { id := fold, sym := some mleEvalLabel, directive := some 129, after := some m1, sameThread := true, alone := true },
      { id := next, sym := some mleEvalLabel, directive := some 129, nth := 2, after := some m1, sameThread := true, alone := true }]
    premises := [
      placedAt "c1:Placed" m1 code,
      pre "c1:RowPre",
      at2 "c1:DotAt" m1 dot (fun h s1 s ↦ letI : Host := h
        match placeOf code with
        | some k => fits s1.dataRegions && dotAtB s1 s k
        | none => false) (fun h s1 s ↦ letI : Host := h; match placeOf code with | some k => rowWhy s1 s k true | none => "not placed"),
      placedAt "c2:Placed" m1 code,
      pre "c2:RowPre",
      { name := "c2:AtFold", stops := [m1, fold, next]
        check := fun c ↦ c.at m1 fun s1 ↦ c.at fold fun s ↦ c.at next fun s' ↦ c.onHost fun h ↦ letI : Host := h
          let answer := fun (ss : List Stop) ↦ match placeOf code with
            | some k => match ss.find? fun s ↦ !(fits s1.dataRegions && atFoldB s1 s k) with
              | some s => ((.fails (rowWhy s1 s k false), still) : Verdict × String)
              | none => (.holds, s!"the rows {ss.map fun s ↦ (s.reg .rcx).toNat} of {(rowCtxOf s1).R}; {still}")
            | none => (.fails "not placed", "")
          s.offRseq s1 fun s ↦ if 2 ≤ (rowCtxOf s1).R then s'.offRseq s1 fun s' ↦ answer [s, s'] else answer [s] }] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
