module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds.Cuts
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the rounds: the walks

- `wP` (5769 to the loop's head 5836): the lanes from `848(%rsp)` to `headL`, their parities in
  `headP`, the counter `8`;
- `wA` (5836 to 6027): the first round of an iteration, from `headL`, `headP` and the round
  constant at region 1's `0` to `midL`, `midP`;
- `wB` (6027): the second, with the round constant at region 1's `8`, to `headL`, `headP`, the
  counter `16` more; back to 5836 while it is not `200` (`backC`), else on through the epilogue
  to 6260 with the lanes at `848(%rsp)`.

Each leaf's facts are checked here by the kernel on the literal states: the registers kept, the
writes inside `limL` (`limX` at the end), and each output lane's and parity's normal form the
model's round (`roundNF`), one iteration's checks for every iteration.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Keccak.X64
open ProverX64V3Clmul.Execute.SegmentsSegment (code)

set_option Elab.async false

sym_walk wP := run code jt [5836] 5769 cP.S
sym_walk wA := run code jt [6027] 5836 cH.S
sym_walk wB := run code jt [5836, 6260] 6027 cM.S

public section

theorem p_eq : run code jt [5836] 5769 cP.S = some [⟨[], wP.S0, .at 5836⟩] := wP

theorem a_eq : run code jt [6027] 5836 cH.S = some [⟨[], wA.S0, .at 6027⟩] := wA

theorem b_eq : run code jt [5836, 6260] 6027 cM.S =
    some [⟨[(backC, true)], wB.S0, .at 5836⟩, ⟨[(backC, false)], wB.S1, .at 6260⟩] := wB

/-- **The prologue's leaf**: the writes inside `limL`, RSP `R`, R15 kept; the lanes at `headL`
and their parities at `headP`; the counter `8`. -/
theorem p_leaf : writesWithin wP.S0 limL = true ∧ wP.S0.reg .rsp = some (.ptr 0 8) ∧
    wP.S0.reg .r15 = some (.reg .r15) ∧ holdsNF wP.S0 headL headP (atomsOf lanesL) = true ∧
    slotIs wP.S0 48 (.lit 8) = true := by
  decide +kernel

/-- **The first round's leaf**: the writes inside `limA`, RSP `R`, R15 kept; the round at
`midL`, its parities at `midP`; each copy in `midDup` the register's value. -/
theorem a_leaf : writesWithin wA.S0 limA = true ∧ wA.S0.reg .rsp = some (.ptr 0 8) ∧
    wA.S0.reg .r15 = some (.reg .r15) ∧ holdsNF wA.S0 midL midP (roundNF 0 headL headP) = true ∧
    midDup.all (fun p ↦ locOut wA.S0 (.s p.1) != none &&
      locOut wA.S0 (.s p.1) == wA.S0.reg p.2.1) = true := by
  decide +kernel

/-- **The second round's back edge**: the writes inside `limL`, RSP `R`, R15 kept; the round at
`headL`, its parities at `headP`; the counter `ctrS`. -/
theorem b_back : writesWithin wB.S0 limL = true ∧ wB.S0.reg .rsp = some (.ptr 0 8) ∧
    wB.S0.reg .r15 = some (.reg .r15) ∧ holdsNF wB.S0 headL headP (roundNF 8 midL midP) = true ∧
    slotIs wB.S0 48 ctrS = true := by
  decide +kernel

/-- **The last iteration's exit**: the writes inside `limX`, RSP `R`, R15 kept; the round at
`848(%rsp)`. -/
theorem b_exit : writesWithin wB.S1 limX = true ∧ wB.S1.reg .rsp = some (.ptr 0 8) ∧
    wB.S1.reg .r15 = some (.reg .r15) ∧
    (List.finRange 25).all (fun i ↦ nfIs (locOut wB.S1 lanesL[i]) (roundNF 8 midL midP)[i]) =
      true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds
