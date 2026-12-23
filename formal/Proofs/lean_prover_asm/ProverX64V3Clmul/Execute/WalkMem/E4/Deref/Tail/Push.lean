module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Push

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the push's facts

The facts the row's walks (`RowWalk.lean`) and the pushes (`InChunk.lean`, `NewChunk.lean`) use,
beside `E3/Row.lean`'s (`Held.rows_le`, `On.withPc`, `Step.withR`, `Held.rowW_not_slot`).

- `counts_room`: `TailOk`'s counts premise gives the bumps'.
- `lastHdr_eval`, `endA_eval`, `rowA_eval`: the addresses the row's walks form (the chunks' pointer
  in a register `rP`, `3 n` in `rN`; `E3/Set/Push.lean`'s `ofNat_24`, `ofNat_succ`, `trunc_lt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3
open ProverAsm.Model.Execute (Mem maxCells emitOf)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (DerefMode)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 s : LS} {L : Nat} {m0 m : MachineData}

/-! ## The counts' bound -/

omit [Host] in
/-- **`TailOk`'s counts premise gives the bumps'**: below `maxSteps` steps, at most
`30 · steps + 1` counts leave room for two more. -/
theorem counts_room {x : Mem GPow} {steps : Nat} (h : x.counts ≤ 30 * steps + 1)
    (hs : steps < ProverAsm.Model.Execute.maxSteps) : x.counts + 2 < 2 ^ 32 := by
  have e : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
  rw [e] at hs
  omega

/-! ## The addresses the row's walks form -/

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- **The last chunk's header** (`5330`): with `kk + 1` chunks at `P` (in `rP`), RBX `P + 24 kk`. -/
theorem lastHdr_eval {rP : Reg64} {P : BitVec 64} {kk : Nat} (hk : kk + 1 < 2 ^ 64)
    (h13 : env.regs rP = P) (hbx : env.regs .rbx = BitVec.ofNat 64 (kk + 1)) :
    (Sym.ite (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)))
      (lastHdr rP) (.reg .rbx)).eval env = P + BitVec.ofNat 64 (24 * kk) := by
  have hne : BitVec.ofNat 64 (kk + 1) ≠ 0#64 := by
    intro h0
    have := congrArg BitVec.toNat h0
    rw [E1.toNat_ofNat_lt hk] at this
    simp at this
  have hc : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0))).eval env =
      true := by
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, hbx,
      BitVec.and_self]
    simpa using hne
  show (if _ then _ else _) = _
  simp only [hc, ↓reduceIte]
  simp only [lastHdr, Sym.eval, BinOp.apply, low_W64, ext_W64, h13, hbx]
  rw [Set.ofNat_24, Set.ofNat_succ, show BitVec.ofNat 64 18446744073709551592 = -24 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

omit [Host] in
/-- The end of the chunks' headers (`endA`): `P + 24 (kk + 1)`, `24` past the last. -/
theorem endA_eval {rP rN : Reg64} {P : BitVec 64} {kk : Nat} (h13 : env.regs rP = P)
    (hbp : env.regs rN = BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2) :
    (endA rP rN).eval env = P + BitVec.ofNat 64 (24 * kk) + BitVec.ofInt 64 24 := by
  simp only [endA, Sym.eval, BinOp.apply, low_W64, ext_W64, h13, hbp]
  rw [Set.ofNat_24, Set.ofNat_succ, show BitVec.ofInt 64 24 = 24 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

omit [Host] in
/-- The row (`rowA`): the chunk's pointer `Q` plus `24` its length `r`. -/
theorem rowA_eval {Q : BitVec 64} {r : Nat} (hq : env.load 5 8 8 = Q)
    (h15 : env.regs .r15 = BitVec.ofNat 64 r) :
    rowA.eval env = Q + BitVec.ofNat 64 (24 * r) + BitVec.ofInt 64 0 := by
  simp only [rowA, Sym.eval, BinOp.apply, low_W64, ext_W64, hq, h15]
  rw [Set.ofNat_24, show BitVec.ofInt 64 0 = 0 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

end

/-! ## Addresses in the frame and the step -/

omit [Host] in
/-- A byte `b` past `R` is byte `b + 8` of region `0`. -/
theorem R_add (R : BitVec 64) (a b : Nat) (h : a = b + 8) :
    R + BitVec.ofNat 64 b = R - 8#64 + BitVec.ofNat 64 a := by
  subst h; rw [BitVec.ofNat_add]; abel

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
