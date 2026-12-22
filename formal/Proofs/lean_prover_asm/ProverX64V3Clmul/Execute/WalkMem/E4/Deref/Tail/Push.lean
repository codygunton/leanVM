module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Bumps

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the push's facts

The facts the row's walks (`RowWalk.lean`) and the pushes (`InChunk.lean`, `NewChunk.lean`) use,
beside `E3/Row.lean`'s (`Held.rows_le`, `On.withPc`, `Step.withR`, `Held.rowW_not_slot`).

- `counts_room`: `TailOk`'s counts premise gives the bumps'.
- `lastHdr_eval`, `endA_eval`, `rowA_eval`: the addresses the row's walks form.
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

omit [Host] [Kraken.Labels] in
theorem ofNat_succ (x : Nat) : BitVec.ofNat 64 (x + 1) = BitVec.ofNat 64 x + 1 := by
  rw [BitVec.ofNat_add]; rfl

omit [Host] [Kraken.Labels] in
theorem ofNat_24 (x : Nat) : BitVec.ofNat 64 (24 * x) = 24 * BitVec.ofNat 64 x := by
  rw [BitVec.ofNat_mul]; rfl

omit [Host] in
/-- **The last chunk's header** (`5330`): with `kk + 1` chunks at `P`, RBX `P + 24 kk`. -/
theorem lastHdr_eval {P : BitVec 64} {kk : Nat} (hk : kk + 1 < 2 ^ 64)
    (h13 : env.regs .r13 = P) (hbx : env.regs .rbx = BitVec.ofNat 64 (kk + 1)) :
    (Sym.ite (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0))) lastHdr
      (.reg .rbx)).eval env = P + BitVec.ofNat 64 (24 * kk) := by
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
  rw [ofNat_24, ofNat_succ, show BitVec.ofNat 64 18446744073709551592 = -24 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

omit [Host] in
/-- The end of the chunks' headers (`endA`): `P + 24 (kk + 1)`, `24` past the last. -/
theorem endA_eval {P : BitVec 64} {kk : Nat} (h13 : env.regs .r13 = P)
    (hbp : env.regs .rbp = BitVec.ofNat 64 (kk + 1) + BitVec.ofNat 64 (kk + 1) * BitVec.ofNat 64 2) :
    endA.eval env = P + BitVec.ofNat 64 (24 * kk) + BitVec.ofInt 64 24 := by
  simp only [endA, Sym.eval, BinOp.apply, low_W64, ext_W64, h13, hbp]
  rw [ofNat_24, ofNat_succ, show BitVec.ofInt 64 24 = 24 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

omit [Host] in
/-- The row (`rowA`): the chunk's pointer `Q` plus `24` its length `r`. -/
theorem rowA_eval {Q : BitVec 64} {r : Nat} (hq : env.load 5 8 8 = Q)
    (h15 : env.regs .r15 = BitVec.ofNat 64 r) :
    rowA.eval env = Q + BitVec.ofNat 64 (24 * r) + BitVec.ofInt 64 0 := by
  simp only [rowA, Sym.eval, BinOp.apply, low_W64, ext_W64, hq, h15]
  rw [ofNat_24, show BitVec.ofInt 64 0 = 0 by decide,
    show BitVec.ofNat 64 2 = 2 from rfl, show BitVec.ofNat 64 8 = 8 from rfl]
  ring

omit [Host] in
/-- A 32-bit truncation fits four bytes. -/
theorem trunc_lt (x : Sym) : ((Sym.un .trunc .W32 x).eval env).toNat < 256 ^ 4 := by
  simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

end

/-! ## Addresses in the frame and the step -/

omit [Host] in
/-- A byte `b` past `R` is byte `b + 8` of region `0`. -/
theorem R_add (R : BitVec 64) (a b : Nat) (h : a = b + 8) :
    R + BitVec.ofNat 64 b = R - 8#64 + BitVec.ofNat 64 a := by
  subst h; rw [BitVec.ofNat_add]; abel

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
