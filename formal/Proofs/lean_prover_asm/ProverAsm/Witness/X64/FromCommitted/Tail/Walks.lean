module

public import ProverAsm.Witness.X64.FromCommitted.Tail.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public import Elf.X64.Sym.ReplaceLow
public import Bridge.ProverAsm.Statement.Runtime.Basic
public meta import ProverAsm.Witness.X64.FromCommitted.Tail.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessFromCommitted

/-!
# `from_committed` after the tasks: the walks

The walks between the cuts, the checks of their leaves' edges and calls (the walks' states are definitions of this
module), and the values of the branches' conditions.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessFromCommitted

set_option Elab.async false

@[expose] public section

/-- The frame's range. -/
def LF : List (Nat × Nat × Nat) := [(0, 0, 224)]

/-- The frame's range and `IN_TASK`. -/
def LI : List (Nat × Nat × Nat) := [(0, 0, 224), (2, 0, 1)]

/-- The ranges of the `Witness`'s write-out. -/
def LW : List (Nat × Nat × Nat) := [(0, 0, 224), (1, 0, 88), (5, 0, 40)]

/-- `block_lanes_into`'s result. -/
def LR : List (Nat × Nat × Nat) := [(0, 48, 72)]

sym_walk v331 := run code jt cuts t331.i t331.S
sym_walk v344 := run code jt cuts t344.i t344.S
sym_walk v354 := run code jt cuts t354.i t354.S
sym_walk v359 := run code jt cuts t359.i t359.S
sym_walk v362 := run code jt cuts t362.i t362.S
sym_walk v366 := run code jt cuts t366.i t366.S
sym_walk v368 := run code jt cuts t368.i t368.S
sym_walk v416 := run code jt cuts t416.i t416.S
sym_walk vS617 := run code jt [] 617 stopS
sym_walk vS487 := run code jt [] 487 stopS

theorem chk_331 : writesWithin v331.S0 LI = true ∧ edgeOk2 σNone t331 t362 5 v331.S0 LI = true ∧
    writesWithin v331.S1 LI = true ∧ v331.S1.reg .rsp = some (.ptr 0 0) ∧ v331.S1.reg .rdi = some (.lit 2560000) ∧
    callOk2 σ344 [(.rax, 33)] [] t331 t344 5 v331.S1 LI [] [] = true := by decide +kernel

theorem chk_344 : v344.S0.reg .rsp = some (.ptr 0 8) ∧ writesWithin v344.S1 LF = true ∧
    v344.S1.reg .rsp = some (.ptr 0 0) ∧ v344.S1.reg .rdi = some (.ptr 0 48) ∧
    v344.S1.reg .rsi = some (.var 26) ∧ v344.S1.reg .rdx = some (.ptr 0 88) ∧
    ((∀ i < 8, findWrite 0 (88 + i) v344.S1.mem = some (.lit 1, i)) ∧
      (∀ i < 8, findWrite 0 (96 + i) v344.S1.mem = some (.var 33, i)) ∧
      ∀ i < 8, findWrite 0 (104 + i) v344.S1.mem = some (.lit 12800, i)) ∧
    callOk2 [] [] [(0, 48, 34), (0, 56, 35)] t344 t354 5 v344.S1 LF LR [] = true := by decide +kernel

theorem chk_354 : writesWithin v354.S1 LF = true ∧ v354.S1.reg .rsp = some (.ptr 0 0) ∧
    v354.S1.reg .rdi = some (.var 35) ∧ callOk2 [] [] [] t354 t359 5 v354.S1 LF [] [] = true := by decide +kernel

theorem chk_359 : writesWithin v359.S0 [] = true ∧ edgeOk2 σPad t359 t362 5 v359.S0 [] = true := by decide +kernel

theorem chk_362 : writesWithin v362.S0 LF = true ∧ v362.S0.reg .rsp = some (.ptr 0 0) ∧
    v362.S0.reg .rdi = some (.lit 40) ∧ callOk2 [] [(.rax, 36)] [] t362 t366 5 v362.S0 LF [] [] = true := by
  decide +kernel

theorem chk_366 : v366.S0.reg .rsp = some (.ptr 0 8) ∧ writesWithin v366.S0 [] = true ∧
    edgeOk2 [] t366 t368 5 v366.S0 [] = true := by decide +kernel

theorem chk_368 : writesWithin v368.S3 LW = true ∧ edgeOk2 [] t368 t416 6 v368.S3 LW = true ∧
    writesWithin v368.S4 LW = true ∧ v368.S4.reg .rsp = some (.ptr 0 0) ∧ v368.S4.reg .rdi = some (.var 28) ∧
    callOk2 [] [] [] t368 t416 6 v368.S4 LW [] [] = true := by decide +kernel

theorem chk_416 : exitOk 224 t416.toCut v416.S0 (.var 16) [] = true ∧ v416.S0.mem = [] := by decide +kernel

section
variable [Host] {k : Nat}

open ProverAsm.Runtime (AtStop stopEntries)

/-- The padding's extent's failed allocation. -/
theorem stop_617 (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 617))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st :=
  stop_call hp vS617 (fun lf h ↦ by
    rw [List.mem_singleton.mp h]; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

/-- The `Vec<Extent>`'s failed allocation. -/
theorem stop_487 (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 487))
    (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8) :
    Eventually (step1 Host.exe) AtStop st :=
  stop_call hp vS487 (fun lf h ↦ by
    rw [List.mem_singleton.mp h]; exact ⟨_, by simp [stopEntries], rfl⟩) hpc h8 hmap

end

/-! ## The conditions -/

/-- `(1 << n_log) >> 9` with the whole word. -/
def blocksW : Sym := .bin .shr .W64 (.bin .shl .W64 (.lit 1) (.var 25)) (.lit 9)

section
variable [Kraken.Labels] {env : Env} {n w B : Nat}

omit [Kraken.Labels] in
theorem blocks_all : ∀ n < 60,
    BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 9) =
      BitVec.ofNat 64 (2 ^ n / 512) ∧
    BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 n)))) (BitVec.ofNat 64 9) =
      BitVec.ofNat 64 (2 ^ n / 512) := by decide +kernel

theorem blocksS_eval (h : env.vars 25 = BitVec.ofNat 64 n) (hn : n < 60) :
    blocksS.eval env = BitVec.ofNat 64 (2 ^ n / 512) := by
  simp only [blocksS, Sym.eval, h]; exact (blocks_all n hn).2

theorem blocksW_eval (h : env.vars 25 = BitVec.ofNat 64 n) (hn : n < 60) :
    blocksW.eval env = BitVec.ofNat 64 (2 ^ n / 512) := by
  simp only [blocksW, Sym.eval, h]; exact (blocks_all n hn).1

omit [Kraken.Labels] in
theorem blocks_lt (hn : n < 60) : 2 ^ n / 512 < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.pow_lt_pow_right (by decide) (by omega))

/-- `a < b` on 64 bits, of two numbers. -/
theorem ult_eval {a b : Sym} (ha : a.eval env = BitVec.ofNat 64 w) (hb : b.eval env = BitVec.ofNat 64 B)
    (hw : w < 2 ^ 64) (hB : B < 2 ^ 64) : (SBool.cmp .ult .W64 a b).eval env = decide (w < B) := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, ha, hb, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hB]

/-- `a = b` on 64 bits, of two numbers. -/
theorem eq_eval {a b : Sym} (ha : a.eval env = BitVec.ofNat 64 w) (hb : b.eval env = BitVec.ofNat 64 B)
    (hw : w < 2 ^ 64) (hB : B < 2 ^ 64) : (SBool.cmp .eq .W64 a b).eval env = decide (w = B) := by
  simp only [SBool.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, ha, hb]
  by_cases h : w = B
  · simp [h]
  · rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr fun he ↦ h (by
      have := congrArg BitVec.toNat he
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hB] at this)

/-- `a > b` (`ja`) is false when `a ≤ b`. -/
theorem ja_false {a b : Sym} (ha : a.eval env = BitVec.ofNat 64 w) (hb : b.eval env = BitVec.ofNat 64 B)
    (hB : B < 2 ^ 64) (h : w ≤ B) :
    (((SBool.cmp .ult .W64 a b).not).and (SBool.cmp .eq .W64 a b).not).eval env = false := by
  have hw : w < 2 ^ 64 := Nat.lt_of_le_of_lt h hB
  show (!(SBool.cmp .ult .W64 a b).eval env && !(SBool.cmp .eq .W64 a b).eval env) = false
  rw [ult_eval ha hb hw hB, eq_eval ha hb hw hB]
  rcases Nat.lt_or_eq_of_le h with h | h <;> simp [h]

/-- `from_extents`' last `assert!` (`written = n_blocks` or a padding) holds when `written ≤ n_blocks`. -/
theorem orb_false {u v : Sym} {p q : SBool} (hp : (p.eval env || q.eval env) = true) :
    (SBool.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 u (.ite p (.lit 1) (.lit 0)))
      (.bin .merge .W8 v (.ite q (.lit 1) (.lit 0)))) (.lit 0)).eval env = false := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, Width.bits, setWidth_replaceLow]
  cases h1 : p.eval env <;> cases h2 : q.eval env <;> simp only [h1, h2, Bool.or_false, Bool.or_true,
      Bool.false_eq_true, ↓reduceIte] at hp ⊢ <;> first | decide | cases hp

end

end

end ProverAsm.Witness.X64.FromCommitted.Tail
