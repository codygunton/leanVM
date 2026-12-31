module

public import ProverAsm.Runtime.X64.Topology.PerfCores.ScanKit

/-!
# Loops over one counter (x86-64)

`perf_cores`' loops that read one byte per round count with one register `c`: at round `i` it holds `C0 + i`, the byte's
address is `A + i`, and the loop ends at `n`, which the code tests as `c + 1 = L`, as the address `A + n`, or as
`c + 1 + L = 0`. The facts here are equations of 64-bit words, so no bound on `C0` or `A` is needed.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- One further. -/
theorem adv1 (a : BitVec 64) (i : Nat) : a + BitVec.ofNat 64 i + BitVec.ofNat 64 1 = a + BitVec.ofNat 64 (i + 1) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add_lcancel {a b c : BitVec 64} (h : a + b = a + c) : b = c := by
  have h1 : a + b - a = b := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have h2 : a + c - a = c := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [← h1, h, h2]

theorem add_rcancel {a b c : BitVec 64} (h : b + a = c + a) : b = c := by
  rw [BitVec.add_comm b, BitVec.add_comm c] at h
  exact add_lcancel h

/-- Two counts of one word are one count. -/
theorem count_inj {x c : BitVec 64} {m n : Nat} (h : x = c + BitVec.ofNat 64 m) (h' : x = c + BitVec.ofNat 64 n)
    (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) : m = n := by
  have := congrArg BitVec.toNat (add_lcancel (h.symm.trans h'))
  rwa [nlit hm, nlit hn] at this

theorem add_swap3 (a b c : BitVec 64) : a + b + c = a + c + b := by
  rw [BitVec.add_assoc, BitVec.add_comm b, ← BitVec.add_assoc]

/-- An address `320` bytes below a region. -/
theorem alias320 {x y b : BitVec 64} (h : x = y) (hb : b = y + BitVec.ofNat 64 320) :
    x = b + BitVec.ofInt 64 (-320) := by
  rw [h, hb, BitVec.add_assoc, show BitVec.ofNat 64 320 + BitVec.ofInt 64 (-320) = 0#64 by decide, BitVec.add_zero]

/-- A region's base that is a multiple of `2 ^ k`, as the executor's bound says it (`alignFact`). -/
theorem aligned_bound [Kraken.Labels] {env : Env} {r k : Nat} (hk : k < 64) (h : (env.base r).toNat % 2 ^ k = 0) :
    ((Sym.bin .and .W64 (.ptr r 0) (.lit (2 ^ k - 1))).eval env).toNat < 1 := by
  have h2 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero, BitVec.toNat_and, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod, h]
  exact Nat.one_pos

/-- The first bytes of a readable range. -/
theorem Rd.take {d : DataMem} {a : BitVec 64} {n k : Nat} (h : Rd d a n) (hk : k ≤ n) : Rd d a k :=
  ⟨fun i hi ↦ h.1 i (by omega), Nat.le_trans (Nat.add_le_add_left hk _) h.2⟩

/-- A word by its value. -/
theorem word_eq {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = 0#64 + BitVec.ofNat 64 n := by
  rw [BitVec.zero_add, ← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem word_val {x : BitVec 64} {n : Nat} (h : x = 0#64 + BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : x.toNat = n := by
  rw [h, BitVec.zero_add, nlit hn]

/-- What a stretch keeps, with more registers given up. -/
theorem Kp.widen {cl cl' : List Reg64} {m0 m : MachineData} (h : Kp cl m0 m)
    (hc : (allRegs.all fun r ↦ cl'.contains r || !cl.contains r) = true) : Kp cl' m0 m :=
  ⟨h.mem, h.df, fun r hr ↦ h.regs r (by
    have h1 := List.all_eq_true.mp hc r (mem_allRegs r)
    rw [hr, Bool.false_or, Bool.not_eq_true'] at h1
    exact h1)⟩

/-- The counter's value after a round. -/
theorem reg_inc [Kraken.Labels] {env : Env} {r : Reg64} :
    (Sym.bin .add .W64 (.reg r) (.lit 1)).eval env = env.regs r + BitVec.ofNat 64 1 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

/-- A walk's conditions as equations of 64-bit words. -/
macro "evalb" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, SBool.eval, BinOp.apply, UnOp.apply, CmpOp.apply, low_W64, ext_W64, roE_regs,
    Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, beq_eq_false_iff_ne, ne_eq] $[$loc]?)

end

end ProverAsm.Runtime.Topo.PerfCores
