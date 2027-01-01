module

public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Edge
public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Bits
public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Walks

/-!
# `Program::new`'s check: `valid0`

`v0_step`: `n` not a power of two at most `2^30`, to `err`; else to the loop's head at the first
instruction, the column bases computed (`colSym`, `σV0`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew
open ProverAsm.Bus.X64.Coarsen (envAt_vars)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- A substitution's lookup off its keys. -/
theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : ∀ q ∈ σ, j ≠ q.1) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    rw [List.lookup_cons, beq_false_of_ne (h q List.mem_cons_self)]
    exact ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

theorem σV0_keys : ∀ q ∈ σV0, 80 ≤ q.1 := by decide

/-- `SHL` by a literal `k`: a product by `2^k`. -/
theorem shl_lit (x : BitVec 64) {k : Nat} (hc : shiftCount .W64 (BitVec.ofNat 64 k) = k) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 k) = x * BitVec.ofNat 64 (2 ^ k) := by
  simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.shiftLeft_eq_mul_twoPow]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

theorem shl4 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 4) = x * 16#64 :=
  shl_lit x (by decide)
theorem shl5 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 5) = x * 32#64 :=
  shl_lit x (by decide)
theorem shl6 (x : BitVec 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 6) = x * 64#64 :=
  shl_lit x (by decide)

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- The ghosts the base regions name: the frame's base, `out`, `TABLES`. -/
theorem low_ghosts {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S A P g st)
    (h8 : A.rs[8]? = some (23, 56)) (hl : A.labels.lookup gPowTablesLabel = some 8) :
    g 17 = rspOf r.m0 - BitVec.ofNat 64 fsz ∧ g 5 = reg r.m0 .rdi ∧
      g 23 = addrOf gPowTablesLabel :=
  ⟨base17 hA, hA.fixed.regs .rdi, base_ghost hA h8 hl⟩

/-- **The column bases** `valid0`'s walk computes. -/
theorem colSym_eval {g : Nat → BitVec 64} (hG : EncG r g) {d : MachineData} {i : Nat}
    (hi : i < 13) :
    (colSym i).eval (valid0.envAt r.k g d) =
      g 31 + BitVec.ofNat 64 (8 * (cols.getD i 0 * r.prog.length)) := by
  obtain ⟨-, -, -, h30, -, -, hm, h48⟩ := hG
  have e40 : g 40 = BitVec.ofNat 64 (16 * r.prog.length) := hm 0 (by decide) (by decide)
  have e41 : g 41 = BitVec.ofNat 64 (3 * r.prog.length) := hm 1 (by decide) (by decide)
  have e43 : g 43 = BitVec.ofNat 64 (5 * r.prog.length) := hm 3 (by decide) (by decide)
  have e44 : g 44 = BitVec.ofNat 64 (9 * r.prog.length) := hm 4 (by decide) (by decide)
  interval_cases i <;>
    simp only [colSym, cols, List.getD_cons_zero, List.getD_cons_succ, Sym.eval, envAt_vars] <;>
    (try simp only [shl4, shl5, shl6]) <;>
    (try simp only [BinOp.apply, low_W64, ext_W64]) <;>
    simp only [h30, e40, e41, e43, e44, h48, ← BitVec.natCast_eq_ofNat, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] <;>
    ring

/-- `valid0`'s ghosts at the head. -/
theorem gV0_low {env : Env} {j : Nat} (hj : j < 80) : gOf σV0 env j = env.vars j :=
  gOf_off (lookup_none fun q hq he => by have := σV0_keys q hq; omega)

/-- `valid0`'s column bases at the head. -/
theorem gV0_col {g : Nat → BitVec 64} {d : MachineData} {i : Nat} (hi : i < 13) :
    gOf σV0 (valid0.envAt r.k g d) (colG.getD i 0) = (colSym i).eval (valid0.envAt r.k g d) ∧
      gOf σV0 (valid0.envAt r.k g d) (93 + i) = (colSym i).eval (valid0.envAt r.k g d) := by
  interval_cases i <;> exact ⟨rfl, rfl⟩

/-- **From `valid0`**: `err` when `n`'s test fails, else the head at the first instruction. -/
theorem v0_step (hr : r.Ok rt S) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S valid0 (PValid0 rt r) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ r.In S err (PErr rt r) st' ∨
      ∃ g', r.At S head (PLoop rt r 0) g' st') st := by
  have hv := hA.p
  obtain ⟨h0, h57, -, h30, -⟩ := hv.2.1
  have hn : (g 30).toNat = r.prog.length := by
    rw [h30, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h57 (by decide))]
  refine At2.walk hr.1 hA wV0 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `n` not a power of two at most `2^30`
    have c1 : v0Fail (g 30) = true := hc.1
    rw [v0Fail_eq, hn] at c1
    refine .done _ (.inl (to_err hr hS hA ⟨rfl, by decide +kernel⟩ hv hm hpc eV0e
      (by decide +kernel) (programNewE_err_n hv.1 fun ⟨hp, h30'⟩ => ?_)))
    rw [decide_eq_true hp, decide_eq_true h30'] at c1
    exact absurd c1 (by decide)
  · -- the head
    have c1 : v0Fail (g 30) = false := hc.1
    rw [v0Fail_eq, hn] at c1
    have hp : r.prog.length.isPowerOfTwo ∧ r.prog.length ≤ 2 ^ 30 := by
      simpa using c1
    have hlim : writesWithin wV0.S1 [(0, 0, fsz)] = true := writes_of_edgeOk2 eV0h
    have hv' := pv0_leaf hr hS hA rfl hm hlim hv
    have hlow : ∀ j < 80, gOf σV0 (valid0.envAt r.k g st.data) j = g j :=
      fun j hj => gV0_low hj
    obtain ⟨h17, h5, h23⟩ := low_ghosts hA rfl (by decide)
    have hP : PLoop rt r 0 (gOf σV0 (valid0.envAt r.k g st.data)) st'.data := by
      refine ⟨PValid0.congr hlow hv', hp.1, hp.2, h0, rfl, ?_, fun i hi => ?_, fun i hi => ?_,
        fun p hp => absurd hp (Nat.not_lt_zero _)⟩
      · show (Sym.bin .add .W64 (.var 43) (.bin .mul .W64 (.var 43) (.lit 2))).eval _ = _
        have e43 : g 43 = BitVec.ofNat 64 (5 * r.prog.length) := hv.2.1.2.2.2.2.2.2.1 3 (by decide)
          (by decide)
        simp only [Sym.eval, envAt_vars, BinOp.apply, low_W64, ext_W64, e43,
          ← BitVec.natCast_eq_ofNat, Nat.cast_mul, Nat.cast_ofNat]
        ring
      · rw [(gV0_col hi).1, colSym_eval hv.2.1 hi, hlow 31 (by decide)]
      · rw [(gV0_col hi).2, ← (gV0_col hi).1]
        show _ = _ + (Sym.lit 0).eval _ * 8#64
        simp only [Sym.eval, BitVec.zero_mul, BitVec.add_zero]
    refine .done _ (.inr ⟨_, hA.next (B := head) hm hpc (σ := σV0) (p := 11) (lim := [(0, 0, fsz)])
      eV0h (fresh_words hr hS hP (by rw [hlow 17 (by decide)]; exact h17)
        (by rw [hlow 5 (by decide)]; exact h5) (by rw [hlow 23 (by decide)]; exact h23))
      (alias_loop hP) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) hP⟩)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
