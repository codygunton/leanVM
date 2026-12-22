module

public import ProverAsm.Ntt.X64.RebuildNext.Step
public import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsRebuildNext
public meta import ProverAsm.Ntt.X64.RebuildNext.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Call2
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.OpeningsRebuildNext

/-!
# `next`, x86v3clmul: the copy loops

From `alloc` (after `malloc`), the run is masked into the block by 16 words a pass (`copy16`),
then 4 (`copy4`), then 1 (`copy1`); the pass that reaches `L` writes the result and returns.

- `wAlloc`, `wCopy16`, `wCopy4`, `wCopy1`: the walks, their leaves checked by the kernel;
- `P16`, `P4`, `P1`: the loops' facts, `Pc` and the bounds of the index;
- `copy16_step`, `copy4_step`, `copy1_step`: from a loop's head, the return or a head with the index
  larger;
- `alloc_spec`: from `alloc`, the return or a stop (`handle_error`, the allocation failed).
-/

namespace ProverAsm.Ntt.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Contract.Commit.RebuildNext ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt.OpeningsRebuildNext (code)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

sym_walk wAlloc := run code (jumpTable code) cuts alloc.i alloc.S
sym_walk wCopy16 := run code (jumpTable code) cuts copy16.i copy16.S
sym_walk wCopy4 := run code (jumpTable code) cuts copy4.i copy4.S
sym_walk wCopy1 := run code (jumpTable code) cuts copy1.i copy1.S

/-! ## Arithmetic -/

/-- The high bits of a word: `x & -2^k`. -/
theorem and_high (x : BitVec 64) {k m : Nat} (hk : k ≤ 64) (hm : m = 2 ^ 64 - 2 ^ k) :
    (x &&& BitVec.ofNat 64 m).toNat = x.toNat / 2 ^ k * 2 ^ k := by
  subst hm
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx := x.isLt
  generalize x.toNat = n at hx ⊢
  have e1 : 2 ^ 64 - 2 ^ k = (2 ^ (64 - k) - 1) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hk]
  have e2 : n / 2 ^ k * 2 ^ k = (n >>> k) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases hi : k ≤ i
  · rw [Nat.add_sub_cancel' hi]
    by_cases h64 : i < 64
    · simp [hi, show i - k < 64 - k by omega]
    · have : n.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, this]
  · simp [hi]

/-- The test of bits 2 and 3 of `L`'s low byte: `L mod 16 < 4`. -/
theorem w8_and12 (x : BitVec 64) :
    (low .W8 x &&& low .W8 (BitVec.ofNat 64 12) = 0#8) ↔ x.toNat % 16 < 4 := by
  have e : x.toNat % 16 = (x.setWidth 8).toNat % 16 := by
    rw [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide)]
  rw [e]
  simp only [low, Width.bits]
  generalize x.setWidth 8 = y
  revert y
  decide

/-- The facts of `copy16`'s head: the limit `L / 16 * 16` (ghost 40), the index a multiple of 16
below it. -/
def P16 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pc c g d ∧ g 40 = BitVec.ofNat 64 ((g 32).toNat / 16 * 16) ∧ (g 37).toNat % 16 = 0 ∧
    (g 37).toNat + 16 ≤ (g 32).toNat / 16 * 16

/-- The facts of `copy4`'s head: the limit `L / 4 * 4` (ghost 40), the index a multiple of 4 below
it. -/
def P4 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pc c g d ∧ g 40 = BitVec.ofNat 64 ((g 32).toNat / 4 * 4) ∧ (g 37).toNat % 4 = 0 ∧
    (g 37).toNat + 4 ≤ (g 32).toNat / 4 * 4

/-- The facts of `copy1`'s head: the index below `L`. -/
def P1 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Pc c g d ∧ (g 37).toNat + 1 ≤ (g 32).toNat

section
variable [Host] {k : Nat}

theorem vars_eq {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (j : Nat) :
    (A.envAt k g d).vars j = g j := rfl

theorem g40_chunks {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (i' : Sym) :
    gOf (σChunks i') (A.envAt k g d) 40 = g 40 := by
  simp only [gOf, sv, σChunks, List.lookup_cons]
  rfl

theorem g40_set {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} (v i' : Sym) :
    gOf ((40, v) :: σChunks i') (A.envAt k g d) 40 = v.eval (A.envAt k g d) := by
  simp only [gOf, sv, List.lookup_cons]
  rfl

/-- The ghosts at the next head, as `copy_step` gives them. -/
theorem next_ghosts {A : Cut2} {g : Nat → BitVec 64} {st : MachineState} {i' : Sym}
    {ex : List (Nat × Sym)} (hex : ex.all (fun q => q.1 == 40) = true) {n : Nat}
    (hi : (i'.eval (A.envAt k g st.data)).toNat = n) :
    (gOf (ex ++ σChunks i') (A.envAt k g st.data) 37).toNat = n ∧
      gOf (ex ++ σChunks i') (A.envAt k g st.data) 32 = g 32 := by
  obtain ⟨e37, -, -, ekeep⟩ := gOf_chunks hex i' (A.envAt k g st.data)
  exact ⟨by rw [e37, hi], ekeep 32 (by decide) (by decide) (by decide) (by decide)⟩

/-- An `At2` with facts that follow from its facts. -/
theorem atWith {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz Out H A P g st) (h : P' g st.data) : At2 k m0 fsz Out H A P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h⟩

/-- The copy loops' heads, by number: `copy16`, `copy4`, `copy1`. -/
def nodeN : Nat → Cut2
  | 0 => copy16
  | 1 => copy4
  | _ => copy1

/-- The copy loops' facts, by number. -/
def factN (c : Call) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => P16 c
  | 1 => P4 c
  | _ => P1 c

/-- What a pass of a copy loop reaches: the return, or a loop's head with the index larger. -/
def CopyNext (c : Call) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  Done c st' ∨ ∃ j' g', At2 k c.m0 frameSize (Out c) Hb (nodeN j') (factN c j') g' st' ∧
    (g' 32).toNat - (g' 37).toNat < (g 32).toNat - (g 37).toNat

/-- **`copy1`'s pass**: the next pass, or the return. -/
theorem copy1_step (hp : Placed code k) {c : Call} (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) Hb copy1 (P1 c) g st) :
    Eventually (step1 Host.exe) (CopyNext (k := k) c g) st := by
  obtain ⟨hpc0, hlt⟩ := hA.p
  have hA' := atWith hA hpc0
  have h32 := (g 32).isLt
  have h1 : (g 37 + 1#64).toNat = (g 37).toNat + 1 := toNat_add_ofNat _ _ (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCopy1 (by walk_ret) ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq] at hc
    have hne : (g 32).toNat ≠ (g 37).toNat + 1 := fun h =>
      by simp [BitVec.eq_of_toNat_eq (h.trans h1.symm)] at hc
    have hi' : ((Sym.bin .add .W64 (.var 37) (.lit 1)).eval (copy1.envAt k g st.data)).toNat =
        (g 37).toNat + 1 := h1
    have hB := copy_step he (A := copy1) (B := copy1) (kA := 1) (kB := 1) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl hA' hm hpc (ex := []) rfl (by decide +kernel)
      (by decide +kernel) hi' (by omega) (comm := false) (by decide +kernel)
    obtain ⟨n37, n32⟩ := next_ghosts (ex := []) rfl hi'
    refine .done _ (.inr ⟨2, _, atWith hB ⟨hB.p, ?_⟩, ?_⟩) <;> rw [n37, n32] <;> omega
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq] at hc
    have heq : g 32 = g 37 + 1#64 := by simpa using hc.1
    exact .done _ (.inl (copy_exit he (kA := 1) (by decide) rfl rfl rfl (by decide +kernel) hA' hm hpc
      (by decide +kernel) (by rw [heq, h1]) (comm := false) (by decide +kernel) (by decide +kernel)))

omit [Host] in
theorem toNat_lit_add {x : BitVec 64} {n : Nat} (h : x.toNat + n < 2 ^ 64) :
    (BitVec.ofNat 64 n + x).toNat = n + x.toNat := by
  rw [BitVec.add_comm, toNat_add_ofNat _ _ h]
  omega

/-- **`copy4`'s pass**: the next pass, `copy1`, or the return. -/
theorem copy4_step (hp : Placed code k) {c : Call} (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) Hb copy4 (P4 c) g st) :
    Eventually (step1 Host.exe) (CopyNext (k := k) c g) st := by
  obtain ⟨hpc0, h40, hmod, hlt⟩ := hA.p
  have hA' := atWith hA hpc0
  have h32 := (g 32).isLt
  have f40 : (g 40).toNat = (g 32).toNat / 4 * 4 := by
    rw [h40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h4 : (BitVec.ofNat 64 4 + g 37).toNat = 4 + (g 37).toNat := toNat_lit_add (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCopy4 (by walk_ret) ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    trivial⟩
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq] at hc
    have hne : (g 40).toNat ≠ 4 + (g 37).toNat := fun h => by
      simp [BitVec.eq_of_toNat_eq (h.trans h4.symm)] at hc
    have hi' : ((Sym.bin .add .W64 (.lit 4) (.var 37)).eval (copy4.envAt k g st.data)).toNat =
        (g 37).toNat + 4 := by rw [← Nat.add_comm]; exact h4
    have hB := copy_step he (A := copy4) (B := copy4) (kA := 4) (kB := 4) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl hA' hm hpc (ex := []) rfl (by decide +kernel)
      (by decide +kernel) hi' (by omega) (comm := true) (by decide +kernel)
    obtain ⟨n37, n32⟩ := next_ghosts (ex := []) rfl hi'
    refine .done _ (.inr ⟨1, _, atWith hB ⟨hB.p, (g40_chunks (A := copy4) _).trans h40 |>.trans
      (by rw [n32]), ?_, ?_⟩, ?_⟩) <;> rw [n37] <;> (try rw [n32]) <;> omega
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq] at hc
    have heq : g 40 = BitVec.ofNat 64 4 + g 37 := by simpa using hc.2.1
    have hne : g 32 ≠ g 40 := by simpa using hc.1
    have hne' : (g 32).toNat ≠ (g 40).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
    have hi' : ((Sym.var 40).eval (copy4.envAt k g st.data)).toNat = (g 37).toNat + 4 := by
      show (g 40).toNat = _; rw [heq, h4]; omega
    have hB := copy_step he (A := copy4) (B := copy1) (kA := 4) (kB := 1) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl hA' hm hpc (ex := []) rfl (by decide +kernel)
      (by decide +kernel) hi' (by omega) (comm := true) (by decide +kernel)
    obtain ⟨n37, n32⟩ := next_ghosts (ex := []) rfl hi'
    refine .done _ (.inr ⟨2, _, atWith hB ⟨hB.p, ?_⟩, ?_⟩) <;> rw [n37, n32] <;> omega
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq] at hc
    have heq : g 40 = BitVec.ofNat 64 4 + g 37 := by simpa using hc.2.1
    have heq' : g 32 = g 40 := by simpa using hc.1
    exact .done _ (.inl (copy_exit he (kA := 4) (by decide) rfl rfl rfl (by decide +kernel) hA' hm
      hpc (by decide +kernel) (by rw [heq', heq, h4]; omega) (comm := true) (by decide +kernel)
      (by decide +kernel)))

/-- **`copy16`'s pass**: the next pass, `copy4`, `copy1`, or the return. -/
theorem copy16_step (hp : Placed code k) {c : Call} (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) Hb copy16 (P16 c) g st) :
    Eventually (step1 Host.exe) (CopyNext (k := k) c g) st := by
  obtain ⟨hpc0, h40, hmod, hlt⟩ := hA.p
  have hA' := atWith hA hpc0
  have h32 := (g 32).isLt
  have f40 : (g 40).toNat = (g 32).toNat / 16 * 16 := by
    rw [h40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h16 : (BitVec.ofNat 64 16 + g 37).toNat = 16 + (g 37).toNat := toNat_lit_add (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wCopy16 (by walk_ret) ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq] at hc
    have hne : (g 40).toNat ≠ 16 + (g 37).toNat := fun h => by
      simp [BitVec.eq_of_toNat_eq (h.trans h16.symm)] at hc
    have hi' : ((Sym.bin .add .W64 (.lit 16) (.var 37)).eval (copy16.envAt k g st.data)).toNat =
        (g 37).toNat + 16 := by rw [← Nat.add_comm]; exact h16
    have hB := copy_step he (A := copy16) (B := copy16) (kA := 16) (kB := 16) (by decide)
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hA' hm hpc (ex := []) rfl (by decide +kernel)
      (by decide +kernel) hi' (by omega) (comm := true) (by decide +kernel)
    obtain ⟨n37, n32⟩ := next_ghosts (ex := []) rfl hi'
    refine .done _ (.inr ⟨0, _, atWith hB ⟨hB.p, (g40_chunks (A := copy16) _).trans h40 |>.trans
      (by rw [n32]), ?_, ?_⟩, ?_⟩) <;> rw [n37] <;> (try rw [n32]) <;> omega
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq] at hc
    have heq : g 40 = BitVec.ofNat 64 16 + g 37 := by simpa using hc.2.1
    have heq' : g 32 = g 40 := by simpa using hc.1
    exact .done _ (.inl (copy_exit he (kA := 16) (by decide) rfl rfl rfl (by decide +kernel) hA' hm
      hpc (by decide +kernel) (by rw [heq', heq, h16]; omega) (comm := true) (by decide +kernel)
      (by decide +kernel)))
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq] at hc
    have hm4 : (g 32).toNat % 16 < 4 := (w8_and12 _).mp (by simpa using hc.1)
    have heq : g 40 = BitVec.ofNat 64 16 + g 37 := by simpa using hc.2.2.1
    have hne : g 32 ≠ g 40 := by simpa using hc.2.1
    have hne' : (g 32).toNat ≠ (g 40).toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
    have hi' : ((Sym.var 40).eval (copy16.envAt k g st.data)).toNat = (g 37).toNat + 16 := by
      show (g 40).toNat = _; rw [heq, h16]; omega
    have hB := copy_step he (A := copy16) (B := copy1) (kA := 16) (kB := 1) (by decide)
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hA' hm hpc (ex := []) rfl (by decide +kernel)
      (by decide +kernel) hi' (by omega) (comm := true) (by decide +kernel)
    obtain ⟨n37, n32⟩ := next_ghosts (ex := []) rfl hi'
    refine .done _ (.inr ⟨2, _, atWith hB ⟨hB.p, ?_⟩, ?_⟩) <;> rw [n37, n32] <;> omega
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq] at hc
    have hm4 : ¬(g 32).toNat % 16 < 4 := fun h => by simp [(w8_and12 _).mpr h] at hc
    have heq : g 40 = BitVec.ofNat 64 16 + g 37 := by simpa using hc.2.2.1
    have hi' : ((Sym.var 40).eval (copy16.envAt k g st.data)).toNat = (g 37).toNat + 16 := by
      show (g 40).toNat = _; rw [heq, h16]; omega
    have hB := copy_step he (A := copy16) (B := copy4) (kA := 16) (kB := 4) (by decide)
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl hA' hm hpc
      (ex := [(40, .bin .and .W64 (.var 32) (.lit 18446744073709551612))]) rfl (by decide +kernel)
      (by decide +kernel) hi' (by omega) (comm := true) (by decide +kernel)
    obtain ⟨n37, n32⟩ := next_ghosts (ex := [(40, .bin .and .W64 (.var 32) (.lit 18446744073709551612))])
      rfl hi'
    have n40 : gOf ([(40, .bin .and .W64 (.var 32) (.lit 18446744073709551612))] ++ σChunks (.var 40))
        (copy16.envAt k g st.data) 40 = BitVec.ofNat 64 ((g 32).toNat / 4 * 4) := by
      rw [List.singleton_append, g40_set]
      apply BitVec.eq_of_toNat_eq
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, vars_eq]
      rw [and_high (g 32) (k := 2) (by decide) (by decide), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      rfl
    refine .done _ (.inr ⟨1, _, atWith hB ⟨hB.p, by rw [n40, n32], ?_, ?_⟩, ?_⟩) <;> rw [n37] <;>
      (try rw [n32]) <;> omega

/-- **The copy loops**: from a loop's head, the return. -/
theorem copy_spec (hp : Placed code k) {c : Call} (he : Entry c) {j : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) Hb (nodeN j) (factN c j) g st) :
    Eventually (step1 Host.exe) (Done c) st :=
  Cfg.spec2 nodeN (fun _ => Hb) (factN c) (fun _ g _ => (g 32).toNat - (g 37).toNat)
    (fun j _ _ h => match j, h with
      | 0, h => copy16_step hp he h
      | 1, h => copy4_step hp he h
      | _ + 2, h => copy1_step hp he h) hA

theorem alloc_ghosts {ex : List (Nat × Sym)} (hex : ex.all (fun q => q.1 == 40) = true)
    {g : Nat → BitVec 64} {d : MachineData} :
    gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g d) 37 = 0#64 ∧
      gOf ((36, maskSym) :: (ex ++ σChunks (.lit 0))) (alloc.envAt k g d) 32 = g 32 := by
  obtain ⟨e37, -, -, ekeep⟩ := gOf_chunks hex (.lit 0) (alloc.envAt k g d)
  exact ⟨(gOf_cons_ne (by decide)).trans e37,
    (gOf_cons_ne (by decide)).trans (ekeep 32 (by decide) (by decide) (by decide) (by decide))⟩

/-- The limit of a copy loop from `alloc`: `L & -2^b`. -/
theorem alloc_limit {g : Nat → BitVec 64} {d : MachineData} {b m : Nat} (hb : b ≤ 64)
    (hm : m = 2 ^ 64 - 2 ^ b) :
    gOf ((36, maskSym) :: [(40, .bin .and .W64 (.var 32) (.lit m))] ++ σChunks (.lit 0))
      (alloc.envAt k g d) 40 = BitVec.ofNat 64 ((g 32).toNat / 2 ^ b * 2 ^ b) := by
  rw [List.cons_append, gOf_cons_ne (by decide), List.singleton_append, g40_set]
  apply BitVec.eq_of_toNat_eq
  have := (g 32).isLt
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, vars_eq]
  rw [and_high (g 32) hb hm, BitVec.toNat_ofNat, Nat.mod_eq_of_lt
    (lt_of_le_of_lt (Nat.div_mul_le_self _ _) this)]

/-- **From `alloc`**: `malloc` failed and `handle_error` stops the run, or the copy loops and the
return. -/
theorem alloc_spec (hp : Placed code k) {c : Call} (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 frameSize (Out c) Hb alloc (PAlloc c) g st) :
    Eventually (step1 Host.exe) (fun st' => Done c st' ∨ AtStop st') st := by
  obtain ⟨hpa, hrt⟩ := hA.p
  have hL1 := hpa.L1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAlloc (by walk_ret) ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact .done _ (.inr ⟨_, by simp [stopEntries], hpc.1⟩)
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq, BitVec.and_self] at hc
    obtain ⟨σ', hrt⟩ := hrt.resolve_left (by simpa using hc.2.2.1)
    have hge : 16 ≤ (g 32).toNat := by simpa [BitVec.ult] using hc.1
    have hB := alloc_edge he (B := copy16) (kB := 16) (by decide) rfl rfl rfl rfl rfl hA hpa hrt hm
      hpc (ex := [(40, .bin .and .W64 (.var 32) (.lit 18446744073709551600))]) rfl
      (by decide +kernel) (by decide +kernel) (by omega)
    obtain ⟨n37, n32⟩ := alloc_ghosts (k := k) (g := g) (d := st.data)
      (ex := [(40, .bin .and .W64 (.var 32) (.lit 18446744073709551600))]) rfl
    refine (copy_spec hp he (j := 0) (atWith hB ⟨hB.p, ?_, ?_, ?_⟩)).mono fun _ h => .inl h
    · rw [n32]
      exact alloc_limit (b := 4) (m := 18446744073709551600) (by decide) (by decide)
    · rw [n37]; rfl
    · rw [n37, n32]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; omega
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq, BitVec.and_self] at hc
    obtain ⟨σ', hrt⟩ := hrt.resolve_left (by simpa using hc.2.2.1)
    have hge : 4 ≤ (g 32).toNat := by simpa [BitVec.ult] using hc.2.1
    have hB := alloc_edge he (B := copy4) (kB := 4) (by decide) rfl rfl rfl rfl rfl hA hpa hrt hm
      hpc (ex := [(40, .bin .and .W64 (.var 32) (.lit 18446744073709551612))]) rfl
      (by decide +kernel) (by decide +kernel) (by omega)
    obtain ⟨n37, n32⟩ := alloc_ghosts (k := k) (g := g) (d := st.data)
      (ex := [(40, .bin .and .W64 (.var 32) (.lit 18446744073709551612))]) rfl
    refine (copy_spec hp he (j := 1) (atWith hB ⟨hB.p, ?_, ?_, ?_⟩)).mono fun _ h => .inl h
    · rw [n32]
      exact alloc_limit (b := 2) (m := 18446744073709551612) (by decide) (by decide)
    · rw [n37]; rfl
    · rw [n37, n32]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; omega
  · simp only [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      vars_eq, BitVec.and_self] at hc
    obtain ⟨σ', hrt⟩ := hrt.resolve_left (by simpa using hc.2.1)
    have hB := alloc_edge he (B := copy1) (kB := 1) (by decide) rfl rfl rfl rfl rfl hA hpa hrt hm
      hpc (ex := []) rfl (by decide +kernel) (by decide +kernel) (by omega)
    obtain ⟨n37, n32⟩ := alloc_ghosts (k := k) (g := g) (d := st.data) (ex := []) rfl
    refine (copy_spec hp he (j := 2) (atWith hB ⟨hB.p, ?_⟩)).mono fun _ h => .inl h
    rw [n37, n32]; simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]; omega

end

end

end ProverAsm.Ntt.X64.RebuildNext
