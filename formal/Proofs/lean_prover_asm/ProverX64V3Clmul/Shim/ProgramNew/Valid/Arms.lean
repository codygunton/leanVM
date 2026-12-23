module

public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Jt

/-!
# `Program::new`'s check: the arms of `.LJTI188_1` and their joins

Each step walks from a check's cut (`chk`, `PChk rest`) to the next one or to `err`:

| cut | slots it tests | next |
|---|---|---|
| `.LBB188_102` (`XOR`, `MUL`, `JUMP`) | `7` | `.LBB188_104` |
| `.LBB188_104` (`SET`) | `8` | `.LBB188_106` |
| `.LBB188_106` | `9` to `14` | `.LBB188_118` |
| `.LBB188_126` (`DEREF`) | the flags `7`, `8` | `.LBB188_106` |
| `.LBB188_121` (`KECCAK`) | the flag word `14` (`kec_ok`) | `.LBB188_118` |

Each bounds check of `c n + pc` against `16 n` passes (`bound_dead`, `pc < n ≤ 2^30`): the panics'
block `.LBB188_341` is never reached.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew
open ProverAsm.Bus.X64.Coarsen (envAt_vars)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-! ## The checks left -/

/-- A nonzero slot from `k` on: the zeros' check fails. -/
theorem zeroFrom_false {v : Nat → Nat} {k s : Nat} (hks : k ≤ s) (hs : s < 16) (h : v s ≠ 0) :
    zeroFrom v k = false := by
  unfold zeroFrom
  rw [List.all_eq_false]
  exact ⟨s, List.mem_range.mpr hs, by simp [h]; omega⟩

/-- Slots `k` to `m - 1` zero: the zeros' check from `k` is the one from `m`. -/
theorem zeroFrom_skip {v : Nat → Nat} {k m : Nat} (hkm : k ≤ m)
    (h : ∀ s, k ≤ s → s < m → v s = 0) : zeroFrom v k = zeroFrom v m := by
  unfold zeroFrom
  congr 1
  funext s
  by_cases h1 : s < k
  · simp [h1, show s < m by omega]
  by_cases h2 : s < m
  · simp [h1, h2, h s (by omega) h2]
  · simp [h1, h2]

/-- The zeros' check from slot `15`. -/
theorem zeroFrom_15 (v : Nat → Nat) : zeroFrom v 15 = rest118 v := by
  rw [zeroFrom_succ v (by decide), zeroFrom_16, Bool.and_true]
  rfl

/-- A `DEREF`'s flags, as tests. -/
theorem derefOk_eq (v : Nat → Nat) :
    derefOk v = ((v 7 == 0 && v 8 == 0) || (v 7 == 1 && v 8 == 0) || (v 7 == 0 && v 8 == 1)) :=
  rfl

/-! ## The tests on words -/

/-- `==` of two words below `2^64`. -/
theorem cmp_eq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ofNat_eq_iff ha hb]

/-- `<` of two words below `2^64`. -/
theorem cmp_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- `x &&& x`. -/
theorem and_self_W64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A bounds check passes**: `c n + pc < 16 n`; its failure contradicts `pc < n ≤ 2^30`. -/
theorem bound_dead {pc : Nat} {g : Nat → BitVec 64} (h : LoopG r pc g) {i j : Nat}
    (hj : 40 + i = j) (hi : i < 16) (h8 : i ≠ 8) (hc : encMult.getD i 0 < 16)
    (hb : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g j) (g 80)) (g 40)) = true) : False := by
  rw [(h.bound hj hi h8 hc).1] at hb
  cases hb

/-- `bound_dead`, the sum the other way round. -/
theorem bound_dead' {pc : Nat} {g : Nat → BitVec 64} (h : LoopG r pc g) {i j : Nat}
    (hj : 40 + i = j) (hi : i < 16) (h8 : i ≠ 8) (hc : encMult.getD i 0 < 16)
    (hb : (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 80) (g j)) (g 40)) = true) : False := by
  rw [(h.bound hj hi h8 hc).2] at hb
  cases hb

/-- **A check's leaf at `err`**: the instruction invalid. -/
theorem loop_err (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {pc : Nat} {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : r.At S A P g st) (hc : CheckCut A)
    (hP : PLoop rt r pc g st.data) (hm : Match (A.envAt r.k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (r.k + err.i))
    (hok : edgeOk2 [] A err 11 Sy [(0, 0, fsz)] = true)
    (hcv : (A.dirty ++ [(0, 0, fsz)]).all (covered [] [] A err) = true)
    (hv : asmValid (word r.prog · pc) = false) : r.In S err (PErr rt r) st' :=
  to_err hr hS hA hc hP.1 hm hpc hok hcv (programNewE_err_pc hP.1.1 hP.2.2.2.1 hv)

/-- What a check's step reaches: `err`, or the cut `j` with the check left `rest`. -/
def ChkOut (rt : Runtime) (S : Nat) (r : Run) (j : Nat) (rest : (Nat → Nat) → Bool) (pc : Nat)
    (st : MachineState) : Prop :=
  r.In S err (PErr rt r) st ∨ ∃ g, r.At S (chk j) (PChk rt r rest pc) g st

/-- **`.LBB188_102`**: slot `7`. -/
theorem arm102 (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (chk label_102Offset) (PChk rt r rest102 pc) g st) :
    Eventually (step1 Host.exe) (ChkOut rt S r label_104Offset rest104 pc) st := by
  obtain ⟨hP, hv⟩ := hA.p
  have hL := hP.g
  refine At2.walk hr.1 hA w102 (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (bound_dead hL (i := 5) (j := 45) rfl (by decide) (by decide) (by decide) hc.1).elim
  · have h7 := word_ne hP (i := 4) (s := 7) (ρ := 15) (by decide) rfl rfl (loopCut_elem _ (by decide)) hc.1
    exact .done _ (.inl (loop_err hr hS hA ⟨rfl, by decide +kernel⟩ hP hm hpc e102e
      (by decide +kernel) (hv.trans (zeroFrom_false (le_refl 7) (by decide) h7))))
  · have h7 := word_zero hP (i := 4) (s := 7) (ρ := 15) (by decide) rfl rfl (loopCut_elem _ (by decide)) hc.1
    exact .done _ (.inr (loop_next hr hS hA rfl hP hm hpc e102n (by decide +kernel)
      (hv.trans (zeroFrom_skip (by decide) fun s h1 h2 => by
        obtain rfl : s = 7 := by omega
        exact h7))))

/-- **`.LBB188_104`**: slot `8`. -/
theorem arm104 (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (chk label_104Offset) (PChk rt r rest104 pc) g st) :
    Eventually (step1 Host.exe) (ChkOut rt S r label_106Offset rest106 pc) st := by
  obtain ⟨hP, hv⟩ := hA.p
  have hL := hP.g
  refine At2.walk hr.1 hA w104 (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (bound_dead hL (i := 6) (j := 46) rfl (by decide) (by decide) (by decide) hc.1).elim
  · have h8 := word_ne hP (i := 5) (s := 8) (ρ := 16) (by decide) rfl rfl (loopCut_elem _ (by decide)) hc.1
    exact .done _ (.inl (loop_err hr hS hA ⟨rfl, by decide +kernel⟩ hP hm hpc e104e
      (by decide +kernel) (hv.trans (zeroFrom_false (le_refl 8) (by decide) h8))))
  · have h8 := word_zero hP (i := 5) (s := 8) (ρ := 16) (by decide) rfl rfl (loopCut_elem _ (by decide)) hc.1
    exact .done _ (.inr (loop_next hr hS hA rfl hP hm hpc e104n (by decide +kernel)
      (hv.trans (zeroFrom_skip (by decide) fun s h1 h2 => by
        obtain rfl : s = 8 := by omega
        exact h8))))

/-- **`.LBB188_106`**: slots `9` to `14`. -/
theorem arm106 (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (chk label_106Offset) (PChk rt r rest106 pc) g st) :
    Eventually (step1 Host.exe) (ChkOut rt S r label_118Offset rest118 pc) st := by
  obtain ⟨hP, hv⟩ := hA.p
  have hL := hP.g
  -- slot `s` (region `11 + i`) nonzero: the check fails
  have bad : ∀ {st' : MachineState} {Sy : SState} (i s : Nat), i < 13 → cols.getD i 0 = s →
      9 ≤ s → Match ((chk label_106Offset).envAt r.k g st.data) Sy st'.data →
      st'.pc = Host.addrOf (r.k + err.i) →
      edgeOk2 [] (chk label_106Offset) err 11 Sy [(0, 0, fsz)] = true →
      (!CmpOp.apply .eq .W64 (((chk label_106Offset).envAt r.k g st.data).load (11 + i) 0 8)
        (BitVec.ofNat 64 0)) = true →
      Eventually (step1 Host.exe) (ChkOut rt S r label_118Offset rest118 pc) st' :=
    fun i s hi hs h9 hm hpc hok hc => .done _ (.inl (loop_err hr hS hA ⟨rfl, by decide +kernel⟩ hP
      hm hpc hok (by decide +kernel) (hv.trans (zeroFrom_false h9 (hs ▸ cols_lt hi)
        (word_ne hP hi hs rfl (loopCut_elem _ hi) hc)))))
  have z : ∀ (i s : Nat), i < 13 → cols.getD i 0 = s →
      (!CmpOp.apply .eq .W64 (((chk label_106Offset).envAt r.k g st.data).load (11 + i) 0 8)
        (BitVec.ofNat 64 0)) = false → word r.prog s pc = 0 :=
    fun i s hi hs hc => word_zero hP hi hs rfl (loopCut_elem _ hi) hc
  refine At2.walk hr.1 hA w106 (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (bound_dead hL (i := 4) (j := 44) rfl (by decide) (by decide) (by decide) hc.1).elim
  · exact bad 6 9 (by decide) rfl (by decide) hm hpc e106e1 hc.1
  · exact (bound_dead hL (i := 10) (j := 50) rfl (by decide) (by decide) (by decide) hc.1).elim
  · exact bad 7 10 (by decide) rfl (by decide) hm hpc e106e3 hc.1
  · exact (bound_dead hL (i := 9) (j := 49) rfl (by decide) (by decide) (by decide) hc.1).elim
  · exact bad 8 11 (by decide) rfl (by decide) hm hpc e106e5 hc.1
  · exact (bound_dead hL (i := 12) (j := 52) rfl (by decide) (by decide) (by decide) hc.1).elim
  · exact bad 9 12 (by decide) rfl (by decide) hm hpc e106e7 hc.1
  · exact (bound_dead hL (i := 2) (j := 42) rfl (by decide) (by decide) (by decide) hc.1).elim
  · exact bad 10 13 (by decide) rfl (by decide) hm hpc e106e9 hc.1
  · exact (bound_dead hL (i := 11) (j := 51) rfl (by decide) (by decide) (by decide) hc.1).elim
  · exact bad 11 14 (by decide) rfl (by decide) hm hpc e106e11 hc.1
  · have z14 := z 11 14 (by decide) rfl hc.1
    have z13 := z 10 13 (by decide) rfl hc.2.2.1
    have z12 := z 9 12 (by decide) rfl hc.2.2.2.2.1
    have z11 := z 8 11 (by decide) rfl hc.2.2.2.2.2.2.1
    have z10 := z 7 10 (by decide) rfl hc.2.2.2.2.2.2.2.2.1
    have z9 := z 6 9 (by decide) rfl hc.2.2.2.2.2.2.2.2.2.2.1
    refine .done _ (.inr (loop_next hr hS hA rfl hP hm hpc e106n (by decide +kernel)
      (hv.trans ((zeroFrom_skip (by decide) fun s h1 h2 => ?_).trans (zeroFrom_15 _)))))
    obtain rfl | rfl | rfl | rfl | rfl | rfl : s = 9 ∨ s = 10 ∨ s = 11 ∨ s = 12 ∨ s = 13 ∨ s = 14 :=
      by omega
    exacts [z9, z10, z11, z12, z13, z14]

/-- **`.LBB188_126`**: a `DEREF`'s flags, slots `7` and `8`. -/
theorem arm126 (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (chk label_126Offset) (PChk rt r rest126 pc) g st) :
    Eventually (step1 Host.exe) (ChkOut rt S r label_106Offset rest106 pc) st := by
  obtain ⟨hP, hv⟩ := hA.p
  have hL := hP.g
  obtain ⟨l7, lt7⟩ := load_at (c := chk label_126Offset) hP (i := 4) (s := 7) (ρ := 15) (by decide) rfl rfl
    (loopCut_elem _ (by decide))
  obtain ⟨l8, lt8⟩ := load_at (c := chk label_126Offset) hP (i := 5) (s := 8) (ρ := 16) (by decide) rfl rfl
    (loopCut_elem _ (by decide))
  have bad : ∀ {st' : MachineState} {Sy : SState},
      Match ((chk label_126Offset).envAt r.k g st.data) Sy st'.data →
      st'.pc = Host.addrOf (r.k + err.i) →
      edgeOk2 [] (chk label_126Offset) err 11 Sy [(0, 0, fsz)] = true →
      derefOk (word r.prog · pc) = false →
      Eventually (step1 Host.exe) (ChkOut rt S r label_106Offset rest106 pc) st' :=
    fun hm hpc hok hd => .done _ (.inl (loop_err hr hS hA ⟨rfl, by decide +kernel⟩ hP hm hpc hok
      (by decide +kernel) (by rw [hv]; show (derefOk _ && _) = false; rw [hd, Bool.false_and])))
  have good : ∀ {st' : MachineState} {Sy : SState},
      Match ((chk label_126Offset).envAt r.k g st.data) Sy st'.data →
      st'.pc = Host.addrOf (r.k + label_106Offset) →
      edgeOk2 [] (chk label_126Offset) (chk label_106Offset) 24 Sy [(0, 0, fsz)] = true →
      derefOk (word r.prog · pc) = true →
      Eventually (step1 Host.exe) (ChkOut rt S r label_106Offset rest106 pc) st' :=
    fun hm hpc hok hd => .done _ (.inr (loop_next hr hS hA rfl hP hm hpc hok (by decide +kernel)
      (by rw [hv]; show (derefOk _ && _) = _; rw [hd, Bool.true_and]; rfl)))
  have e7 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (word r.prog 7 pc)) (BitVec.ofNat 64 1) =
      decide (word r.prog 7 pc = 1) := cmp_eq_ofNat lt7 (by decide)
  have z7 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (word r.prog 7 pc)) (BitVec.ofNat 64 0) =
      decide (word r.prog 7 pc = 0) := cmp_eq_ofNat lt7 (by decide)
  have z8 : CmpOp.apply .eq .W64 (BitVec.ofNat 64 (word r.prog 8 pc)) (BitVec.ofNat 64 0) =
      decide (word r.prog 8 pc = 0) := cmp_eq_ofNat lt8 (by decide)
  have u8 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (word r.prog 8 pc)) (BitVec.ofNat 64 2) =
      decide (word r.prog 8 pc < 2) := cmp_ult_ofNat lt8 (by decide)
  refine At2.walk hr.1 hA w126 (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (bound_dead hL (i := 5) (j := 45) rfl (by decide) (by decide) (by decide) hc.1).elim
  · exact (bound_dead' hL (i := 6) (j := 46) rfl (by decide) (by decide) (by decide) hc.1).elim
  · -- `(1, 0)`
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (((chk label_126Offset).envAt r.k g st.data).load 16 0 8)
        (((chk label_126Offset).envAt r.k g st.data).load 16 0 8)) (BitVec.ofNat 64 0) = true := hc.1
    have c2 : CmpOp.apply .eq .W64 (((chk label_126Offset).envAt r.k g st.data).load 15 0 8)
        (BitVec.ofNat 64 1) = true := hc.2.1
    rw [and_self_W64, l8, z8, decide_eq_true_iff] at c1
    rw [l7, e7, decide_eq_true_iff] at c2
    exact good hm hpc e126n2 (by rw [derefOk_eq, c1, c2]; rfl)
  · -- `(1, ≠ 0)`
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (((chk label_126Offset).envAt r.k g st.data).load 16 0 8)
        (((chk label_126Offset).envAt r.k g st.data).load 16 0 8)) (BitVec.ofNat 64 0) = false := hc.1
    have c2 : CmpOp.apply .eq .W64 (((chk label_126Offset).envAt r.k g st.data).load 15 0 8)
        (BitVec.ofNat 64 1) = true := hc.2.1
    rw [and_self_W64, l8, z8, decide_eq_false_iff_not] at c1
    rw [l7, e7, decide_eq_true_iff] at c2
    exact bad hm hpc e126e2 (by rw [derefOk_eq, c2]; simp [c1])
  · -- slot `7` neither `0` nor `1`
    have c1 : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (((chk label_126Offset).envAt r.k g st.data).load 15 0 8)
        (((chk label_126Offset).envAt r.k g st.data).load 15 0 8)) (BitVec.ofNat 64 0)) = true := hc.1
    have c2 : CmpOp.apply .eq .W64 (((chk label_126Offset).envAt r.k g st.data).load 15 0 8)
        (BitVec.ofNat 64 1) = false := hc.2.1
    rw [and_self_W64, l7, z7] at c1
    rw [l7, e7, decide_eq_false_iff_not] at c2
    have c1' : word r.prog 7 pc ≠ 0 := by simpa using c1
    exact bad hm hpc e126e3 (by rw [derefOk_eq]; simp [c1', c2])
  · -- `(0, 0)` or `(0, 1)`
    have c1 : CmpOp.apply .ult .W64 (((chk label_126Offset).envAt r.k g st.data).load 16 0 8)
        (BitVec.ofNat 64 2) = true := hc.1
    have c2 : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (((chk label_126Offset).envAt r.k g st.data).load 15 0 8)
        (((chk label_126Offset).envAt r.k g st.data).load 15 0 8)) (BitVec.ofNat 64 0)) = false :=
      hc.2.1
    rw [l8, u8, decide_eq_true_iff] at c1
    rw [and_self_W64, l7, z7] at c2
    have c2' : word r.prog 7 pc = 0 := by simpa using c2
    refine good hm hpc e126n4 ?_
    rw [derefOk_eq, c2']
    rcases (by omega : word r.prog 8 pc = 0 ∨ word r.prog 8 pc = 1) with h | h <;> rw [h] <;> rfl
  · -- slot `8` at least `2`
    have c1 : CmpOp.apply .ult .W64 (((chk label_126Offset).envAt r.k g st.data).load 16 0 8)
        (BitVec.ofNat 64 2) = false := hc.1
    have c2 : (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (((chk label_126Offset).envAt r.k g st.data).load 15 0 8)
        (((chk label_126Offset).envAt r.k g st.data).load 15 0 8)) (BitVec.ofNat 64 0)) = false :=
      hc.2.1
    rw [l8, u8, decide_eq_false_iff_not] at c1
    rw [and_self_W64, l7, z7] at c2
    have c2' : word r.prog 7 pc = 0 := by simpa using c2
    exact bad hm hpc e126e4 (by
      rw [derefOk_eq, c2']
      simp [show word r.prog 8 pc ≠ 0 by omega, show word r.prog 8 pc ≠ 1 by omega])

/-- **`.LBB188_121`**: a `KECCAK`'s flag word, slot `14`. -/
theorem arm121 (hr : r.Ok rt S) (hS : fsz ≤ S) {pc : Nat} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At S (chk label_121Offset) (PChk rt r rest121 pc) g st) :
    Eventually (step1 Host.exe) (ChkOut rt S r label_118Offset rest118 pc) st := by
  obtain ⟨hP, hv⟩ := hA.p
  have hL := hP.g
  obtain ⟨l14, lt14⟩ := load_at (c := chk label_121Offset) hP (i := 11) (s := 14) (ρ := 22) (by decide) rfl rfl
    (loopCut_elem _ (by decide))
  have hk := kec_ok (((chk label_121Offset).envAt r.k g st.data).load 22 0 8)
  have h14 : (((chk label_121Offset).envAt r.k g st.data).load 22 0 8).toNat = word r.prog 14 pc := by
    rw [l14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt14]
  rw [h14] at hk
  have bad : ∀ {st' : MachineState} {Sy : SState},
      Match ((chk label_121Offset).envAt r.k g st.data) Sy st'.data →
      st'.pc = Host.addrOf (r.k + err.i) →
      edgeOk2 [] (chk label_121Offset) err 11 Sy [(0, 0, fsz)] = true →
      ProverAsm.Model.Shim.keccakFlagsAreValid (word r.prog 14 pc) = false →
      Eventually (step1 Host.exe) (ChkOut rt S r label_118Offset rest118 pc) st' :=
    fun hm hpc hok hd => .done _ (.inl (loop_err hr hS hA ⟨rfl, by decide +kernel⟩ hP hm hpc hok
      (by decide +kernel) (by rw [hv]; show (_ && _) = false; rw [hd, Bool.false_and])))
  refine At2.walk hr.1 hA w121 (by simp [AllOf, Stop.RetOk]) ⟨fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (bound_dead hL (i := 11) (j := 51) rfl (by decide) (by decide) (by decide) hc.1).elim
  · have c1 : kec5 (((chk label_121Offset).envAt r.k g st.data).load 22 0 8) = true := hc.1
    rw [c1] at hk
    exact bad hm hpc e121e1 (by simpa using hk.symm)
  · have c1 : kec10 (((chk label_121Offset).envAt r.k g st.data).load 22 0 8) = true := hc.1
    rw [c1] at hk
    exact bad hm hpc e121e2 (by simpa using hk.symm)
  · have c1 : kecBig (((chk label_121Offset).envAt r.k g st.data).load 22 0 8) = true := hc.1
    rw [c1] at hk
    exact bad hm hpc e121e3 (by simpa using hk.symm)
  · have c1 : kecPop (((chk label_121Offset).envAt r.k g st.data).load 22 0 8) = true := hc.1
    have c2 : kecBig (((chk label_121Offset).envAt r.k g st.data).load 22 0 8) = false := hc.2.1
    have c3 : kec10 (((chk label_121Offset).envAt r.k g st.data).load 22 0 8) = false := hc.2.2.1
    have c4 : kec5 (((chk label_121Offset).envAt r.k g st.data).load 22 0 8) = false := hc.2.2.2.1
    rw [c1, c2, c3, c4] at hk
    exact .done _ (.inr (loop_next hr hS hA rfl hP hm hpc e121n (by decide +kernel)
      (by rw [hv]; show (_ && _) = _; rw [← hk, Bool.true_and]; rfl)))
  · have c1 : kecPop (((chk label_121Offset).envAt r.k g st.data).load 22 0 8) = false := hc.1
    rw [c1] at hk
    exact bad hm hpc e121e4 (by simpa using hk.symm)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
