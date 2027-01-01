module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopNext
public import ProverX64V3Clmul.Execute.ExecOnce.LoopMark
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `pops` and `stream_of` dropped (993 to 1026)

After the marks `Plan::new` drops what only its loop needed: `pops`' buffer (993), then `stream_of`'s table (1009),
whose block starts at its buckets, `24 (mask + 1)` bytes rounded up to 16 below the control bytes.

- `c993_step`: `pops`' buffer freed if there is one;
- `and_neg16`, `tab_start`: the block's start as the code computes it;
- `c1009_step`: the table freed if there is one. The code skips the call for a table of no bytes too, which none is: a
  live block has fewer than `2 ^ 61` bytes;
- `frees_step`: both.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- The buckets' bytes but the last one's, `24 mask`, rounded down to 16. -/
def tabS : Sym :=
  .bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.var 63) (.lit 8))
    (.bin .mul .W64 (.bin .mul .W64 (.var 63) (.lit 8)) (.lit 2))) (.lit 18446744073709551600)

/-- The table's block. -/
def tabPS : Sym := .bin .add .W64 (.lit 18446744073709551584) (.bin .sub .W64 (.var 62) tabS)

end

public section

/-- `andq $-16`. -/
theorem and_neg16 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 18446744073709551600 = BitVec.ofNat 64 (n / 16 * 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (by decide : 18446744073709551600 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : n / 16 * 16 < 2 ^ 64)]
  have e1 : 18446744073709551600 = (2 ^ 60 - 1) <<< 4 := by decide
  have e2 : n / 16 * 16 = (n >>> 4) <<< 4 := by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [e1, e2]
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ i
  · rw [show 4 + (i - 4) = i by omega, decide_eq_true (show i ≥ 4 from h4), Bool.true_and, Bool.true_and]
    by_cases h : i - 4 < 60
    · rw [decide_eq_true h, Bool.and_true]
    · rw [decide_eq_false h, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · rw [decide_eq_false (show ¬ i ≥ 4 from h4), Bool.false_and, Bool.false_and, Bool.and_false]

/-- `x - t - 32`, as the code forms it. -/
theorem sub_start (x : BitVec 64) (t : Nat) :
    BitVec.ofNat 64 18446744073709551584 + (x - BitVec.ofNat 64 t) = x - BitVec.ofNat 64 (t + 32) := by
  bv_omega

section
variable [Kraken.Labels] {E : Env} {ctrl : BitVec 64} {m : Nat}

theorem tabS_eval (h63 : E.vars 63 = BitVec.ofNat 64 m) (hm : 24 * m < 2 ^ 64) :
    tabS.eval E = BitVec.ofNat 64 (24 * m / 16 * 16) := by
  simp only [tabS, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [h63, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, show m * 8 + m * 8 * 2 = 24 * m by omega,
    and_neg16 hm]

/-- **The block's start**: the control bytes less the buckets' bytes rounded up to 16. -/
theorem tab_start (h62 : E.vars 62 = ctrl) (h63 : E.vars 63 = BitVec.ofNat 64 m) (hm : 24 * m < 2 ^ 64) :
    tabPS.eval E = ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (m + 1)) := by
  have h1 : tabPS.eval E = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551584)
      (BinOp.apply .sub .W64 (E.vars 62) (tabS.eval E)) := rfl
  have h2 : HashTable.ctrlOff 24 (m + 1) = 24 * m / 16 * 16 + 32 := by
    unfold HashTable.ctrlOff
    omega
  rw [h1, tabS_eval h63 hm, h62, h2]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact sub_start ctrl _

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl : List Region} {M M1 M' : DataMem → Prop}
  {g0 g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop} {v : VecHdr}
  {ctrl : BitVec 64} {m : Nat}

/-- **993's step**: `pops`' buffer freed if there is one. -/
theorem c993_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S) (h59 : g 59 = v.cap)
    (h60 : g 60 = v.ptr) (hnd : ∀ b ∈ v.block 8, b ∉ bl) (hM : HeldM c (v.block 8 ++ bl) M) (hM' : HeldM c bl M')
    (hMM : ∀ d, M d → M' d) (hA : AtD k c D c993 P g st) (hP : PAft c g0 (v.block 8 ++ bl) M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = g j) ∧ AtD k c D c1009 (PAft c g0 bl M') g' st') st := by
  obtain ⟨w0, w1, -⟩ := w993
  have h := opt_free he hl hfree (A := c993) (B := c1009) rfl rfl rfl rfl rfl rfl rfl rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) rfl ok_c993 ⟨w0, w1⟩ call_c993_1 hnd hM hM' hMM hA hP
  refine At2.walk hp hA wk993 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (h.1 st' hm ?_ hpc), fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : g 59 = 0 := of_decide_eq_true (cmp0E.symm.trans hc.1)
    unfold VecHdr.block
    rw [ite_eq_left (h59.symm.trans h0)]
  · have h0 : g 59 ≠ 0 := of_decide_eq_false (cmp0E.symm.trans hc.1)
    exact h.2 st1 (v.ptr, 8 * v.cap.toNat) hm (by
      unfold VecHdr.block
      rw [ite_eq_right fun h1 ↦ h0 (h59.trans h1)]) h60 hpc

/-- **1009's step**: `stream_of`'s table freed if there is one. -/
theorem c1009_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S) (h62 : g 62 = ctrl)
    (h63 : g 63 = BitVec.ofNat 64 m) (hm64 : m < 2 ^ 64) (hnd : ∀ b ∈ HashTable.block 24 ctrl m, b ∉ bl)
    (hM : HeldM c (HashTable.block 24 ctrl m ++ bl) M) (hM' : HeldM c bl M') (hMM : ∀ d, M d → M' d)
    (hA : AtD k c D c1009 P g st) (hP : PAft c g0 (HashTable.block 24 ctrl m ++ bl) M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = g j) ∧ AtD k c D c1026 (PAft c g0 bl M') g' st') st := by
  obtain ⟨-, -, hW⟩ := w993
  obtain ⟨-, -, hk2⟩ := ok_c1009
  obtain ⟨r1, r2, -⟩ := call_c1009_2
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 63) (.var 63)) (.lit 0)).eval (c1009.envAt k g st.data) =
      decide (m = 0) := by
    refine eqS_eval (x := m) (y := 0) ?_ rfl hm64 (by decide)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact h63
  -- an allocated table's size
  have size : m ≠ 0 → HashTable.ctrlOff 24 (m + 1) + m + 1 + 16 < 2 ^ 63 := fun h0 ↦ by
    obtain ⟨σ', hrt⟩ := hP.rt
    have hX : (ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (m + 1)), HashTable.ctrlOff 24 (m + 1) + m + 1 + 16) ∈
        HashTable.block 24 ctrl m ++ bl := List.mem_append_left _ (by
      unfold HashTable.block
      rw [ite_eq_right h0]
      exact List.mem_singleton_self _)
    exact Nat.lt_trans (hrt.at'.2.1.2.2 _ ((hrt.live _).mpr (.inl hX))).2.2.2.1 (by decide)
  refine At2.walk hp hA wk1009 ⟨trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no table
    have h0 := of_decide_eq_true (hz.symm.trans hc.1)
    have hP1 : PAft c g0 bl M g st.data := by
      rw [h0] at hP
      exact hP
    have hD := edge_D he (A := c1009) (B := c1026) (mA := []) (mB := []) rfl rfl rfl rfl rfl rfl (σ := []) (by decide)
      ok_c1009F hA (M := M') { hP1 with mem := hMM _ hP1.mem } hM' hm hpc (fun _ _ ↦ fresh2_none (by decide))
      (fun q hq ↦ by cases hq)
    exact .done _ ⟨_, fun _ ↦ rfl, hD⟩
  · -- a table of no bytes: dead
    exfalso
    have hs := size (of_decide_eq_false (hz.symm.trans hc.2.1))
    unfold HashTable.ctrlOff at hs
    have h1 := eqS_eval (E := c1009.envAt k g st.data) (b := .lit 18446744073709551567) (y := 18446744073709551567)
      (add_eval (b := .var 63) (tabS_eval (E := c1009.envAt k g st.data) h63 (by omega)) h63) rfl (by omega) (by decide)
    have h2 := of_decide_eq_true (h1.symm.trans hc.1)
    omega
  · -- `free`
    have h0 := of_decide_eq_false (hz.symm.trans hc.2.1)
    have hs := size h0
    unfold HashTable.ctrlOff at hs
    have hbk : HashTable.block 24 ctrl m = [(ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (m + 1)),
        HashTable.ctrlOff 24 (m + 1) + m + 1 + 16)] := by
      unfold HashTable.block
      rw [ite_eq_right h0]
    rw [hbk] at hP hM hnd
    exact free_ret he hl hfree (A := c1009) (B := c1026) rfl rfl rfl rfl rfl rfl rfl rfl
      (fun q hq ↦ absurd hq List.not_mem_nil) rfl hk2 hW (fun _ h ↦ limP_off rfl h) ⟨r1, r2⟩
      (tab_start (E := c1009.envAt k g st.data) h62 h63 (by omega)) (hnd _ (List.mem_singleton_self _)) hM hM' hMM hA hP
      hm hpc

/-- **`pops` and `stream_of` dropped**: from 993 to 1026, `bl` left. -/
theorem frees_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hfree : FreeSpec c.rt c.S) (h59 : g 59 = v.cap)
    (h60 : g 60 = v.ptr) (h62 : g 62 = ctrl) (h63 : g 63 = BitVec.ofNat 64 m) (hm64 : m < 2 ^ 64)
    (hnd : ∀ b ∈ v.block 8, b ∉ HashTable.block 24 ctrl m ++ bl) (hnd' : ∀ b ∈ HashTable.block 24 ctrl m, b ∉ bl)
    (hM : HeldM c (v.block 8 ++ (HashTable.block 24 ctrl m ++ bl)) M)
    (hM1 : HeldM c (HashTable.block 24 ctrl m ++ bl) M1)
    (hM' : HeldM c bl M') (h1 : ∀ d, M d → M1 d) (h2 : ∀ d, M1 d → M' d) (hA : AtD k c D c993 P g st)
    (hP : PAft c g0 (v.block 8 ++ (HashTable.block 24 ctrl m ++ bl)) M g st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', (∀ j, g' j = g j) ∧ AtD k c D c1026 (PAft c g0 bl M') g' st') st :=
  (c993_step hp he hl hfree h59 h60 hnd hM hM1 h1 hA hP).bind fun _ ⟨_, hg, hB⟩ ↦
    (c1009_step hp he hl hfree ((hg 62).trans h62) ((hg 63).trans h63) hm64 hnd' hM1 hM' h2 hB hB.p).mono
      fun _ ⟨g'', hg', hC⟩ ↦ ⟨g'', fun j ↦ (hg' j).trans (hg j), hC⟩

#guard_axioms c993_step
#guard_axioms c1009_step
#guard_axioms frees_step

end

end ProverX64V3Clmul.Execute.ExecOnce
