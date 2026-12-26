module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopNew
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): past an entry of the witness (625, 632)

- `WitOk`: the witness's entries in what the loop keeps of the memory: each name, and its entries' pointer and count;
- `srch_next`: past an entry of another name, to the next one, or to 687 after the last;
- `AtEnd`: the search's end: no entry of the name (687), or its first one, at `bcmp`'s return (632).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.End (StrRefAt)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- **The witness's entries**: entry `i`'s name, its entries' pointer and count `we i`. -/
structure WitOk (c : Call) (M0 : DataMem → Prop) (we : Nat → BitVec 64 × Nat) : Prop where
  ref : ∀ d, M0 d → ∀ i (hi : i < c.n), StrRefAt d (c.entryAt i + 8#64) c.names[i]
  ents : ∀ d, M0 d → ∀ i < c.n, WordAt d (c.entryAt i + BitVec.ofNat 64 32) 8 (we i).1.toNat ∧
    WordAt d (c.entryAt i + BitVec.ofNat 64 40) 8 (we i).2

/-- **The search's end**: no entry of the name, or its first one, `i`, the comparison's result zero. -/
def AtEnd [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 g1 : Nat → BitVec 64)
    (bl0 : List Region) (M0 : DataMem → Prop) (e p : BitVec 64) (s : String) (v : Nat) (h : StrHdr) (ss : List StrE)
    (ps : List Nat) (st : MachineState) : Prop :=
  (s ∉ c.names ∧ ∃ g, AtNew k c D c687 g0 g1 bl0 M0 e p s v h ss ps g st) ∨
  ∃ i, c.names[i]? = some s ∧ (∀ j < i, c.names[j]? ≠ some s) ∧ ∃ g, g 135 = c.entryAt i ∧
    (g 137).setWidth 32 = 0 ∧ AtNew k c D c632 g0 g1 bl0 M0 e p s v h ss ps g st

/-- The last entry's test. -/
def witLast : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551568) (.var 136)) (.lit 0)

end

public section

section
variable [Kraken.Labels] {E : Env}

omit [Kraken.Labels] in
/-- `48` less. -/
theorem dec48 (m : Nat) : BitVec.ofNat 64 18446744073709551568 + BitVec.ofNat 64 (48 * (m + 1)) =
    BitVec.ofNat 64 (48 * m) := by
  have h0 : BitVec.ofNat 64 18446744073709551568 + BitVec.ofNat 64 48 = 0#64 := by decide
  rw [show 48 * (m + 1) = 48 + 48 * m from (Nat.mul_succ 48 m).trans (Nat.add_comm _ _), BitVec.ofNat_add,
    ← BitVec.add_assoc, h0, BitVec.zero_add]

/-- The bytes left after an entry, and the last entry's test. -/
theorem witLast_eval {i n : Nat} (hi : i < n) (hn : 48 * n ≤ 2 ^ 64) (h : E.vars 136 = BitVec.ofNat 64 (48 * (n - i))) :
    witLast.eval E = decide (i + 1 = n) ∧
      (Sym.bin .add .W64 (.lit 18446744073709551568) (.var 136)).eval E = BitVec.ofNat 64 (48 * (n - (i + 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), (Nat.add_sub_cancel' hi).symm⟩
  rw [show i + 1 + m - i = m + 1 by rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm]] at h
  rw [Nat.add_sub_cancel_left]
  have h1 : (Sym.bin .add .W64 (.lit 18446744073709551568) (.var 136)).eval E = BitVec.ofNat 64 (48 * m) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551568) (E.vars 136) = _
    rw [h]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact dec48 m
  refine ⟨?_, h1⟩
  have hm : 48 * m < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by
    rw [Nat.add_comm]; exact Nat.lt_add_of_pos_right (Nat.succ_pos i)) (by decide)) hn
  show (low .W64 ((Sym.bin .add .W64 (.lit 18446744073709551568) (.var 136)).eval E) ==
    low .W64 (BitVec.ofNat 64 0)) = _
  rw [h1, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.zero_mod]
  constructor
  · intro h0
    rw [(Nat.mul_eq_zero.mp h0).resolve_left (by decide)]
  · intro h0
    rw [Nat.left_eq_add.mp h0]

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl0 : List Region} {M0 : DataMem → Prop}
  {g0 g1 g : Nat → BitVec 64} {st st' : MachineState} {X : Region} {o : Nat} {e p : BitVec 64} {s : String} {v : Nat}
  {h : StrHdr} {ss : List StrE} {ps : List Nat} {tm : String → Option Nat} {we : Nat → BitVec 64 × Nat} {i : Nat}

/-- **Past entry `i`**, of another name, by a leaf that writes the frame alone. -/
theorem srch_next (he : Entry c) (hS : StrA c bl0 M0 h ss ps tm) {A : Cut2} (hrsA : A.rs = rs2 ++ [(135, 48)])
    (hdA : A.dirty = lim0) (hbA : A.bounds = frameAl) (hA : AtNew k c D A g0 g1 bl0 M0 e p s v h ss ps g st)
    {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hi : i < c.n) (hb : ∀ j < i, c.names[j]? ≠ some s)
    (hne : c.names[i]? ≠ some s) (h135 : g 135 = c.entryAt i) (h136 : g 136 = BitVec.ofNat 64 (48 * (c.n - i)))
    (hc : (witLast.eval (A.envAt k g st.data) = true ∧ edgeOk2 [] A c687 12 S lim0 = true ∧
        st'.pc = Host.addrOf (k + c687.i)) ∨
      (witLast.eval (A.envAt k g st.data) = false ∧ edgeOk2 σWn A c625 12 S lim0 = true ∧
        st'.pc = Host.addrOf (k + c625.i))) :
    (s ∉ c.names ∧ ∃ g, AtNew k c D c687 g0 g1 bl0 M0 e p s v h ss ps g st') ∨
    (i + 1 < c.n ∧ (∀ j < i + 1, c.names[j]? ≠ some s) ∧ ∃ g, g 135 = c.entryAt (i + 1) ∧
      g 136 = BitVec.ofNat 64 (48 * (c.n - (i + 1))) ∧ AtNew k c D c625 g0 g1 bl0 M0 e p s v h ss ps g st') := by
  have hnw := he.witNw
  unfold NoWrap at hnw
  obtain ⟨hl, hr⟩ := witLast_eval (E := A.envAt k g st.data) hi (by omega) h136
  have hb' : ∀ j < i + 1, c.names[j]? ≠ some s := fun j hj ↦
    (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (hb j) fun h ↦ h ▸ hne
  rcases hc with ⟨h0, hk, hpc⟩ | ⟨h0, hk, hpc⟩
  · have hlast : i + 1 = c.n := of_decide_eq_true (hl.symm.trans h0)
    refine .inl ⟨fun hs ↦ ?_, _, hA.edge he hS (B := c687) (mB := []) hrsA rfl hdA rfl hbA rfl (by decide) hk hm hpc
      (fun _ ↦ fresh2_none (by decide)) fun q hq ↦ by cases hq⟩
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hs
    exact hb' j (by rw [hlast]; exact hj) (by rw [List.getElem?_eq_getElem hj, e])
  · have hlast : i + 1 ≠ c.n := of_decide_eq_false (hl.symm.trans h0)
    have hlt : i + 1 < c.n := by omega
    have h135' : gOf σWn (A.envAt k g st.data) 135 = c.entryAt (i + 1) := by
      refine (gOf_at (x := .bin .add .W64 (.lit 48) (.var 135)) rfl).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (g 135) = _
      rw [h135]
      simp only [BinOp.apply, low_W64, ext_W64, Call.entryAt]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    have h136' : gOf σWn (A.envAt k g st.data) 136 = BitVec.ofNat 64 (48 * (c.n - (i + 1))) :=
      (gOf_at (x := .bin .add .W64 (.lit 18446744073709551568) (.var 136)) rfl).trans hr
    exact .inr ⟨hlt, hb', _, h135', h136',
      hA.edge he hS (B := c625) (mB := [(135, 48)]) hrsA rfl hdA rfl hbA rfl (by decide) hk hm hpc
        (fun hkm ↦ fresh_wit he (A := A) (B := c625) hA.at' hlt rfl rfl rfl (rs2_gOf (by decide)) hkm h135')
        fun q hq ↦ by
          obtain rfl : q = (.var 135, 12, 0) := List.mem_singleton.mp hq
          exact (BitVec.add_zero _).symm⟩

#guard_axioms srch_next

end

end ProverX64V3Clmul.Execute.ExecOnce
