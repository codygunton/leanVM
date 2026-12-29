module

public import ProverAsm.Layout.X64.Build.Back.BcLoop
public import ProverAsm.Layout.X64.Build.Jobs.Counters.Common

/-!
# The bytecode counters (D5) (x86-64): the inline loop's facts

- `Slot5`, `Wrote5`, `Mid5`: the facts at a slot, after its write, and between two chunks.
- `cLen_le`, `cLen_pos`, `cLen_end`: the length of a chunk. `digit_byte`, `bytes_eval`: the bits of a slot's count.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3 ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Disp
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

section
variable [Host] (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : BuildArgs) (cd : Nat)
  (tb : BitVec 64) (m0 : MachineData) (g0 : Nat → BitVec 64) (dS : MachineData) (wins : Array Win) (b : Bufs) (l : Nat →
      BitVec 64 × Nat)
  (σ : RtState) (ba : BufAddrs) (w t j : Nat)

@[expose] public section

/-- **At slot `j` of task `t`** (2745). -/
def Slot5 (st : MachineState) : Prop :=
  ∃ g, AtT cd m0 c2745 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (w * t + j)) g st ∧ S5 a wins ba w t g
      ∧ j < cLen
    (lenOf wins 4) w t ∧
    g 285 = BitVec.ofNat 64 (w * t + j) ∧ g 286 = BitVec.ofNat 64 (8 * j) ∧
    g 289 = g0 22 + BitVec.ofNat 64 (8 * a.bytecodeCount.getD (w * t + j) 0) ∧ g 290 = colOf ba wins 4 + BitVec.ofNat 64
        (8 * (w * t + j))

/-- **Slot `j` of task `t` is written** (2756). -/
def Wrote5 (st : MachineState) : Prop :=
  ∃ g, AtT cd m0 c2756 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (w * t + j + 1)) g st ∧
      S5 a wins ba w t g ∧ j < cLen
    (lenOf wins 4) w t ∧
    g 285 = BitVec.ofNat 64 (w * t + j) ∧ g 286 = BitVec.ofNat 64 (8 * j)

/-- **Before task `t`'s first slot** (2743). -/
def Mid5 (st : MachineState) : Prop :=
  ∃ g, AtT cd m0 c2743 (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba (w * t)) g st ∧ S5 a wins ba w t g ∧
      g 285 = BitVec.ofNat 64 (w * t)

end

end

public section

theorem cLen_le {n w t j : Nat} (ht : w * t < n) (hj : j < cLen n w t) : w * t + j < n := by unfold cLen at hj; omega

theorem cLen_pos {n w t : Nat} (ht : w * t < n) (hw : 0 < w) : 0 < cLen n w t := by unfold cLen; omega

/-- After a task's last slot. -/
theorem cLen_end {n w t j : Nat} (hj : j + 1 = cLen n w t) : (n ≤ w * (t + 1) → w * t < n → w * t + j + 1 = n) ∧
    (w * (t + 1) < n → w * t + j + 1 = w * (t + 1)) := by
  unfold cLen at hj
  rw [Nat.mul_succ]
  exact ⟨fun h1 h2 ↦ by omega, fun h ↦ by omega⟩

/-- A digit of a word is the byte that a walk writes. -/
theorem digit_byte (v : BitVec 64) (i : Nat) : UInt8.ofNat (v.toNat / 256 ^ i) = Sym.byteOf v i := by
  unfold Sym.byteOf
  rw [Nat.pow_mul]

/-- The slots from the chunk's first on. -/
theorem rest_eval [Kraken.Labels] {E : Env} {n w t : Nat} (h1 : E.vars 275 = BitVec.ofNat 64 n)
    (h2 : E.vars 276 = BitVec.ofNat 64 w)
    (h3 : E.vars 281 = -BitVec.ofNat 64 t) (hn : n < 2 ^ 64) (ht : w * t < n) : restS.eval E = BitVec.ofNat 64
    (n - w * t) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.vars 276) (E.vars 281)) (E.vars 275) = _
  rw [h1, h2, h3]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.mul_neg, ← BitVec.ofNat_mul, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, mod64 hn, mod64 (show w * t < 2 ^ 64 by omega), mod64 (show n - w * t < 2 ^ 64 by omega)]
  omega

/-- The bytes of a task's chunk. -/
theorem bytes_eval [Kraken.Labels] {E : Env} {n w t : Nat} (h2 : E.vars 276 = BitVec.ofNat 64 w)
    (hr : restS.eval E = BitVec.ofNat 64 (n - w * t))
    (hw : w < 2 ^ 64) (hn : n - w * t < 2 ^ 64) :
    (Sym.bin .shl .W64 (.ite (.cmp .ult .W64 (.var 276) restS) (.var 276) restS) (.lit 3)).eval E = BitVec.ofNat 64
    (8 * cLen n w t) := by
  show BinOp.apply .shl .W64 (if (SBool.cmp .ult .W64 (.var 276) restS).eval E = true then E.vars 276 else restS.eval E)
      (BitVec.ofNat 64 3) = _
  rw [ult_eval (E := E) (x := .var 276) (y := restS) h2 hr hw hn, hr, h2, ← apply_ite (BitVec.ofNat 64),
      Counters.shl3_apply]
  unfold cLen
  congr 2
  by_cases hx : w < n - w * t
  · rw [decide_eq_true hx, ite_eq_left rfl, Nat.min_eq_left (Nat.le_of_lt hx)]
  · rw [decide_eq_false hx, ite_eq_right Bool.false_ne_true, Nat.min_eq_right (Nat.le_of_not_lt hx)]

section
variable [Host] {Q : BitVec 64 × BitVec 64} {rt₀ rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell tb
    : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {cd κ : Nat}
  {m0 dS : MachineData} {g0 g g' : Nat → BitVec 64} {wins : Array Win} {b : Bufs} {l : Nat → BitVec 64 × Nat}
      {σ : RtState} {ba : BufAddrs}
    {w t i j : Nat}
  {st : MachineState}

/-- The ghosts of a slot's three regions. -/
theorem set3 {A : Cut2} {m : Nat} {g : Nat → BitVec 64} (hA : AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS
    wins b l σ ba m) g st)
    (h1 : ∀ p ∈ A.rs, p.1 ≠ 288 ∧ p.1 ≠ 289 ∧ p.1 ≠ 290)
    (h2 : stFree (some 288) A.S = true ∧ stFree (some 289) A.S = true ∧ stFree (some 290) A.S = true)
    (x y z : BitVec 64) :
    ∃ g1, AtT cd m0 A (I5 rt S σ0 T pool wp cell sc a tb m0 g0 dS wins b l σ ba m) g1 st ∧ g1 288 = x ∧ g1 289 = y ∧
        g1 290 = z ∧
      ∀ j, j ≠ 288 → j ≠ 289 → j ≠ 290 → g1 j = g j := by
  have I := hA.p
  refine ⟨setG (setG (setG g 288 x) 289 y) 290 z, At2.update (At2.update (At2.update hA (by decide) (fun p hp ↦
      (h1 p hp).1) h2.1 (fun _ ↦ Iff.rfl)
    (I.ghost fun j hj ↦ setG_ne (by omega))) (by decide) (fun p hp ↦ (h1 p hp).2.1) h2.2.1 (fun _ ↦ Iff.rfl)
    (I.ghost fun j hj ↦ by rw [setG_ne (by omega), setG_ne (by omega)])) (by decide) (fun p hp ↦ (h1 p hp).2.2) h2.2.2
    (fun _ ↦ Iff.rfl)
    (I.ghost fun j hj ↦ by rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]), ?_, ?_, setG_eq,
    fun j h1 h2 h3 ↦ ?_⟩
  · rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
  · rw [setG_ne (by decide), setG_eq]
  · rw [setG_ne h3, setG_ne h2, setG_ne h1]

omit [Host] in
/-- A ghost that an edge leaves. -/
theorem gOf_same [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} {E : Env} (h : sameG σ j = true) :
    gOf σ E j = E.vars j := by
  unfold sameG at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact gOf_none (beq_iff_eq.1 h)
  · exact gOf_some h

end

end

end ProverAsm.Layout.X64.Build.Back
