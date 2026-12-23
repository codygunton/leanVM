module

public import ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E2.HintStep
public import ProverX64V3Clmul.Execute.WalkMem.E2.Model
public import ProverX64V3Clmul.Execute.WalkMem.E2.Words
public import ProverX64V3Clmul.Execute.WalkMem.E2.CellEntry
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Bits
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Body
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Get
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit

/-!
# `walk::<Mem>`'s `DigitDecomposeExp` handler (x86-64): the logarithm and the start

From `HintPre` at the entry (`.LBB484_43`, 343): the value's cell (`cell_entry`, `OutOfMemory` past
`MAX_CELLS`), `Mem::get` (`get_word`), `in_k` and `bounded_dlog(x, nbits)` (`dlog_call`); at 1465
`bounded_dlog`'s tag (`NotAGPower`), `n` to slots `112` and `720`, and the start: `start`, or the
start cell's check (`OutOfMemory`), `Mem::get`, `in_k`, `bounded_dlog(y, 7)` and its tag (2625).
`front_step`: `HintPost` on the way's errors, or `AtBits` (2628) with the model's `x`, `n`, `s`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec WordE)
open ProverX64V3Clmul.Hints (DlogSpec dlogFrame)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells runHint inK)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open LeanVM.Prover (Exec.BitsDest)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval ult_lit_eval Match.slotWord)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt sHint)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecomposeExp (FaultCall FaultRet)
open ProverX64V3Clmul.Execute.WalkMem.E2.ExpPow (keeps reg_of_keeps)

@[expose] public section

/-- **At `bits_base`** (`.LBB484_438`, 2628): `HintInv` at `s1` holding `s`'s `Mem`, R14 the hint
`h`, RBP the `Mem`; RBX the start `sv`; `n`'s low word at slot `112`, its high word at `720`. -/
def AtBits [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (m : MachineData) (h : BitVec 64)
    (nv sv : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2628) ∧ ∃ s1 : LS, s1.mem = s.mem ∧ HintInv c s L m h s1 st.data ∧
    reg st.data .r14 = h ∧ reg st.data .rbp = c.ma ∧ reg st.data .rbx = BitVec.ofNat 64 sv ∧
    WordAt st.data.dmem (c.slot 112) 8 (nv % 2 ^ 64) ∧
    WordAt st.data.dmem (c.slot 720) 8 (nv / 2 ^ 64)

section
variable [Kraken.Labels] {env : Env}

/-- `None`: the tag's low bit clear. -/
theorem noneC_eval {r : Option Nat}
    (h : env.load 0 760 1 = BitVec.ofNat 64 (if r.isSome then 1 else 0)) :
    noneC.eval env = r.isNone := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.load 0 760 1) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0) = _
  rw [h]
  cases r <;> simp only [Option.isSome_some, Option.isSome_none, Option.isNone_some,
    Option.isNone_none, Bool.false_eq_true, ↓reduceIte] <;> decide

/-- `start_cell`'s tag byte `t` (`0` or `1`). -/
theorem noCellC_eval {t : Nat} (h : env.load 5 32 1 = BitVec.ofNat 64 t) (ht : t < 2) :
    noCellC.eval env = decide (t = 0) := by
  show CmpOp.apply .eq .W8 (env.load 5 32 1) (BitVec.ofNat 64 0) = _
  rw [h]
  interval_cases t <;> decide

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- The `Mem`'s pointer (region `2`). -/
theorem ptr2_eval {d : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64} :
    (Sym.ptr 2 0).eval (c.env d ex ro ret) = c.ma :=
  (eval_ptr (c.env_base_fixed _ _ _ _ (j := 2) rfl) 0).trans (BitVec.add_zero _)

omit [Host] in
/-- A slot below `752` or past `784` misses `bounded_dlog`'s result, and lies in the walk's frame. -/
theorem slot_off752 (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat}
    (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n) (ho : o + n ≤ 752 ∨ 784 ≤ o) {p : BitVec 64}
    (hp : InRange (c.slot o) n p) : InRange c.R walkFrame p ∧ ¬ InRange (c.slot 752) 32 p := by
  refine ⟨E3.slot_above hnw hle hn hp, fun h' ↦ ?_⟩
  have a := slot_range hnw hle hn hp
  have b := slot_range hnw (o := 752) (n := 32) (by decide) (by decide) h'
  omega

omit [Host] in
/-- **A slot's word kept by a `bounded_dlog` call** (`AtDlogG`'s frame clause). -/
theorem word_off752 {d d' : DataMem} (hnw : NoWrap (c.R - 8#64) frameBytes) {o n w : Nat}
    (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n) (ho : o + n ≤ 752 ∨ 784 ≤ o)
    (hk : ∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 752) 32 p → d'.get? p = d.get? p)
    (hw : WordAt d (c.slot o) n w) : WordAt d' (c.slot o) n w :=
  wordAt_keep hw fun p hp ↦ hk p (slot_off752 hnw hle hn ho hp).1 (slot_off752 hnw hle hn ho hp).2

/-- `bounded_dlog`'s tag at slot `752`'s low byte. -/
theorem tag_load {d : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {r : Option Nat} (hdo : DlogOut d.dmem (c.slot 752) r) :
    (c.env d ex ro ret).load 0 760 1 = BitVec.ofNat 64 (if r.isSome then 1 else 0) := by
  have h1 := (WordAt.split (p := 1) (q := 7) hdo.1).1
  rw [Nat.mod_eq_of_lt (by split <;> norm_num)] at h1
  exact E3.slot_load (o := 752) h1

omit [Host] in
/-- `bounded_dlog`'s `Some k`: `k`'s low and high words at slots `768`, `776`. -/
theorem some_words {d : DataMem} {r : Option Nat} (hdo : DlogOut d (c.slot 752) r) {nv : Nat}
    (hs : r = some nv) : nv < 2 ^ 128 ∧ WordAt d (c.slot 768) 8 (nv % 2 ^ 64) ∧
      WordAt d (c.slot 776) 8 (nv / 2 ^ 64) := by
  have hn := hdo.2 nv hs
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, E2.BitDecompose.slot_add' c 752 16]
    at hn
  have hnv : nv < 2 ^ 128 := by have := lt_of_wordAt hn; simpa using this
  obtain ⟨hlo, hhi⟩ := WordAt.split (p := 8) (q := 8) hn
  rw [E2.BitDecompose.slot_add' c 768 8] at hhi
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
  rw [e] at hlo hhi
  exact ⟨hnv, hlo, hhi⟩

#guard_axioms slot_off752
#guard_axioms word_off752
#guard_axioms tag_load
#guard_axioms some_words

end

end ProverX64V3Clmul.Execute.WalkMem.E2.DigitDecomposeExp
