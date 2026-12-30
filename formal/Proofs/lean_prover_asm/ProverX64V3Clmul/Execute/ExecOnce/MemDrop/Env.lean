module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteFoldClosure0
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMemMem
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
public import ProverAsm.Model.End.Entry
public import ProverAsm.Runtime.HashTable
public import ProverAsm.Runtime.LibcWitness.Bcmp
public import ProverX64V3Clmul.Execute.SegRun.WriteSafe
public import ProverX64V3Clmul.Calib.Run
public import ProverX64V3Clmul.Execute.SegRun.Args.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Sites
public import ProverX64V3Clmul.Execute.WalkMem.Contract
public import ProverX64V3Clmul.Execute.WalkMem.EndsGlue
public import ProverX64V3Clmul.Execute.WalkMem.Fields
public import ProverX64V3Clmul.Shim.Contracts
public import ProverX64V3Clmul.Shim.Drop.Run

/-!
# `drop_glue::<Mem>` (x86-64): the blocks' environments and tests

At a state of the run (`Tail`): the areas the start states' regions are (the frame, the `Mem`,
`free`'s GOT slot), the environment of `tS`'s blocks (`Cx.wfT`) and its match (`Cx.mT`), `free`'s
GOT slot's bytes (`Cx.got_byte`); the tests the blocks make of a word (`eq0`, `and_self_eq0`,
`sub1_eq0`), and the offsets' arithmetic.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

open ProverX64V3Clmul.Execute.ExecuteMemMem

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr

open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm Loc within_add Within wf_of_list)

open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt memBytes)

open ProverAsm.Model.Execute (Mem)

open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `free`'s GOT slot. -/
abbrev got [Kraken.Labels] : Blk := (gotAddr "free", 8)

end

public section

/-! ## Words and tests -/

theorem within_self {a : BitVec 64} {n : Nat} : Within a n a n := ⟨le_rfl, le_rfl⟩

/-- A word compared with zero. -/
theorem eq0 (x : BitVec 64) :
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  rw [CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rfl

/-- A word is zero exactly when its `test` says so. -/
theorem and_self_eq0 (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  rw [CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [← BitVec.toNat_inj]
  rfl

/-- A count one less. -/
theorem sub1_toNat {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    (BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)).toNat = n - 1 := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A count one less is zero exactly when it was one. -/
theorem sub1_eq0 {n : Nat} (h1 : 1 ≤ n) (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = decide (n = 1) := by
  rw [CmpOp.apply, low_W64, low_W64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff,
    ← BitVec.toNat_inj, sub1_toNat h1 hn]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod]
  omega

/-- `2 ^ 64 - k` plus `x` is `x - k`. -/
theorem lit_add {k : Nat} (hk : 0 < k) (hk' : k ≤ 2 ^ 64) (x : BitVec 64) :
    BitVec.ofNat 64 (2 ^ 64 - k) + x = x - BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 2 ^ 64 - k < 2 ^ 64 by omega)]
  rcases Nat.lt_or_ge k (2 ^ 64) with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.add_comm]
  · rw [show k = 2 ^ 64 by omega, Nat.mod_self, Nat.sub_self, Nat.sub_zero, Nat.zero_add,
      Nat.add_comm, Nat.add_mod_right]

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

/-- **A word of the locals**, the same in two memories that agree on the locals. -/
theorem loc_word {F : Fr} {objs all : List Blk} (V : Pre F rt S σ objs all m0) {d d' : DataMem}
    (hl : ∀ a, Loc F m0 a → d'.get? a = d.get? a) {off : Nat} (h8 : 8 ≤ off) (hle : off + 8 ≤ 8 + F.L) :
    wordOf d' (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 off) 8 =
      wordOf d (stackBelow m0 (F.P + 8) + BitVec.ofNat 64 off) 8 :=
  Shim.Drop.wordOf_eq_of fun i hi ↦ hl _ (by
    have := V.T; have := V.top; have hb := V.base; have := V.ok.loc
    unfold Loc
    rw [Shim.Drop.add_add_ofNat, inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega),
      toNat_add_of_lt (by rw [hb]; omega), hb]
    omega)

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
