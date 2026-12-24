module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Pages
public import ProverAsm.Runtime.WriteSafe
public import ProverAsm.Runtime.LibcWitness.Bcmp

/-!
# `drop_glue::<Mem>` (x86-64): the blocks' environments and tests

At a state of the run (`Tail`): the areas the start states' regions are (the frame, the `Mem`,
`free`'s GOT slot), the environment of `tS`'s blocks (`Cx.wfT`) and its match (`Cx.mT`), `free`'s
GOT slot's bytes (`Cx.got_byte`); the tests the blocks make of a word (`eq0`, `and_self_eq0`,
`sub1_eq0`), and the offsets' arithmetic.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.MemDrop

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib ProverX64V3Clmul.KeccakGkr
open ProverX64V3Clmul.Shim.Drop (Fr Pre Post Tail Pushed Blk frm Loc within_add Within wf_of_list)
open ProverX64V3Clmul.Execute.ExecuteMemMem
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs MemFullAt memBytes)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `free`'s GOT slot. -/
abbrev got [Kraken.Labels] : Blk := (gotAddr "free", 8)

/-- The environment of `tS`'s blocks: the frame, the `Mem`, `free`'s GOT slot. -/
abbrev TE [Kraken.Labels] (m0 m : MachineData) (a : BitVec 64) (ret : BitVec 64 := 0) : Env :=
  ME m0 m [(a, memBytes), got] ret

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

/-- A word read from memory, as a `BitVec`, has the word's value. -/
theorem toNat_ofNat_of_wordAt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) :
    (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rw [← h.2]
  exact ProverAsm.Runtime.LibcWitness.wordOf_lt d a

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

/-! ## The areas at a state of the run -/

section
variable (C : Cx k rt S Sf σ hm y m0 mp)
include C

/-- `free`'s GOT slot holds `free`'s address, at any state of the run. -/
theorem Cx.got_byte (T : Tail mF rt S σ (memFree hm y) m0 mp d st) {j : Nat} (hj : j < 8) :
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 j) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec j) := by
  rw [T.get_got C.V C.P hj]
  exact bytes_of_wordAt (C.V.pre.2.2.2.2.1.1 "free" (by decide)).1 j hj

theorem Cx.frmOk (T : Tail mF rt S σ (memFree hm y) m0 mp d st) :
    Mapped st.data.dmem (frm mF m0).1 (frm mF m0).2 ∧ NoWrap (frm mF m0).1 (frm mF m0).2 :=
  ⟨C.V.frm_mapped (T.kept C.P), C.V.frm_noWrap⟩

theorem Cx.memArea (T : Tail mF rt S σ (memFree hm y) m0 mp d st) :
    (Mapped st.data.dmem C.a memBytes ∧ NoWrap C.a memBytes) ∧
      Apart (frm mF m0).1 (frm mF m0).2 C.a memBytes :=
  C.V.area_obj (T.kept C.P) C.mem_obj within_self (by decide)

theorem Cx.gotArea (T : Tail mF rt S σ (memFree hm y) m0 mp d st) :
    (Mapped st.data.dmem got.1 got.2 ∧ NoWrap got.1 got.2) ∧
      Apart (frm mF m0).1 (frm mF m0).2 got.1 got.2 :=
  C.V.area_got (T.kept C.P)

theorem Cx.mem_got : Apart C.a memBytes got.1 got.2 := C.V.apart_og C.mem_obj within_self (by decide)

/-- **`tS`'s environment** (the frame, the `Mem`, `free`'s GOT slot) is well formed. -/
theorem Cx.wfT (T : Tail mF rt S σ (memFree hm y) m0 mp d st) (ret : BitVec 64) :
    (TE m0 st.data C.a ret).WF := by
  have hf := C.frmOk T
  have ha := C.memArea T
  have hg := C.gotArea T
  refine wf_of_list (fun x hx ↦ ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [hf, ha.1, hg.1]
  · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    exact ⟨⟨ha.2, hg.2⟩, C.mem_got⟩

/-- **`tS` matches** a state of the run whose RBX holds the `Mem`. -/
theorem Cx.mT (T : Tail mF rt S σ (memFree hm y) m0 mp d st) (hb : st.data.regs.get64 .rbx = C.a)
    (ret : BitVec 64) : Match (TE m0 st.data C.a ret) tS st.data := by
  have h0 : Match (TE m0 st.data C.a ret) (init [72, 768, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] []
      [(.label "free@GOTPCREL", 2, 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
      ⟨T.rsp.trans (eval_ptr8 _ _ _ _).symm, hb.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
      ⟨(BitVec.add_zero _).symm, trivial⟩
  exact h0.withKnownBytes fun j hj ↦ by
      simp only [Env.ofMachine_mem0, Env.base_ofMachine_eq, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, Nat.zero_add, Sym.eval]
      exact C.got_byte T hj

/-- A word of the `Mem` loaded in `tS`'s environment. -/
theorem Cx.tload (T : Tail mF rt S σ (memFree hm y) m0 mp d st) (ret : BitVec 64) {off : Nat}
    (h : off + 8 ≤ memBytes) {v : Nat} (hw : WordAt m0.dmem (C.a + BitVec.ofNat 64 off) 8 v) :
    (TE m0 st.data C.a ret).load 1 off 8 = BitVec.ofNat 64 v :=
  C.mload T rfl rfl h hw

end

end

end ProverX64V3Clmul.Execute.ExecOnce.MemDrop
