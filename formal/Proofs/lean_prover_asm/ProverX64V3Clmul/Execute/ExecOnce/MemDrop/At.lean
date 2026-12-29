module

public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Pages
public import ProverX64V3Clmul.Execute.ExecOnce.MemDrop.Env

/-!
# `drop_glue::<Mem>` (x86-64): the blocks' environments

At a state of the run (`Tail`): the areas the start states' regions are (the frame, the `Mem`,
`free`'s GOT slot), the environment of `tS`'s blocks (`Cx.wfT`) and its match (`Cx.mT`), `free`'s
GOT slot's bytes (`Cx.got_byte`).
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

/-- The environment of `tS`'s blocks: the frame, the `Mem`, `free`'s GOT slot. -/
abbrev TE [Kraken.Labels] (m0 m : MachineData) (a : BitVec 64) (ret : BitVec 64 := 0) : Env :=
  ME m0 m [(a, memBytes), got] ret

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState} {hm : MemHdrs} {y : Mem GPow}
  {m0 mp : MachineData} {d : List Blk} {st : MachineState}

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
