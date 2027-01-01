module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public import ProverX64V3Clmul.Execute.WalkMem.ErrCall

/-!
# `walk::<Mem>`'s `Set` handler (x86-64): the cell out of range

At directive 3653 (`a ≥ MAX_CELLS`), the handler calls `ExecError::new(144(%rsp), program, pc,
&OutOfMemory)` (`wErr`, the fault's tag `6` at `464(%rsp)`): `err_call`, the loop with the
runtime's new state and the error at `144(%rsp)`, owning its site's block.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Set

open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec NewErrAt errBytes faultBytes)
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat}

omit [Host] in
/-- Region `0`'s pointer `o + 8` is the frame slot `o`. -/
theorem ptr_slot (c : Ctx) (o : Nat) :
    c.R - 8#64 + BitVec.ofInt 64 ((o + 8 : Nat) : Int) = c.slot o := by
  rw [BitVec.ofInt_natCast]
  simpa using (c.slot_add o 0).symm

/-- **`ExecError::new` for `OutOfMemory`**: from directive 3653, the loop at `s`, the machine reaches
the call's return (3661) with the loop at `s` but the runtime's state and `TABLE`'s, a `Step`
handing out the error's blocks `eb`, the error at `144(%rsp)` (its fault's tag `6`), the fixed
locals kept; or a stop. -/
theorem err_call (hpl : Placed ExecuteMem.code k) (he : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {st0 : MachineState} (h : On c s L st0.data)
    (hpc : st0.pc = Host.addrOf (k + 3653))
    (hprog : WordAt st0.data.dmem (c.slot 72) 8 c.ph.program.toNat) {R : MachineState → Prop}
    (hstop : ∀ st, AtAllocFailure st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + 3661) →
      ∀ (σ' : RtState) (tb' : Option GPowHdr) (eb : List Region),
      On c { s with σ := σ', tb := tb' } L st.data →
      Step c s { s with σ := σ', tb := tb' } eb st0.data st.data →
      (∃ f pc, NewErrAt st.data.dmem (c.slot 144) f pc eb ∧
        ∀ i < 4, f i = some (UInt8.ofNat (6 / 256 ^ i))) → (∀ b ∈ eb, b ∉ s.blocks) →
      (∀ p, slotBytes c p → st.data.dmem.get? p = st0.data.dmem.get? p) →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R st0 := by
  obtain ⟨hw1, hok1, hf6, hrsp1, hrdi1, hrcx1, hrsi1, -⟩ := err_leaf
  have hwf : (c.env st0.data [] [] (Host.addrOf (k + 3661)).toBitVec).WFRo :=
    h.env_wf (by simp) (by simp) (by simp)
  have hm : Match (c.env st0.data [] [] (Host.addrOf (k + 3661)).toBitVec) sNone st0.data :=
    h.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hnw := h.frame_noWrap
  refine walk_then hpl wErr hwf ⟨rfl, trivial⟩ hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  have hb0 : (c.env st0.data [] [] (Host.addrOf (k + 3661)).toBitVec).regions[0]? =
      some (c.R - 8#64, frameBytes) := rfl
  have hptr : ∀ off : Int, (Sym.ptr 0 off).eval (c.env st0.data [] []
      (Host.addrOf (k + 3661)).toBitVec) = c.R - 8#64 + BitVec.ofInt 64 off := fun off ↦ by
    show Env.base _ 0 + _ = _
    rw [Env.base_eq hb0]
  have hrsp : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrsp1, hptr]
    simp
  have hdf : st1.data.df = false := hm1.df.trans h.df
  obtain ⟨hk, hs, hW, -⟩ := h.leafW hwf hm1 hw1 hok1
  have hrdi : reg st1.data .rdi = c.slot 144 := (hm1.regs .rdi _ hrdi1).trans
    ((hptr 152).trans (ptr_slot c 144))
  have hrcx : reg st1.data .rcx = c.slot 464 := (hm1.regs .rcx _ hrcx1).trans
    ((hptr 472).trans (ptr_slot c 464))
  have hrsi : reg st1.data .rsi = c.ph.program := (hm1.regs .rsi _ hrsi1).trans
    ((slot_load (o := 72) hprog).trans (by simp))
  have hP := h.errNewPre hrsp hdf hk hs (fun p hp ↦ ⟨(hW p hp).1, (hW p hp).2.1⟩) hrdi
    (by decide) hrcx (by decide) (by decide) hrsi
  -- `out`'s bytes: frame bytes, off what `Held` reads and the fixed locals.
  have hout : ∀ p, InRange (c.slot 144) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := fun p hp ↦
    h.range_free (lo := 152) (hi := 256) (by decide) (slot_range hnw (by decide) (by decide) hp)
  refine call_leafS hpc1 (he s.σ) hP (fun st2 hpc2 hrsp2 hQ ↦ ?_) hstop
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hrsp]; exact BitVec.sub_add_cancel _ _
  obtain ⟨σ', tb', eb, hon2, hstep2, hnew, hfresh, -⟩ := h.of_errNew hrsp hdf hk hs hW
    (fun p hp ↦ hout p (by rwa [hrdi] at hp)) hQ hrsp2' hbaby
  rw [hrdi] at hnew
  obtain ⟨-, σ'', eb', hrp, -⟩ := hQ
  refine cont st2 hpc2 σ' tb' eb hon2 hstep2 ⟨_, _, hnew, fun i hi ↦ ?_⟩ hfresh fun p hp ↦ ?_
  · -- The fault's tag, as the leaf wrote it.
    show st1.data.dmem.get? (reg st1.data .rcx + BitVec.ofNat 64 i) = _
    rw [hrcx, c.slot_add, hm1.mem 0 _ _ hb0 (464 + 8 + i) (by decide +revert)]
    unfold memByte
    rw [hf6 i hi]
    interval_cases i <;> rfl
  · obtain ⟨hpR, hpn⟩ := slot_not_range (lo := 152) (hi := 256) hnw (by decide) hp
    rw [h.rtPost_keeps hrsp hk hrp hpR fun hg ↦ hpn ?_]
    · exact hs p fun hw ↦ (hW p hw).2.2 hp
    · rw [hrdi] at hg
      exact slot_range hnw (by decide) (by decide) hg

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Set
