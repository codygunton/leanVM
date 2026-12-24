module

public import ProverX64V3Clmul.Execute.ExecOnce.Glue0

/-!
# `execute_once` (x86-64): part P0's steps

From each cut of part P0, the run reaches the next cut with its facts (`Facts0`), or a stop:

- `entry_step`: `errNew` (`OutOfMemory`), `ok` (fewer than two streams) or `headI` at `i = 1`;
- `headI_step`: `headJ` at `j = 0`; the `slice_index_fail` leaf (2790) is dead (`i < n`);
- `headJ_step`, `cmp_step`: `ok` (no stream given twice), `headI` at `i + 1`, `headJ` at `j + 1`,
  `bcmp`'s return at `cmp`, `format_inner`'s at `fmt` (a name given twice), or a stop;
- `fmt_step`: `errNew` (`Witness`); `errNew_step`: `ExecError::new`'s return at `errRet`, or a stop;
- `errRet_step`: the return's cut `ret`, the result holding the error;
- `ret_step`: the return, as the contract asks.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {k : Nat} {c : Call}

/-- The entry's test `main_frame > 268435455`, as the walk forms it. -/
@[expose] def mfBig : SBool :=
  (SBool.cmp .ult .W64 (.load 2 120 4) (.lit 268435455)).not.and
    (SBool.cmp .eq .W64 (.load 2 120 4) (.lit 268435455)).not

/-- The entry's test `len < 2`. -/
@[expose] def lenSmall : SBool := SBool.cmp .ult .W64 (.var 2) (.lit 2)

/-- At cut `B` with facts `P`, ghosts `g`. -/
abbrev AtC (k : Nat) (c : Call) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop)
    (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 frameSize c.fr.Out (heap c) B P g st

/-- **The entry's step**: `errNew` (`OutOfMemory`), `ok`, or `headI` at `i = 1`. -/
theorem entry_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c entry (Pe c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c errNew (PE c) g' st') ∨
      (∃ g', AtC k c ok (POk c) g' st') ∨
      ∃ g', AtC k c headI (PI c) g' st' ∧ (g' 23).toNat = 1) st := by
  have hd : st.data = c.m0 := hA.p
  obtain ⟨hok0, hok1, hok2⟩ := ok_ent
  obtain ⟨hcv0, hcv1, hcv2, hw0, hw1, hw2⟩ := cov_ent
  set E := entry.envAt k g st.data with hE
  have hfx := hA.fixed
  have hmem : E.mem0 = c.m0.dmem := by rw [← hd]; rfl
  have hprog : E.base 2 = c.prog := by
    rw [Env.base_eq (show E.regions[2]? = some (g Reg64.rsi.idx, 216) from rfl)]
    exact hfx.regs .rsi
  have hmf : E.load 2 120 4 = BitVec.ofNat 64 c.mf := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hprog, hmem, he.mf.2]
  have hmf32 : c.mf < 2 ^ 32 := by
    have := ProverAsm.Runtime.wordOf_lt_pow c.m0.dmem (c.prog + 120#64) 4
    rw [he.mf.2] at this
    simpa using this
  have hbig : mfBig.eval E = decide (maxCells ≤ c.mf) := by
    have hlt : (BitVec.ofNat 64 c.mf).toNat = c.mf := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hult : (BitVec.ofNat 64 c.mf).ult (BitVec.ofNat 64 268435455) = decide (c.mf < 268435455) := by
      simp only [BitVec.ult, hlt, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    have heq : (BitVec.ofNat 64 c.mf == BitVec.ofNat 64 268435455) = decide (c.mf = 268435455) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, hlt,
        BitVec.toNat_ofNat]
    simp only [mfBig, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hmf, hult, heq, maxCells]
    by_cases h1 : c.mf < 268435455 <;> by_cases h2 : c.mf = 268435455 <;> simp [h1, h2] <;> simp only [hlt] at * <;> omega
  have hrcx : (reg c.m0 .rcx).toNat = c.n := he.len
  have hsmall : lenSmall.eval E = decide (c.n < 2) := by
    simp only [lenSmall, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    rw [show E.vars 2 = reg c.m0 .rcx from hfx.regs .rcx]
    simp only [BitVec.ult, BitVec.toNat_ofNat, hrcx]
    rfl
  have hrt0 : c.fr.RtNow c.σ [] st.data := hd ▸ he.ok.rtNow
  have hdf : E.df = false := by rw [hE, ← he.df, ← hd]; rfl
  refine At2.walk hp hA wEnt ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `main_frame ≥ MAX_CELLS`: the fault `OutOfMemory`
    have hc0 : mfBig.eval E = true := hc.1
    rw [hbig] at hc0
    have hrt1 := rtNow_leaf hA hrt0 hm hw0 (frame_writes he rfl hA hrt0)
    have hpc' : st'.pc = Host.addrOf (k + errNew.i) := hpc
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hok0 (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (covered_cov (fun _ _ => rfl) hcv0 fun _ h => h)
      ⟨hm.df.trans hdf, c.σ, [], hrt1, .inl ⟨rfl, of_decide_eq_true hc0, rfl⟩⟩⟩)
  · -- fewer than two streams: none given twice
    have hc0 : lenSmall.eval E = true := hc.1
    have hc1 : mfBig.eval E = false := hc.2.1
    rw [hsmall] at hc0
    rw [hbig] at hc1
    have hn2 := of_decide_eq_true hc0
    have hrt1 := rtNow_leaf hA hrt0 hm hw1 (frame_writes he rfl hA hrt0)
    have hpc' : st'.pc = Host.addrOf (k + ok.i) := hpc
    refine .done _ (.inr (.inl ⟨_, At2.next hA hm hpc' hok1 (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (covered_cov (fun _ _ => rfl) hcv1 fun _ h => h)
      ⟨hm.df.trans hdf, hrt1, by have := of_decide_eq_false hc1; simp only [maxCells] at this ⊢; omega,
        ?_⟩⟩))
    rintro ⟨i, hi, j, hj, -⟩
    omega
  · -- on to stream `i = 1`
    have hc0 : lenSmall.eval E = false := hc.1
    have hc1 : mfBig.eval E = false := hc.2.1
    rw [hsmall] at hc0
    rw [hbig] at hc1
    have hn2 : 2 ≤ c.n := by have := of_decide_eq_false hc0; omega
    sorry


/-- **`headI`'s step**: `headJ` at `j = 0`; `slice_index_fail` is dead. -/
theorem headI_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c headI (PI c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c headJ (PJ c) g' st' ∧ g' 23 = g 23 ∧
      (g' 26).toNat = 0) st := by
  sorry

/-- **`headJ`'s step**: `ok`, `headI` at `i + 1`, `headJ` at `j + 1`, or `bcmp`'s return. -/
theorem headJ_step (hp : Placed code k) (he : Entry c) (hbcmp : BcmpSpec c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c headJ (PJ c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c ok (POk c) g' st') ∨
      (∃ g', AtC k c headI (PI c) g' st' ∧ (g' 23).toNat = (g 23).toNat + 1) ∨
      (∃ g', AtC k c headJ (PJ c) g' st' ∧ g' 23 = g 23 ∧ (g' 26).toNat = (g 26).toNat + 48) ∨
      ∃ g', AtC k c cmp (PC c) g' st' ∧ g' 23 = g 23 ∧ g' 26 = g 26) st := by
  sorry

/-- **`cmp`'s step**: `ok`, `headI` at `i + 1`, `headJ` at `j + 1`, `format_inner`'s return, or a
stop. -/
theorem cmp_step (hp : Placed code k) (he : Entry c) (hfmt : TwiceFormatSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c cmp (PC c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c ok (POk c) g' st') ∨
      (∃ g', AtC k c headI (PI c) g' st' ∧ (g' 23).toNat = (g 23).toNat + 1) ∨
      (∃ g', AtC k c headJ (PJ c) g' st' ∧ g' 23 = g 23 ∧ (g' 26).toNat = (g 26).toNat + 48) ∨
      (∃ g', AtC k c fmt (PF c) g' st') ∨ AtStop st') st := by
  sorry

/-- **`fmt`'s step**: `errNew` with the `Witness` fault. -/
theorem fmt_step (hp : Placed code k) (he : Entry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtC k c fmt (PF c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c errNew (PE c) g' st') st := by
  sorry

/-- **`errNew`'s step**: `ExecError::new`'s return at `errRet`, or a stop. -/
theorem errNew_step (hp : Placed code k) (he : Entry c) (hnew : ExecErrorNewSpec c.rt c.S)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c errNew (PE c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c errRet (PR c) g' st') ∨ AtStop st') st := by
  sorry

/-- **`errRet`'s step**: the return's cut, the result holding the error, which `Res` accepts. -/
theorem errRet_step (hp : Placed code k) (he : Entry c) {Res : MachineData → List Region → Prop}
    (hres : ∀ d bl e, P0Err c e → ErrOut c e d.dmem bl → Res d bl)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c errRet (PR c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c ret (PRet Res c) g' st') st := by
  sorry

/-- **The return**: `ret` to the caller, RSP 8 above the entry's, the callee-saved registers kept,
memory changed only in the frame, the result, the `Vec`, the heap and the outer memory, the facts of
the return. -/
theorem ret_step (hp : Placed code k) (he : Entry c) {Res : MachineData → List Region → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c ret (PRet Res c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧ Saved c.m0 st'.data ∧
      SameOutside c.m0.dmem st'.data.dmem (fun q ↦ InLim (ret.envAt k g st.data) (ret.dirty ++ lim0) q ∨
        c.fr.Heapish q ∨ c.fr.Out q ∨ Unm c.m0 q) ∧ PRet Res c g st'.data) st := by
  sorry

end

end ProverX64V3Clmul.Execute.ExecOnce
