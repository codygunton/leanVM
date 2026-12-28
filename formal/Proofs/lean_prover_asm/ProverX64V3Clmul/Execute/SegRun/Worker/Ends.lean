module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Head
public import ProverX64V3Clmul.Execute.SegRun.Worker.Walks

/-!
# The segment worker (x86-64): the entry's step and the return

- `Between.leaf`: `Between` after a leaf that writes only the frame below the entry's RSP;
- `entry_step`: from the entry, the return's cut (an empty range) or the first segment's head,
  its closures the environment's (`σEnt`'s loads of loads, `deref_eval`);
- `fin_step`: from the return's cut, the return as `WorkerPost` says.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## Values -/

section
variable [Kraken.Labels]

/-- **A word read through a region**: `derefAt r a o` is the word at `a + o`. -/
theorem deref_eval (E : Env) (r : Nat) (a : Sym) (o : Nat) :
    (derefAt r a o).eval E = BitVec.ofNat 64 (wordOf E.mem0 (a.eval E + BitVec.ofNat 64 o) 8) := by
  show E.load r (o + (BinOp.apply .sub .W64 (a.eval E) (E.base r + BitVec.ofInt 64 0)).toNat) 8 = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
  congr 2
  simp only [BinOp.apply, low_W64, ext_W64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm (BitVec.ofNat 64 o),
    ← BitVec.add_assoc, BitVec.add_comm (E.base r), BitVec.sub_add_cancel]

omit [Kraken.Labels] in
/-- A word of `x`'s bits, as a value. -/
theorem ofNat_word {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) :
    BitVec.ofNat 64 (wordOf d a 8) = x := by
  rw [h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

/-! ## The frame's writes -/

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

omit [GPowTable T] [SharedGPowTable T] in
/-- A byte the frame's range of a leaf writes is on the stack below the entry's RSP. -/
theorem frame_write (he : c.Entry) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8)) {a : BitVec 64}
    (ha : InLim env lim0 a) : scratch c.m0 (c.S + workerFrame) a ∧ InRange c.fr.base (workerFrame + 8) a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  simp only [lim0, List.mem_singleton] at hq
  subst hq
  rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have r1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := r1
  have r2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := r2
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := r3
  have r4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := r4
  have hF : frameSize = 2096 := rfl
  have hW : workerFrame = 2096 := rfl
  simp only [hF] at h1 h2
  unfold scratch
  refine ⟨?_, ?_⟩
  · rw [inRange_iff (by rw [r3']; omega), r3']; omega
  · rw [inRange_iff (by rw [r4']; omega), r4']; omega

/-- **`Between` after a leaf** that writes only the frame below the entry's RSP. -/
theorem Between.leaf (he : c.Entry) {cc : Nat} (hcc : cc ≤ max c.lo c.hi) {σ' : RtState}
    {bl : Nat → List Region} {d d' : MachineData} (hb : Between c cc σ' bl d)
    (hk : Kept d.dmem d'.dmem) {env : Env}
    (h0 : env.regions[0]? = some (c.fr.base, frameSize + 8))
    (hs : SameOutside d.dmem d'.dmem (InLim env lim0)) : Between c cc σ' bl d' :=
  hb.keep hk hs
    (fun a ha ↦ by
      obtain ⟨-, hr⟩ := frame_write he h0 ha
      obtain ⟨i, hi, rfl⟩ := inRange_addr hr
      exact he.ok.safe_frame hb.rt.own hi)
    (fun a ha ↦ hb.stack_foot he hcc (by
      have := (frame_write he h0 ha).1
      unfold scratch at this
      unfold scratchRet InRange at *
      omega))
    (fun a ha ↦ .inr (frame_write he h0 ha).1)
    fun a ha ↦ he.ok.mapped_scratchRet hb.kept.toRel (by
      show scratchRet c.m0 (c.S + workerFrame) a
      have := (frame_write he h0 ha).1
      unfold scratch at this
      unfold scratchRet InRange at *
      omega)

end

/-! ## The steps -/

variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

omit [GPowTable T] [SharedGPowTable T] in
/-- Region 0 of a worker's cut: the frame. -/
theorem region0 {B : Cut2} (hrs : B.rs.take 1 = [(17, frameSize + 8)])
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 frameSize c.Out H B P g st) :
    (B.envAt k g st.data).regions[0]? = some (c.fr.base, frameSize + 8) := by
  show (B.regions g)[0]? = _
  rw [Cut.regions_get]
  have : B.rs[0]? = some (17, frameSize + 8) := by
    rw [← List.getElem?_take_of_lt (j := 1) (by decide), hrs]; rfl
  rw [this, Option.map_some, hA.fixed.base_eq]
  rfl

omit [GPowTable T] [SharedGPowTable T] [Host] in
/-- The writes of a leaf an `edgeOk2` checks. -/
theorem edgeOk2_within {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

omit [GPowTable T] [SharedGPowTable T] in
/-- The entry's test `lo < hi`. -/
theorem cond_lt {E : Env} (h4 : E.vars Reg64.rsi.idx = reg c.m0 .rsi)
    (h3 : E.vars Reg64.rdx.idx = reg c.m0 .rdx) {b : Bool}
    (h : (SBool.not (.cmp .ult .W64 (.var Reg64.rsi.idx) (.var Reg64.rdx.idx))).eval E = b) :
    c.lo < c.hi ↔ b = false := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, h4, h3] at h
  subst h
  simp [BitVec.ult, Call.lo, Call.hi]

end

end ProverX64V3Clmul.Execute.SegRun.Worker
