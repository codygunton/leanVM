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
    fun a ha ↦ .inr (frame_write he h0 ha).1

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

/-- **The return**: from the return's cut, the return as `WorkerPost` says. -/
theorem fin_step (hp : Placed code k) (he : c.Entry) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out c.H fin (Pfin c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧
      WorkerPost c.K c.rt c.S c.σ c.plan c.s c.p c.bs c.E c.pg c.n c.m0 st'.data) st := by
  obtain ⟨-, -, -, -, hokX⟩ := ok_fin
  obtain ⟨σ', bl, hb, hdf⟩ := hA.p
  have elo : c.lo = (reg c.m0 .rsi).toNat := rfl
  have ehi : c.hi = (reg c.m0 .rdx).toNat := rfl
  have h0 := region0 (B := fin) rfl hA
  refine At2.walk hp hA wFin ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hpc : st'.pc = Int64.ofBitVec ((Sym.var 16).eval (fin.envAt k g st.data)) := hpc
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc (lim := lim0) hokX
  have hW : writesWithin wFin.S0 lim0 = true := by
    simp only [exitOk, Bool.and_eq_true] at hokX; exact hokX.2
  have hb' := hb.leaf he le_rfl (hm.kept_ro hA.wf) h0 (hm.sameOutside_within hA.wf hW)
  refine .done _ ⟨e1, e2, σ', bl, ⟨e3, hb'.rt.at'.1, hb'.rt.at'.2.1, ?_, ?_, hb'.rt.at'.2.2⟩,
    hm.df.trans hdf, ?_, (fun c' h1 h2 ↦ hb'.done c' h1 (by omega)), fun b ↦ ?_⟩
  · refine hb'.frame.mono fun q h ↦ ?_
    rcases h with (h | h) | h | ⟨c', h1, h2, h⟩
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (segW_workerW h1 (by omega) h)))
  · intro q hq
    rcases hb'.rt.own q hq with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · intro q hq
    rcases hb'.rt.own q hq with h | h
    · exact .inl h
    · exact .inr h
  · rw [hb'.rt.live b, mem_doneBlocks]
    constructor
    · rintro (⟨c', h1, h2, h⟩ | h)
      · exact .inr ⟨c', h1, by omega, h⟩
      · exact .inl h
    · rintro (h | ⟨c', h1, h2, h⟩)
      · exact .inr h
      · exact .inl ⟨c', h1, by omega, h⟩

end

end ProverX64V3Clmul.Execute.SegRun.Worker
