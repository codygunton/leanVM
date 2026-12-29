module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Args

/-!
# The segment worker (x86-64): `Prediction::args`' precondition at its call

At `preArgs`' call of `Prediction::args` (RSP the frame's base, RDI the seeds' table's slot at
frame offset 192, RSI the prediction, RDX `a`), its precondition `ArgsPreG` holds with
`S - argsFrame` bytes of stack below its frame (`argsPre_of`):

- `slot_in`, `slot_apart`, `slot_bytes`: the slot's 32 bytes are the frame's, on the worker's
  stack;
- `Mid.area`: a region the worker reads is mapped, does not wrap, is off the callee's stack and
  none of it the runtime's.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr NotOwned InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (ArgsPreG ArgsArea argsFrame argBytes argsConsts
  emptyTableLabel emptyGroupLabel)

public section

variable {T : Type} [Kraken.Labels] {c : Call T}

/-! ## The seeds' table's slot -/

section
variable (he : c.Entry)
include he

/-- **The seeds' table's slot** is on the worker's stack and in its frame. -/
theorem slot_in {a : BitVec 64} (h : InRange c.seedsA 32 a) :
    scratch c.m0 (c.S + workerFrame) a ∧ InRange c.fr.base (workerFrame + 8) a := by
  obtain ⟨h1, h2, h3, h4⟩ := he.ok.rsp_toNat
  have h1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := h1
  have h2' : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := h2
  have h3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := h3
  have h4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := h4
  have hF : workerFrame = 2096 := rfl
  have e : c.seedsA.toNat = c.fr.base.toNat + 192 := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by omega), e] at h
  refine ⟨?_, ?_⟩
  · unfold scratch
    rw [inRange_iff (by omega), h3']
    omega
  · rw [inRange_iff (by omega)]
    omega

/-- A range apart from the frame is apart from the slot. -/
theorem slot_apart {a : BitVec 64} {n : Nat} (h : Apart c.fr.base (workerFrame + 8) a n) :
    Apart c.seedsA 32 a n := by
  obtain ⟨-, h2, -, h4⟩ := he.ok.rsp_toNat
  have h4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := h4
  have hF : workerFrame = 2096 := rfl
  have e : c.seedsA.toNat = c.fr.base.toNat + 192 := toNat_add_ofNat _ _ (by omega)
  unfold Apart at h ⊢
  rw [e]
  omega

/-- Bytes off the worker's stack are off the slot. -/
theorem slot_bytes {b : BitVec 64} {n : Nat}
    (h : ∀ i < n, ¬scratchRet c.m0 (c.S + workerFrame) (b + BitVec.ofNat 64 i)) :
    ∀ i < n, ¬InRange c.seedsA 32 (b + BitVec.ofNat 64 i) := fun i hi hr ↦
  h i hi (he.ok.frame_scratch (slot_in he hr).2)

end

/-! ## The precondition -/

omit [Kraken.Labels] in
theorem argsConsts_len : ∀ q ∈ argsConsts, q.2.length = 16 := by
  simp [argsConsts]

variable [GPowTable T] [SharedGPowTable T]

section
variable (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region} {xb : List Region}
  {F : Nat → Cell} {d : MachineData} (h : Mid c cc σ' bl xb F d) (hbase : rspOf d = c.fr.base)
include he h hbase

/-- **A region the worker reads**, at a call from the frame's base: mapped, not wrapping, off the
callee's stack, none of it the runtime's. -/
theorem Mid.area {R : Region} (hR : R ∈ c.reads) :
    Mapped d.dmem R.1 R.2 ∧ NoWrap R.1 R.2 ∧
      (∀ i < R.2, ¬scratchRet d c.S (R.1 + BitVec.ofNat 64 i)) ∧
      ∀ i < R.2, ¬σ'.own (R.1 + BitVec.ofNat 64 i) := by
  have hc := he.read_clean hR
  exact ⟨fun i hi ↦ h.kept _ (hc.2.1 i hi), hc.1, fun i hi hs ↦
    (he.rOk _ (.inl ⟨R, hR, inRange_of_lt _ hi⟩)).2.2 (he.ok.scratch_sub hbase hs),
    fun i hi ↦ Fr.not_own_clean h.rt.own hc hi⟩

/-- A region the worker reads is an `ArgsArea` of the call. -/
theorem Mid.argsArea (hS : argsFrame ≤ c.S) {R : Region} (hR : R ∈ c.reads) :
    ArgsArea (c.S - argsFrame) σ' d R.1 R.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.area he hbase hR
  refine ⟨h1, h2, ?_, h4⟩
  rw [Nat.sub_add_cancel hS]
  exact h3

/-- **`Prediction::args`' precondition at `preArgs`' call** of segment `cc`. -/
theorem argsPre_of (hfew : min c.p.at2.cursors.length c.p.dcur.length < 2 ^ 60) (h2 : cc < c.hi) (hS : argsFrame ≤ c.S) (hdf : d.df = false)
    (hrdi : reg d .rdi = c.seedsA) (hrsi : reg d .rsi = c.E.pr)
    (hrdx : (reg d .rdx).toNat = c.ka cc) :
    ArgsPreG c.rt (c.S - argsFrame) σ' c.p c.hc c.hd c.ha d := by
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have r1' : c.S + workerFrame ≤ (rspOf c.m0).toNat := r1
  have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + workerFrame) := r3
  have r4' : c.fr.base.toNat = (rspOf c.m0).toNat - workerFrame := r4
  have hF : workerFrame = 2096 := rfl
  have e : c.seedsA.toNat = c.fr.base.toNat + 192 := toNat_add_ofNat _ _ (by omega)
  have hcc : cc < c.bs.length := Nat.lt_trans h2 he.hi
  have hS' : c.S - argsFrame + argsFrame = c.S := Nat.sub_add_cancel hS
  refine ⟨by rw [hS']; exact he.ok.rtPre_call h.rt hbase h.kept.toRel, hdf, ?_, ?_, ?_,
    ?_, h.argsArea he hbase hS Call.ha_mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h.argsArea he hbase hS Call.empty_mem, ?_, ?_, fun q hq ↦ ?_, he.groupPool, ?_, hfew, he.nodup, ?_⟩
  · -- align
    have := he.align
    rw [hbase, r4']
    omega
  · rw [hrsi]; exact h.predAt he h2
  · rw [hrsi]; exact h.argsAt he h2
  · rw [hrsi]; exact h.argsArea he hbase hS Call.pr_mem
  · -- out
    intro i hi
    rw [hrdi, Call.seedsA, addr_add]
    exact h.kept _ (he.ok.frame_clean.2.1 _ (by show 192 + i < workerFrame + 8; omega))
  · rw [hrdi]
    unfold NoWrap
    rw [e]
    omega
  · -- outStack
    have hb : rspOf d - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + workerFrame) :=
      hbase ▸ he.ok.base_sub
    rw [hS', hrdi, hb]
    unfold Apart
    rw [e, r3']
    omega
  · -- outOwn
    rintro p ⟨r, hr, hp⟩
    rw [List.mem_singleton] at hr
    subst hr
    rw [hrdi] at hp
    obtain ⟨i, hi, rfl⟩ := inRange_addr (slot_in he hp).2
    exact Fr.not_own_clean h.rt.own he.ok.frame_clean hi
  · -- outGot
    intro l hl i hi hr
    rw [hrdi] at hr
    exact he.ok.2.2.2.2.2 l hl i hi (he.ok.frame_scratch (slot_in he hr).2)
  · rw [hrdi, hrsi]
    exact slot_apart he (he.read_frame Call.pr_mem (by simp [predBytes]))
  · rw [hrdi]
    exact slot_bytes he fun i hi ↦ (he.rOk _ (.inl ⟨_, Call.ha_mem, inRange_of_lt _ hi⟩)).2.2
  · -- tableWords
    refine ⟨h.wordAt he h2 Call.empty_mem (o := 0) (BitVec.add_zero _).symm (by simp) he.empty.1,
      fun i hi ↦ ?_⟩
    match i, hi with
    | 0, _ => exact h.wordAt he h2 Call.empty_mem (o := 8) rfl (by simp) he.empty.2.1
    | 1, _ => exact h.wordAt he h2 Call.empty_mem (o := 16) rfl (by simp) he.empty.2.2.1
    | 2, _ => exact h.wordAt he h2 Call.empty_mem (o := 24) rfl (by simp) he.empty.2.2.2
  · rw [hrdi]
    exact slot_apart he (he.read_frame Call.empty_mem (by simp))
  · -- consts
    have hq' : q ∈ workerConsts := List.mem_append_left _ hq
    have hR := Call.const_mem (c := c) hq'
    rw [argsConsts_len q hq] at hR
    refine ⟨h.argsArea he hbase hS hR, fun i hi ↦ ?_, he.aligned q hq, ?_⟩
    · rw [h.read he h2 (.inl ⟨_, Call.const_mem hq', inRange_of_lt _ hi⟩)]
      exact he.consts q hq' i hi
    · rw [hrdi]
      exact slot_apart he (he.read_frame hR (by simp))
  · rw [hrdx]
    exact he.two cc hcc
  · rw [hrdx]
    intro a ha
    show (c.p.start (c.bs.getD cc 0)).fp + a.1 < 2 ^ 32
    have := (he.fits cc hcc).1
    have := he.offs a ha
    omega

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
