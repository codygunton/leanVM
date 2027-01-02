module

public import ProverAsm.Commit.X64.Keep.Loop
public import ProverAsm.Commit.X64.Keep.JReady
public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Contract.Commit.StackOff
import ProverAsm.Heavy

/-!
# `commit_keeping` calls `transform` with its stack off the hole

`commit_keeping`'s stack is data memory at its start, and the hole is not (`CommitPre`). So `transform`'s stack is off
the hole (`transform_stack_off`) and off the job's `Fresh` (`transform_stack_rt`), and `transform`'s contract off the
hole (`TransformSpecOnce InHole`) gives its run at `commit_keeping`'s calls (`TransformRun.of_once`).

`TransformPreOnce` asks that the job's bytes are off what the pool's code uses. `Keep/PoolOff.lean` proves it, and
`TransformRun.of_once` takes it as a premise. `TransformPreOnce` asks for the other clauses of `TransformPre` at some
stack `Ss'` of the sink. `TransformRun` has them at `Ss'`, and `Keep/PubStart.lean` takes `2 ^ 64`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

/-- The `n ≤ 2^62` bytes from `2^62` are in the hole. -/
theorem gap_in_hole {n : Nat} (hn : n ≤ 2 ^ 62) : ∀ q, InRange (BitVec.ofNat 64 (2 ^ 62)) n q → InHole q :=
    fun q hq ↦ by
  have e : (BitVec.ofNat 64 (2 ^ 62)).toNat = 2 ^ 62 := by rw [BitVec.toNat_ofNat]; omega
  have h : (q - BitVec.ofNat 64 (2 ^ 62)).toNat < n := hq
  rw [BitVec.toNat_sub, e] at h
  have := q.isLt
  unfold InHole
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **`transform`'s stack is off the hole** at a call of `commit_keeping`, entered at the frame's base. -/
theorem transform_stack_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (d : MachineData) (hd : rspOf d = Fragment.fragBase m0) : ∀ q, scratchRet d Sr q → ¬ InHole q := by
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hhu : HoleUnmapped m0.dmem := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hhu, -⟩ := h
    exact hhu
  exact fun q hq ↦ stack_off_hole hstk hhu (Fragment.callee_scratchRet hstk hSr hd hq)

/-- **`transform`'s stack is none of the memory that the runtime could change at the start**: it is data memory there,
none of the runtime's, and off the scratches. So it is off the job's `Fresh`. -/
theorem transform_stack_rt (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    (d : MachineData) (hd : rspOf d = Fragment.fragBase m0) :
    ∀ q, scratchRet d Sr q → ¬ RtMem σ0 T sc.lines m0.dmem q := fun _ hq ↦
  have hstk : StackOk m0 S := h.2.2.2.1.1
  (rtMem_not_ret h (Fragment.callee_scratchRet hstk hSr hd hq)).2

/-- **At a call of `transform`, its precondition for a sink with a split initializer** (`TransformPreOnce`): the state
is `CallAt`, at some `Ss'`; `transform`'s stack is off `Bad` and `Fresh` at each entry at the frame's base (`hstk`); the
job's bytes are off what the pool's code uses at each call where `J` holds (`hpool`); the job's `Same` keeps the bytes
off
the job (`hagree`); the entry has what a dispatch needs (`hentry`, `hjob`, `hits`, `hmem`); and the window's claims are
admissible off `Bad` where `J` holds, at the real `Ss` (`hcode`). -/
theorem CallAt.preOnce {StpS : MachineState → Prop} {Bad : BitVec 64 → Prop} {Ss Ss' : Nat} {j : SinkJob}
    {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel}
    (hstk : ∀ d, rspOf d = Fragment.fragBase m0 → ∀ q, scratchRet d Sr q → ¬ Bad q ∧ ¬ j.Fresh q)
    (hpool : ∀ os i σ lines d, DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d → J os i σ lines d →
      (∀ q, JobByte Jb H d.dmem q → ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)) ∧
        (∀ q, HeapAt H d.dmem q → ¬ DispatchReads pool wp T cell d.dmem q ∧ ¬ dispatchRo T q) ∧
        ∀ q, j.Fresh q → ¬ DispatchReads pool wp T cell d.dmem q ∧ ¬ dispatchRo T q ∧ ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q))
    (hagree : ∀ d d', j.Same d d' → ∀ q, ¬ Jb q → ¬ j.Fresh q →
      ¬ (∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) → d.get? q = d'.get? q)
    (hentry : ∀ σ lines d, rspOf d = Fragment.fragBase m0 → DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d →
      reg d .r8 = frameAt m0 240 → DispatchOff Sr σ T pool wp { sc with lines := lines } d)
    (hjob : ∀ b w buf ev tb i σ lines d, b ≤ 1 → rspOf d = Fragment.fragBase m0 → reg d .rdi = frameAt m0 480 →
      reg d .rsi = frameAt m0 1712 → reg d .r8 = frameAt m0 240 →
      DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d → NttL σ0 m0 σ T lines (buf, 8 * winWords m0 b) ev tb d →
      J (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) i σ lines d →
      JobOff Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf) j Jb H d)
    (hits : ∀ b w buf ev tb i σ lines d, FragSame S σ0 pool wp T sc m0 d →
      J (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) i σ lines d →
      InTaskOff (sc.tbs 0 + addrOf inTaskDtpoffLabel) (keepArgs m0 msg b w buf) j Jb H d)
    (hmem : ∀ b w buf ev tb i σ lines d, rspOf d = Fragment.fragBase m0 → reg d .rdi = frameAt m0 480 →
      reg d .rsi = frameAt m0 1712 → reg d .r8 = frameAt m0 240 →
      DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d → FragSame S σ0 pool wp T sc m0 d →
      NttL σ0 m0 σ T lines (buf, 8 * winWords m0 b) ev tb d → FreshK σ0 σ m0 (buf, 8 * winWords m0 b) d →
      J (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) i σ lines d →
      CallerMem Sr σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf)
        (sc.tbs 0 + addrOf inTaskDtpoffLabel) d)
    (hcode : ∀ b w buf ev tb σ lines d, b ≤ 1 → 0 < w → w ≤ 2 ^ b →
      J (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) (2 ^ b - w) σ lines d →
      SinkAdmissibleOnceTo StpS Bad (dispatchRo T) Host.exe rt Ss T (keepArgs m0 msg b w buf) j Jb H)
    {b w : Nat} {buf ev tb : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hc : CallAt rt S Sr Ss' σ0 T pool wp cell sc m0 msg j Jb H J b w buf ev tb σ lines d) :
    TransformPreOnceTo StpS Bad Host.exe rt Sr Ss σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf)
        j Jb H
      d := by
  obtain ⟨hb1, hw0, hwb, hd, hdi, hsi, hrt, hfs, hN, hbuf, hJ, -, hpre⟩ := hc
  have h8 : reg d .r8 = frameAt m0 240 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, h8, -⟩ := id hpre
    exact h8
  exact ⟨hstk d hd, (hpool _ _ _ _ _ hrt hJ).1, (hpool _ _ _ _ _ hrt hJ).2.1, (hpool _ _ _ _ _ hrt hJ).2.2, hagree,
    hentry σ lines d hd hrt h8, hjob b w buf ev tb _ σ lines d hb1 hd hdi hsi h8 hrt hN hJ,
    hits b w buf ev tb _ σ lines d hfs hJ, ⟨Ss', hpre⟩, hcode b w buf ev tb σ lines d hb1 hw0 hwb hJ,
    hmem b w buf ev tb _ σ lines d hd hdi hsi h8 hrt hfs hN hbuf hJ⟩

/-- **`transform`'s contract off `Bad` gives its run for a job** (`TransformRun`, at each `Ss'`): the job meets the
contract's premises at the real `Ss`, and each state at a call has `TransformPreOnce` (`CallAt.preOnce`).
`SinkJob.Steps` can use that the job's invariant holds of some memory: `TransformPre` gives it at each call. -/
theorem TransformRun.of_once {Bad : BitVec 64 → Prop} {Ss Ss' : Nat} {tb0 : BitVec 64} {off0 : Nat}
    (htr : TransformSpecOnce Bad rt Sr Ss cell tb0 off0) (htb : sc.tbs 0 = tb0) (hoff : sc.off = off0) {j : SinkJob}
    {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel}
    (hsink : SinkSpec rt Ss (keepSink m0) j Jb H) (hsteps : (∃ d, j.Inv d) → j.Steps) (hcomp : j.Composes Jb H)
    (hpre : ∀ b w buf ev tb σ lines d, CallAt rt S Sr Ss' σ0 T pool wp cell sc m0 msg j Jb H J b w buf ev tb σ lines d →
      TransformPreOnce Bad Host.exe rt Sr Ss σ T pool wp cell { sc with lines := lines } (keepArgs m0 msg b w buf)
        j Jb H
        d) :
    TransformRun rt S Sr Ss' σ0 T pool wp cell sc m0 msg j Jb H J :=
  fun b w buf ev tb σ lines d hc ↦
    have ⟨_, _, _, _, _, _, _, _, _, _, _, hAw, hc'⟩ := id hc
    htr σ T pool wp { sc with lines := lines } (keepArgs m0 msg b w buf) j Jb H htb hoff hsink
      (hsteps ⟨_, hc'.2.2.2.2.1.1⟩) hcomp hAw d (hpre b w buf ev tb σ lines d hc)

/-- **`J` fixes the window's buffer and the by-halves flag**: they are the pins'. -/
theorem keep_pins (h1 : 1 ≤ codeLogOf m0) (hrw : 0 < rwOf m0) {lanes : Nat} {Model : JModel} {pin : JPins}
    (hpb : pin.b ≤ 1) {b i : Nat} (hb1 : b ≤ 1) {buf ev tb : BitVec 64} {σ : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hJ : JInst σ0 T sc lanes m0 Model pin (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) i σ lines d) :
    b = pin.b ∧ buf = pin.buf := by
  obtain ⟨hos, -⟩ := hJ
  have hos' : (buf, 8 * winWords m0 b) :: tableBlocks m0 ev tb =
      (pin.buf, 8 * winWords m0 pin.b) :: tableBlocks m0 pin.ev pin.tb := hos
  obtain ⟨hbuf, hww⟩ := Prod.mk.inj (List.cons.inj hos').1
  exact ⟨winWords_inj hb1 hpb h1 hrw (Nat.eq_of_mul_eq_mul_left (by decide) hww), hbuf⟩

end

end

#guard_axioms gap_in_hole
#guard_axioms transform_stack_off
#guard_axioms transform_stack_rt
#guard_axioms CallAt.preOnce
#guard_axioms TransformRun.of_once
#guard_axioms keep_pins

end ProverAsm.Commit.X64.Keep
