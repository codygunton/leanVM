module

public import ProverAsm.Commit.X64.Keep.Loop
public import ProverAsm.Commit.X64.Keep.JReady
public import ProverAsm.Contract.Commit.MerkleAdmissibleOff
public import ProverAsm.Contract.Commit.StackOff
import ProverAsm.Heavy

/-!
# `commit_keeping` calls `transform` with its stack off the hole

`commit_keeping`'s stack is data memory at its start, and the hole is not (`CommitPre`). So `transform`'s stack is off
the hole (`transform_stack_off`), and `transform`'s contract off the hole (`TransformSpecOff InHole`) gives its run at
`commit_keeping`'s calls (`TransformRun.of_off`). The premise on the sink's code is `WinRealizedOff`: the code realizes
the claims' steps on each window, for the calls whose stacks are off the hole.

`TransformPreOff` asks for the other clauses of `TransformPre` at some stack `Ss'` of the sink. They are proved at
`2 ^ 64`, by `sinkReady` with `WinRealizedOff.noCall`.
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
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hhu⟩ := h
    exact hhu
  exact fun q hq ↦ stack_off_hole hstk hhu (Fragment.callee_scratchRet hstk hSr hd hq)

/-- **`transform`'s contract off `Bad` gives its run for a job** (`TransformRun`, at each `Ss'`): the job meets the
contract's premises at the real `Ss`, `transform`'s stack is off `Bad` at each entry at the frame's base, and the
window's claims are admissible off `Bad` where `J` holds. -/
theorem TransformRun.of_off {Bad : BitVec 64 → Prop} {Ss Ss' : Nat} {tb0 : BitVec 64} {off0 : Nat}
    (htr : TransformSpecOff Bad rt Sr Ss cell tb0 off0) (htb : sc.tbs 0 = tb0) (hoff : sc.off = off0) {j : SinkJob}
    {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel}
    (hsink : SinkSpec rt Ss (keepSink m0) j Jb H) (hsteps : j.Steps) (hcomp : j.Composes Jb H)
    (hstk : ∀ d, rspOf d = Fragment.fragBase m0 → ∀ q, scratchRet d Sr q → ¬ Bad q)
    (hcode : ∀ b w buf ev tb σ lines d, b ≤ 1 → 0 < w → w ≤ 2 ^ b →
      J (otherBlocks m0 (buf, 8 * winWords m0 b) ev tb) (2 ^ b - w) σ lines d →
      SinkAdmissibleOff Bad Host.exe rt Ss T (keepArgs m0 msg b w buf) j Jb H) :
    TransformRun rt Sr Ss' T pool wp cell sc m0 msg j Jb H J :=
  fun b w buf ev tb σ lines d ⟨hb1, hw0, hwb, hd, hJ, hAw, hpre⟩ ↦
    htr σ T pool wp { sc with lines := lines } (keepArgs m0 msg b w buf) j Jb H htb hoff hsink hsteps hcomp hAw d
      ⟨hstk d hd, .inr ⟨⟨Ss', hpre⟩, hcode b w buf ev tb σ lines d hb1 hw0 hwb hJ⟩⟩

/-! ## The sink's code on a window -/

/-- **`WinRealized` for the calls whose stacks are off `Bad`**: the sink's code realizes the claims' steps on the window
`w` of `2^pin.b` (`SinkStepsRealizedOff Bad`). -/
def WinRealizedOff (Bad : BitVec 64 → Prop) (rt : Runtime) (Ss T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (cx : Ctx) (pin : JPins) (j : SinkJob) (Jb : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (uptr : Nat → BitVec 64) (N cut : Nat) (Arena : BitVec 64 → Prop)
    (fa : BitVec 64) (w : Nat) : Prop :=
  ∃ (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)), (∀ d, AlignedWords (L d)) ∧
    AlignedWords O ∧
    SinkStepsRealizedOff Bad Host.exe rt Ss (keepSink m0) j Jb H T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)
      L O (Ctx.mStepsL (MerkleInst.cstep cx (frameAt m0 1344) pin.np uptr N cut Arena (fun _ ↦ fa))
        (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1))) MerkleInst.l0
      (j.Ready (keepArgs m0 msg pin.b w pin.buf).firstRow (keepArgs m0 msg pin.b w pin.buf).windowRows cx.sh.b
        (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane))
      (MerkleSame (frameAt m0 1344) Arena (keepFree T sc))

section
variable {Bad : BitVec 64 → Prop} {Ss : Nat} {cx : Ctx} {pin : JPins} {Jb : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
  {fa : BitVec 64} {w : Nat}

/-- With `2 ^ 64` bytes of stack no call starts, so `WinRealized` there follows. -/
theorem WinRealizedOff.noCall {j : SinkJob}
    (h : WinRealizedOff Bad rt Ss T sc m0 msg cx pin j Jb H uptr N cut Arena fa w) :
    WinRealized rt (2 ^ 64) T sc m0 msg cx pin j Jb H uptr N cut Arena fa w := by
  obtain ⟨L, O, hLa, hOa, hr⟩ := h
  exact ⟨L, O, hLa, hOa, hr.noCall⟩

/-- **The Merkle sink's calls on the window `w` are admissible off `Bad`**, from the sink's code there. -/
theorem winAdmissibleOff {lh : LeafHasher} {blk : Nat → List K}
    (hL : MerkleInst.Layout (frameAt m0 1344) pin.np uptr N cut Arena (keepFree T sc))
    (hfa : NoWrap fa cx.G0 ∧ ∀ i < cx.G0, Arena (fa + BitVec.ofNat 64 i))
    (hh : codeLogOf m0 = cx.sh.h) (hN : N = 2 ^ cx.sh.h)
    (hk : ∀ b w buf, (keepArgs m0 msg b w buf).blockLog T = cx.sh.b) (hbb : cx.sh.b + pin.b ≤ cx.sh.h)
    (hSR : WinRealizedOff Bad rt Ss T sc m0 msg cx pin
      (merkleJob (frameAt m0 1344) pin.np pin.up uptr N cut lh [] Arena (keepFree T sc)
        (merkleEff cx (frameAt m0 1344) pin.np uptr N cut Arena fa)
        (MerklePre cx (frameAt m0 1344) pin.np uptr N cut Arena (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b))
          blk)) Jb H uptr N cut Arena fa w) :
    SinkAdmissibleOff Bad Host.exe rt Ss T (keepArgs m0 msg pin.b w pin.buf)
      (merkleJob (frameAt m0 1344) pin.np pin.up uptr N cut lh [] Arena (keepFree T sc)
        (merkleEff cx (frameAt m0 1344) pin.np uptr N cut Arena fa)
        (MerklePre cx (frameAt m0 1344) pin.np uptr N cut Arena (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b))
          blk)) Jb H := by
  have hwr : (keepArgs m0 msg pin.b w pin.buf).windowRows = 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ cx.sh.b := by
    show 2 ^ (codeLogOf m0 - pin.b) = _
    rw [hh, ← Nat.pow_add]; congr 1; omega
  have hfirst : (keepArgs m0 msg pin.b w pin.buf).firstRow =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) * 2 ^ cx.sh.b := by
    show (keepArgs m0 msg pin.b w pin.buf).windowRows * (w - 1) = _
    rw [hwr, Nat.mul_right_comm]
  have hwt : (keepArgs m0 msg pin.b w pin.buf).windowRows / 2 ^ cx.sh.b = 2 ^ (cx.sh.h - cx.sh.b - pin.b) := by
    rw [hwr, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  obtain ⟨L, O, hLa, hOa, hr⟩ := hSR
  exact merkle_sinkAdmissibleOff hL hfa hN rfl (hk pin.b w pin.buf) hfirst hwt (Nat.two_pow_pos _)
    (Nat.dvd_mul_right _ _) hLa hOa hr

end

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
#guard_axioms TransformRun.of_off
#guard_axioms WinRealizedOff.noCall
#guard_axioms winAdmissibleOff
#guard_axioms keep_pins

end ProverAsm.Commit.X64.Keep
