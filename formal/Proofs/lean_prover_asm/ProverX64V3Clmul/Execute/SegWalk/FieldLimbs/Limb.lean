module

public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Obs.Model
public import ProverX64V3Clmul.Execute.SegWalk.FieldLimbs.Contract

/-!
# `walk::<Segment>`'s `FieldLimbs` handler (x86-64): at a put's start

`put(b + j, limb j)` for `j < len ≤ 3` are three inlined copies of `Machine::put`, each starting
where the one before it ends (`startAt j`: `.LBB520_538` 3093, 3181, 3772). `LimbAt`: at the start
of put `j`, the handler's end so far (`HandlerEnd`), RBP `len`, RBX `b`, the word's limbs still to
write in R14 and the frame, the machine stepped to `putEachSeg s1 b (limb w) j`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FieldLimbs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutEach (PutStep kept)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

@[expose] public section

/-- Put `j`'s start: directive 3093, 3181 or 3772. -/
def startAt : Nat → Nat
  | 0 => 3093
  | 1 => 3181
  | _ => 3772

/-- **At put `j`'s start**, the run from `b`, `len` cells, the word `w`, the machine `s1` at the
loop's entry: the handler's end so far; RBP `len`, RBX `b`; R14 the first limb at put 0; the
segment at `0(%rsp)`, the second limb at `48(%rsp)` up to put 1, the third at `24(%rsp)`; the
machine stepped to `putEachSeg s1 b (limb w) j`. -/
structure LimbAt [Host] (k : Nat) (c : HCtx) (s1 : SegMem GPow) (b len : Nat) (w : E) (j : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + startAt j)
  fin : HandlerEnd c (fw c) kept st.data
  rbp : reg st.data .rbp = BitVec.ofNat 64 len
  rbx : reg st.data .rbx = BitVec.ofNat 64 b
  r14 : j = 0 → reg st.data .r14 = w.c0.lane.toBitVec
  segW : WordAt st.data.dmem c.R 8 c.sa.toNat
  l1 : j ≤ 1 → WordAt st.data.dmem (c.R + 48#64) 8 w.c1.lane.toNat
  l2 : WordAt st.data.dmem (c.R + 24#64) 8 w.c2.lane.toNat
  step : PutStep c s1 b (limb w) j st.data

end

end ProverX64V3Clmul.Execute.SegWalk.FieldLimbs
