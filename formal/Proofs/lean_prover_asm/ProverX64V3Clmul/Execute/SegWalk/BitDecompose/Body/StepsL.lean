module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.StepsT

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: `spread`

From `linked`: a linked cell's `Segment::spread` (`PutKit.spread_leaf`, to `afterSpread`, then
`spread_exit`), else `put` done (`PutKit.keep_leaf`, to `exit`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx AtP PL PX put_s3 s3 s3_seg_own keep_leaf
  spread_leaf)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (linked_eval)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **After `spread`**: to `exit`. -/
theorem spread_exit (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH afterSpread (PX X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X exit (PX X fr)) st :=
  hA.walk hp wS ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (keep_leaf H.toLPre (A := afterSpread) (B := exit) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl
      (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1 hA id ok_SX.1 ok_SX.2 hl.1
      hl.2.2), trivial⟩

/-- **`spread` if the cell was linked**: from `linked`, `put` done at `exit` (through
`Segment::spread` for a linked cell), or a stop entry in `spread`. -/
theorem linked_next (hp : Placed code k) (hSp : SpreadSpec X.d.rt X.d.S) (H : BPre X)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH linked (PL X fr) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X exit (PX X fr) st' ∨ AtStop st') st := by
  obtain ⟨hg, -, -, -, -, -, hw, h48⟩ := hA.p
  have eL := linked_eval (E := linked.envAt k g st.data) h48
  refine hA.walk hp wL ⟨rfl, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;> simp only [CondsOk, AllOf, eL, and_true] at hcd
  · obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ := ok_LS
    refine (spread_leaf hSp H.toLPre (A := linked) (B := afterSpread) ⟨rfl, rfl, rfl⟩ rfl
      ⟨rfl, rfl, rfl⟩ rfl (vo := 528) (by decide)
      (fun w hw ↦ List.mem_append_right frameWords hw) hA (by simpa using hcd) hok hlim hcov hrsp
      hrdi hrsi (by rw [hrdx]; rfl) hm hpc).bind fun st'' h ↦ ?_
    rcases h with ⟨_, hS⟩ | h
    · exact (spread_exit hp H hS).mono fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  · have hput : X.d.s.put X.t X.v = s3 X := by
      have hne : (PutKit.cx X).state ≠ .linked := by simpa using hcd
      rw [put_s3 hw]; simp [hne]
    exact .done _ (.inl (keep_leaf H.toLPre (A := linked) (B := exit) ⟨rfl, rfl, rfl⟩
      ⟨rfl, rfl, rfl⟩ rfl hput s3_seg_own hA
      (fun ⟨hg, hdf, σ2, h2, tb2, hs, _⟩ ↦ ⟨hg, hdf, σ2, h2, tb2, hs, trivial⟩) ok_LX.1 ok_LX.2
      hm hpc))

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
