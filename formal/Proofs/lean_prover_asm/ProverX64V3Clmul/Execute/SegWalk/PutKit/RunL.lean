module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.RunW

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): a copy whose cell is a `u32`'s low bits

`run_ensL`: `run_ensW` for a copy with one cell cut whose word has one lane (`Lanes.zero`,
`Cuts.Zero`), its walks `WalksL` (`WalksL.toW`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)

public section

/-- **A copy of one lane**: its cuts' other lanes the literal `0`, a same word's lanes rewritten
(`Cuts`' defaults). -/
abbrev Cuts.Zero (C : Cuts) : Prop := C.w1 = .lit 0 ∧ C.w2 = .lit 0 ∧ C.sameRw = true

/-- A store's test of the kit's kind, as `CLeafW` over `Lanes.zero`, for a copy of one lane. -/
theorem CLeaf.toW {C : Cuts} {lf : Leaf} (hz : C.Zero) (h : CLeaf C lf) :
    CLeafW C.toW Lanes.zero C.cell lf := by
  obtain ⟨h1, h2, h3⟩ := hz
  unfold CLeaf at h
  rw [h1, h2, h3] at h
  simp only [↓reduceIte] at h
  rcases h with h | h | ⟨hs, hb, hok, hsame⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨hs, hb, .inr ⟨hok, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩)
    · have := hsame i (by omega)
      rwa [Nat.mod_eq_of_lt hi] at this
    · have := hsame (8 + i) (by omega)
      rwa [show 8 + (8 + i) = 16 + i by omega, show (8 + i) % 8 = i by omega] at this

/-- `WalksL`'s walks, as `WalksW`'s with the one cell cut and `Lanes.zero`. -/
theorem WalksL.toW {C : Cuts} {jt : List (Nat × Nat)} {cg : Nat} {R1 R2 Rf : Sym} (hz : C.Zero)
    (W : WalksL C jt cg R1 R2 Rf) : WalksW C.toW jt cg R1 R2 Rf Lanes.zero where
  n := W.n
  p := W.p.imp fun _ ⟨hs, h⟩ ↦ ⟨C.cell, List.mem_cons_self, hs, h⟩
  c A hA := by
    rw [List.mem_singleton.1 hA]
    exact W.c.imp fun _ h ↦ h.toW hz
  t := W.t
  r := W.r
  g := W.g
  v := W.v
  l := W.l
  a := W.a

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} {C : Cuts}
  {jt : List (Nat × Nat)} {cg : Nat} {R1 R2 Rf : Sym}

/-- **A copy's run**, its cell a `u32`'s low bits in `cg`: `run_ensW` with the one cell cut, the
word's other lanes zero. -/
theorem run_ensL {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hp : Placed code k) (hO : OverE E X.d.rt X.d.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadE E X.d.rt X.d.S) (H : LPre X fr os) (hL : LowG X cg)
    (hC : C.Ok os) (W : WalksL C jt cg R1 R2 Rf) (hv1 : X.v.c1.lane.toNat = 0)
    (hv2 : X.v.c2.lane.toNat = 0) {st : MachineState} (hE : AtP k X C.ens (PN X fr) st)
    (hz : C.Zero) :
    Eventually E.tr (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ E.Stp st') st :=
  run_ensW (C := C.toW) hR hF hI hp hO hG hSp H hL { toOk := hC, cellsOk := fun _ h ↦ nomatch h }
    (Lanes.zero_ok hv1 hv2) (W.toW hz) hE

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
