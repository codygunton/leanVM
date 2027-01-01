module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.FrameScan
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Iter
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.LinkScan
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Reserve.Walk

/-!
# `segments::run`'s part a2 (x86-64): from the last check to the dispatch

- `RdyI`: the facts at 1873: the objects after `reserve` and `grow_to`, and the frame and the function's own blocks as they
  were at 1862 (memory `dS`): the bounds, the prediction, the words;
- `last_walk`: from 1451 after iteration `FIRST` to 1873: the bounds, `Prediction::own`, `unseen_is_empty`, `reserve`,
    `grow_to`; or, where `unseen_is_empty` fails, to the drop of the prediction (1545).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow maxIndex)
open ProverAsm.Model.Segments (Prediction Arg segmentCount reach unseenIsEmpty bounds)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegRun (PredAt ArgsAt)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred (PCore)

@[expose] public section

/-- **The facts at 1873**: the ghosts `gS` and memory `dS` at 1862, the bounds' block at `b`. -/
structure RdyI [Host] (X : Px a2Fx) (p : Prediction Arg) (n q : Nat) (hc hd ha : VecHdr) (b : BitVec 64) (w : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (gS : Nat → BitVec 64) (dS : DataMem) (g : Nat → BitVec 64) (st :
        MachineState) : Prop where
  atR : At2 X.c.k X.c.m0 frameSize (Out X.c) NoH ready
    (LeftP X.c gS ([(b, 8 * (q + 1))] ++ X.own) es dS (prepared w (reach p n))) g st X.c.rel
  gs : GSame a2Fx X.g0 gS
  g280 : gS 280 = b
  fill : Fill b (bd n q) (q + 1) dS
  len : WordAt dS (X.c.R + BitVec.ofNat 64 80) 8 (q + 1)
  pred : PredAt dS (X.c.R + 328#64) hc hd p
  args : ArgsAt dS (X.c.R + 384#64) ha p.args
  own : Disjoint ([(b, 8 * (q + 1))] ++ X.own)

end

public section

variable [Host] {X : Px a2Fx} {p : Prediction Arg} {n q : Nat} {hc hd ha : VecHdr} {fb : List Region} {w : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {g g0 : Nat → BitVec 64} {st st0 : MachineState} {R : MachineState → Prop} {k : Nat}

/-- The bounds' numbers. -/
theorem bdN_of (H : AwI X X.c p n hc hd ha fb k w es g0 st0) (F : Fits p n q) (hq : q = segmentCount n X.c.threads)
    (hst : 0 < p.stride) : BdN X q n :=
  ⟨hq ▸ H.gs.g201, H.gs.g202, H.gs.g203, F.two, F.le, F.n32 hst⟩

/-- **From the last check to the dispatch** (1451 to 1873), or to the drop of the prediction (1545). -/
theorem last_walk (G : Lib X.c) (L : A2Lib X.c) (hLow : LowOk X.c) (H : AwI X X.c p n hc hd ha fb 5 w es g0 st0) (F :
    Fits p n q)
    (hq : q = segmentCount n X.c.threads) (hst : 0 < p.stride) (hcu : min p.at2.cursors.length p.dcur.length < 2 ^ 60)
    (hpos : 0 < w.1.used) (hstop : ∀ st', AllocAbort st' → R st')
    (hA : X.At fe [] (fun _ _ ↦ True) g st)
    (kD : ¬ unseenIsEmpty w p (bounds n q) = true → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st')
    (kR : unseenIsEmpty w p (bounds n q) = true → ∀ b gS dS g' st', RdyI X p n q hc hd ha b w es gS dS g' st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hX := H.ok
  have P := H.pred
  have hcl := H.core.going.go.counts.2
  obtain ⟨⟨-, h209, -⟩, ⟨-, h213⟩, -⟩ := P.words2
  obtain ⟨hm, hB, hM⟩ := memFull_of H.core
  have B := bdN_of H F hq hst
  have E := F.end32
  have M := memL_of hM hB
  have h2 := F.two
  have h8 := F.le
  refine bounds_walk hX hstop L.alloc B H.g220 hA fun b g1 st1 h1 ↦ ?_
  refine own_walk hX hstop hLow L.own P hcu B E.f5 E.fn E.h5 E.hn h1 fun g2 st2 h2' ↦ ?_
  refine links_walk hX G.free M (linkL_of H.core G.pre G.layout hM hB) E
    ⟨F.two, B.lt, h209, h213, P.lts.1, P.lts.2.1, rfl, hcu, List.mem_singleton_self _⟩ h2'
    (fun hn ↦ kD fun hun ↦ hn (noOwn_of hM (by omega) (by omega) hun)) fun hno g3 st3 h3 ↦ ?_
  -- the middle frames, in either copy of the scan
  have key : ∀ {A C D : Cut2}, Twin A C D → X.At A [(b, 8 * (q + 1))] (FsQ b n q p w.1 hm 1) g3 st3 →
      Eventually (step1 Host.exe) R st3 := fun hT h3 ↦ by
    refine frames_walk hT hX G.free M hcl (P.frN F) B h3 (fun hbd g4 st4 h4 ↦ ?_) fun hn ↦ kD fun hun ↦ hn (bdDone_of hun)
    obtain ⟨hgs, -, ⟨σ, hS⟩, ⟨hF, h280, h282, -, -⟩, h302⟩ := h4.p
    have hg4 := hgs.base hX
    have hit := (sc_headSlots h4 (C := rs0) rfl hg4).inTask
    rw [H.it] at hit
    have hC4 := H.core.since G hS hit
    have hR : (rs0.regions g4)[0]? = some (X.c.R - 8#64, 2456) := by
      rw [show rs0.regions g4 = baseRegions X.c from
        (hg4.regions 1862 _ _ [] [] [] [] [] 0 [] [] []).trans (List.append_nil _)]
      rfl
    have hlen : WordAt st4.data.dmem (X.c.R + BitVec.ofNat 64 80) 8 (q + 1) := by
      have h := word_eval h4 (r := 0) (o := 80 + 8) (v := .bin .add .W64 (.var 282) (.lit 2)) (by decide) hR
      rw [Merge.frame_add] at h
      have e : Sym.eval (rs0.envAt X.c.k g4 st4.data) (.bin .add .W64 (.var 282) (.lit 2)) = BitVec.ofNat 64 (q + 1) := by
        show BinOp.apply .add .W64 (g4 282) (BitVec.ofNat 64 2) = _
        rw [h282, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, show q - 1 + 2 = q + 1 by omega]
      rwa [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := B.lt; omega)] at h
    have hf := P.frame hX h4 (ws0 := []) rfl fun _ h ↦ List.mem_append_right _ (List.mem_append_left _
        (List.mem_append_right _ h))
    obtain ⟨p1, p2⟩ := P.now hX hS hf
    have I : RsvIn X w es :=
      { entry := G.pre
        image := G.kit
        align := G.align
        pre := H.core.pre G.pre G.layout
        pool := H.core.site
        own_off := fun b hb hb' ↦ not_apart_self (H.core.pos (List.mem_append_right _ hb))
          ((List.pairwise_append.mp H.core.apart.2).2.2 b hb' b hb)
        pos := hpos }
    exact reserve_walk hX I hstop L.calloc L.grow L.extend H.gs.g204 (Nat.lt_trans F.reach (by decide)) h4 h302 hit
      fun g5 st5 h5 ↦ kR (unseen_of hM (by omega) (by omega) hno hbd) b g4 st4.data.dmem g5 st5
        ⟨h5, hgs, h280, hF, hlen, p1, p2, (LoopEntry.disjoint_append_iff.mp hC4.apart).2.1⟩
  exact h3.elim (key (.inl ⟨rfl, rfl, rfl⟩)) (key (.inr ⟨rfl, rfl, rfl⟩))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
