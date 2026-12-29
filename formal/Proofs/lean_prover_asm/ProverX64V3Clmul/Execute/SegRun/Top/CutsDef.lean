module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteMoveDef
public import ProverX64V3Clmul.Execute.ExecOnce.CallPlacedDef
public import ProverAsm.Model.Segments.SegAt
public import ProverX64V3Clmul.Execute.SegRun.Worker.ContractJt

/-!
# Part of `Cuts` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.Cuts`:
`Failed`, `ContE`, `ReadsOff`, `contE`, `At`, `Fail`, `SiteIn`, `ObPin`, `Ret`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open LeanVM LeanVM.Parameters LeanVM.Semantics

open ProverAsm.Model.Execute (Mem WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll bounds segmentCount reach execDriver segMachine LoopsRows SegsCountRows)

open ProverAsm.Model.Trace (CountRow)

open ProverX64V3Clmul.Hints

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.ExecOnce

open ProverX64V3Clmul.Execute.SegRun (ErrAt ErrIs)

open ProverAsm.Statement.RawVec

@[expose] public section

/-- **No dispatch may change what the environment reads.** `finish` needs it. An environment that writes `TOPOLOGY`, which it reads, does not have it. -/
def ReadsOff [Kraken.Labels] (c : Ctx) : Prop := ∀ m q, c.E.reads m q → ¬ EnvW c q

/-- **The pool at a cut of the merge**: `SiteAt`, and for the same places `PoolHeld`, where the environment is one that `finish` takes (`ReadsOff`): the merge runs in
each environment, and has no use of `PoolHeld`. -/
def SiteIn [Kraken.Labels] (c : Ctx) (σ : RtState) (tb : Option GPowHdr) (lv : List Region) (d : DataMem) : Prop :=
  ∃ P l, AtSite c P σ l tb lv d ∧ (ReadsOff c → PoolHeld c P σ l d)

/-- **The rows' continuation** (`SegRunPost`'s `LoopsRows`): the steps `es'` pushed since the entry
are the emits of rows `rs`, and the rows of every run with segments from `s` follow `rs` to make
the rows of a run from the entry's `x0`. -/
def ContE [Kraken.Labels] (c : Ctx) (s : WalkState GPow) (es' : List ProverAsm.Model.Trace.Emit) :
    Prop :=
  ∃ rs : List CountRow, es' = rs.map (·.emit) ∧ ∀ y rs'', LoopsRows c.plan c.prog c.threads s y rs'' →
    LoopsRows c.plan c.prog c.threads c.x0 y (rs ++ rs'')

/-- **What the merge carries from the segments' run** (`OutsPin`), for a caller to choose: `holds`, a fact of the outputs' array's address, which the merge's cuts
have under `∃` (`finish_frame`: it is the segments' run's); `links`, whether the links' table, where empty, points at the static group. -/
class ObPin where
  holds : BitVec 64 → Prop
  links : Prop

/-- The headers and pointers in memory `d`, the table `t`. -/
structure Hdrs.At [Kraken.Labels] (h : Hdrs) (c : Ctx) (t : GPow) (d : DataMem) : Prop where
  table : GPowAt d (c.R + 1744#64) h.hg t
  pages : ∃ n, VecHdrAt d (c.R + 776#64) h.hp n
  cursors : ∃ n, VecHdrAt d (c.R + 328#64) h.hc n
  steps : ∃ n, VecHdrAt d (c.R + 360#64) h.hd n
  args : ∃ n, VecHdrAt d (c.R + 384#64) h.ha n
  cap : WordAt d (c.R + 192#64) 8 h.cap ∧ h.cap ≠ 0
  outs : WordAt d (c.R + 24#64) 8 h.ob.toNat
  bounds : WordAt d (c.R + 112#64) 8 h.bp.toNat

/-- **The dispatch failed** (`Dispatch … none`): a segment's walk did not stop where it should
(`RunSegs` to `none`), or a merge's check failed (`mergeAll` to `none`). -/
def Failed [Kraken.Labels] (c : Ctx) (p : Prediction Arg) (n : Nat) (yp : WalkState GPow) : Prop :=
  RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp none ∨
    ∃ s' gs, RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
      mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = none

/-- **`Fail` (4355, `.LBB485_696`)**: the dispatch failed (`Failed`); the objects hold some state, which
the caller drops; the outputs are dropped, their blocks no longer in `own`, which is the blocks the tail
puts back or frees (`OwnHeld`), the outputs' `Vec` (`192`, `24`) among them; the pool is set up (`SiteIn`). -/
structure Fail [ObPin] [Host] (c : Ctx) (s t yp : WalkState GPow)
    (p : Prediction Arg) (n : Nat) (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region)
    (σ : RtState) (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 4355 σ (bl ++ own) tb st
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  slots : ∃ it, HeadSlots c it st.data.dmem
  failed : Failed c p n yp
  env : RunEnv c σ tb st.data.dmem
  objs : ∃ w es'', ObjsHeld c σ tb st.data.dmem w (c.es0 ++ es'') bl
  ownLive : ∀ b ∈ own, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own)
  held : ∃ h buf, OwnHeld c yp own (fun _ ↦ False) h buf st.data.dmem ∧
    WordAt st.data.dmem (c.R + 24#64) 8 h.ob.toNat ∧
    WordAt st.data.dmem (c.R + 192#64) 8 h.cap ∧ h.cap = segmentCount n c.threads
  site : SiteIn c σ tb (bl ++ own) st.data.dmem
  links : ObPin.links → ExecOnce.LinksStatic st.data.dmem c.ma

/-- **`Ret` (4843, `.LBB485_786`)**: the epilogue next; the result written for the model's end `r`
from the entry, as `ExecOnce.SegRunPost`'s cases say; no block of the function's own live; the blocks
returned pairwise apart (`apart`, from the cuts' `ownApart` and, for an error's, `Ends.ErrAt.nodup`
with `Ends.disjoint_of_live`). -/
structure Ret [Host] (c : Ctx) (σ : RtState) (bl eb : List Region)
    (tb : Option GPowHdr) (st : MachineState) : Prop where
  base : Base c 4843 σ (bl ++ eb) tb st
  apart : Disjoint (bl ++ eb)
  run : ∃ r, c.Run' c.x0 r ∧
    match r with
    | .ok (some y) => eb = [] ∧ (∃ rows, LoopsRows c.plan c.prog c.threads c.x0 y rows ∧
        WalkMem.ObjsAt c.K st.data.dmem c.ma c.ra c.la y (c.es0 ++ rows.map (·.emit)) bl) ∧
        WordAt st.data.dmem c.res 8 (2 ^ 64 - 1) ∧ WordAt st.data.dmem (c.res + 8#64) 1 1 ∧
        WordAt st.data.dmem (c.ra + 40#64) 8 c.plan.prog.size
    | .ok none => eb = [] ∧ (∃ y es', WalkMem.ObjsAt c.K st.data.dmem c.ma c.ra c.la y (c.es0 ++ es') bl) ∧
        WordAt st.data.dmem c.res 8 (2 ^ 64 - 1) ∧ WordAt st.data.dmem (c.res + 8#64) 1 0
    | .error e => ErrAt st.data.dmem c.res eb ∧ ErrIs st.data.dmem c.res e ∧
        WalkMem.RunTaken st.data.dmem c.ra ∧
        ∃ (hm : MemHdrs) (y : Mem GPow) (hk : VecHdr) (n : Nat),
          WalkMem.MemFullAt st.data.dmem c.ma hm y ∧ VecHdrAt st.data.dmem c.la hk n ∧
          bl = hm.blocks y ++ hk.block lanesBytes

end

end ProverX64V3Clmul.Execute.SegRun.Top

namespace ProverX64V3Clmul.Execute.SegRun.Top

open ProverAsm.Model.Segments (LoopsRows SegsCountRows RunSegs segMachine bounds segmentCount Prediction Arg SegOut)

open ProverAsm.Model.Trace (CountRow)

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {c : Ctx}

/-- **After a merged dispatch**, whose segments' rows made serial are `rows`: the rows'
continuation from the merged state. -/
theorem PassE.contE {p : Prediction Arg} {n : Nat} {yp w s' : WalkState GPow} {gs : List SegOut}
    {es' : List ProverAsm.Model.Trace.Emit} {rows : List CountRow} (h : PassE c p n yp es')
    (hd : ProverAsm.Model.Segments.Dispatch (segMachine c.plan) p
      (bounds n (segmentCount n c.threads)) yp (some w))
    (hs : RunSegs (segMachine c.plan) p (bounds n (segmentCount n c.threads)) 0 yp (some (s', gs)))
    (hr : SegsCountRows c.plan c.prog p (bounds n (segmentCount n c.threads))
      (segmentCount n c.threads) 0 yp s' (fun _ ↦ 0) rows) :
    ContE c w (es' ++ rows.map (·.emit)) := by
  obtain ⟨-, rs, he, hk⟩ := h
  exact ⟨rs ++ rows, by rw [he, List.map_append], fun y rs'' h' ↦ hk w y s' gs rows rs'' hd hs hr h'⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
