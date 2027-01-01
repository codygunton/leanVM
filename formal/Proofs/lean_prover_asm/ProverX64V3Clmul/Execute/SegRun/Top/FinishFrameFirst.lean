import ProverX64V3Clmul.Execute.SegRun.Top.FinishFrameOf
import ProverAsm.Heavy

/-!
# P.07: the first text of `finishFrame` against `FinishFrame`

`finishFrame_first_of_landed`: `FinishFrame` gives the conclusion of the first text of P.07, if two more facts hold at the join.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine mergeAll LinksBy)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

/-- **`FinishFrame` gives the first text's conclusion**, with two premises that the first text does not have:

- `links`: the bound on the model's lists of linked cells at the head of the pass. `finish_at_join` has it at each dispatch of the run;
- `held`: the pool's site also has `PoolHeld`, where the call's writes stay off its reads (`ReadsOff`).

The other premises are premises of the first text or parts of them. The first text has more, which are not needed: the source of what the call may write
(`SeedDispatchEnv`), and the segments' results at `ob` (`RanSegs`, `JoinedSlots`). `LibDf` is in the place of the first text's `DfKept`, which is false for a C library that copies backwards.

That the first text is false without `links` is known by review only, not by a proof: with a list of `2 ^ 60` links at the start, the next link asks the
allocator for `2 ^ 63` bytes, and the run stops at the capacity overflow, which is no failed allocation. -/
theorem finishFrame_first_of_landed [Host] {fns : List (Kraken.Label × List Directive)} {libcStack workerStack : Nat} {tls cell : BitVec 64} {off : Nat}
    (new : FinishFrame fns libcStack workerStack tls cell off)
    (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (st : MachineState)
    (ob : BitVec 64) (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (z : StackParts)
    (h1 : RuntimeContracts c.rt libcStack workerStack tls cell off) (h2 : libcStack ≤ c.S)
    (h3 : PinnedCalleePlacement fns mergeCode) (h4 : DispKit.LibDf c.rt libcStack tls off) (h5 : Placed SegmentsRun.code c.k)
    (h6 : ∀ q, c.KSreads q → c.K.reads q)
    (h7 : ∃ entry : SegRun.Top.Ctx, NoWrap entry.pl 48 ∧
      ExecOnce.SegRunPre entry.K entry.E entry.rt entry.S entry.σ0 entry.plan entry.prog entry.threads entry.x0 entry.es0 entry.bl0 entry.tb0 entry.m0 ∧
      (c = entry ∨ ∃ σ0 σ1 pn launch warm, ColdSetupAt entry σ0 σ1 pn launch warm ∧ c = entry.rebase σ1 pn))
    (h8 : Merge.AtRan c s t yp p n es bl own σ tb st) (h9 : ∃ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem)
    (h10 : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat)
    (links : LinksBy s) (held : ReadsOff c → ∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → PoolHeld c P σ l st.data.dmem)
    (h11 : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)))
    (h12 : mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w)
    (h13 : ∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → z.Fit (c.S + WalkMem.walkFrame) P.Sd) :
    Eventually (step1 Host.exe) (fun fin ↦ AllocAbort fin ∨
      ∃ bl' own' σ' tb' P l obl fx sb,
        let F := finG c P σ' l fin.data.dmem obl fx z
        c.At 3625 fin ∧ AtFin c s t yp p n es bl' own' σ' tb' fin ∧
        AtSite c P σ' l tb' (bl' ++ own') fin.data.dmem ∧
        z.Fit (c.S + WalkMem.walkFrame) P.Sd ∧
        F.base = ob ∧ F.L = gs.length ∧ 0 < F.L ∧
        WordAt fin.data.dmem (c.R + 984#64) 8 (2 ^ 55 - 2) ∧
        WalkMem.InsMatch c.plan c.prog ∧ F.FinPre c.rt ∧ F.OutsHeap obl ∧
        PassOff F c.ra ∧ F.FinEntry ∧ F.FixPre sb ∧ F.CntPre c.ra ∧ F.SrcPcs ∧
        F.RowSetForm fin.data.dmem) st :=
  let ⟨P, l, hs⟩ := h9
  (new c s t yp p n es bl own σ tb st ob s' gs w z h1 h2 h3 h4 h5 h6 h7 h8 ⟨P, l, hs, fun hr ↦ held hr P l hs⟩ h10 links h11 h12 h13).mono
    fun _ h ↦ h.imp_right fun ⟨a, b, c1, d, e, f, g1, i, j, k1, k2, k3, _, k5⟩ ↦ ⟨a, b, c1, d, e, f, g1, i, j, k1, k2, k3, k5⟩

#guard_axioms finishFrame_first_of_landed

end ProverX64V3Clmul.Execute.SegRun.Top
