module

public import ProverX64V3Clmul.Execute.SegRun.Top.SegJoin
import ProverAsm.Heavy

/-!
# A dispatch that sets the pool up, to the join in the call's own terms (x86-64)

After a setup of the pool in a dispatch, `ColdJoin` has the join in `coldCtx`, the call from the setup's end on: its memory at the start is that of the setup's end. Here the join is in `c.rebase σ1 pn`: the same call from its own entry, memory included, where the runtime has the
threads of `σ1` and the new blocks `pn`.

- `ColdJoinEntry`: the launch, the setup's end (2028) with the setup's step, and the join in `c.rebase σ1 pn`;
- `cold_from`: from a launch with given values to the setup's end, and from there to the join. The walk is `Prep.launch_joined_cold_at`'s;
- **`ColdJoin.entry`**: a launch that has `ColdJoin` has `ColdJoinEntry` too.

Each is a statement about the run from the launch. That their setups' ends or their joins are the same state is not said.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Execute.SegRun (workerFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial

/-- **A launch with no pool, in the call's own terms.** First the setup: to its end (2028), or to a stop of it (`Setup`). From there the join, or a stop of a claim (`Claim`), in the same call with the threads of `σ1` and the setup's new blocks `pn`. `line`: the dispatcher's scratch line. -/
@[expose] public def ColdJoinEntry [Host] (Claim Setup : MachineState → Prop) (off : Nat) (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop :=
  ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64), LaunchedAt c s t yp p n es bl own σ tb ob st ∧
    WordAt st.data.dmem (itOf c) 1 0 ∧
    ∃ (I : Image) (line : BitVec 64 × Nat), ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem ∧ ColdOff I c (c.σ0.tls 0) line tb (bl ++ own) ∧
      (∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q) ∧
      Eventually (step1 Host.exe) (fun warm ↦ Setup warm ∨ ∃ (σ1 : RtState) (pn : List Region), c.At 2028 warm ∧ (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧
        SetupStep c (SetupW (c.σ0.tls 0) c.threads) σ st.data.dmem σ1 warm.data.dmem ∧
        Eventually (step1 Host.exe) (fun st' ↦ Claim st' ∨ EventsJoined (c.rebase σ1 pn) s t yp p n es ob st') warm) st

public section

variable [Host] {Setup : MachineState → Prop} {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n off S Sd : Nat} {tls cell : BitVec 64} {st : MachineState}

/-- **From a launch with given values and no pool**: to the setup's end (2028) or a stop of it, and from there, with the setup's `σ1` and `pn`, to the join. The walk is `Prep.launch_joined_cold_at`'s. -/
theorem cold_from {J : MachineState → Prop} {es : List Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr} {ob : BitVec 64} {pg : Nat → BitVec 64} {r : Prep.Fx} {I : Image} {line : BitVec 64 × Nat} (hJ : StopsOk J)
    (hcl : ∀ (σ1 : RtState) (pn : List Region), Prep.ClaimRuns J (c.rebase σ1 pn) S) (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitIn Setup c.rt Si (c.σ0.tls 0) off)
    (L : Prep.LIn c s t yp p n es bl own σ tb ob pg r st) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem)
    (C : ColdSite I c σ (c.σ0.tls 0) off line st.data.dmem) (hoff : ColdOff I c (c.σ0.tls 0) line tb (bl ++ own)) (hwr : ∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (SegRun.outBytes * ProverAsm.Model.Segments.segmentCount n c.threads)) :
    Eventually (step1 Host.exe) (fun warm ↦ Setup warm ∨ ∃ (σ1 : RtState) (pn : List Region), c.At 2028 warm ∧ (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧
      SetupStep c (SetupW (c.σ0.tls 0) c.threads) σ st.data.dmem σ1 warm.data.dmem ∧
      Eventually (step1 Host.exe) (fun st' ↦ J st' ∨ EventsJoined (c.rebase σ1 pn) s t yp p n es ob st') warm) st := by
  have hls := hP.links L0.finish.reads
  obtain ⟨W, hE⟩ := F.env
  have so := L.sofar
  obtain ⟨Si, hbS, hSi, hinit, -⟩ := F.initUp
  have hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q := fun q hq ↦ hwr q (.inr (.inr (.inr hq)))
  have hro : ∀ q, RoByte c q → Top.Plain c σ (c.σ0.tls 0) line st.data.dmem q := fun q hq ↦ ro_plain so L0.finish.ro hline hq
  have henv := L.launch.env.1.table
  have held := coldHeld_at so L0.finish.ro C hoff hline L.layout.objs_noWrap fun q hq ↦ table_mem so henv.1 henv.2.1 henv.2.2 hq
  have hW : ∀ q, PoolWrites (c.σ0.tls 0) c.threads q ∨ InRange (c.σ0.tls 0 + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ Hints.TableMem tb q ∧ ¬ c.E.reads (c.virt st.data.dmem) q ∧ ¬ RoByte c q := fun q hq ↦ by
    obtain ⟨o, ho, hin⟩ := Prep.setupW_obj hq
    have hw : c.E.writes c.m0 q := hwr q (.inl hq)
    refine ⟨hw, (hoff q (.inl ⟨_, Obj.region (setupObj_in C.sub ho), hin⟩)).2, fun h ↦ ?_, fun h ↦ (L0.finish.ro q h).2.1 hw⟩
    rw [hE] at h
    exact Prep.setupW_topo C.link C.sub hq h
  have hEl : ∀ q, StartStatic q ∨ InRange (c.σ0.tls 0 + addrOf scratchDtpoffLabel) scratchCellBytes q ∨
      InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q := by
    rintro q (hq | hq | hq)
    · exact hwr q (.inr (.inl hq))
    · exact hwr q (.inr (.inr (.inl (by rw [scratchCell_obj C.cold.loader.scratch]; exact hq))))
    · exact hline q hq
  exact (Prep.launch_joined_cold_at hJ L0.join.lib.placed L hs.counts (hset (hwr _ (.inl (.inl (.inl (inRange_self (by decide)))))) Si hbS hinit) hSi C held rfl F.room F.budget F.drain hro
    (fun ctrl h1 h2 q hq ↦ hro q (hls.ro ctrl h1 h2 q hq)) (hP.clear L0.finish.reads) hP.inTask hW hEl (fun _ _ _ _ h ↦ by rw [hE]; exact h.env_ok _)
    (fun _ q hq ↦ by rw [hE] at hq; exact hq) hbx fun _ _ _ ↦ hcl _ _).mono fun _ h ↦ h.imp_right fun ⟨σ1, pn, ⟨h1, h2, h3⟩, h⟩ ↦
      ⟨σ1, pn, h1, h2, h3, h.mono fun _ h ↦ h.imp_right (·.events (c := c.rebase σ1 pn) hls)⟩

/-- **A launch with no pool goes on to the join in the call's own terms.** `hcl`: the stops of the claims in the call after the setup; `hset`: the setup's contract with its stops in `Setup`. -/
theorem ColdJoin.entry {J Setup' : MachineState → Prop} (hJ : StopsOk J) (hcl : ∀ (σ1 : RtState) (pn : List Region), Prep.ClaimRuns J (c.rebase σ1 pn) S)
    (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitIn Setup c.rt Si (c.σ0.tls 0) off) (h : ColdJoin J Setup' off c s t yp p n st) :
    ColdJoinEntry J Setup off c s t yp p n st := by
  obtain ⟨es, bl, own, σ, tb, ob, hN, hclear, I, line, C, hoff, hwr, -⟩ := h
  refine ⟨es, bl, own, σ, tb, ob, hN, hclear, I, line, C, hoff, hwr, ?_⟩
  obtain ⟨σ0, d0, lv0, bl0, it, bp, hm, pg, hLa, hP, hr0, hF, hK, hbx, h112⟩ := hN
  exact cold_from hJ hcl L0 F hs hset (Prep.LIn.of_launch L0.join.lib.layout (.of_entry L0.join.lib.pre) hLa hr0 hF hK h112) hP C hoff hwr hbx

/-- Wider claims' stops, and the setup's stops tied to the run from `s0`. -/
theorem ColdJoinEntry.tied {Claim Claim' : MachineState → Prop} {s0 : MachineState} (hc : ∀ st, Claim st → Claim' st) (hr : Runs Host.exe s0 st)
    (h : ColdJoinEntry Claim (fun st ↦ Setup st ∨ ¬ Runs Host.exe s0 st) off c s t yp p n st) : ColdJoinEntry Claim' Setup off c s t yp p n st := by
  obtain ⟨es, bl, own, σ, tb, ob, h1, h2, I, line, h3, h4, h5, h⟩ := h
  exact ⟨es, bl, own, σ, tb, ob, h1, h2, I, line, h3, h4, h5, (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) h).mono fun _ ⟨h, hr'⟩ ↦
    h.imp (·.resolve_right fun hn ↦ hn (hr.trans hr')) fun ⟨σ1, pn, a, b, c, h⟩ ↦ ⟨σ1, pn, a, b, c, h.mono fun _ h ↦ h.imp_left (hc _)⟩⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.ColdJoin.entry
