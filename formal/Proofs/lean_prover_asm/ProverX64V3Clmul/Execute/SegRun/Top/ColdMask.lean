module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdWalk
public import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Heavy

/-!
# The start of the pool's setup at a host with data in the place of some directives (x86-64)

The facts of `ColdSite`, and what the setup leaves (`ColdUp`), speak of labels only, so they go over to such a host and back. `maskCtx`: the call there.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Pool.SegRun

variable [H : Host] {N : Nat → Prop} [DecidablePred N] {I : Image} {c : Ctx} {σ : RtState} {tb : BitVec 64} {off Sd k : Nat} {line : BitVec 64 × Nat} {d : DataMem} {b : BitVec 64} {st : MachineState}

@[expose] public section

/-- The same call at a host with data in the place of some directives. -/
def maskCtx (N : Nat → Prop) [DecidablePred N] (c : Ctx) : @Ctx (H.mask N) :=
  @Ctx.mk (H.mask N) c.K c.KSreads c.KSentries (@ExecOnce.DispatchEnv.mk (H.mask N) c.E.Ok c.E.writes c.E.reads c.E.needs c.E.fresh_ok c.E.one_le c.E.keep c.E.reads_frame c.E.writes_frame c.E.fresh_ok_of c.E.needs_frame
    c.E.not_needs c.E.reads_own (by rw [mask_inst]; exact c.E.topo) (by rw [mask_inst]; exact c.E.topoReads)) c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 c.k

/-- **The pool is set up, at 2028**, from the memory `d` at 2006: what `cold_setup_named` says there. `b`: RBX at 2006. -/
def ColdUp [Host] (c : Ctx) (σ : RtState) (tb : BitVec 64) (off Sd : Nat) (line : BitVec 64 × Nat) (d : DataMem) (k : Nat) (b : BitVec 64) (st' : MachineState) : Prop :=
  st'.pc = Host.addrOf (k + 2028) ∧ reg st'.data .rsp = c.R ∧ st'.data.df = false ∧ reg st'.data .rbx = b ∧
    (∀ o < 2448, st'.data.dmem.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
    ∃ σ' p wp, PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) st'.data.dmem ∧ σ'.tls 0 = tb ∧
      (∀ q, PoolMem p wp c.threads st'.data.dmem q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone) ∧
      (∀ q, PoolBytes σ' c.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls st'.data.dmem q ∨
        ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ColdSrc σ d tb line q) ∧
      SetupStep c (fun q ↦ PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) σ d σ' st'.data.dmem

end

public section

/-- The facts at the launch speak of labels only. -/
theorem coldSite_mask (h : ColdSite I c σ tb off line d) : @ColdSite (H.mask N) I (maskCtx N c) σ tb off line d := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine @ColdSite.mk (H.mask N) I (maskCtx N c) σ tb off line d ?_ ?_ h3 ?_ h5 h6 ?_ ?_
  all_goals rwa [mask_inst]

theorem coldUp_unmask (h : @ColdUp (H.mask N) (maskCtx N c) σ tb off Sd line d k b st) : ColdUp c σ tb off Sd line d k b st := by
  obtain ⟨h1, h2, h3, h4, h5, σ', p, wp, g1, g2, g3, g4, g5⟩ := h
  rw [mask_addrOf] at h1
  refine ⟨h1, h2, h3, h4, h5, σ', p, wp, ?_, g2, ?_, ?_, ?_⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := g1
    rw [mask_inst] at k1 k2 k4 k5 k7 k8
    exact ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩
  · rw [mask_inst] at g3
    exact g3
  · rw [mask_inst] at g4
    exact g4
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := g5
    rw [mask_inst] at k2 k7
    exact ⟨k1, k2, k3, k4, k5, k6, k7⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
