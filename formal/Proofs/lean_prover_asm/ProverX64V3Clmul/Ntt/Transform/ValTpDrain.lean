module

public import ProverX64V3Clmul.Ntt.Transform.ValTp
public import ProverX64V3Clmul.Ntt.Transform.ValKitDrain

/-!
# `drain`'s contract at the transpose's site

`tp_drain`, from the pool's contract for race-free jobs (`DrainSpecRaceFree`) and the closure's (`TlmSpec`).
The pool's contract is only here, so that the definitions and the job's lemmas in `ValTp` do not depend on its form.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Ntt.Transpose
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.DispKit (DispPost DispSite DispCtx HeadInv AtDoneK)
open ProverAsm.Contract.Commit.TransformJobs (ScratchCellByte CellSame)

@[expose] public section

section
variable [Host] {rt : Runtime} {S T : Nat} {tb : BitVec 64} {off : Nat} {tbs : Nat → BitVec 64}
  {c : TCapture} {job : Job} {cell : BitVec 64} {w0 : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat}

/-- **`drain`'s contract at the transpose's site**, from the pool's for race-free jobs and the closure's
(`TlmSpec`), for a `WORKER_ID` cell off the output and the message. -/
theorem tp_drain (hd : DrainSpecRaceFree rt (tlmStack S) cell off) (hs : TlmSpec rt S tb off)
    (ok : TlmOk tb off job.data c)
    (hwc : ∀ i < 8, ¬ InRange c.out (8 * c.outLen) (cell + BitVec.ofNat 64 i) ∧
      ¬ InRange c.msg (8 * c.msgLen) (cell + BitVec.ofNat 64 i))
    (htb : tbs 0 = tb) (hje : job.entry = Kraken.label! tlmLabel) (hjt : job.tasks = c.tiles)
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre (tlmStack S) T job cell 0 w0 m ∧
        DrainIn rt (tlmStack S) T tbs off job (TlmInv off job.data c) (InRegions (tlmRegions c job.data))
          (fun _ _ ↦ True) (fun _ ↦ []) (tlmBf c tb off) σ lines m)
      (fun m m' ↦ DispPost (tlmStack S + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        (tlmBf c tb off) rt σ T tbs off lines
        (JobVal T job.tasks (tlmEff c) (CellSame tb off) (tlmBf c tb off) (fun _ ↦ False) tbs off (fun _ ↦ [])
          (KeepsLiveJob rt (tlmStack S) T tbs off job cell (TlmInv off job.data c)
            (InRegions (tlmRegions c job.data)) (fun _ _ ↦ True) (tlmEff c) (CellSame tb off) (fun _ ↦ [])))
        m m') := by
  obtain ⟨hu, hcf, hif, hrf, his, hrs, hff, hrace, hat, hcom⟩ := tlm_race ok hwc
  have hnw : NoWrap c.out (8 * c.outLen) := ok.nowrap _ List.mem_cons_self
  exact kit_drain hd hu (tlm_jobSpec hs ok htb hje hjt) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hcf hif hrf his hrs hff
    hrace hat hcom (fun q hq ↦
      ⟨fun _ hw ↦ hq (.inl (tlmW_out ok.geom hnw hw)), id, fun _ h ↦ h, fun h ↦ hq (.inr h)⟩) hcg

end

end

end ProverX64V3Clmul.Ntt.Transform
