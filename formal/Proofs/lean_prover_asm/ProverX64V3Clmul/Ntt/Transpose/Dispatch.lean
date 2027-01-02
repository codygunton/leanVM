module

public import ProverX64V3Clmul.Ntt.Transpose.Job
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Runtime.Placed
import ProverAsm.Heavy

/-!
# A dispatch of `transpose_lane_major`'s job

`tlm_dispatch`: from the opening of the dispatch to the end of the site's wait, under the pool's contract. The premise
`Site` is for each legal place of the claims' stacks. The result `TlmEnd` holds of the memory at the end of the wait:
every tile of the output, made from the message in `d0`, and what else may have changed.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0

set_option Elab.async false

@[expose] public section

/-- **What the dispatch leaves** in the memory `d`, from `drain`'s entry `m`: every tile of the output, the runtime's
step with the workers' lines `lines'`, no new live block but lines, and memory as it was but in the output, the
scratches, the runtime's memory and the pool's bytes. -/
structure TlmEnd [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (wp : BitVec 64)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (t : TCapture) (d0 : DataMem) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  tiles : ∀ i < t.tiles, ∀ j < t.chunk, BytesAt d (t.outAddr i j) (t.tileBytes d0 i j)
  step : RtStep rt T tbs off σ lines σ' lines' m { m with dmem := d }
  new : NewLiveIn σ σ' T lines lines' []
  hole : HoleKept m { m with dmem := d }
  kept : KeptOff (RtMem σ T lines m.dmem) m.dmem d
  same : SameOutside m.dmem d fun q =>
    (scratch m (S + drainFrame) q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts (reg m .rdi) q ∨
      LateFree σ wp T tbs q) ∨ RtMem σ T lines m.dmem q ∨
    (∃ w < T, InRange (scratchCell (tbs w) off) scratchCellBytes q) ∨ InRange t.out (8 * t.outLen) q
  ids : WorkerIdsSet T wp tbs m.dmem → WorkerIdsSet T wp tbs d

end

public section

variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J₀ I stop : MachineState → Prop} {k ka kf kr : Nat} {t : TCapture} {d0 : DataMem}

/-- The claims' facts together. -/
theorem tlmEnd_of {D : Disp} {γ : Ghost} {d : DataMem} (hf : D.first = 0) (hn : D.job.tasks = t.tiles)
    (hg : t.Geometry) (hnw : NoWrap t.out (8 * t.outLen))
    (h : LocalReal D True t.ClaimW (t.ClaimQ d0) γ d) :
    ∃ lines', TlmEnd D.rt D.S D.T D.tbs D.off D.wp D.σ D.lines D.m t d0 γ.rt lines' d := by
  obtain ⟨⟨cs, gs, lines', h1, h2, -, -, h3, h4, h5, h6, -, h7⟩, -, hid⟩ := h
  have hgs : cs.flatMap gs = [] := by
    rw [List.flatMap_eq_nil_iff]
    exact fun c hc => (h2 c hc).1.1
  rw [hgs] at h4
  rw [hf, hn] at h1
  refine ⟨lines', TCapture.claims_done h1 fun c hc => (h2 c hc).1, h3, h4, h5, h6, h7.mono fun q hq => ?_, hid⟩
  exact hq.imp_right fun hq => hq.imp_right fun hq => hq.imp_right fun ⟨c, hc, hw⟩ =>
    TCapture.claim_out hg hnw (h1.claimOf c hc) hw

/-- The site's facts name no stop, and no cause of a refused request. -/
theorem Site.because {D : Disp} (h : Site D t) (short : Prop) (stop : MachineState → Prop) (hs : ∀ st, D.stop st → stop st) : @Site (Host.because short) { D with stop } t := by
  have e := h.ok.toStop stop
  have e' := fun a st b => hs st (h.stop a st b)
  because_of h at short

/-- **A dispatch of the transpose's job**, from its opening to the end of the site's wait. Its stops hold those of a failed
call of the allocator (`hnull`). -/
theorem tlm_dispatch (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hp : NativeRustcX64.Placed code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hn : job.tasks = t.tiles)
    (hg : t.Geometry) (hnw : NoWrap t.out (8 * t.outLen))
    (hnull : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → stop st)
    (hS : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      Site (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) t ∧ t.SameMsg d0 mem) :
    Eventually (step1 Host.exe) (fun st => stop st ∨ st.pc = out ∧ I st ∧
      (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', TlmEnd rt S T tbs off wp σ lines m t d0 σ' lines' st.data.dmem) ∧
      Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have hC := (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCause (kf := kf)).mono hnull
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d => LocalReal
    (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ => 0) m.dmem) True t.ClaimW (t.ClaimQ d0) γ d)
    slot out priv J₀ I (fun short st => @ClaimStop (Host.because short) (@ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls (Host.because short) kf) st ∨ stop st) μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells hA.loc hA.there hA.room hA.entry0
    hA.exited0 hopen hA.quiet (hC.ok hA.stops) fun short stk mem P => ⟨hA.slots stk mem, ?_⟩).1.mono fun st h => h.imp hC.drain ?_
  · exact @LocalJob.dispatch (Host.because short) _ _ _ _ _ _ _ _ ((hA.restop (hC.ok hA.stops short)).entry stk mem) P
      (@tlm_local (Host.because short) _ _ _ _ _ _ _ hp hkr hka hkf ((hS stk mem P).1.because short _ fun _ => .inr) (fun _ => .inl) (hS stk mem P).2)
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, tlmEnd_of
      (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ => 0) m.dmem) rfl hn hg hnw hγ⟩, hγ.2.1⟩

end

#guard_axioms tlm_dispatch

end ProverX64V3Clmul.Ntt.Transpose
