module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Claims
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Value

/-!
# `slot_slices`' dispatch

- `SlicesAt`: the workers' slots in memory `d` hold vectors that add up, in `E`, to the model's `slotSlices`; a slot that no claim filled is empty.
- `slices_dispatch`: from the opening of the dispatch to the end of the site's wait. Its premises on the site are the pool's (`DrainSpecMachine`,
  `DispatchAt`) and the place of the job's bytes; those on the job are its memory at the start (`JobIn`, `TaskEnv.Ok`), with no
  byte of the hole, and its data (`TaskEnv.Model`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotSlices

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Model.KeccakGkr (Shape slotSlices)
open ProverX64V3Clmul.KeccakGkr.SlotSlicesClosure0Closure1

@[expose] public section

/-- **The slots hold the model's slices**, shared out over the workers: `a w` are the bytes of worker `w`'s vector, zeros if its slot is empty. -/
def SlicesAt (arr : BitVec 64) (T : Nat) (sh : Shape) (committed : Array K) (point : List E) (d : DataMem) : Prop :=
  ∃ a : Nat → Nat → UInt8,
    (∀ w < T, WordAt d (slotOf arr w + BitVec.ofNat 64 0) 8 (2 ^ 64 - 1) ∧ a w = (fun _ ↦ 0) ∨ ∃ p, SlotVec (slotOf arr w) (2 ^ sh.slotLog) d p (a w)) ∧
    ∀ j < 64 * 2 ^ sh.slotLog, ((List.range T).map fun w ↦ valE (a w) j).sum = (slotSlices sh committed point).getD j 0

variable [Host] {k : Nat} {x : Ctx} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}
  {ids : Prop} {J : BitVec 64 → Prop} {v : TaskEnv} {sh : Shape} {committed : Array K} {point : List E}

/-- Where the job's bytes `J` lie: mapped, off what the pool and the runtime own, and no worker's slot in what the dispatch keeps fixed. -/
structure JobPlace (x : Ctx) (D : Disp) (J : BitVec 64 → Prop) : Prop where
  mapped : ∀ q, J q → (D.m.dmem.get? q).isSome
  off : ∀ q, J q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧ OffRt D.σ D.T D.tbs D.off D.lines q
  free : ∀ w < x.T, ∀ q, InRange (slotOf x.arr w) 24 q → ¬ D.Fixed q

/-- A claim's refused allocation ends in the allocator's failure. -/
theorem sliceCalls_exits : AllocExits (sliceCalls k) := fun s hs st h _ ↦ by
  obtain rfl := List.mem_singleton.1 hs
  exact FailStop.alloc h

/-- The job's memory does not name the cause of a refusal, nor the claims' stops. -/
theorem JobIn.because {e : DataMem} (h : JobIn k x tbs ids job J e) (short : Prop) (stp : MachineState → Prop) : @JobIn (Host.because short) k { x with stp } tbs ids job J e :=
  @JobIn.mk (Host.because short) _ _ _ _ _ _ _ h.data h.entry h.tasks h.ids h.room h.budget h.words h.obj h.idx h.lit h.read h.slot h.arr h.init h.pos h.small

/-- Nor does the tasks' environment. -/
theorem TaskEnv.Ok.because {a : BitVec 64} {R : BitVec 64 → Prop} {e : DataMem} (h : v.Ok a R e) (short : Prop) : @TaskEnv.Ok (Host.because short) v a R e :=
  @TaskEnv.Ok.mk (Host.because short) _ _ _ _ h.words h.obj h.cbs h.hbs h.nibsA h.masks h.low4

/-- **`slot_slices`' dispatch**: a claim stops, or the site is at `out` in a state of `I`, the wait over; the slots' blocks are live blocks that the
claims kept (`SlotReal`), and the slots hold the model's slices. -/
theorem slices_dispatch (hd : DrainSpecMachine x.rt x.S cell off)
    (hA : DispatchAt x.rt x.S x.T tbs off job cell σ lines wp o m slot priv out J₀ I x.stp) (hp : Placed code k)
    (hst : ∀ s, ClaimNull (sliceCalls k) s → x.stp s) (hj : JobIn k x tbs ids job J m.dmem) (hv : v.Ok x.cenv x.R m.dmem) (hM : v.Model sh committed point) (hpt : 8 ≤ point.length)
    (hn : job.tasks = (sh.n >>> 8) * 2 ^ sh.slotLog) (hs : x.slots = 2 ^ sh.slotLog)
    (hJ : ∀ stk mem, JobPlace x (dispOf x.rt x.S x.T tbs off job cell σ lines 0 m slot priv x.stp stk mem) J)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < x.T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ x.stp st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ γ, SlotReal (dispOf x.rt x.S x.T tbs off job cell σ lines 0 m slot priv x.stp (fun _ ↦ 0) m.dmem) False False (slotK x.arr x.slots v.delta)
        (slotW x) (fun _ _ _ ↦ True) γ st.data.dmem) ∧ SlicesAt x.arr x.T sh committed point st.data.dmem) o := by
  have hf : v.Fits x.slots job.tasks := by rw [hs, hn]; exact hM.fits
  refine (ClaimRunSlots.dispatch (stop := orCause (nullN fun H ↦ @sliceCalls H k) x.stp) hd hA
    (orCause_ok (nullN_ok fun H ↦ @sliceCalls_exits H k) hA.stops) (fun short ↦ by
      have h := @slices_claims (Host.because short) k { x with stp := orCause (nullN fun H ↦ @sliceCalls H k) x.stp short }
      exact h hp (fun _ ↦ .inl) (hj.because short _) (hv.because short) hf) (slices_use hj) (fun stk mem ↦ ?_) hhu hnw).mono fun st h ↦
    h.imp (fun h ↦ h.stop (nullN_here (calls := fun H ↦ @sliceCalls H k) fun short hs ↦ .cons (LibSite.vecTo short hs) .nil) (hst st)) fun ⟨h1, h2, h3, γ, h4⟩ ↦ ⟨h1, h2, h3, ⟨γ, h4⟩, ?_⟩
  · have P := hJ stk mem
    exact ⟨P.mapped, P.off, fun c q _ hq ↦ .inl (hj.read q hq).1, fun c q hc hq ↦ ⟨(hj.slot _ hc.2.2 q hq).1, P.free _ hc.2.2 q hq⟩⟩
  · obtain ⟨cs, gs, hti, -, hsl, -⟩ := h4.out
    have hti : Tiles x.T 0 ((sh.n >>> 8) * 2 ^ sh.slotLog) cs := hn ▸ hti
    refine ⟨fun w ↦ accOf v.delta (cs.filter (·.worker == w)), fun w hw ↦ ?_, fun j hj ↦ slots_total hM hpt hti hj⟩
    rcases (hsl w hw).1 with ⟨e, h⟩ | ⟨-, p, h⟩
    · exact .inl ⟨h, congrArg (accOf v.delta) e⟩
    · exact .inr ⟨p, hs ▸ h⟩

#guard_axioms slices_dispatch

end

end ProverX64V3Clmul.KeccakGkr.SlotSlices
