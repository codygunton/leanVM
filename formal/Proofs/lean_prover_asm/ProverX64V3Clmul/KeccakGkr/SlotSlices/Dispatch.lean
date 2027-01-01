module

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
  refine (ClaimRunSlots.dispatch hd hA (slices_claims hp hst hj hv (by rw [hs, hn]; exact hM.fits)) (slices_use hj) (fun stk mem ↦ ?_) hhu hnw).mono fun st h ↦
    h.imp_right fun ⟨h1, h2, h3, γ, h4⟩ ↦ ⟨h1, h2, h3, ⟨γ, h4⟩, ?_⟩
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
