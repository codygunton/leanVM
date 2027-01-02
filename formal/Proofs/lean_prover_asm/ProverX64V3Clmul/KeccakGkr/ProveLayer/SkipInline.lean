module

public import ProverX64V3Clmul.KeccakGkr.Skip.Fresh
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Base
import ProverAsm.Heavy

/-!
# `prove_layer`'s dispatch of `skip_sums`: Closure1's precondition and the inline path (x86-64)

`SkipSite` is what `prove_layer` holds at the head of the dispatch: Closure1's invariant with every
slot empty, the job's bytes off the dispatch's own writes and off the runtime's memory, and the
workers' `SCRATCH` cells off those writes.

- `SkipSite.pre`: **the precondition of Closure1's call** on `⟨w0, 0, n⟩`, from `SkipSite` and the
  head's state (`HeadInv`), at the state of the inline call.
- `tramp_closure1`: Closure1's run as the kit's trampoline contract.
- `skip_dispatch`: from the head, the inline path to the dispatch's end, and the pool's path to the
  call of `drain`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Model.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Skip

public section

section

variable [Kraken.Labels] {K : DispSite} {c : DispCtx} {hslots : List (Nat × Nat × DVal)} {n : Nat}
  {E : SkipEnv} {M : SkipModel} {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop}
  {σc : RtState} {lines : Nat → BitVec 64 × Nat} {d0 : MachineData}

/-- **What the caller holds at the head** for Closure1. -/
structure SkipSite (K : DispSite) (c : DispCtx) (E : SkipEnv) (M : SkipModel)
    (WitInv : DataMem → Prop) (WitFp Keep : BitVec 64 → Prop) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (n : Nat) (d0 : MachineData) : Prop where
  env : E.env = K.e c
  cell : E.cell = c.X.cell
  threads : M.T = c.X.T
  tasks : M.tasks = n
  inv : SkipInv E M WitInv WitFp Keep d0.dmem
  empty : SlotsEmpty E M d0.dmem
  /-- The job's bytes are off what the dispatch writes before the call. -/
  jOff : ∀ p, SkipJ E M WitFp Keep p → ¬ DispW K c d0 p
  /-- The job's bytes are off the runtime's memory. -/
  jRt : ∀ p, SkipJ E M WitFp Keep p → OffRt σc c.X.T c.X.tbs c.X.off lines p
  /-- The slots are off the frame and what the threads share with the dispatch. -/
  slotsOff : ∀ p, InRange E.slots (128 * M.T) p → ¬ K.Stk c p ∧ ¬ c.X.Shared lines d0.dmem p
  /-- The workers' `SCRATCH` cells are off what the dispatch writes before the call. -/
  cells : ∀ i < c.X.T, ∀ p, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes p →
    ¬ DispW K c d0 p

/-- The dispatch keeps the bytes off its own writes. -/
theorem pubKeep_off {d : DataMem} (h : PubKeep K c hslots d0 d) {p : BitVec 64}
    (hp : ¬ DispW K c d0 p) : d.get? p = d0.dmem.get? p := by
  by_cases hin : InRange c.base K.fsz p
  · exact h.frame p hp hin
  · refine h.same p fun h' ↦ ?_
    rcases h' with rfl | h' | h' | h'
    · exact hp (by simp [DispW])
    · exact hin h'
    · exact hp (by simp [DispW, h'])
    · exact hp (by simp [DispW, h'])

/-- **The state of Closure1's precondition**: its invariant on empty slots, the runtime's state, and
the call's frame off the job. -/
@[expose] def SkipPre (E : SkipEnv) (M : SkipModel) (WitInv : DataMem → Prop)
    (WitFp Keep : BitVec 64 → Prop) (T : Nat) (tbs : Nat → BitVec 64) (off Si : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  SkipInv E M WitInv WitFp Keep m.dmem ∧ SlotsEmpty E M m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    (∀ p, SkipJ E M WitFp Keep p ∨ scratchRet m Si p → OffRt σ T tbs off lines p) ∧
    ∀ p, scratchRet m Si p → ¬ SkipJ E M WitFp Keep p

/-- **The precondition of Closure1's inline call** from what the caller holds at the head. -/
theorem SkipSite.pre (h : SkipSite K c E M WitInv WitFp Keep σc lines n d0)
    (hwf : WitFrame WitInv WitFp) (hI : HeadInv K c σc lines d0)
    {Si : Nat} (hSi : Si + 8 ≤ c.S) {m : MachineData} (hr : rspOf m = c.base + 8#64)
    (hk : PubKeep K c hslots d0 m.dmem) :
    RtAt c.rt σc m.dmem ∧ SkipPre E M WitInv WitFp Keep c.X.T c.X.tbs c.X.off Si σc lines m := by
  have hf := hI.fr
  obtain ⟨hJ, hsl⟩ := (show _ ∧ _ from ⟨h.jOff, h.inv.congr h.empty hwf fun p hp ↦ pubKeep_off hk (h.jOff p hp)⟩)
  obtain ⟨hinv, hlive, hgot⟩ := hI.rt
  have hstk : ∀ q, K.Stk c q → ¬ σc.own q ∧ GotApart q 1 := fun q hq ↦
    ⟨hI.stkOwn q hq, fun l hl i hi hin ↦ by
      have he : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
      exact hI.stkGot l hl i hi (he ▸ hq)⟩
  -- what the dispatch writes is neither the runtime's own bytes nor a GOT slot
  have hch : ∀ q, (q = c.X.it ∨ InRange c.base K.fsz q ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨
      InRange c.lo (c.S - 8) q) → ¬ σc.own q ∧ GotApart q 1 := by
    rintro q (hq | hq | hq | hq)
    · exact ⟨(hI.own q (shared_it hq)).1, hI.got (.inl hq)⟩
    · exact hstk q (hf.frame_stk hq)
    · exact ⟨(hI.own q (.inl (.inl hq))).1, hI.got (.inr hq)⟩
    · exact hstk q (hf.out_stack hq).1
  have hret : ∀ q, scratchRet m Si q → K.Stk c q ∧ DispW K c d0 q := fun q hq ↦
    ⟨scratchRet_stk hf hr hSi hq, by
      rcases scratchRet_low hf hr hSi hq with h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inr h)))⟩
  have hNs : NoWrap E.slots (128 * M.T) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hNs, -⟩ := h.inv.noWrap
    exact hNs
  refine ⟨⟨c.rt.inv_frame σc _ _ hinv fun p hp ↦ hk.same p fun h' ↦ (hch p h').1 hp,
    LiveApart.of_kept hlive hk.kept, GotSlots.of_sameOutside hgot hk.same fun l hl i hi h' ↦
      (hch _ h').2 l hl i hi (by unfold InRange; simp)⟩, hsl,
    h.empty.congr hNs fun p hp ↦ pubKeep_off hk (hJ p hp),
    fun i hi ↦ ?_, fun p hp ↦ ?_, fun p hp hj ↦ hJ p hj (hret p hp).2⟩
  · obtain ⟨hsa, hl, hd, hc, ht, hw, hL⟩ := hI.tls i hi
    exact ⟨ScratchAt.congr hsa (fun j hj ↦ hk.kept _ (hsa.2.2.2.2.2.2.2.1 j hj))
      (fun p hp ↦ pubKeep_off hk (h.cells i hi p hp)), hl, hd, hc, ht,
      fun p hp ↦ ⟨hk.kept p (hw p hp).1, (hw p hp).2⟩, hL⟩
  · rcases hp with hp | hp
    · exact h.jRt p hp
    · obtain ⟨hs, hw⟩ := hret p hp
      refine ⟨(hstk p hs).1, (hstk p hs).2, fun i hi hin ↦ ?_⟩
      rcases hin with hin | hin
      · exact h.cells i hi p hin hw
      · exact hI.stackX p hs (.inl (.inr (.inr ⟨i, hi, hin⟩)))

/-- **What Closure1's inline call returns** for the site: nothing with no task; else its run's
return (`ClaimOut`) on the one claim `[0, n)`, with the worker's slot filled and its 65 totals, the call's
stack off the slots. The scratches' lines stay. -/
@[expose] def SkipVal (rt : Runtime) (E : SkipEnv) (M : SkipModel) (Si n w0 : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) :
    Prop :=
  lines' = lines ∧ ((n = 0 ∧ σ' = σ ∧ m' = m) ∨ (0 < n ∧ (∀ p, scratch m Si p → ¬ InRange E.slots (128 * M.T) p) ∧
    ∃ pl, ClaimOut rt Si E M σ σ' pl ⟨0, n, w0⟩ m m'))

end

section

variable [Host] {c : DispCtx} {n : Nat} {E : SkipEnv} {M : SkipModel} {vt : BitVec 64}
  {WitInv : DataMem → Prop} {WitFp Keep : BitVec 64 → Prop} {σc : RtState}
  {lines : Nat → BitVec 64 × Nat} {Stp : MachineState → Prop}

/-- **Closure1's run as the dispatch's trampoline contract**, on empty slots. -/
theorem tramp_closure1 {Si : Nat} {e : BitVec 64} (he : E.env = e) (hcell : E.cell = c.X.cell)
    (hT : M.T = c.X.T) (hn : M.tasks = n) (hn64 : n < 2 ^ 64)
    (hrun : Closure1Run Stp c.rt Si c.X.tbs c.X.off E M vt WitInv WitFp Keep fun _ _ ↦ True) :
    CallOrStop Stp (Kraken.label! SkipClmulSkipBlockClosure1.entryLabel)
      (fun m ↦ reg m .rdi = e ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ RtAt c.rt σc m.dmem ∧
        SkipPre E M WitInv WitFp Keep c.X.T c.X.tbs c.X.off Si σc lines m)
      (DispPost Si (fun _ ↦ False) (InRange E.slots (128 * M.T)) c.rt σc c.X.T c.X.tbs c.X.off lines
        (SkipVal c.rt E M Si n c.X.w0)) := by
  subst he
  rintro m ⟨hdi, hsi, hdx, hn0, hso, hal, hdf, hcw, hw0, hrt, hinv, hemp, htls, hoff, hsJ⟩
  rw [← hT] at hw0 htls hoff ⊢
  have hcl : ClaimOf M.T M.tasks ⟨0, n, c.X.w0⟩ := ⟨hn0, hn.ge, hw0⟩
  have hNs : NoWrap E.slots (128 * M.T) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hNs, -⟩ := hinv.noWrap
    exact hNs
  have hcp : ClaimPre Si (skipJob E M vt) E.cell (SkipInv E M WitInv WitFp Keep)
      (SkipJ E M WitFp Keep) (fun _ _ ↦ True) ⟨0, n, c.X.w0⟩ m :=
    ⟨hdi, by rw [hsi]; rfl, by rw [hdx]; exact BitVec.toNat_ofNat .. |>.trans (Nat.mod_eq_of_lt hn64),
      hso, hal, hsJ, hcell ▸ hcw, hinv, trivial, hdf⟩
  have hnil := skipHeap_empty hemp
  have hheap : HeapPre Si σc M.T c.X.tbs c.X.off lines (skipHeap E M) m := by
    refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩ <;> rw [hnil] at hb <;> exact (List.not_mem_nil hb).elim
  refine (hrun _ hcl σc lines m ⟨hcp, hheap, hrt, htls, hoff⟩).mono fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, σ', pl, ho⟩ | hstop
  · obtain ⟨⟨-, hsv, hdf', -⟩, hstep, -⟩ := claim_effect hcl hcp hheap hrt htls hoff ho
    refine .inl ⟨hpc, hrsp, hsv, hdf', σ', lines, hstep, fun q hq ↦ ?_, rfl, .inr ⟨hn0, fun p hp h ↦
      hsJ p (by unfold scratch scratchRet InRange at *; omega) (.inr h), pl, ho⟩⟩
    have hnf := hemp _ hw0
    have hnew := (ho.slot.resolve_left fun h ↦ hnf h.1).2
    have hfr : ∀ b ∈ pl.blocks, InRange b.1 b.2 q → σc.own q ∨ (m.dmem.get? q).isNone := by
      intro b hb hin
      unfold InRange at hin
      have := hnew.fresh b hb _ hin
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    have hrtm : σc.own q ∨ (m.dmem.get? q).isNone → RtMem σc M.T lines m.dmem q := fun h ↦
      h.imp_right .inl
    refine ho.frame.2.2.2.1 q fun h ↦ hq ?_
    rcases h with h | (h | h | h | ⟨-, h | ⟨b, hb, h⟩⟩) | h | h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inl h
    · exact .inr (.inr (.inr (hrtm (hfr (pl.box, boxBytes) (by simp [Place.blocks])
        (by unfold InRange at h ⊢; exact Nat.lt_trans h (show hdrOff < boxBytes by decide))))))
    · exact .inr (.inr (.inr (hrtm (hfr (pl.buf, totBytes) (by simp [Place.blocks]) h))))
    · exact .inr (.inr (.inl (slots_of_slot hNs hw0 h)))
    · exact .inr (.inr (.inr (hrtm (hfr b hb h))))
    · exact h.elim
    · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr hstop

/-- **`prove_layer`'s dispatch of `skip_sums`, up to the pool**: from the head, under Closure1's run
with the stops `Stp`, one of them; or the dispatch's end by the inline path, with the memory Closure1's return leaves; or, with
two tasks and two threads, `drain`'s entry. -/
theorem skip_dispatch {k Si Sd Sw : Nat} (hp : Placed ProverProveLayer.code k)
    (hSi : Si + 8 ≤ c.S) (hSd : Sd + drainFrame + 8 ≤ c.S) (hSw : Sw + 8 ≤ c.S)
    (hwake : FutexWakeSpec Sw) (hwf : WitFrame WitInv WitFp) {st : MachineState}
    (hh : AtHeadK skipK k c σc lines n st) (hn64 : n < 2 ^ 64)
    (hs : SkipSite skipK c E M WitInv WitFp Keep σc lines n st.data)
    (hrun : Closure1Run Stp c.rt Si c.X.tbs c.X.off E M vt WitInv WitFp Keep fun _ _ ↦ True) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨
      (∃ σ' lines', AtDoneK skipK k c σc lines (InRange E.slots (128 * M.T))
        (SkipVal c.rt E M Si n c.X.w0) st.data σ' lines' st') ∨
      AtDrain skipK k c n Sd st.data st') st := by
  refine Eventually.bind (pub_specK skipD k c n Sd Sw hp hSd hSw hwake lines σc st hh) fun s1 h1 ↦ ?_
  rcases h1 with hd | hi
  · exact .done _ (.inr (.inr hd))
  · exact (inl_done skipD skipI hp hh hs.slotsOff hSi
      (PreI := fun σ lines m ↦ RtAt c.rt σ m.dmem ∧
        SkipPre E M WitInv WitFp Keep c.X.T c.X.tbs c.X.off Si σ lines m)
      (tramp_closure1 hs.env hs.cell hs.threads hs.tasks hn64 hrun)
      (fun _ ht ↦ hs.pre hwf hh.inv hSi ht.rsp ht.keep)
      (fun h0 ↦ ⟨rfl, .inl ⟨h0, rfl, rfl⟩⟩) hi).mono fun _ h ↦ h.imp_right .inl

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.skip_dispatch
