module

public import ProverAsm.Runtime.LibcWitness.DrainStep
public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.ClaimOnce
public import ProverAsm.Runtime.ClaimTls

/-!
# The dispatches of each kind of claim, beside the library

`dispatch_any`: a dispatch whose claims are safe on the host where the run ends gives the pool's end, for each kind of claim. The theorems after it have the premises and the results of
`ClaimRunTls.dispatchOwn`, `ClaimRunSlots.dispatch`, `ClaimRunAlloc.dispatch` and `ClaimRunOnce.dispatch`, with the site on the program and the claims on that host.
-/

namespace ProverAsm.Runtime.DrainStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.LocalJob ProverAsm.Runtime.LibcWitness

public section

/-- **The claims of a dispatch are safe on a host**, and what they leave is `Post`. -/
@[expose] def ClaimsSafe [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData)
    (slot priv : BitVec 64 → Prop) (stop : MachineState → Prop) (wp : BitVec 64) (Post : Ghost → DataMem → Prop) : Prop :=
  ∀ stk mem, EntryAt (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) → BarFix (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) → Placed S T stk σ m mem →
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot), Safe (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem)
      (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem S T stk m j M d → ∀ σ' d', Late rt T wp tbs γ.rt d σ' d' → Post { γ with rt := σ' } d') Inv fp

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {m : MachineData} {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop}

/-- Claims that use the slot of their worker. -/
theorem tls_safe (e : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp)
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {V : Nat → BitVec 64 → Prop} {Po R : Claim → BitVec 64 → Prop} {N : Claim → Nat}
    (hrun : ClaimRunTls rt S T tbs job cell Inv J eff (ownW V Po) R N stop) (F : FoldsOwn T job.tasks Inv J eff V Po R)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R (ownW V Po)) (hnw : ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) (h0 : Inv m.dmem) :
    ClaimsSafe rt S T tbs off job cell σ lines m slot priv stop wp (fun γ d ↦ SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False (effSlots V eff m.dmem) (ownW V Po) (ownQ Po eff m.dmem) γ d) := by
  subst e
  intro stk mem E B P
  exact SlotJob.dispatch E P (ClaimRunTls.slotJob (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) E B P hrun F (hJ stk mem) hnw h0)

/-- Claims that allocate and use the slot of their worker. -/
theorem slots_safe (e : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp)
    {ids : Prop} {J : BitVec 64 → Prop} {Ks : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat}
    (hrun : ClaimRunSlots rt S T tbs ids job cell J Ks R W Q N stop m.dmem) (hK : SlotUse T job.tasks J Ks R W Q m.dmem) (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    ClaimsSafe rt S T tbs off job cell σ lines m slot priv stop wp (fun γ d ↦ SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False Ks W Q γ d) := by
  subst e
  intro stk mem E B P
  obtain ⟨X, Inv, fp, h⟩ := SlotJob.dispatch E P (ClaimRunSlots.slotJob (U := False) (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) (E.ok P) ((hJ stk mem).bytes E B P) hrun hK
    (E.hole P hhu) fun hid ↦ ⟨E.idsOk, fun w hw ↦ ⟨rfl, hnw hid w hw⟩⟩)
  exact ⟨X, Inv, fp, h.post_mono fun γ M h j hj d hd σ' d' hl ↦ by
    obtain ⟨cs, gs, h1, h2, h3⟩ := h j hj d hd σ' d' hl
    exact ⟨cs, gs, h1, fun w hw ↦ ⟨(h2 w hw).1.1, (h2 w hw).2⟩, h3⟩⟩

/-- Claims that allocate and keep no block. -/
theorem alloc_safe (e : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp)
    {ids : Prop} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {N : Claim → Nat}
    (hrun : ClaimRunAlloc rt S T tbs ids job cell Inv J eff W R N stop) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q) (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    ClaimsSafe rt S T tbs off job cell σ lines m slot priv stop wp (fun γ d ↦ LocalPost rt S T tbs off job cell σ lines m slot priv stop eff W γ d) := by
  subst e
  intro stk mem E B P
  exact LocalJob.dispatch E P (ClaimRunAlloc.localJob (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) (E.ok P) ((hJ stk mem).bytes E B P) hrun hc hap hInv (E.hole P hhu)
    fun hid ↦ ⟨E.idsOk, fun w hw ↦ ⟨rfl, hnw hid w hw⟩⟩)

/-- Claims that allocate, keep blocks and share an `Once` cell. -/
theorem once_safe (e : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp)
    {ids : Prop} {J : BitVec 64 → Prop} {O : OnceCell} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat}
    (hrun : ClaimRunOnce O rt S T tbs ids job cell J R W Q N stop m.dmem) (hU : OnceUse T job.tasks J O R W Q m.dmem) (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hfix : ∀ stk mem q, O.A q → ¬ (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem).Fixed q) (hhu : HoleUnmapped m.dmem)
    (hew : NoWrap (gotAddr "__errno_location") 8) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    ClaimsSafe rt S T tbs off job cell σ lines m slot priv stop wp (fun γ d ↦ CellReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False O W Q γ d) := by
  subst e
  intro stk mem E B P
  exact OnceJob.dispatch E P (ClaimRunOnce.onceJob (U := False) (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) (E.ok P) ((hJ stk mem).bytes E B P) hU (hfix stk mem) hrun
    (E.errno P hew hU.noWrap fun q hq ↦ hfix stk mem q (.inl hq)) (E.hole P hhu) fun hid ↦ ⟨E.idsOk, fun w hw ↦ ⟨rfl, hnw hid w hw⟩⟩)

end

section
variable [K : Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop} {L : Lib}

/-- **A dispatch beside the library, for each kind of claim.** -/
theorem dispatch_any {ls : List Label} {Out : Int64 → Int64} (hd : DrainSpecAt L ls Out rt S cell off) (he : SiteEnds ls out I stop m) (hout : out = Out (retOf m))
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop) {Post : Ghost → DataMem → Prop}
    (hs : @ClaimsSafe (K.haltAt ls out) rt S T tbs off job cell σ lines m slot priv stop wp Post) : Eventually L.step (DrainDone Post out I stop m) o := by
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine hd T job 0 σ tbs lines Post slot out priv J₀ I stop μ _ o m ⟨hA.pre, hA.cellEq, hA.rtAt, hA.tls, hA.cells, hA.loc, hA.there, hA.room, hA.entry0, hA.exited0, hopen, hA.quiet, hA.stops,
    fun stk mem P ↦ ⟨hA.slots stk mem, ?_⟩⟩ he hout
  have hl : @instLabelsOfHost (K.haltAt ls out) = @instLabelsOfHost K := halt_inst
  have E := hA.entry stk mem
  have B := hA.pool stk mem
  rw [← hl] at E B
  have h := hs stk mem E B P
  rw [hl] at h
  exact h

/-- **`ClaimRunTls.dispatchOwn` beside the library.** -/
theorem ClaimRunTls.dispatchL {ls : List Label} {Out : Int64 → Int64} (hd : DrainSpecAt L ls Out rt S cell off) (he : SiteEnds ls out I stop m) (hout : out = Out (retOf m))
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {V : Nat → BitVec 64 → Prop} {Po R : Claim → BitVec 64 → Prop} {N : Claim → Nat}
    (hrun : @ClaimRunTls (K.haltAt ls out) rt S T tbs job cell Inv J eff (ownW V Po) R N stop) (F : FoldsOwn T job.tasks Inv J eff V Po R)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R (ownW V Po)) (hnw : ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) (h0 : Inv m.dmem) :
    Eventually L.step (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have e := there_wp hA.there
  have hl : @instLabelsOfHost (K.haltAt ls out) = @instLabelsOfHost K := halt_inst
  have hs := @tls_safe (K.haltAt ls out) rt S T off tbs job cell wp σ lines m slot priv stop e
  rw [hl] at hs
  refine (dispatch_any hd he hout hA (hs hrun F hJ hnw h0)).monoR fun st h ↦ h.imp_right ?_
  subst e
  rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
  obtain ⟨-, -, -, -, -, -, hwk, -⟩ := SlotReal.out hγ
  exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, slotEnd_late (m' := { m with dmem := st.data.dmem }) (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) F hγ
    (fun _ _ ↦ rfl) hA.pre.2.2.2.2.2.2.2.2 hA.there.array.1⟩, hwk⟩

/-- **`ClaimRunSlots.dispatch` beside the library.** -/
theorem ClaimRunSlots.dispatchL {ls : List Label} {Out : Int64 → Int64} (hd : DrainSpecAt L ls Out rt S cell off) (he : SiteEnds ls out I stop m) (hout : out = Out (retOf m))
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {ids : Prop} {J : BitVec 64 → Prop} {Ks : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat}
    (hrun : @ClaimRunSlots (K.haltAt ls out) rt S T tbs ids job cell J Ks R W Q N stop m.dmem) (hK : SlotUse T job.tasks J Ks R W Q m.dmem) (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually L.step (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False Ks W Q γ st.data.dmem) o := by
  have e := there_wp hA.there
  have hl : @instLabelsOfHost (K.haltAt ls out) = @instLabelsOfHost K := halt_inst
  have hs := @slots_safe (K.haltAt ls out) rt S T off tbs job cell wp σ lines m slot priv stop e
  rw [hl] at hs
  refine (dispatch_any hd he hout hA (hs hrun hK hJ hhu hnw)).monoR fun st h ↦ h.imp_right ?_
  rintro ⟨hpc, hi, ⟨j, -, hw⟩, hγ⟩
  exact ⟨hpc, hi, ⟨j, hw⟩, hγ⟩

/-- **`ClaimRunAlloc.dispatch` beside the library.** -/
theorem ClaimRunAlloc.dispatchL {ls : List Label} {Out : Int64 → Int64} (hd : DrainSpecAt L ls Out rt S cell off) (he : SiteEnds ls out I stop m) (hout : out = Out (retOf m))
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {ids : Prop} {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop} {N : Claim → Nat}
    (hrun : @ClaimRunAlloc (K.haltAt ls out) rt S T tbs ids job cell Inv J eff W R N stop) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q) (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually L.step (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have e := there_wp hA.there
  have hl : @instLabelsOfHost (K.haltAt ls out) = @instLabelsOfHost K := halt_inst
  have hs := @alloc_safe (K.haltAt ls out) rt S T off tbs job cell wp σ lines m slot priv stop e
  rw [hl] at hs
  refine (dispatch_any hd he hout hA (hs hrun hc hap hJ hInv hhu hnw)).monoR fun st h ↦ h.imp_right ?_
  subst e
  rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
  exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, drainEnd_late (m' := { m with dmem := st.data.dmem }) (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) hc hap hγ
    (fun _ _ ↦ rfl) hA.pre.2.2.2.2.2.2.2.2 hA.there.array.1⟩, hγ.2.1⟩

/-- **`ClaimRunOnce.dispatch` beside the library.** -/
theorem ClaimRunOnce.dispatchL {ls : List Label} {Out : Int64 → Int64} (hd : DrainSpecAt L ls Out rt S cell off) (he : SiteEnds ls out I stop m) (hout : out = Out (retOf m))
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {ids : Prop} {J : BitVec 64 → Prop} {O : OnceCell} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat}
    (hrun : @ClaimRunOnce (K.haltAt ls out) O rt S T tbs ids job cell J R W Q N stop m.dmem) (hU : OnceUse T job.tasks J O R W Q m.dmem) (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hfix : ∀ stk mem q, O.A q → ¬ (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem).Fixed q) (hhu : HoleUnmapped m.dmem)
    (hew : NoWrap (gotAddr "__errno_location") 8) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually L.step (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, CellReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False O W Q γ st.data.dmem) o := by
  have e := there_wp hA.there
  have hl : @instLabelsOfHost (K.haltAt ls out) = @instLabelsOfHost K := halt_inst
  have hs := @once_safe (K.haltAt ls out) rt S T off tbs job cell wp σ lines m slot priv stop e
  have hr : @CellReal (K.haltAt ls out) = @CellReal K := by unfold CellReal; rw [hl]
  rw [hl, hr] at hs
  refine (dispatch_any hd he hout hA (hs hrun hU hJ hfix hhu hew hnw)).monoR fun st h ↦ h.imp_right ?_
  rintro ⟨hpc, hi, ⟨j, -, hw⟩, hγ⟩
  exact ⟨hpc, hi, ⟨j, hw⟩, hγ⟩

end

end

#guard_axioms ClaimRunTls.dispatchL
#guard_axioms ClaimRunSlots.dispatchL
#guard_axioms ClaimRunAlloc.dispatchL
#guard_axioms ClaimRunOnce.dispatchL

end ProverAsm.Runtime.DrainStep
