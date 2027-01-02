module

public import ProverAsm.Runtime.X64.DrainCause
public import ProverAsm.Runtime.ClaimAlloc

/-!
# A dispatch of claims that allocate, from a premise for each cause

`ClaimRunSlots.dispatch_each`, `ClaimRunSlots.dispatch_some`, `ClaimRunAlloc.dispatch_each`: the dispatch of such claims, where the claims' walk is given for each cause of a refused request (`EachCause`), with the function's own stops.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable [H : Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState} {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData}
  {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I stop : MachineState → Prop}

/-- **`ClaimRunSlots.dispatch` with the function's stops.** -/
theorem ClaimRunSlots.dispatch_each (hd : DrainSpecMachine rt S cell off) (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop) {ids : Prop}
    {J : BitVec 64 → Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {N : Claim → Nat}
    (hrun : EachCause (fun h s ↦ @ClaimRunSlots h rt S T tbs ids job cell J K R W Q N s m.dmem) stop) (hK : SlotUse T job.tasks J K R W Q m.dmem)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False K W Q γ st.data.dmem) o := by
  obtain ⟨_, hC, hr⟩ := hrun
  exact (ClaimRunSlots.dispatch hd hA (hC.ok hA.stops) (fun short ↦ (@ClaimRunSlots.mono_stop (Host.because short) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ .inl) (hr short))) hK hJ hhu hnw).mono fun _ h ↦ h.imp_left hC.drain

/-- **The same dispatch, where the number of a claim's segments is known only for each cause** (`ClaimRunSlots.dispatch` has one number for all causes). -/
theorem ClaimRunSlots.dispatch_some (hd : DrainSpecMachine rt S cell off) (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop) {ids : Prop}
    {J : BitVec 64 → Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop}
    (hrun : EachCause (fun h s ↦ ∃ N, @ClaimRunSlots h rt S T tbs ids job cell J K R W Q N s m.dmem) stop) (hK : SlotUse T job.tasks J K R W Q m.dmem)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False K W Q γ st.data.dmem) o := by
  obtain ⟨_, hC, hr⟩ := hrun
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d ↦ SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False
    K W Q γ d) slot out priv J₀ I _ μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells
    hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen hA.quiet (hC.ok hA.stops) fun short stk mem P ↦ ⟨hA.slots stk mem, ?_⟩).mono fun st h ↦ h.imp hC.drain ?_
  · have hA' := hA.restop (hC.ok hA.stops short)
    obtain ⟨N, hr⟩ := hr short
    exact ClaimRunSlots.safe (H := Host.because short) (@ClaimRunSlots.mono_stop (Host.because short) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ .inl) hr) (hA'.entry stk mem) (hA'.pool stk mem) P hK
      ((hJ stk mem).restop _) hhu hnw
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, hγ⟩

/-- **`ClaimRunAlloc.dispatch` with the function's stops.** -/
theorem ClaimRunAlloc.dispatch_each (hd : DrainSpecMachine rt S cell off) (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop) {ids : Prop}
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    (hrun : EachCause (fun h s ↦ ∃ N, @ClaimRunAlloc h rt S T tbs ids job cell Inv J eff W R N s) stop) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
        Woken T wp σ.thr m.dmem st.data.dmem) o := by
  obtain ⟨_, hC, hr⟩ := hrun
  choose N hr using hr
  exact (ClaimRunAlloc.dispatch hd hA (hC.ok hA.stops) (fun short ↦ (@ClaimRunAlloc.mono_stop (Host.because short) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ .inl) (hr short))) hc hap hJ hInv hhu hnw).mono fun _ h ↦ h.imp_left hC.drain

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.ClaimRunSlots.dispatch_each
#guard_axioms ProverAsm.Runtime.ClaimRunSlots.dispatch_some
#guard_axioms ProverAsm.Runtime.ClaimRunAlloc.dispatch_each
