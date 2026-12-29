module

public import ProverAsm.Runtime.ClaimAlloc
public import ProverAsm.Runtime.ClaimTls
public import ProverX64V3Clmul.Runtime.SegAlloc

/-!
# Part of `ClaimAlloc` (x86-64)

Declarations of `ProverAsm.Runtime.ClaimAlloc`:
`ClaimRunSlots.dispatch`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
      {J₀ I stop : MachineState → Prop}

/-- **A dispatch of claims that allocate and use their worker's slot**, from the opening of the dispatch to the end of
the site's wait: a claim
stops, or the site is at `out` in a state of `I`, the wait over, and memory is as `SlotReal` says: the slots hold what
the claims left, in their order, with the blocks that they kept. -/
theorem ClaimRunSlots.dispatch (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop) {ids : Prop}
    {J : BitVec 64 → Prop} {K : Slots} {R W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem →
    Prop} {N : Claim → Nat}
    (hrun : ClaimRunSlots rt S T tbs ids job cell J K R W Q N stop m.dmem) (hK : SlotUse T job.tasks J K R W Q m.dmem)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hhu : HoleUnmapped m.dmem) (hnw : ids → ∀ w < T, NoWrap (tbs w + addrOf workerIdDtpoffLabel) 8) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      ∃ γ, SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦ 0) m.dmem) False False K W Q γ
          st.data.dmem) o := by
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d ↦ SlotReal (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ ↦
      0) m.dmem) False False
    K W Q γ d) slot out priv J₀ I stop μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells
    hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen hA.quiet hA.stops fun stk mem P ↦
        ⟨hA.slots stk mem, ?_⟩).mono fun st h ↦ h.imp_right ?_
  · have E := hA.entry stk mem
    obtain ⟨X, Inv, fp, h⟩ := SlotJob.dispatch E P (ClaimRunSlots.slotJob (U := False)
      (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) (E.ok P)
          ((hJ stk mem).bytes E (hA.pool stk mem) P) hrun hK (E.hole P hhu)
      fun hid ↦ ⟨E.idsOk, fun w hw ↦ ⟨rfl, hnw hid w hw⟩⟩)
    exact ⟨X, Inv, fp, h.post_mono fun γ M h j hj d hd σ' d' hl ↦ by
      obtain ⟨cs, gs, h1, h2, h3⟩ := h j hj d hd σ' d' hl
      exact ⟨cs, gs, h1, fun w hw ↦ ⟨(h2 w hw).1.1, (h2 w hw).2⟩, h3⟩⟩
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, hγ⟩

end

end

end ProverAsm.Runtime
