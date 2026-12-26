module

public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# Inline pool dispatches: the pool's part from the pool's contract (x86-64)

`OpenCode.run_of_drain` proves `PoolRun` from `DrainSpec`. The kit gives every premise about the view of `drain`'s entry (`viewPre`,
`viewEntry`). What is left is the site's:

- `Window`: the code between the opening store and the end of the wait (`QuietOpen`, `QuietWait`), and that the wait's invariant holds
  RSP, the direction flag and the registers that the release reads where the wait ends;
- `JobSafe`: the job's safety on the machine at each legal place of the claims' stacks, its end `JobEnd` in the real memory.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

section
variable [Host]

/-- **The site's window**, for the opening state `o` and the view `m`: `out` is the directive where the wait ends. -/
def Window (k : Nat) (c : DispCtx) (pR : Reg64) (kr : List Reg64) (un Sd : Nat) (σ : RtState) (slot priv : BitVec 64 → Prop)
    (o : MachineState) (m : MachineData) : Prop :=
  ∃ (J I : MachineState → Prop) (μ : MachineState → Nat),
    QuietOpen Host.exe c.rt Sd c.X.T c.X.wp σ slot priv o m J μ ∧
    QuietWait Host.exe c.X.p slot m J (Host.addrOf (k + un)) I ∧
    ∀ st, I st → st.pc = Host.addrOf (k + un) →
      rspOf st.data = c.base + 16#64 ∧ st.data.df = false ∧ ∀ r ∈ pR :: kr, reg st.data r = reg o.data r

/-- **What a job leaves in the real memory `d`** when the wait is over, from the view `m`: the runtime's step, what changed, the workers that started, and
the site's facts `Val`. -/
def JobEnd (c : DispCtx) (Sd : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop)
    (m : MachineData) (γ : Ghost) (d : DataMem) : Prop :=
  ∃ lines', KeptOff (RtMem σ c.X.T lines m.dmem) m.dmem d ∧
    RtStep c.rt c.X.T c.X.tbs c.X.off σ lines γ.rt lines' m { m with dmem := d } ∧
    SameOutside m.dmem d (fun q ↦ scratch m (Sd + drainFrame) q ∨ InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q ∨
      Counts c.X.p q ∨ Bf q ∨ RtMem σ c.X.T lines m.dmem q ∨ LateFree σ c.X.wp c.X.T c.X.tbs q) ∧
    Woken c.X.T c.X.wp σ.thr m.dmem d ∧ ∀ m' : MachineData, m'.dmem = d → Val σ lines γ.rt lines' m m'

/-- **The job is safe on the machine**, at each legal place of the claims' stacks, and leaves `JobEnd` in the real memory. -/
def JobSafe (c : DispCtx) (Sd : Nat) (job : Job) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop)
    (slot priv : BitVec 64 → Prop) (stop : MachineState → Prop) (m : MachineData) : Prop :=
  ∀ stk mem, ProverAsm.Runtime.Placed Sd c.X.T stk σ m mem →
    ∃ (X : Type) (Inv : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      Safe (dispFor c.rt Sd c.X.T c.X.tbs c.X.off job c.X.cell σ lines 0 m slot priv stop stk mem)
        (fun γ M ↦ ∀ j < entryClosed, ∀ d, EndMem Sd c.X.T stk m j M d → ∀ σ' d', Late c.rt c.X.T c.X.wp c.X.tbs γ.rt d σ' d' →
          JobEnd c Sd σ lines Bf Val m { γ with rt := σ' } d') Inv fp

end

end

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat} {c : DispCtx}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState} {n : Nat} {sh : MachineState}

/-- **The pool's part of a dispatch, from the pool's contract**, the site's window and the job's safety. `slot` and `priv` are the
slots of its own that the site uses while the dispatch is open, in its frame above the calls' slot. -/
theorem OpenCode.run_of_drain {pool : Nat} (D : OpenCode code K rs pool) (hh : AtHeadK K k c σc lines n sh)
    (H : HeadThere K c σc lines sh.data) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    (hd : DrainSpec c.rt Sd c.X.cell c.X.off) (hw0 : c.X.w0 = 0) (hroom : CounterRoom c.X.T n 0)
    {stop : MachineState → Prop} (hstop : StopsOk stop) {slot priv : BitVec 64 → Prop}
    (hsp : ∀ q, slot q ∨ priv q → K.Stk c q ∧ c.base.toNat + 16 ≤ q.toNat) {Bf : BitVec 64 → Prop}
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) → MachineData → MachineData → Prop}
    (hwin : ∀ v o m, AtOpenK K k c D.pR D.kr D.op n sh.data v o → ViewOf c (Host.addrOf (k + K.back)) o.data m →
      Window k c D.pR D.kr D.un Sd σc slot priv o m)
    (hjob : ∀ v o m, AtOpenK K k c D.pR D.kr D.op n sh.data v o → (∀ r ∈ K.callRegs, reg o.data r.1 = r.2.eval c sh.data) →
      ViewOf c (Host.addrOf (k + K.back)) o.data m → JobSafe c Sd (K.job c n) σc lines Bf Val slot priv stop m) :
    PoolRun stop D k c n Sd σc lines Bf Val sh.data := by
  intro v o m ho hcr hv
  have hI := hh.inv
  obtain ⟨hpre, hex⟩ := viewPre hI ho hv D.okData hSd
  rw [hw0] at hpre
  have hE := fun stk mem ↦ viewEntry H hI ho hv hSd hsp stop stk mem
  obtain ⟨E, -, ewp, hret⟩ := hE (fun _ ↦ 0) m.dmem
  have hthere := E.there
  rw [ewp] at hthere
  obtain ⟨J, I, μ, hopen, hwait, hreg⟩ := hwin v o m ho hv
  have hrdi : reg m .rdi = c.X.p := hv.rdi
  refine (hd c.X.T (K.job c n) 0 σc c.X.tbs lines (fun γ M ↦ JobEnd c Sd σc lines Bf Val m γ M) slot (Host.addrOf (k + D.un)) priv J I
    stop μ c.X.wp o m hpre H.cell0 E.rt E.tls H.cellsGot (fun p hp ↦ ?_) hthere hroom (hrdi ▸ hv.entry) (hrdi ▸ hex) hopen
    (hrdi ▸ hwait) hstop fun stk mem hP ↦ ⟨(hE stk mem).2.1, hjob v o m ho hcr hv stk mem hP⟩).mono fun st h ↦ h.imp_right ?_
  · have hs : StackOk m (Sd + drainFrame) := hpre.1
    by_cases h8 : InRange (rspOf m) 8 p
    · exact hret p h8
    · refine (E.loc p (.inl ?_)).1
      unfold StackOk at hs
      unfold scratchRet InRange at hp
      show InRange _ _ _
      unfold InRange at h8 ⊢
      have := (rspOf m).isLt
      bv_omega
  · rintro ⟨hpc, hIst, ⟨j, -, hwt⟩, γ, lines', h1, h2, h3, h4, h5⟩
    obtain ⟨r1, r2, r3⟩ := hreg st hIst hpc
    exact ⟨γ.rt, lines', hpc, r1, r2, r3, ⟨j, hrdi ▸ hwt⟩, h1, h2, h3, h4, h5 _ rfl⟩

end

#guard_axioms OpenCode.run_of_drain

end ProverX64V3Clmul.DispKit
