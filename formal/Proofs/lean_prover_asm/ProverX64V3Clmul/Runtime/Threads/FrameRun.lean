import Elf.X64.Frame
import ProverX64V3Clmul.Runtime.Threads.ReadFrame
import ProverX64V3Clmul.Ntt.Transform.DpJoin

/-!
# The footprint of a run from its statement: the frame argument (a trial, not for landing)

A landed end-state theorem holds for every memory. Instantiated at a small memory `d₀` (the bytes of `M`, the rest
unmapped), it gives a run on `d₀`. `Eventually.frameRun` turns that run into one on the real memory whose every step is
the same step from EVERY view that agrees with the current memory on `M`, and leaves each byte outside `M` as that view
had it (`FrameStep M`): the read and write footprint of each step is in `M`. It uses only `step1_frame_dmem`
(`Elf/X64/Frame.lean`, the write frame: a step that succeeds on a sub-memory succeeds identically on a larger one, and
keeps every byte outside the sub-memory's domain), not the run's proof.

`deep_call_frame`: `transform`'s walk from 1021 to the call of `__tls_get_addr` (`Transform.deep_call`), its footprint
derived from its landed statement alone.
-/

namespace ProverAsm.Threads.FrameRun

open NativeRustcX64 NativeRustc

variable [Host]

/-- `d'` agrees with `d` on the bytes of `M`. -/
def AgreeOn (M : BitVec 64 → Prop) (d d' : DataMem) : Prop := ∀ q, M q → d'.get? q = d.get? q

/-- **A step within `M`**: from every view `d` that agrees with the state's memory on `M`, the step (from that view)
ends in `P`, every byte outside `M` as the view had it. -/
def FrameStep (M : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  ∀ d, AgreeOn M s.data.dmem d →
    step1 Host.exe ⟨{ s.data with dmem := d }, s.pc⟩ fun s' ↦ P s' ∧ ∀ q, ¬ M q → s'.data.dmem.get? q = d.get? q

/-- The end of a run on the small memory, read on the large one: a sub-memory `d₁` of the state's memory, with the
small memory's domain, at which `Q` holds. -/
def OnSmall (d₀ : DataMem) (Q : MachineState → Prop) (s' : MachineState) : Prop :=
  ∃ d₁, MemSub d₁ s'.data.dmem ∧ (∀ q, d₁.get? q = none ↔ d₀.get? q = none) ∧
    Q ⟨{ s'.data with dmem := d₁ }, s'.pc⟩

open Classical in
/-- The bytes of `d` in `M`; the others unmapped. -/
noncomputable def restrictTo (M : BitVec 64 → Prop) (d : DataMem) : DataMem := d.filter fun q _ ↦ decide (M q)

omit [Host] in
open Classical in
theorem restrictTo_get? {M : BitVec 64 → Prop} {d : DataMem} {q : BitVec 64} :
    (restrictTo M d).get? q = (d.get? q).filter fun _ ↦ decide (M q) :=
  Std.ExtHashMap.getElem?_filter'

/-- **A step within `M` accesses only bytes of `M`**: its request spans, reads and writes, are all in `M`
(`Sym.step1Acc M M`), from the state's own memory. From the view that keeps only `M`'s bytes the step succeeds
(`FrameStep`), so each span it asks is mapped there (`step1_mapped`), so in `M`; and the state's memory agrees with that
view on `M` (`step1Acc_agree`). -/
theorem FrameStep.accAg {M : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop} (h : FrameStep M s P) :
    Sym.step1Acc M M Host.exe s fun st ↦ ∃ m₁ : MachineData, P ⟨m₁, st.pc⟩ ∧ Ag M M m₁.dmem st.data.dmem ∧
      st.data = { m₁ with dmem := st.data.dmem } := by
  have hag : AgreeOn M s.data.dmem (restrictTo M s.data.dmem) := fun q hq ↦ by
    show (restrictTo M s.data.dmem).get? q = s.data.dmem.get? q
    rw [restrictTo_get?]
    simp only [hq, decide_true]
    cases s.data.dmem.get? q <;> rfl
  have hin : ∀ q, MappedIn (restrictTo M s.data.dmem) q → M q := fun q hq ↦ by
    by_contra hm
    unfold MappedIn at hq
    rw [restrictTo_get?] at hq
    simp [hm] at hq
  have h1 := Kraken.Effects.AllAcc.mono hin hin (step1_mapped (h _ hag))
  have h2 := step1Acc_agree (m := { s.data with dmem := restrictTo M s.data.dmem }) (d₂ := s.data.dmem)
    (fun q hq ↦ hag q (hq.elim id id)) h1
  exact Kraken.Effects.AllAcc.post (fun _ ⟨m₁, hp, ha, he⟩ ↦ ⟨m₁, hp.1, ha, he⟩) h2

omit [Host] in
/-- Checked accesses and a post of the same effects: both at once. -/
theorem _root_.Kraken.Effects.AllAcc.and_all {Rd Wr : BitVec 64 → Prop} {P Q : MachineState → Prop} {e : Effects}
    (h : e.AllAcc Rd Wr P) (h' : e.All Q) : e.AllAcc Rd Wr fun s ↦ P s ∧ Q s := by
  induction e with
  | done a => exact ⟨h, h'⟩
  | @undefined _ _ cont ih => exact fun v => ih v (h v) (h' v)
  | require_read_access sp cont ih => exact ⟨h.1, ih () h.2 h'⟩
  | require_write_access sp cont ih => exact ⟨h.1, ih () h.2 h'⟩
  | require_exec_access p cont ih => exact ih () h h'
  | _ => exact h.elim

/-- **A step within `M` is a step accessing only `M`, with its own post**: `FrameStep.accAg`, and the step from the
state's own memory (a view agreeing with itself) ends in `P`. -/
theorem FrameStep.acc {M : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop} (h : FrameStep M s P) :
    Sym.step1Acc M M Host.exe s P :=
  Kraken.Effects.AllAcc.post (fun _ h ↦ h.2.1) (Kraken.Effects.AllAcc.and_all h.accAg (h _ fun _ _ ↦ rfl))

/-- **A run within `M` accesses only `M`.** -/
theorem Eventually.frameAcc {M : BitVec 64 → Prop} {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (FrameStep M) Q s) : Eventually (Sym.step1Acc M M Host.exe) Q s :=
  Eventually.of_imp (fun _ _ h ↦ h.acc) h

/-- **The frame run**: a run to `Q` on a memory whose domain is `d₀`'s, all of it in `M`, is a run of `FrameStep M`
steps from every larger memory, to `Q` read on a sub-memory. -/
theorem Eventually.frameRun {M : BitVec 64 → Prop} {Q : MachineState → Prop} {d₀ : DataMem}
    (hM : ∀ q, d₀.get? q ≠ none → M q) :
    ∀ {s : MachineState}, Eventually (step1 Host.exe) Q s →
      (∀ q, s.data.dmem.get? q = none ↔ d₀.get? q = none) → ∀ D : DataMem, MemSub s.data.dmem D →
      Eventually (FrameStep M) (OnSmall d₀ Q) ⟨{ s.data with dmem := D }, s.pc⟩ := by
  intro s h
  induction h with
  | done s hq =>
    intro hdom D hsub
    exact .done _ ⟨s.data.dmem, hsub, hdom, hq⟩
  | step s mid hs _ ih =>
    intro hdom D hsub
    refine .step _ (fun s' ↦ ∃ m₁ : MachineData, mid ⟨m₁, s'.pc⟩ ∧ s'.data = { m₁ with dmem := s'.data.dmem } ∧
        MemSub m₁.dmem s'.data.dmem ∧ ∀ q, m₁.dmem.get? q = none ↔ d₀.get? q = none) ?_ ?_
    · intro d hd
      have hM' : ∀ q, s.data.dmem.get? q ≠ none → M q := fun q hq ↦ hM q fun h0 ↦ hq ((hdom q).2 h0)
      have hsd : MemSub s.data.dmem d := fun p b hb ↦ by
        rw [hd p (hM' p (by rw [hb]; exact Option.some_ne_none b))]
        exact hsub p b hb
      exact step1_frame_dmem (m := s.data) (pc := s.pc) (MemFrame.init hsd) hs fun m₁ d₂ pc' hf hmid ↦
        ⟨⟨m₁, hmid, rfl, hf.sub, fun q ↦ (hf.dom q).trans (hdom q)⟩, fun q hq ↦
          hf.out q (Classical.byContradiction fun h0 ↦ hq (hM' q h0))⟩
    · rintro ⟨sd, spc⟩ ⟨m₁, hmid, hE, hsub', hdom'⟩
      simp only at hE hsub' hmid
      rw [hE]
      exact ih ⟨m₁, spc⟩ hmid hdom' sd.dmem hsub'

/-- **The run from a small memory**: `Eventually.frameRun` from the start, the small memory `d₀` under `m`'s. -/
theorem Eventually.frameRun₀ {M : BitVec 64 → Prop} {Q : MachineState → Prop} {d₀ : DataMem} {m : MachineData}
    {pc : Int64} (hM : ∀ q, d₀.get? q ≠ none → M q) (hsub : MemSub d₀ m.dmem)
    (h : Eventually (step1 Host.exe) Q ⟨{ m with dmem := d₀ }, pc⟩) :
    Eventually (FrameStep M) (OnSmall d₀ Q) ⟨m, pc⟩ :=
  Eventually.frameRun hM h (fun _ ↦ Iff.rfl) m.dmem hsub

open ProverX64V3Clmul.Ntt ProverX64V3Clmul.Ntt.Transform ProverAsm.Runtime ProverAsm.Statement
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 in
/-- **`transform`'s call of `__tls_get_addr` (1021), its footprint from its landed statement**: for every memory
`d₀` under the real one, all of whose bytes are in `M`, on which the frame is the walk's environment (`dcEnv`: the
632 frame bytes mapped; the only premise on memory), each step of the run from the real state is the same from every
view agreeing on `M`, and leaves every byte outside `M` as that view had it; at the end `deep_call`'s post holds of a
sub-memory with `d₀`'s domain. `deep_call`'s proof is not touched. -/
theorem deep_call_frame {k : Nat} (hk : Placed AdditiveNttF64Transform.code k) {m : MachineData} {B : BitVec 64}
    {d₀ : DataMem} {M : BitVec 64 → Prop} (hM : ∀ q, d₀.get? q ≠ none → M q) (hsub : MemSub d₀ m.dmem)
    (hwf : (dcEnv k B { m with dmem := d₀ }).WFRo) (hsp : rspOf m = B + 8#64)
    (hdi : reg m .rdi = addrOf inTaskTlsIndexLabel) :
    Eventually (FrameStep M) (OnSmall d₀ fun st' ↦ st'.pc = Kraken.label! "__tls_get_addr@PLT" ∧
      retOf st'.data = Host.addrOf (k + 1022) ∧ rspOf st'.data = B ∧
      reg st'.data .rdi = addrOf inTaskTlsIndexLabel ∧ reg st'.data .rbp = reg m .rbp ∧
      reg st'.data .r14 = reg m .r14 ∧ st'.data.df = m.df ∧ Kept d₀ st'.data.dmem ∧
      SameOutside d₀ st'.data.dmem (InRange B 8)) ⟨m, Host.addrOf (k + 1021)⟩ :=
  Eventually.frameRun₀ hM hsub
    (deep_call (st := ⟨{ m with dmem := d₀ }, Host.addrOf (k + 1021)⟩) hk hwf rfl hsp hdi)

end ProverAsm.Threads.FrameRun
