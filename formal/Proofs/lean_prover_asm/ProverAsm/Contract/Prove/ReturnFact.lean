module

public import ProverAsm.Contract.Prove.ExecuteOnceShared
import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Heavy

/-!
# The contracts of `execute_once` and `execute_with` with a fact of the shared memory at the return (x86-64)

A contract says at the return that the shared memory is in its state, and no more. A call may leave a fact `Q` that its entry does not have, such as that `TOPOLOGY` is set. Here the contracts take `Q` as a parameter.

- `ExecVocab.Keeps V Q`: `Q` depends on the shared bytes only, so a step that leaves them alone keeps it. `keeps_topology`: that `TOPOLOGY` is detected is such a fact;
- `ExecVocab.withFact`: the shared memory with `Q` in its state;
- `OnceFactPost`, `ExecuteOnceFact`: `execute_once`'s return has `Q`, or its result is `None`. After `None` there is a second call, so nothing is asked of the first;
- `ExecuteWithFact`: `execute_with`'s return has `Q`.

No premise is on `Q` at the entry.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-- **`Q` depends on the shared bytes only**: two memories with the same shared bytes both have it, or neither. -/
def ExecVocab.Keeps [Kraken.Labels] (V : ExecVocab) (Q : DataMem → Prop) : Prop :=
  ∀ ⦃σ : RtState⦄ ⦃d d' : DataMem⦄ ⦃H : BitVec 64 → Prop⦄, V.Sh.At σ d H → (∀ p, H p → d'.get? p = d.get? p) → (Q d ↔ Q d')

/-- **The same shared memory, with the fact `Q`.** -/
def ExecVocab.withFact [Kraken.Labels] (V : ExecVocab) (Q : DataMem → Prop) (hQ : V.Keeps Q) : ExecVocab where
  Sh :=
    { At := fun σ d H ↦ V.Sh.At σ d H ∧ Q d
      off := fun h ↦ V.Sh.off h.1
      step := fun h h1 h2 h3 h4 h5 h6 ↦ ⟨V.Sh.step h.1 h1 h2 h3 h4 h5 h6, (hQ h.1 h3).1 h.2⟩ }
  writes := V.writes
  frees := V.frees
  topology h := V.topology h.1
  writes_held h := V.writes_held h.1
  frees_held h := V.frees_held h.1
  congr h := V.congr h.1

section
variable {Trace Block : Type}

/-- The results `None` of those that `R` allows. -/
def OnceRel.none (R : OnceRel Trace Block) : OnceRel Trace Block := fun p s o ks ↦ R p s o ks ∧ o = .ok Option.none

/-- **`ExecuteOncePost` with the fact `Q`, or the result is `None`.** -/
def OnceFactPost [Kraken.Labels] (V : ExecVocab) (Q : DataMem → Prop) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop)
    (program : ProverAsm.Model.Shim.Program) (seg : Bool) (m m' : MachineData) : Prop :=
  (ExecuteOncePost V R XR rt S σ H program seg m m' ∧ Q m'.dmem) ∨ ExecuteOncePost V (OnceRel.none R) XR rt S σ H program seg m m'

/-- **`ExecuteOnceSharedIn` with the fact `Q` at the return** (`OnceFactPost`). -/
def ExecuteOnceFact [Host] (Stp : MachineState → Prop) (V : ExecVocab) (Q : DataMem → Prop) (PR : ProgramRepr) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input)
    (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop :=
  ∀ σ H program bl seg, SpecOrStop Stp (Kraken.label! executeOnceLabel) (ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg) (OnceFactPost V Q R XR rt S σ H program seg)

/-- `ExecuteWithFact` by steps of `tc`. -/
def ExecuteWithFactBy [Host] (tc : MachineState → (MachineState → Prop) → Prop) (Stp : MachineState → Prop) (V : ExecVocab) (Q : DataMem → Prop) (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input)
    (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop :=
  ∀ σ H program bl m, ExecuteWithPre PR rt S σ x program bl m ∧
      SharedAt V S σ H [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48), (reg m .r9, 24)] m ∧
      InputsOff PR H (InRange (reg m .r9) 24) S σ program bl m ∧
      SegCall Z σ0 m0 S [(reg m .rdi, 296), (reg m .r9, 24)] σ m ∧
      SegReads Z σ0 m0 [(reg m .rsi, 216), (reg m .r8, 48)] ∧ HeldIn Z σ0 m0 σ H ∧
      (∀ q, scratchRet m S q ∨ InRange (reg m .r9) 24 q → ¬ SrcByte σ0 m0 q) →
    Eventually tc (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ExecuteWithSharedPost V C XR rt S σ H x program m st.data ∧ Q st.data.dmem) ∨ Stp st) ⟨m, Kraken.label! executeWithLabel⟩

/-- **`ExecuteWithShared` with the fact `Q` at the return.** -/
def ExecuteWithFact [Host] (Stp : MachineState → Prop) (V : ExecVocab) (Q : DataMem → Prop) (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input)
    (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop :=
  ExecuteWithFactBy (step1 Host.exe) Stp V Q PR C XR rt S x Z σ0 m0

end

end

public section

/-- A true fact is kept. -/
theorem ExecVocab.Keeps.true [Kraken.Labels] {V : ExecVocab} : V.Keeps fun _ ↦ True := fun _ _ _ _ _ _ ↦ Iff.rfl

/-- **That `TOPOLOGY` is detected depends on the shared bytes only.** -/
theorem ExecVocab.keeps_topology [Kraken.Labels] (V : ExecVocab) : V.Keeps fun d ↦ ∃ T, TopologyAt T d := fun _ _ _ H h hs ↦ by
  have at' : ∀ i < topoBytes, H (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    V.topology h _ (inRange_add (show i < 24 by unfold topoBytes at hi; omega))
  exact ⟨Exists.imp fun _ ht ↦ ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦ hs _ (at' i hi),
    Exists.imp fun _ ht ↦ ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦ (hs _ (at' i hi)).symm⟩

section
variable {Trace Block : Type} [Kraken.Labels] {V : ExecVocab} {Q : DataMem → Prop} {R R' : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {σ : RtState} {H : BitVec 64 → Prop}
  {program : ProverAsm.Model.Shim.Program} {seg : Bool} {m m' : MachineData}

/-- A return with a result of `R` is one with a result of each wider relation. -/
theorem ExecuteOncePost.wider (h : ExecuteOncePost V R XR rt S σ H program seg m m') (hR : ∀ o ks, R program seg o ks → R' program seg o ks) : ExecuteOncePost V R' XR rt S σ H program seg m m' := by
  obtain ⟨σ', H', hS, o, ks, ebl, kbl, h1, h⟩ := h
  exact ⟨σ', H', hS, o, ks, ebl, kbl, hR _ _ h1, h⟩

/-- A return with a fact is one with each weaker fact. -/
theorem OnceFactPost.mono {Q' : DataMem → Prop} (h : OnceFactPost V Q R XR rt S σ H program seg m m') (hQ : ∀ d, Q d → Q' d) : OnceFactPost V Q' R XR rt S σ H program seg m m' :=
  h.imp_left fun h ↦ ⟨h.1, hQ _ h.2⟩

/-- The return without the fact. -/
theorem OnceFactPost.post (h : OnceFactPost V Q R XR rt S σ H program seg m m') : ExecuteOncePost V R XR rt S σ H program seg m m' :=
  h.elim (·.1) (·.wider fun _ _ ↦ And.left)

end

section
variable {Trace Block : Type} [Host] {Stp : MachineState → Prop} {V : ExecVocab} {Q : DataMem → Prop} {PR : ProgramRepr} {R : OnceRel Trace Block} {C : Callees (EntryTypes Trace Block)}
  {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {x : Input} {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData}

/-- `execute_once`'s contract without the fact. -/
theorem ExecuteOnceFact.shared (h : ExecuteOnceFact Stp V Q PR R XR rt S x Z σ0 m0) : ExecuteOnceSharedIn Stp V PR R XR rt S x Z σ0 m0 :=
  fun σ H program bl seg m hm ↦ (h σ H program bl seg m hm).mono fun _ ↦ Or.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c.post⟩

/-- `execute_once`'s contract has the true fact. -/
theorem ExecuteOnceSharedIn.fact (h : ExecuteOnceSharedIn Stp V PR R XR rt S x Z σ0 m0) : ExecuteOnceFact Stp V (fun _ ↦ True) PR R XR rt S x Z σ0 m0 :=
  fun σ H program bl seg m hm ↦ (h σ H program bl seg m hm).mono fun _ ↦ Or.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, .inl ⟨c, trivial⟩⟩

/-- `execute_with`'s contract without the fact. -/
theorem ExecuteWithFact.shared (h : ExecuteWithFact Stp V Q PR C XR rt S x Z σ0 m0) : ExecuteWithShared Stp V PR C XR rt S x Z σ0 m0 :=
  fun σ H program bl m hm ↦ (h σ H program bl m hm).mono fun _ ↦ Or.imp_left fun ⟨a, b, c, _⟩ ↦ ⟨a, b, c⟩

end

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.ExecVocab.keeps_topology
