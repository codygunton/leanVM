module

public import ProverX64V3Clmul.Calib.Run
public import ProverAsm.Commit.X64.Within

/-! # Runs of paths of blocks under any step relation, their accesses within given bytes -/

namespace ProverX64V3Clmul.Calib

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Commit.X64 (StepRel EnvIn exec_atR)

public section

variable [Host] {env : Env} {tr : StepRel} {Rd Wr : BitVec 64 → Prop}

/-- `path_then` under any step relation that takes each step within `Rd` and `Wr`, which hold the regions.
**A path of blocks** run where its tests hold: from `S` at its first block, the machine reaches
`S'` where the path goes after its last one. -/
theorem path_thenR (htr : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hwf : env.WFRo) (hin : EnvIn env Rd Wr) {R : MachineState → Prop} :
    ∀ (ps : List (List Directive × Option Label)) (ks : List Nat) {kf : Nat} {S S' : SState}
      {cs : List (SBool × Bool)} {st : MachineState},
      Linked ps ks kf → execPath ps S = some (S', cs) → (∀ p ∈ cs, p.1.eval env = p.2) →
      Match env S st.data → st.pc = Host.addrOf (ks.headD kf) →
      (∀ st', Match env S' st'.data → st'.pc = Host.addrOf kf → Eventually tr R st') →
      Eventually tr R st
  | [], [], _, _, _, _, _, _, hx, _, hm, hpc, cont => by
    cases hx
    exact cont _ hm hpc
  | (b, o) :: ps, k :: ks, kf, S, S', cs, st, ⟨hb, hn, hl⟩, hx, hc, hm, hpc, cont => by
    unfold execPath at hx
    split at hx
    next S1 x he =>
      split at hx
      next oc S2 cs' ho hr =>
        cases hx
        refine exec_atR htr hin hb he hwf (fun l hx ↦ by subst hx; cases o <;> simp [stepOk] at ho) hpc hm
          fun st1 hm1 hp1 ↦ path_thenR htr hwf hin ps ks hl hr
            (fun p hp ↦ hc p (List.mem_append_right _ hp)) hm1 ?_ cont
        cases x with
        | fall =>
          cases o with
          | none => change k + b.length = _ at hn; rw [← hn]; exact hp1
          | some l => simp [stepOk] at ho
        | jump l =>
          cases o with
          | none => simp [stepOk] at ho
          | some l' =>
            simp only [stepOk, Option.some.injEq] at ho
            split at ho
            next e => cases e; change Kraken.Labels.label! l = _ at hn; rw [← hn]; exact hp1
            next => cases ho
        | cond c l =>
          cases o with
          | none =>
            simp only [stepOk, Option.some.injEq] at ho
            subst ho
            have := hc _ (List.mem_append_left _ (List.mem_singleton_self _))
            simp only [PcOk, this, Bool.false_eq_true, ↓reduceIte] at hp1
            change k + b.length = _ at hn; rw [← hn]; exact hp1
          | some l' =>
            simp only [stepOk] at ho
            split at ho
            next e =>
              cases e
              simp only [Option.some.injEq] at ho
              subst ho
              have := hc _ (List.mem_append_left _ (List.mem_singleton_self _))
              simp only [PcOk, this, ↓reduceIte] at hp1
              change Kraken.Labels.label! l = _ at hn; rw [← hn]; exact hp1
            next => cases ho
        | call l => cases o <;> simp [stepOk] at ho
        | ret a => cases o <;> simp [stepOk] at ho
      next => cases hx
    next => cases hx
  | [], _ :: _, _, _, _, _, _, h, _, _, _, _, _ => h.elim
  | _ :: _, [], _, _, _, _, _, h, _, _, _, _, _ => h.elim

/-- `part_then` under any step relation. **A path run as one block, placed in a placed function**: from its first block at `k + j`, where
its tests `L` hold, the machine reaches where the path goes after its last block, at `k + kf`. -/
theorem part_thenR (htr : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) {code : List Directive} {k : Nat} (hp : Placed code k)
    (hwf : env.WFRo) (hin : EnvIn env Rd Wr)
    {ps : List (List Directive × Option Label)} {S S' : SState} {x : Exit} {L : List (SBool × Bool)}
    {j kf : Nat} (hrun : pathPart ps S = some (S', x)) (hx : x = .cond (condsB L) "") (hL : ∀ q ∈ L, q.1.eval env = q.2)
    (hpa : (pathAt code ps j).map Prod.snd = some kf) {R : MachineState → Prop} {st : MachineState}
    (hm : Match env S st.data) (hpc : st.pc = Host.addrOf (k + j))
    (cont : ∀ st', Match env S' st'.data → st'.pc = Host.addrOf (k + kf) → Eventually tr R st') :
    Eventually tr R st := by
  obtain ⟨cs, he, hcx⟩ := execPath_of_part hrun
  have hc : condsB cs = condsB L := (Exit.cond.inj (hcx.symm.trans hx)).1
  obtain ⟨⟨js, jf⟩, hpa', hjf⟩ := Option.map_eq_some_iff.mp hpa
  simp only at hjf
  subst hjf
  have hhead := pathAt_headD hpa'
  refine path_thenR htr hwf hin ps _ (linked_pathAt hp ps hpa') he (condsB_eval (by rw [hc]; exact condsB_eval_of hL))
    hm ?_ cont
  rw [hpc]
  cases js with
  | nil => cases hhead; rfl
  | cons j js => cases hhead; rfl

end

end ProverX64V3Clmul.Calib
