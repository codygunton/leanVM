module

public import ProverX64V3Clmul.Calib.Run
public import Elf.X64.Sym.Cfg.Acc

/-!
# Runs of paths of blocks under a step relation (x86-64)

`path_thenR` and `part_thenR` are `path_then` and `part_then` for each step relation `tr` that holds where the
environment's confined step (`step1Env`) holds. So they give a run that reads and writes only in the environment's
regions. `leaf_done_ro` is `leaf_done` for an environment with read-only regions.
-/

namespace ProverX64V3Clmul.Calib

open NativeRustcX64 NativeRustcX64.Sym

public section

section
variable [Host] {env : Env} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **A path of blocks** run where its tests hold (`path_then`), under a step relation: from `S` at its first
block, the machine reaches
`S'` where the path goes after its last one. -/
theorem path_thenR (ht : ∀ s P, step1Env env Host.exe s P → Eventually tr P s) (hwf : env.WFRo)
    {R : MachineState → Prop} :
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
        obtain ⟨m, pc⟩ := st
        simp only at hpc
        subst hpc
        refine eventually_trans _ _ _ _ (Eventually.of_lift ht (exec_soundE hb he hwf
          (fun l hx ↦ by subst hx; cases o <;> simp [stepOk] at ho) hm)) fun st1 h1 ↦
            path_thenR ht hwf ps ks hl hr (fun p hp ↦ hc p (List.mem_append_right _ hp)) h1.1 ?_ cont
        have hp1 := h1.2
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

/-- **A path run as one block** (`part_then`), under a step relation: from its first block at `k + j`, where
its tests `L` hold, the machine reaches where the path goes after its last block, at `k + kf`. -/
theorem part_thenR (ht : ∀ s P, step1Env env Host.exe s P → Eventually tr P s) {code : List Directive} {k : Nat}
    (hp : NativeRustcX64.Placed code k) (hwf : env.WFRo)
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
  refine path_thenR ht hwf ps _ (linked_pathAt hp ps hpa') he (condsB_eval (by rw [hc]; exact condsB_eval_of hL))
    hm ?_ cont
  rw [hpc]
  cases js with
  | nil => cases hhead; rfl
  | cons j js => cases hhead; rfl

end

variable {m0 : MachineData} {F : Nat}

/-- **A function without calls, at its `ret`** (`leaf_done`), with read-only regions: back at the
return address, RSP 8 above, memory
the same outside the `F` bytes below RSP, `Saved`; for a block that ends in `ret` with RSP at the
frame's offset `F + 8`, writes only in region 0 below `F`, and the callee-saved registers kept. -/
theorem leaf_done_ro [Host] {ro : List Nat} {rest : List (BitVec 64 × Nat)} {next : Int64} {S0 S : SState}
    {st : MachineState} (h : StackOk m0 F) (hwf : ({ frameEnv m0 m0 F rest with roRegions := ro } : Env).WF)
    (hm0 : Match { frameEnv m0 m0 F rest with roRegions := ro } S0 m0)
    (hm : Match { frameEnv m0 m0 F rest with roRegions := ro } S st.data)
    (hpc : PcOk { frameEnv m0 m0 F rest with roRegions := ro } (.ret (.load 0 F 8)) next st)
    (hsp : S.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int))) (hkeep : keeps S0 S = true)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ F) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      SameOutside m0.dmem st.data.dmem (InRange (stackBelow m0 F) F) ∧ Saved m0 st.data := by
  have hnw := frame_noWrap h
  refine ⟨?_, ?_, fun p hp ↦ ?_, hm0.saved hm hwf rfl hkeep⟩
  · simp only [PcOk] at hpc
    rw [hpc]
    exact load_ret h fun _ _ ↦ rfl
  · show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]
    exact frame_rsp (m := m0) (rest := rest) F 8
  · refine hm.get?_mem0 hwf fun ⟨w, hwm, b, sz, hbs, h1, h2⟩ ↦ hp ?_
    obtain ⟨hr, hn⟩ := hw w hwm
    rw [hr] at hbs
    cases hbs
    unfold NoWrap at hnw
    rw [inRange_iff (by omega)]
    omega

end

end ProverX64V3Clmul.Calib
