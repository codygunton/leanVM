module

public import ProverAsm.Runtime.X64.At2But
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.Walk

/-!
# A walk whose calls return to different places (x86-64)

`walk_then` wants the environment's return address to be the one of every call among the leaves. Here only a leaf
whose conditions hold needs it (`walk_c`), so a walk with several calls goes through: `At2.walkRet` takes the cut with
the return address of the call that the conditions choose (`Cut2.withRet`, `At2.withRet`).
-/

namespace NativeRustcX64.Sym

@[expose] public section

variable {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} [Host]

/-- What a sound continuation `rec` gives: only a leaf whose conditions hold needs its return address. -/
abbrev RecC (R : MachineState → (MachineState → Prop) → Prop) (env : Env) (code : List Directive) (k : Nat)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S lv, rec cs j ds S = some lv → code.drop j = ds →
    (∀ lf ∈ lv, CondsOk env lf.conds → lf.stop.RetOk env k) → CondsOk env cs → ∀ m, Match env S m →
      ReachesR R env k lv j m

/-- `goOn` is sound. -/
theorem goOn_c {R : MachineState → (MachineState → Prop) → Prop} {rec}
    (hrec : RecC R env code k rec) {cs j ds S lv}
    (h : goOn cuts rec cs j ds S = some lv) (hds : code.drop j = ds)
    (hret : ∀ lf ∈ lv, CondsOk env lf.conds → lf.stop.RetOk env k) (hcs : CondsOk env cs) {m : MachineData}
    (hm : Match env S m) : ReachesR R env k lv j m := by
  unfold goOn at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩
  · exact hrec cs j ds S lv h hds hret hcs m hm

/-- `goTo` is sound. -/
theorem goTo_c (hp : Placed code k) {R : MachineState → (MachineState → Prop) → Prop} {rec}
    (hrec : RecC R env code k rec) {cs i ds l S lv}
    (hds : code.drop (i + 1) = ds)
    (h : goTo code jt cuts rec cs i ds l S = some lv) (hret : ∀ lf ∈ lv, CondsOk env lf.conds → lf.stop.RetOk env k)
    (hcs : CondsOk env cs) {st : MachineState} (hm : Match env S st.data)
    (hpc : st.pc = Kraken.Labels.label! l) :
    Eventually R (fun st => ∃ lf ∈ lv, lf.Holds env k st) st := by
  unfold goTo at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, hpc⟩
  · rename_i j _
    generalize hx : (if i + 1 ≤ j then dropN (j - (i + 1)) ds else dropN j code) = x at h
    have hdj : code.drop j = x := by
      rw [← hx]
      split
      · rw [dropN_eq, ← hds, List.drop_drop]
        congr 1
        omega
      · rw [dropN_eq]
    rcases x with _ | ⟨_ | l', rest⟩ <;> try cases h
    dsimp only at h
    split at h
    · rename_i hll
      subst hll
      have hl : code[j]? = some (.label l') := by rw [← List.head?_drop, hdj]; rfl
      obtain ⟨d, pc⟩ := st
      simp only at hpc
      rw [hp.label hl] at hpc
      subst hpc
      exact goOn_c hrec h hdj hret hcs hm
    · cases h

/-- **A fork over a jump's candidate targets is sound**: the machine is at the address `t`'s value is. -/
theorem jmpFork_c (hp : Placed code k) {R : MachineState → (MachineState → Prop) → Prop} {rec}
    (hrec : RecC R env code k rec) {t : Sym} {S : SState}
    :
    ∀ (ls : List Label) {cs lv}, jmpFork code cuts rec t S cs ls = some lv →
      (∀ lf ∈ lv, CondsOk env lf.conds → lf.stop.RetOk env k) → CondsOk env cs → ∀ {st : MachineState},
      Match env S st.data → st.pc = Int64.ofBitVec (t.eval env) →
      Eventually R (fun st => ∃ lf ∈ lv, lf.Holds env k st) st := by
  intro ls
  induction ls with
  | nil =>
    intro cs lv h hret hcs st hm hpc
    simp only [jmpFork, Option.some.injEq] at h
    subst h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, hpc⟩
  | cons l ls ih =>
    intro cs lv h hret hcs st hm hpc
    simp only [jmpFork] at h
    split at h
    · rename_i j hj
      split at h
      · rename_i hcode
        cases ha : goOn cuts rec ((SBool.cmp .eq .W64 t (.label l), true) :: cs) j (code.drop j) S with
        | none => simp [ha] at h
        | some a =>
          cases hb : jmpFork code cuts rec t S ((SBool.cmp .eq .W64 t (.label l), false) :: cs) ls with
          | none => simp [ha, hb] at h
          | some b =>
            simp only [ha, hb] at h
            cases h
            cases hc : (SBool.cmp .eq .W64 t (.label l)).eval env
            · exact Eventually.monoR (ih hb (fun lf h => hret lf (List.mem_append_right _ h))
                ⟨hc, hcs⟩ hm hpc) fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
            · have hl : Kraken.Labels.label! l = Host.addrOf (k + j) := hp.label hcode
              have hpc' : st.pc = Host.addrOf (k + j) := by
                rw [← hl, hpc]
                have he : Sym.eval env t = (Kraken.Labels.label! l).toBitVec := by
                  simpa [SBool.eval, CmpOp.apply, low_W64, Sym.eval] using hc
                rw [he]
                rfl
              obtain ⟨d, pc⟩ := st
              simp only at hpc'
              subst hpc'
              exact Eventually.monoR (goOn_c hrec ha rfl
                (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · exact ih h hret hcs hm hpc
    · exact ih h hret hcs hm hpc

/-- **The walk is sound**, its accesses in `env`'s regions. -/
theorem walk_c (hp : Placed code k) (hwf : env.WFRo) :
    ∀ fuel, RecC (step1Env env Host.exe) env code k (walk code jt cuts fuel) := by
  intro fuel
  induction fuel with
  | zero => intro cs j ds S lv h; simp [walk] at h
  | succ fuel ih =>
    intro cs i ds S lv h hds hret hcs m hm
    cases ds with
    | nil => simp [walk] at h
    | cons d ds =>
      have hk : (d :: ds).IsInfixAt Host.prog (k + i) :=
        List.IsInfixAt.trans ⟨[], by rw [hds, List.append_nil]⟩ hp.1 (List.cons_ne_nil _ _)
      have hds' : code.drop (i + 1) = ds := by
        have h1 : ds = (code.drop i).drop 1 := by rw [hds]; rfl
        rw [h1, List.drop_drop]
        try simp [Nat.add_comm]
      simp only [walk] at h
      split at h
      · rename_i S' hd
        refine eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk] at hpc
        subst hpc
        exact goOn_c ih h hds' hret hcs hm1
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ =>
          goTo_c hp ih hds' h hret hcs hm1 hpc
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ =>
          goTo_c hp ih hds' h hret hcs hm1 (by simpa only [PcOk, SBool.eval, ↓reduceIte] using hpc)
      · rename_i S' l hd
        refine eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc
        subst hpc
        exact goOn_c ih h hds' hret hcs hm1
      · rename_i S' c l hc1 hc2 hd
        cases ha : goTo code jt cuts (walk code jt cuts fuel) ((c, true) :: cs) i ds l S' with
        | none => simp [ha] at h
        | some a =>
          cases hb : goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S' with
          | none => simp [ha, hb] at h
          | some b =>
            simp only [ha, hb] at h
            cases h
            refine eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
            simp only [PcOk] at hpc
            cases hc : c.eval env
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc
              obtain ⟨m1, pc⟩ := st
              simp only at hpc
              subst hpc
              exact Eventually.monoR (goOn_c ih hb hds'
                (fun lf h => hret lf (List.mem_append_right _ h)) ⟨hc, hcs⟩ hm1)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
            · simp only [hc, ↓reduceIte] at hpc
              exact Eventually.monoR (goTo_c hp ih hds' ha
                (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm1 hpc)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · rename_i S' l hd
        cases h
        exact Eventually.monoR (stepD_okE hk hwf hm hd fun _ _ => hret _ (List.mem_singleton_self _) hcs)
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · rename_i S' a hd
        cases h
        exact Eventually.monoR (stepD_okE hk hwf hm hd nofun)
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · rename_i hd
        cases hx : stepCmpxchg d S with
        | some r =>
          obtain ⟨St, Sf, c⟩ := r
          simp only [hx] at h
          cases ha : goOn cuts (walk code jt cuts fuel) ((c, true) :: cs) (i + 1) ds St with
          | none => simp [ha] at h
          | some a =>
            cases hb : goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds Sf with
            | none => simp [ha, hb] at h
            | some b =>
              simp only [ha, hb] at h
              cases h
              refine eventually_trans _ _ _ _ (stepCmpxchg_okE hk hwf hm hx) fun st ⟨hmm, hpc⟩ => ?_
              obtain ⟨m1, pc⟩ := st
              simp only at hpc
              subst hpc
              rcases hmm with ⟨hm1, hc⟩ | ⟨hm1, hc⟩
              · exact Eventually.monoR (goOn_c ih ha hds'
                  (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm1)
                  fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
              · exact Eventually.monoR (goOn_c ih hb hds'
                  (fun lf h => hret lf (List.mem_append_right _ h)) ⟨hc, hcs⟩ hm1)
                  fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
        | none =>
        simp only [hx] at h
        cases hc : stepCallVal d S with
        | some r =>
          obtain ⟨S', t⟩ := r
          simp only [hc] at h
          cases h
          exact Eventually.monoR (stepCallVal_okE hk hwf hm hc
              (hret _ (List.mem_singleton_self _) hcs))
            fun st ⟨hm1, hpc, hr⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc, hr⟩
        | none =>
          cases hj : stepJmpVal d S with
          | some t =>
            simp only [hc, hj] at h
            exact eventually_trans _ _ _ _ (stepJmpVal_okE hk hwf hm hj) fun st ⟨hm1, hpc⟩ =>
              jmpFork_c hp ih (jtCands S t) h hret hcs hm1 hpc
          | none =>
            simp only [hc, hj] at h
            cases h
            exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩

end

namespace Cfg

@[expose] public section

/-- The cut with the return address `r` for its walks' calls. -/
def Cut2.withRet (A : Cut2) (r : Nat) : Cut2 := { A with ret := r }

end

public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}

/-- **A cut whose state does not read the return address holds with any.** -/
theorem At2.withRet (hA : At2 k m0 fsz Out H A P g st rel) (hS : stFree none A.S = true) (r : Nat) :
    At2 k m0 fsz Out H (A.withRet r) P g st rel :=
  ⟨hA.pc, hA.fixed, ⟨hA.wf.noWrap, hA.wf.mapped, hA.wf.disjointOf⟩, Match.ret hA.m hS, hA.kept, hA.frame, hA.outer,
    hA.born, hA.p⟩

/-- **A walk from a cut whose calls return to different places**: `r` is the return address of the leaf whose
conditions hold. -/
theorem At2.walkRet {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hA : At2 k m0 fsz Out H A P g st rel) (hS : stFree none A.S = true) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv) (r : Nat)
    (hret : AllOf (fun lf ↦ CondsOk ((A.withRet r).envAt k g st.data) lf.conds →
      lf.stop.RetOk ((A.withRet r).envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds ((A.withRet r).envAt k g st.data) k st' →
      Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have hA' := hA.withRet hS r
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = Host.addrOf (k + A.i) := hA'.pc
  refine eventually_trans _ _ _ _ (walk_c hp hA'.wf _ [] _ _ _ lv hw (dropN_eq A.i code).symm
    (fun _ h ↦ mem_of_allOf hret h) trivial d hA'.m).step1 fun st ⟨lf, hlf, h⟩ ↦ mem_of_allOf cont hlf st h

/-- `At2.walkRet` where the function is placed but for the directive `c`, to which the walk does not come. -/
theorem At2.walkRetB {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {c : Nat} (hp : PlacedBut c code k) [F : FenceAt c code jt cuts]
    (hA : At2 k m0 fsz Out H A P g st rel) (hS : stFree none A.S = true) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (r : Nat)
    (hret : AllOf (fun lf ↦ CondsOk ((A.withRet r).envAt k g st.data) lf.conds → lf.stop.RetOk ((A.withRet r).envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds ((A.withRet r).envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv)
    (hi : A.i ∉ F.B := by first | decide +kernel | exact of_decide_eq_true rfl) : Eventually (step1 Host.exe) R st := by
  obtain ⟨_, hp, hw⟩ := hp.run hi hw
  exact hA.walkRet hp hS hw r hret cont

end

end Cfg

end NativeRustcX64.Sym
