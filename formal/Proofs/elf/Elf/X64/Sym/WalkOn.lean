module

public import Elf.X64.Sym.Walk

/-!
# Walks over a function placed off a set of its directives

`PlacedOn X F k`: the function `F` sits in the program from directive `k` at each of its indices outside `X`,
each of its labels the first of its name (`Placed` off `X`; `Placed.on` gives it for any `X`). The host may hold
other directives at the indices of `X`: a linked executable whose linker relaxed `F`'s thread-local accesses
(`ProverAsm.Runtime.TlsSite`). A walk whose cuts hold `X` runs no directive of `X` (`goOn` stops at a cut before
it runs one), so it is sound on such a host when it does not start in `X` and no label of `F` is in `X`
(`walk_okE_on`, `run_reaches_on`, `walk_then_on`).

HELD (TLS site-map spike, `docs/ai/prover-fv/drafts/tls-sitemap-spike.md`). On a cutover `walk_okE` and its
corollaries become these with `X = []`.
-/

namespace NativeRustcX64.Sym

open NativeRustcX64

@[expose] public section

section
variable [Host]

/-- **`F` placed at `k` off `X`**: each directive of `F` at an index outside `X` is the program's at `k` plus the
index, and if a label, the first of its name. -/
def PlacedOn (X : List Nat) (F : List Directive) (k : Nat) : Prop :=
  ∀ j (h : j < F.length), j ∉ X → Host.prog[k + j]? = some F[j] ∧ labelFirst k j F[j]

/-- A placed function is placed off any set. -/
theorem _root_.NativeRustcX64.Placed.on {F : List Directive} {k : Nat} (hp : Placed F k) (X : List Nat) : NativeRustcX64.Sym.PlacedOn X F k :=
  fun j h _ => ⟨List.isInfixAt_iff_getElem?.mp hp.1 j h, hp.2 j h⟩

end

/-- No directive of `F` at an index of `X` is a label. -/
def noLabelIn (X : List Nat) (F : List Directive) : Bool :=
  X.all fun x => match F[x]? with
    | some (.label _) => false
    | _ => true

/-- Every index of `X` is a cut. -/
def cutsHold (X cuts : List Nat) : Bool := X.all cuts.contains

section
variable [Host] {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
  {X : List Nat}

/-- A label of a function placed off `X`, `X` holding no label, is at its directive's address. -/
theorem PlacedOn.label (hp : PlacedOn X code k) (hX : noLabelIn X code = true) {j : Nat} {l : Label}
    (hj : code[j]? = some (.label l)) : Kraken.Labels.label! l = Host.addrOf (k + j) := by
  obtain ⟨hjl, hF⟩ := List.getElem?_eq_some_iff.mp hj
  have hjX : j ∉ X := fun hm => by
    have := List.all_eq_true.mp hX j hm
    rw [hj] at this
    cases this
  have := (hp j hjl hjX).2
  rw [hF] at this
  exact label_eq_addrOf this

/-- The directive at `i`, outside `X`, of a function placed off `X`, as a one-directive infix. -/
theorem PlacedOn.infix (hp : PlacedOn X code k) {i : Nat} {d : Directive} {ds : List Directive}
    (hds : code.drop i = d :: ds) (hiX : i ∉ X) : [d].IsInfixAt Host.prog (k + i) := by
  have hci : code[i]? = some d := by rw [← List.head?_drop, hds]; rfl
  obtain ⟨hlt, hci'⟩ := List.getElem?_eq_some_iff.mp hci
  rw [List.isInfixAt_iff_getElem?]
  intro t ht
  obtain rfl : t = 0 := by simpa using ht
  simpa [hci'] using (hp i hlt hiX).1

/-- What a sound continuation `rec` gives off `X`, under the step relation `R`: from an index outside `X`. -/
abbrev RecOkOn (R : MachineState → (MachineState → Prop) → Prop) (env : Env) (code : List Directive) (k : Nat)
    (X : List Nat) (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S lv, rec cs j ds S = some lv → code.drop j = ds → j ∉ X →
    (∀ lf ∈ lv, lf.stop.RetOk env k) → CondsOk env cs → ∀ m, Match env S m → ReachesR R env k lv j m

theorem goOn_ok_on {R : MachineState → (MachineState → Prop) → Prop} {rec}
    (hcut : cutsHold X cuts = true) (hrec : RecOkOn R env code k X rec) {cs j ds S lv}
    (h : goOn cuts rec cs j ds S = some lv) (hds : code.drop j = ds)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hcs : CondsOk env cs) {m : MachineData}
    (hm : Match env S m) : ReachesR R env k lv j m := by
  unfold goOn at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩
  · rename_i hc
    exact hrec cs j ds S lv h hds (fun hj => hc (List.all_eq_true.mp hcut j hj)) hret hcs m hm

theorem goTo_ok_on (hp : PlacedOn X code k) (hXl : noLabelIn X code = true) (hcut : cutsHold X cuts = true)
    {R : MachineState → (MachineState → Prop) → Prop} {rec}
    (hrec : RecOkOn R env code k X rec) {cs i ds l S lv}
    (hds : code.drop (i + 1) = ds)
    (h : goTo code jt cuts rec cs i ds l S = some lv) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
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
      rw [hp.label hXl hl] at hpc
      subst hpc
      exact goOn_ok_on hcut hrec h hdj hret hcs hm
    · cases h

theorem jmpFork_ok_on (hp : PlacedOn X code k) (hXl : noLabelIn X code = true)
    (hcut : cutsHold X cuts = true) {R : MachineState → (MachineState → Prop) → Prop} {rec}
    (hrec : RecOkOn R env code k X rec) {t : Sym} {S : SState} :
    ∀ (ls : List Label) {cs lv}, jmpFork code cuts rec t S cs ls = some lv →
      (∀ lf ∈ lv, lf.stop.RetOk env k) → CondsOk env cs → ∀ {st : MachineState},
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
            · have hl : Kraken.Labels.label! l = Host.addrOf (k + j) := hp.label hXl hcode
              have hpc' : st.pc = Host.addrOf (k + j) := by
                rw [← hl, hpc]
                have he : Sym.eval env t = (Kraken.Labels.label! l).toBitVec := by
                  simpa [SBool.eval, CmpOp.apply, low_W64, Sym.eval] using hc
                rw [he]
                rfl
              obtain ⟨d, pc⟩ := st
              simp only at hpc'
              subst hpc'
              exact Eventually.monoR (goOn_ok_on hcut hrec ha rfl
                (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · exact ih h hret hcs hm hpc
    · exact ih h hret hcs hm hpc

/-- **The walk is sound off `X`**, its accesses in `env`'s regions: a walk whose cuts hold `X` runs no directive
of `X`, so it needs `F` only off `X`. -/
theorem walk_okE_on (hp : PlacedOn X code k) (hXl : noLabelIn X code = true) (hcut : cutsHold X cuts = true)
    (hwf : env.WFRo) :
    ∀ fuel, RecOkOn (step1Env env Host.exe) env code k X (walk code jt cuts fuel) := by
  intro fuel
  induction fuel with
  | zero => intro cs j ds S lv h; simp [walk] at h
  | succ fuel ih =>
    intro cs i ds S lv h hds hiX hret hcs m hm
    cases ds with
    | nil => simp [walk] at h
    | cons d ds =>
      have hk : [d].IsInfixAt Host.prog (k + i) := hp.infix hds hiX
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
        exact goOn_ok_on hcut ih h hds' hret hcs hm1
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ =>
          goTo_ok_on hp hXl hcut ih hds' h hret hcs hm1 hpc
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ =>
          goTo_ok_on hp hXl hcut ih hds' h hret hcs hm1
            (by simpa only [PcOk, SBool.eval, ↓reduceIte] using hpc)
      · rename_i S' l hd
        refine eventually_trans _ _ _ _ (stepD_okE hk hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc
        subst hpc
        exact goOn_ok_on hcut ih h hds' hret hcs hm1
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
              exact Eventually.monoR (goOn_ok_on hcut ih hb hds'
                (fun lf h => hret lf (List.mem_append_right _ h)) ⟨hc, hcs⟩ hm1)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
            · simp only [hc, ↓reduceIte] at hpc
              exact Eventually.monoR (goTo_ok_on hp hXl hcut ih hds' ha
                (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm1 hpc)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · rename_i S' l hd
        cases h
        exact Eventually.monoR (stepD_okE hk hwf hm hd fun _ _ => hret _ (List.mem_singleton_self _))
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
              · exact Eventually.monoR (goOn_ok_on hcut ih ha hds'
                  (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm1)
                  fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
              · exact Eventually.monoR (goOn_ok_on hcut ih hb hds'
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
              (hret _ (List.mem_singleton_self _)))
            fun st ⟨hm1, hpc, hr⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc, hr⟩
        | none =>
          cases hj : stepJmpVal d S with
          | some t =>
            simp only [hc, hj] at h
            exact eventually_trans _ _ _ _ (stepJmpVal_okE hk hwf hm hj) fun st ⟨hm1, hpc⟩ =>
              jmpFork_ok_on hp hXl hcut ih (jtCands S t) h hret hcs hm1 hpc
          | none =>
            simp only [hc, hj] at h
            cases h
            exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩

/-- **A walk's leaves, reached, off `X`**: from a state `S` describes at directive `i` outside `X`, the machine
reaches one of them. -/
theorem run_reaches_on (hp : PlacedOn X code k) (hXl : noLabelIn X code = true)
    (hcut : cutsHold X cuts = true) {i : Nat} {S : SState} {lv : List Leaf} {fuel : Nat}
    (hw : run code jt cuts i S fuel = some lv) (hiX : i ∉ X) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {m : MachineData} (hm : Match env S m) :
    Eventually (step1 Host.exe) (fun st => ∃ lf ∈ lv, lf.Holds env k st)
      ⟨m, Host.addrOf (k + i)⟩ :=
  (walk_okE_on hp hXl hcut hwf _ [] i _ S lv hw (dropN_eq i code).symm hiX hret trivial m hm).step1

/-- **A walk run from a machine state, off `X`**: as `walk_then`, for a function placed off `X`. -/
theorem walk_then_on (hp : PlacedOn X code k) (hXl : noLabelIn X code = true)
    (hcut : cutsHold X cuts = true) {i : Nat} {S : SState} {lv : List Leaf}
    (hw : run code jt cuts i S = some lv) (hiX : i ∉ X) (hwf : env.WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk env k) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (step1 Host.exe) R st') lv) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bind (run_reaches_on hp hXl hcut hw hiX hwf (fun _ h => mem_of_allOf hret h) hm)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

end

end

end NativeRustcX64.Sym
