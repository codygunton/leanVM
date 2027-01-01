module

public import Elf.X64.Sym.WalkAcc

/-!
# A walk's steps, each from a directive of the code that is not a cut (threads, a thread's start)

`PoolOff3`'s `Pool/WalkPc.lean` (the parking path), copied, with the directive `j` also one of the walked code's
(`j < code.length`: the walk goes on only at `code.drop j = d :: ds`), which `StartPlace` needs so that a start
function's places are apart from the pool loop's. Merge the two once `Pool/WalkPc.lean` is on main.

`run_reachesAcc` (`Elf.X64.Sym.WalkAcc`) says that a walk reaches its leaves, each step within `Rd` and `Wr`; it
says nothing of where the steps on the way start. The parking path needs it: a worker in the middle of a walk must
not stand where the loop's "way back" places are (`Back`, 55, 66, 195). Here each step of the walk carries the
directive it starts from (`step1Pc`): one of positive size, not a cut, as the walk goes on only at directives that
are not cuts (`goOn`). The proofs are those of `Elf.X64.Sym.Walk`'s `walk_okE` and `Elf.X64.Sym.Sound`'s step
lemmas, with the step relation `step1Pc` in place of `step1Env`:

- `eventually_of_interpPc`, `stepD_okPc`, `stepCallVal_okPc`, `stepJmpVal_okPc`, `stepCmpxchg_okPc`: one directive;
- `goOn_okPc`, `goTo_okPc`, `jmpFork_okPc`, `walk_okPc`: the walk, started at a directive that is not a cut;
- `walk_thenPc`: `walk_thenAcc` with the step relation `step1AccPc`.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

section
variable [Host] {env : Env}

/-- **One step within `env`'s regions from the address of a directive `a` of positive size with `ok a`.** -/
def step1Pc (env : Env) (ok : Nat → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  step1Env env Host.exe s P ∧ ∃ a, s.pc = Host.addrOf a ∧ 0 < Host.layout.size a ∧ ok a

/-- **One step within `Rd` and `Wr` from the address of a directive `k + j` of positive size, `j` not a cut, one of
`code`'s directives.** -/
def step1AccPc (Rd Wr : BitVec 64 → Prop) (code : List Directive) (k : Nat) (cuts : List Nat) (s : MachineState)
    (P : MachineState → Prop) : Prop :=
  step1Acc Rd Wr Host.exe s P ∧
    ∃ j, s.pc = Host.addrOf (k + j) ∧ 0 < Host.layout.size (k + j) ∧ j ∉ cuts ∧ j < code.length

/-- `Host.eventually_of_interpE`, each step from the directive `k`, `ok k`. -/
theorem eventually_of_interpPc {ok : Nat → Prop} {k : Nat} {d : Directive} {p : Program}
    (hdp : (d :: p).IsInfixAt Host.prog k) (hok : ok k) {post : MachineState → Prop} {s : MachineData}
    (h : (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).AllEnv env post) :
    Eventually (step1Pc env ok) post ⟨s, Host.addrOf k⟩ := by
  have hd := hdp.cons.1
  have hsucc := Host.addrOf_succ hd
  match hsize : Host.layout.size k with
  | 0 =>
    apply Eventually.done
    have haddr : Host.addrOf (k + 1) = Host.addrOf k := by simpa [hsize] using hsucc
    simpa [haddr, inert_of_size_zero hd hsize _ ⟨_, _⟩ rfl, Kraken.Effects.AllAcc] using h
  | _ + 1 =>
    refine .step _ post ⟨?_, k, rfl, by omega, hok⟩ fun _ => .done _
    unfold step1Env step1Acc Executable.step
    dsimp only
    rw [show Host.exe = Host.prog.toExecutable from rfl,
      Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
        (Host.directivesAtAddress_addrOf hd (by grind only))]
    simp only [Directives.interp, hsucc, hsize] at h ⊢
    exact h

variable {ok : Nat → Prop}

/-- `stepD_okE`, each step from the directive `k`. -/
theorem stepD_okPc {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k) (hok : ok k)
    {S S' : SState} {x : Exit} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepD d S = some (S', x))
    (hret : ∀ l, x = .call l → env.ret = (Host.addrOf k.succ).toBitVec) :
    Eventually (step1Pc env ok) (fun st => Match env S' st.data ∧
      PcOk env x (Host.addrOf k.succ) st) ⟨m, Host.addrOf k⟩ := by
  apply eventually_of_interpPc hdp hok
  cases d with
  | label l =>
    cases h
    exact done_fall (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hm
  | instr i =>
    cases i with
    | regular aw w op =>
      cases aw with
      | W64 => exact stepOp_ok op S S' x m ⟨Host.addrOf k, Host.addrOf k.succ⟩ hwf hm h hret
      | _ => cases h
    | avx aw w op =>
      cases aw with
      | W64 => exact stepAvx_ok op S S' x m ⟨Host.addrOf k, Host.addrOf k.succ⟩ hwf hm h
      | _ => cases h
  | byteArray _ | word _ _ | nop _ | nops _ => cases h
  | align a pad =>
    obtain ⟨b, rfl⟩ : ∃ b, pad = some b := by
      cases pad with
      | none => cases h
      | some b => exact ⟨b, rfl⟩
    by_cases hb : b = 0x90
    · subst hb
      cases h
      simp only [Directive.interp]
      split
      · exact done_fall (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hm
      · split
        · exact done_fall (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hm
        · exact done_fall (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hm
    · simp [stepD, hb] at h

/-- `stepCallVal_okE`, each step from the directive `k`. -/
theorem stepCallVal_okPc {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    (hok : ok k) {S S' : SState} {v : Sym} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepCallVal d S = some (S', v)) (hret : env.ret = (Host.addrOf k.succ).toBitVec) :
    Eventually (step1Pc env ok) (fun st => Match env S' st.data ∧
      st.pc = Int64.ofBitVec (v.eval env) ∧ retOf st.data = Host.addrOf k.succ) ⟨m, Host.addrOf k⟩ := by
  apply eventually_of_interpPc hdp hok
  cases d with
  | instr i =>
    cases i with
    | regular aw w op =>
      cases aw with
      | W64 =>
        cases op with
        | call t => exact ok_callVal (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hwf hm h hret
        | _ => cases h
      | _ => cases h
    | avx _ _ _ => cases h
  | _ => cases h

/-- `stepJmpVal_okE`, each step from the directive `k`. -/
theorem stepJmpVal_okPc {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    (hok : ok k) {S : SState} {v : Sym} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepJmpVal d S = some v) :
    Eventually (step1Pc env ok) (fun st => Match env S st.data ∧
      st.pc = Int64.ofBitVec (v.eval env)) ⟨m, Host.addrOf k⟩ := by
  apply eventually_of_interpPc hdp hok
  cases d with
  | instr i =>
    cases i with
    | regular aw w op =>
      cases aw with
      | W64 =>
        cases op with
        | jmp t => exact ok_jmpVal (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hwf hm h
        | _ => cases h
      | _ => cases h
    | avx _ _ _ => cases h
  | _ => cases h

/-- `stepCmpxchg_okE`, each step from the directive `k`. -/
theorem stepCmpxchg_okPc {d : Directive} {p : Program} {k : Nat} (hdp : (d :: p).IsInfixAt Host.prog k)
    (hok : ok k) {S St Sf : SState} {c : SBool} {m : MachineData} (hwf : env.WFRo) (hm : Match env S m)
    (h : stepCmpxchg d S = some (St, Sf, c)) :
    Eventually (step1Pc env ok) (fun st =>
      ((Match env St st.data ∧ c.eval env = true) ∨ (Match env Sf st.data ∧ c.eval env = false)) ∧
        st.pc = Host.addrOf k.succ) ⟨m, Host.addrOf k⟩ := by
  apply eventually_of_interpPc hdp hok
  cases d with
  | instr i =>
    cases i with
    | regular aw w op =>
      cases aw with
      | W64 =>
        cases op with
        | lock o a =>
          cases o with
          | cmpxchg src => exact ok_lockCmpxchgFork (p := ⟨Host.addrOf k, Host.addrOf k.succ⟩) hwf hm h
          | _ => cases h
        | _ => cases h
      | _ => cases h
    | avx _ _ _ => cases h
  | _ => cases h

end

/-! ## The walk -/

section
variable [Host] {env : Env} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
  {C : Nat → Prop}

/-- The directive `a` is `k + j` for a `j` of `code` of `C` (for a walk: every directive that is not a cut, and
its start). -/
def NotCut (code : List Directive) (k : Nat) (C : Nat → Prop) (a : Nat) : Prop :=
  ∃ j, a = k + j ∧ C j ∧ j < code.length

/-- What a sound continuation `rec` gives from a directive of `C`, each step from a directive of `C`. -/
abbrev RecOkPc (env : Env) (code : List Directive) (k : Nat) (C : Nat → Prop)
    (rec : List (SBool × Bool) → Nat → List Directive → SState → Option (List Leaf)) : Prop :=
  ∀ cs j ds S lv, rec cs j ds S = some lv → code.drop j = ds → C j →
    (∀ lf ∈ lv, lf.stop.RetOk env k) → CondsOk env cs → ∀ m, Match env S m →
      ReachesR (step1Pc env (NotCut code k C)) env k lv j m

theorem goOn_okPc (hC : ∀ j, j ∉ cuts → C j) {rec} (hrec : RecOkPc env code k C rec) {cs j ds S lv}
    (h : goOn cuts rec cs j ds S = some lv) (hds : code.drop j = ds)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) (hcs : CondsOk env cs) {m : MachineData}
    (hm : Match env S m) : ReachesR (step1Pc env (NotCut code k C)) env k lv j m := by
  unfold goOn at h
  split at h
  · cases h
    exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩
  · rename_i hc
    exact hrec cs j ds S lv h hds (hC j fun hj => hc (List.contains_iff_mem.2 hj)) hret hcs m hm

theorem goTo_okPc (hp : Placed code k) (hC : ∀ j, j ∉ cuts → C j) {rec} (hrec : RecOkPc env code k C rec)
    {cs i ds l S lv}
    (hds : code.drop (i + 1) = ds)
    (h : goTo code jt cuts rec cs i ds l S = some lv) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    (hcs : CondsOk env cs) {st : MachineState} (hm : Match env S st.data)
    (hpc : st.pc = Kraken.Labels.label! l) :
    Eventually (step1Pc env (NotCut code k C)) (fun st => ∃ lf ∈ lv, lf.Holds env k st) st := by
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
      exact goOn_okPc hC hrec h hdj hret hcs hm
    · cases h

theorem jmpFork_okPc (hp : Placed code k) (hC : ∀ j, j ∉ cuts → C j) {rec} (hrec : RecOkPc env code k C rec)
    {t : Sym} {S : SState} :
    ∀ (ls : List Label) {cs lv}, jmpFork code cuts rec t S cs ls = some lv →
      (∀ lf ∈ lv, lf.stop.RetOk env k) → CondsOk env cs → ∀ {st : MachineState},
      Match env S st.data → st.pc = Int64.ofBitVec (t.eval env) →
      Eventually (step1Pc env (NotCut code k C)) (fun st => ∃ lf ∈ lv, lf.Holds env k st) st := by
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
              exact Eventually.monoR (goOn_okPc hC hrec ha rfl
                (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · exact ih h hret hcs hm hpc
    · exact ih h hret hcs hm hpc

/-- **`walk_okE`, each step from a directive of `C`**, which holds every directive that is not a cut. -/
theorem walk_okPc (hp : Placed code k) (hC : ∀ j, j ∉ cuts → C j) (hwf : env.WFRo) :
    ∀ fuel, RecOkPc env code k C (walk code jt cuts fuel) := by
  intro fuel
  induction fuel with
  | zero => intro cs j ds S lv h; simp [walk] at h
  | succ fuel ih =>
    intro cs i ds S lv h hds hi hret hcs m hm
    cases ds with
    | nil => simp [walk] at h
    | cons d ds =>
      have hok : NotCut code k C (k + i) := ⟨i, rfl, hi, by
        have h1 := congrArg List.length hds
        simp only [List.length_drop, List.length_cons] at h1
        omega⟩
      have hk : (d :: ds).IsInfixAt Host.prog (k + i) :=
        List.IsInfixAt.trans ⟨[], by rw [hds, List.append_nil]⟩ hp.1 (List.cons_ne_nil _ _)
      have hds' : code.drop (i + 1) = ds := by
        have h1 : ds = (code.drop i).drop 1 := by rw [hds]; rfl
        rw [h1, List.drop_drop]
        try simp [Nat.add_comm]
      simp only [walk] at h
      split at h
      · rename_i S' hd
        refine eventually_trans _ _ _ _ (stepD_okPc hk hok hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk] at hpc
        subst hpc
        exact goOn_okPc hC ih h hds' hret hcs hm1
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okPc hk hok hwf hm hd nofun) fun st ⟨hm1, hpc⟩ =>
          goTo_okPc hp hC ih hds' h hret hcs hm1 hpc
      · rename_i S' l hd
        exact eventually_trans _ _ _ _ (stepD_okPc hk hok hwf hm hd nofun) fun st ⟨hm1, hpc⟩ =>
          goTo_okPc hp hC ih hds' h hret hcs hm1 (by simpa only [PcOk, SBool.eval, ↓reduceIte] using hpc)
      · rename_i S' l hd
        refine eventually_trans _ _ _ _ (stepD_okPc hk hok hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
        obtain ⟨m1, pc⟩ := st
        simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc
        subst hpc
        exact goOn_okPc hC ih h hds' hret hcs hm1
      · rename_i S' c l hc1 hc2 hd
        cases ha : goTo code jt cuts (walk code jt cuts fuel) ((c, true) :: cs) i ds l S' with
        | none => simp [ha] at h
        | some a =>
          cases hb : goOn cuts (walk code jt cuts fuel) ((c, false) :: cs) (i + 1) ds S' with
          | none => simp [ha, hb] at h
          | some b =>
            simp only [ha, hb] at h
            cases h
            refine eventually_trans _ _ _ _ (stepD_okPc hk hok hwf hm hd nofun) fun st ⟨hm1, hpc⟩ => ?_
            simp only [PcOk] at hpc
            cases hc : c.eval env
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hpc
              obtain ⟨m1, pc⟩ := st
              simp only at hpc
              subst hpc
              exact Eventually.monoR (goOn_okPc hC ih hb hds'
                (fun lf h => hret lf (List.mem_append_right _ h)) ⟨hc, hcs⟩ hm1)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
            · simp only [hc, ↓reduceIte] at hpc
              exact Eventually.monoR (goTo_okPc hp hC ih hds' ha
                (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm1 hpc)
                fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
      · rename_i S' l hd
        cases h
        exact Eventually.monoR (stepD_okPc hk hok hwf hm hd fun _ _ => hret _ (List.mem_singleton_self _))
          fun st ⟨hm1, hpc⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc⟩
      · rename_i S' a hd
        cases h
        exact Eventually.monoR (stepD_okPc hk hok hwf hm hd nofun)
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
              refine eventually_trans _ _ _ _ (stepCmpxchg_okPc hk hok hwf hm hx) fun st ⟨hmm, hpc⟩ => ?_
              obtain ⟨m1, pc⟩ := st
              simp only at hpc
              subst hpc
              rcases hmm with ⟨hm1, hc⟩ | ⟨hm1, hc⟩
              · exact Eventually.monoR (goOn_okPc hC ih ha hds'
                  (fun lf h => hret lf (List.mem_append_left _ h)) ⟨hc, hcs⟩ hm1)
                  fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_left _ hlf, h⟩
              · exact Eventually.monoR (goOn_okPc hC ih hb hds'
                  (fun lf h => hret lf (List.mem_append_right _ h)) ⟨hc, hcs⟩ hm1)
                  fun _ ⟨lf, hlf, h⟩ => ⟨lf, List.mem_append_right _ hlf, h⟩
        | none =>
        simp only [hx] at h
        cases hc : stepCallVal d S with
        | some r =>
          obtain ⟨S', t⟩ := r
          simp only [hc] at h
          cases h
          exact Eventually.monoR (stepCallVal_okPc hk hok hwf hm hc
              (hret _ (List.mem_singleton_self _)))
            fun st ⟨hm1, hpc, hr⟩ => ⟨_, List.mem_singleton_self _, hm1, hcs, hpc, hr⟩
        | none =>
          cases hj : stepJmpVal d S with
          | some t =>
            simp only [hc, hj] at h
            exact eventually_trans _ _ _ _ (stepJmpVal_okPc hk hok hwf hm hj) fun st ⟨hm1, hpc⟩ =>
              jmpFork_okPc hp hC ih (jtCands S t) h hret hcs hm1 hpc
          | none =>
            simp only [hc, hj] at h
            cases h
            exact .done _ ⟨_, List.mem_singleton_self _, hm, hcs, rfl⟩

/-- **`walk_thenAcc` from a directive `i` that is not a cut, each step from a directive that is not one.** -/
theorem walk_thenPc {Rd Wr : BitVec 64 → Prop} (hp : Placed code k) {i : Nat} (hi : i ∉ cuts) {S : SState}
    {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf => lf.stop.RetOk env k) lv)
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n,
      Rd (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) →
      r ∉ env.roRegions → ∀ i < n, Wr (b + BitVec.ofNat 64 i))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → Eventually (step1AccPc Rd Wr code k cuts) R st') lv) :
    Eventually (step1AccPc Rd Wr code k cuts) R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  have h := walk_okPc (jt := jt) (C := (· ∉ cuts)) hp (fun _ h => h) hwf _ [] i _ S lv hw (dropN_eq i code).symm
    hi
    (fun _ h => mem_of_allOf hret h) trivial d hm
  refine eventually_trans _ _ _ _ (Eventually.of_imp (fun _ _ ⟨h1, a, h2, h3, j, h4, h5, h6⟩ =>
      ⟨Kraken.Effects.AllAcc.mono (Env.rd_sub hRd) (Env.wr_sub hWr) h1, j, h4 ▸ h2, h4 ▸ h3, h5, h6⟩) h)
    fun st ⟨lf, hlf, h⟩ => mem_of_allOf cont hlf st h

end

end

end ProverAsm.Threads.Start
