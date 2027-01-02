module

public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
public import ProverAsm.Runtime.X64.StopSite
import ProverAsm.Runtime.X64.HostStep
import ProverAsm.Runtime.AtomicLoad
import ProverAsm.Heavy

/-!
# A walk along a given way, with the states between (x86-64)

`Eventually` names the end of a walk and no state before it. Here a walk goes along a given list of a function's instructions, and each state before its end is at one of them.

- `stepOn On`: a machine step from a state whose address is in `On`. **`stepOn.along`**: what a run of such steps comes to, an execution comes to later, and each state between is in `On`;
- `wayTo code w S`: the symbolic executor along the instructions `w` (labels between them are skipped), with the exit after the last one and the values that the conditions of the jumps must have;
- **`way_ok`**: the machine goes this way.

Each instruction of the way but the last falls through, jumps to a label or jumps on a condition: it is no call and no return.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **A machine step from a state in `On`.** -/
def stepOn [Host] (On : Int64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop := On s.pc ∧ Host.step s P

section
variable (code : List Directive)

/-- The symbolic state and the exit after directive `i` from `S`. -/
def opAt (i : Nat) (S : SState) : Option (SState × Exit) :=
  match code[i]? with
  | some (.instr (.regular .W64 _ op)) => stepOp op S
  | _ => none

/-- The `n` directives from `a` are labels. -/
def skips : Nat → Nat → Bool
  | _, 0 => true
  | a, n + 1 => (match code[a]? with | some (.label _) => true | _ => false) && skips (a + 1) n

/-- Only labels are between directive `a` and directive `j`. -/
def leadsTo (a j : Nat) : Bool := decide (a ≤ j) && skips code a (j - a)

/-- The label `l` is before directive `j`, with only labels between: at most 8 directives before it. -/
def target (l : Label) (j : Nat) : Bool :=
  (List.range 9).any fun n ↦ decide (n ≤ j) && (match code[j - n]? with | some (.label l') => l' == l | _ => false) && skips code (j - n) n

/-- **The symbolic executor along the instructions `w` from `S`**: the state and the exit after the last one, its place, and each jump's condition with the value that the way needs. -/
def wayTo : List Nat → SState → Option (SState × Exit × Nat × List (SBool × Bool))
  | [], _ => none
  | [i], S => (opAt code i S).map fun q ↦ (q.1, q.2, i, [])
  | i :: j :: w, S =>
    match opAt code i S with
    | some (S', .fall) => if leadsTo code (i + 1) j then wayTo (j :: w) S' else none
    | some (S', .jump l) => if target code l j then wayTo (j :: w) S' else none
    | some (S', .cond c l) =>
      if target code l j then (wayTo (j :: w) S').map fun r ↦ (r.1, r.2.1, r.2.2.1, (c, true) :: r.2.2.2)
      else if leadsTo code (i + 1) j then (wayTo (j :: w) S').map fun r ↦ (r.1, r.2.1, r.2.2.1, (c, false) :: r.2.2.2)
      else none
    | _ => none

/-- `wayTo` from the state in which only the 8 bytes below RSP are known to be memory. -/
def wayEnd (w : List Nat) : SState × Exit × Nat × List (SBool × Bool) := (wayTo code w stopS).getD (stopS, .fall, 0, [])

end

end

public section

section
variable [Host] {On : Int64 → Prop} {P : MachineState → Prop} {t : Nat → MachineState} {i : Nat} {s : MachineState}

/-- **What a run of steps on `On` comes to, an execution comes to, with each state before it in `On`.** -/
theorem along_on (h : Eventually (stepOn On) P s) (ht : Trace t) (hi : t i = s) : ∃ j, i ≤ j ∧ P (t j) ∧ ∀ n, i ≤ n → n < j → On (t n).pc := by
  induction h generalizing i with
  | done s h => exact ⟨i, Nat.le_refl _, hi ▸ h, fun n h1 h2 ↦ absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl _)⟩
  | step s mid hs _ ih =>
    subst hi
    obtain ⟨-, h⟩ := (ht i).resolve_right fun h ↦ h.1 ⟨_, hs.2⟩
    obtain ⟨j, h1, h2, h3⟩ := ih _ (h mid hs.2) rfl
    exact ⟨j, Nat.le_of_succ_le h1, h2, fun n h4 h5 ↦ (Nat.eq_or_lt_of_le h4).elim (fun e ↦ e ▸ hs.1) fun h4 ↦ h3 n h4 h5⟩

/-- The same with a first step, so the end is later. -/
theorem stepOn.along (h : stepOn On (t i) (Eventually (stepOn On) P)) (ht : Trace t) : ∃ j, i < j ∧ P (t j) ∧ ∀ n, i ≤ n → n < j → On (t n).pc := by
  obtain ⟨-, h'⟩ := (ht i).resolve_right fun h' ↦ h'.1 ⟨_, h.2⟩
  obtain ⟨j, h1, h2, h3⟩ := along_on (h' _ h.2) ht rfl
  exact ⟨j, h1, h2, fun n h4 h5 ↦ (Nat.eq_or_lt_of_le h4).elim (fun e ↦ e ▸ h.1) fun h4 ↦ h3 n h4 h5⟩

end

section
variable [Host] {code : List Directive} {k : Nat} {env : Env}

private theorem addr_skips (hp : Placed code k) : ∀ (n a : Nat), skips code a n = true → Host.addrOf (k + (a + n)) = Host.addrOf (k + a)
  | 0, _, _ => rfl
  | n + 1, a, h => by
    simp only [skips, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have e := addr_skips hp n (a + 1) h2
    rw [show a + (n + 1) = a + 1 + n by omega, e]
    split at h1
    · next l hl => exact ProverAsm.Runtime.addrOf_label (hp.1.getElem?_of hl rfl)
    · cases h1

private theorem addr_leads (hp : Placed code k) {i j : Nat} (h : leadsTo code (i + 1) j = true) : Host.addrOf (k + i + 1) = Host.addrOf (k + j) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have e := addr_skips hp _ _ h2
  rw [Nat.add_sub_cancel' (of_decide_eq_true h1), ← Nat.add_assoc] at e
  exact e.symm

private theorem label_target (hp : Placed code k) {l : Label} {j : Nat} (h : target code l j = true) : Kraken.label! l = Host.addrOf (k + j) := by
  obtain ⟨n, -, h⟩ := List.any_eq_true.mp h
  obtain ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
  have e := addr_skips hp _ _ h3
  rw [Nat.sub_add_cancel (of_decide_eq_true h1)] at e
  split at h2
  · next l' hl =>
    obtain rfl := eq_of_beq h2
    exact (hp.label hl).trans e.symm
  · cases h2

/-- One instruction of the way is one machine step. -/
private theorem opAt_step1 (hp : Placed code k) (hwf : env.WFRo) {i : Nat} {S : SState} {q : SState × Exit} (h : opAt code i S = some q)
    (hret : ∀ l, q.2 = .call l → env.ret = (Host.addrOf (k + i + 1)).toBitVec) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) :
    Host.step st fun st' ↦ Match env q.1 st'.data ∧ PcOk env q.2 (Host.addrOf (k + i + 1)) st' := by
  unfold opAt at h
  split at h
  · rename_i op hi
    have hdp : [Kraken.Directive.instr (.regular .W64 _ op)].IsInfixAt Host.prog (k + i) :=
      List.isInfixAt_iff_getElem?.mpr fun j hj ↦ by
        obtain rfl : j = 0 := by simpa using hj
        exact hp.1.getElem?_of hi rfl
    obtain ⟨d, pc⟩ := st
    obtain rfl : pc = _ := hpc
    exact stepOp_step1 hdp hwf hm h hret
  · cases h

omit [Host] in
/-- The first step of a way of two or more instructions: how it leads to the next one, and the rest of the way. -/
private theorem wayTo_cons {i j : Nat} {w : List Nat} {S : SState} {r : SState × Exit × Nat × List (SBool × Bool)} (h : wayTo code (i :: j :: w) S = some r) :
    ∃ S1 x cs, opAt code i S = some (S1, x) ∧ wayTo code (j :: w) S1 = some (r.1, r.2.1, r.2.2.1, cs) ∧ (∀ c ∈ cs, c ∈ r.2.2.2) ∧
      ((x = .fall ∧ leadsTo code (i + 1) j = true) ∨ (∃ l, x = .jump l ∧ target code l j = true) ∨ (∃ c l, x = .cond c l ∧ target code l j = true ∧ (c, true) ∈ r.2.2.2) ∨
        ∃ c l, x = .cond c l ∧ leadsTo code (i + 1) j = true ∧ (c, false) ∈ r.2.2.2) := by
  rw [wayTo] at h
  split at h
  · next S1 ho =>
    split at h
    · next hl => exact ⟨S1, _, r.2.2.2, ho, h, fun _ h ↦ h, .inl ⟨rfl, hl⟩⟩
    · cases h
  · next S1 l ho =>
    split at h
    · next hl => exact ⟨S1, _, r.2.2.2, ho, h, fun _ h ↦ h, .inr (.inl ⟨l, rfl, hl⟩)⟩
    · cases h
  · next S1 c l ho =>
    split at h
    · next hl =>
      obtain ⟨r1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨S1, _, r1.2.2.2, ho, h1, fun _ h ↦ List.mem_cons_of_mem _ h, .inr (.inr (.inl ⟨c, l, rfl, hl, List.mem_cons_self⟩))⟩
    · split at h
      · next hl =>
        obtain ⟨r1, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨S1, _, r1.2.2.2, ho, h1, fun _ h ↦ List.mem_cons_of_mem _ h, .inr (.inr (.inr ⟨c, l, rfl, hl, List.mem_cons_self⟩))⟩
      · cases h
  · cases h

/-- One instruction, then the rest. -/
private theorem go_on (hp : Placed code k) (hwf : env.WFRo) {On : Int64 → Prop} {Q : MachineState → Prop} {i : Nat} {a : Int64} {S S1 : SState} {x : Exit} (ho : opAt code i S = some (S1, x))
    (hx : ∀ l, x ≠ .call l) {st : MachineState} (hi : On st.pc) (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data)
    (hn : ∀ s, PcOk env x (Host.addrOf (k + i + 1)) s → s.pc = a) (hg : ∀ s : MachineState, s.pc = a → Match env S1 s.data → stepOn On s (Eventually (stepOn On) Q)) :
    stepOn On st (Eventually (stepOn On) Q) :=
  ⟨hi, step1_mono (opAt_step1 hp hwf ho (fun l h ↦ absurd h (hx l)) hpc hm) fun s h ↦ .step _ _ (hg s (hn s h.2) h.1) fun _ h ↦ h⟩

/-- **The machine goes the way `w`**, if the conditions of its jumps have the values that the way needs: each state before the end is at an instruction of `w`. -/
theorem way_ok (hp : Placed code k) (hwf : env.WFRo) {On : Int64 → Prop} (w : List Nat) : ∀ (S : SState) (r : SState × Exit × Nat × List (SBool × Bool)), wayTo code w S = some r →
    (∀ l, r.2.1 = .call l → env.ret = (Host.addrOf (k + r.2.2.1 + 1)).toBitVec) → (∀ c ∈ r.2.2.2, c.1.eval env = c.2) → (∀ d ∈ w, On (Host.addrOf (k + d))) →
    ∀ st : MachineState, (∀ d, w.head? = some d → st.pc = Host.addrOf (k + d)) → Match env S st.data →
      stepOn On st (Eventually (stepOn On) fun st' ↦ Match env r.1 st'.data ∧ PcOk env r.2.1 (Host.addrOf (k + r.2.2.1 + 1)) st') := by
  induction w with
  | nil =>
    intro _ _ h
    cases h
  | cons i w ih =>
    intro S r h hret hcs hOn st hd hm
    have hpc := hd i rfl
    have hi : On st.pc := by
      rw [hpc]
      exact hOn i List.mem_cons_self
    cases w with
    | nil =>
      rw [wayTo] at h
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hi, step1_mono (opAt_step1 hp hwf hq hret hpc hm) fun _ h ↦ .done _ h⟩
    | cons j w =>
      obtain ⟨S1, x, cs, ho, h1, h2, h3⟩ := wayTo_cons h
      have hg : ∀ s : MachineState, s.pc = Host.addrOf (k + j) → Match env S1 s.data → stepOn On s (Eventually (stepOn On) fun st' ↦ Match env r.1 st'.data ∧ PcOk env r.2.1 (Host.addrOf (k + r.2.2.1 + 1)) st') :=
        fun s hs hm1 ↦ ih S1 _ h1 hret (fun c hc ↦ hcs c (h2 c hc)) (fun d hd ↦ hOn d (List.mem_cons_of_mem _ hd)) s (fun d hd ↦ by
          obtain rfl : j = d := Option.some.inj hd
          exact hs) hm1
      rcases h3 with ⟨rfl, hl⟩ | ⟨l, rfl, hl⟩ | ⟨c, l, rfl, hl, hc⟩ | ⟨c, l, rfl, hl, hc⟩
      · exact go_on hp hwf ho (fun _ h ↦ Exit.noConfusion h) hi hpc hm (fun s (h : s.pc = _) ↦ h.trans (addr_leads hp hl)) hg
      · exact go_on hp hwf ho (fun _ h ↦ Exit.noConfusion h) hi hpc hm (fun s (h : s.pc = _) ↦ h.trans (label_target hp hl)) hg
      · have hc : c.eval env = true := hcs _ hc
        refine go_on hp hwf ho (fun _ h ↦ Exit.noConfusion h) hi hpc hm (fun s h ↦ ?_) hg
        simp only [PcOk, hc, ite_true] at h
        exact h.trans (label_target hp hl)
      · have hc : c.eval env = false := hcs _ hc
        refine go_on hp hwf ho (fun _ h ↦ Exit.noConfusion h) hi hpc hm (fun s h ↦ ?_) hg
        simp only [PcOk, hc, Bool.false_eq_true, ite_false] at h
        exact h.trans (addr_leads hp hl)

open ProverAsm.Runtime.X64.StopSite (siteEnv)

/-- **`stopS` describes each state with 8 bytes of memory below RSP.** -/
theorem site_env {d : MachineData} (h8 : 8 ≤ (rspOf d).toNat) (hmap : Mapped d.dmem (rspOf d - 8#64) 8) (ret : BitVec 64) : (siteEnv d ret).WFRo ∧ Match (siteEnv d ret) stopS d := by
  have hlo : (rspOf d - 8#64).toNat = (rspOf d).toNat - 8 := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (siteEnv d ret).regions[r]? = some (b, n) → r = 0 ∧ b = rspOf d - 8#64 ∧ n = 8 := by
    intro r b n hr
    match r, hr with
    | 0, hr =>
      simp only [siteEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨rfl, hr.1.symm, hr.2.symm⟩
  refine ⟨⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' _ hne hr hr' ↦ ?_⟩, ?_⟩
  · obtain ⟨-, rfl, rfl⟩ := hreg r b n hr
    have := (rspOf d).isLt
    omega
  · obtain ⟨-, rfl, rfl⟩ := hreg r b n hr
    exact hmap i hi
  · exact absurd ((hreg r b n hr).1.trans (hreg r' b' n' hr').1.symm) hne
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf d = (rspOf d - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.stepOn.along
#guard_axioms ProverX64V3Clmul.DispKit.way_ok
#guard_axioms ProverX64V3Clmul.DispKit.site_env
