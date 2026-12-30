module

public import Elf.X64.Sym.Cfg.At2Reach
public import ProverAsm.Runtime.X64.MaskedCall
public import ProverAsm.Runtime.X64.Leg
public import ProverX64V3Clmul.Runtime.Way
import ProverAsm.Heavy

/-!
# A function's own states in one execution, outside the call that it makes (x86-64)

A callee's contract says where a call ends, and not which addresses it runs through. So "the first arrival at an address" can be said of a function's own states: those that are not inside a call that the function makes.

- **`Own t On e a i n`**: from the place `i` to the place `n` of the execution `t`, each step is either from an address of `On`, or it is a whole call: from the entry `e` of a callee, with the return address `a`, to a state at `a` with RSP 8 above;
- **`Own.between`**: so each place from `i` on and before `n` is at an address of `On`, or it is inside such a call. If the address of `t n` is not in `On`, no place of the function's own before `n` is at it;
- `bodyStep On e a Stp`: the step relation for it: a machine step from an address of `On`, or a call as one step, which may end in `Stp` instead. **`along_body`**: what a run of such steps comes to, an execution comes to, with `Own`, or it comes to a state of `Stp`;
- `InBody k n`: the addresses of the instructions among the first `n` directives of a function placed at `k`; `not_inBody`: the address of a later directive is none of them. **`walks_body`**: a walk that the executor finds in these directives alone (`bodyOk`, a check
  of the kernel) is a run of such steps. It is made at the host where all other code is masked, so no premise on other code is needed.

**Not said**: anything of the states inside a call. A callee may pass each address, also one of our own. Nor that the return is the callee's first one: a contract says that the call comes to a return where its postcondition holds, and an earlier return, with own states after it, is not excluded.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **The state `s'` is at the return address of the state `s`, with RSP 8 above**: `s` is at a callee's entry, and `s'` after its return. -/
def Back [Kraken.Labels] (s s' : MachineState) : Prop := s'.pc = retOf s.data ∧ rspOf s'.data = rspOf s.data + 8#64

/-- **From the place `i` to the place `n` of the execution `t`, outside the calls of `e` with return address `a` each state is at an address of `On`.** -/
inductive Own [Kraken.Labels] (t : Nat → MachineState) (On : Int64 → Prop) (e a : Int64) : Nat → Nat → Prop
  | refl (n : Nat) : Own t On e a n n
  /-- One machine step from an address of `On`. -/
  | step {i n : Nat} : On (t i).pc → Own t On e a (i + 1) n → Own t On e a i n
  /-- From the entry `e` of a callee to a return of it to `a`. -/
  | call {i j n : Nat} : i < j → (t i).pc = e → retOf (t i).data = a → Back (t i) (t j) → Own t On e a j n → Own t On e a i n

/-- **A step from an address of `On`, or a whole call of `e` with return address `a`.** The call may end in `Stp` instead. -/
def bodyStep [Host] (On : Int64 → Prop) (e a : Int64) (Stp : MachineState → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  stepOn On s P ∨ (s.pc = e ∧ retOf s.data = a) ∧ ∃ Q, Eventually (step1 Host.exe) Q s ∧ ∀ q, Q q → (Back s q ∧ P q) ∨ Stp q

/-- **The addresses of the instructions among the first `n` directives** of a function placed at `k`. -/
def InBody [Host] (k n : Nat) (a : Int64) : Prop := ∃ j < n, 0 < Host.layout.size (k + j) ∧ a = Host.addrOf (k + j)

/-- All directives but the first `n` of a function placed at `k`. -/
def OffBody (k n : Nat) (i : Nat) : Prop := ¬ ∃ j < n, i = k + j

noncomputable instance (k n : Nat) : DecidablePred (OffBody k n) := fun _ ↦ Classical.propDecidable _

/-- A leaf that jumps out of the first directives of `code`, as the leaf of `code` that stops at the label's directive. -/
def _root_.NativeRustcX64.Sym.Leaf.back (code : List Directive) (lf : Leaf) : Leaf :=
  match lf.stop with
  | .out l => match code.findIdx? (· = .label l) with
    | some j => { lf with stop := .at j }
    | none => lf
  | _ => lf

/-- **The walk of `code` from the cut `A` stays in the first `n` directives**: each leaf of the walk of these alone is a leaf of `code`'s, or it jumps out of them on a condition of `out`. -/
def bodyOk (code : List Directive) (n : Nat) (jt : List (Nat × Nat)) (cuts : List Nat) (A : Cut2) (out : List (SBool × Bool)) : Bool :=
  match run (code.take n) (jumpTable (code.take n)) cuts A.i A.S, run code jt cuts A.i A.S with
  | some lv', some lv => (lv'.map (·.back code)).all fun lf ↦ lv.contains lf || (lf.conds.any (out.contains ·) && match lf.stop with | .at _ => true | .out _ => true | _ => false)
  | _, _ => false

end

public section

section
variable [Kraken.Labels] {t : Nat → MachineState} {On : Int64 → Prop} {e a : Int64} {i j n m : Nat}

theorem Own.le (h : Own t On e a i n) : i ≤ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ _ ih => omega
  | call _ _ _ _ _ ih => omega

/-- **A place before the end** is at an address of `On`, or between the entry of a call, at or before it, and a return of this call to `a` after it. -/
theorem Own.between (h : Own t On e a i n) (h1 : i ≤ m) (h2 : m < n) : On (t m).pc ∨ ∃ c d, i ≤ c ∧ c ≤ m ∧ m < d ∧ d ≤ n ∧ (t c).pc = e ∧ retOf (t c).data = a ∧ Back (t c) (t d) := by
  induction h with
  | refl => omega
  | @step i n h3 h4 ih =>
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact .inl h3
    · exact (ih h1 h2).imp_right fun ⟨c, d, k1, k2⟩ ↦ ⟨c, d, by omega, k2⟩
  | @call i j n h3 h0 h4 h5 h6 ih =>
    by_cases hm : m < j
    · exact .inr ⟨i, j, Nat.le_refl _, h1, hm, h6.le, h0, h4, h5⟩
    · exact (ih (by omega) h2).imp_right fun ⟨c, d, k1, k2⟩ ↦ ⟨c, d, by omega, k2⟩

end

section
variable [Host] {On : Int64 → Prop} {e a : Int64} {Stp : MachineState → Prop} {P : MachineState → Prop} {t : Nat → MachineState} {i : Nat} {s : MachineState}

private theorem back_ne {s s' : MachineState} (h : Back s s') : s' ≠ s := fun e ↦ by
  have h2 := h.2
  rw [e] at h2
  bv_omega

/-- **What a run of a function's own steps comes to, an execution comes to**, with `Own`; or it comes to a state of `Stp`. -/
theorem along_body (h : Eventually (bodyStep On e a Stp) P s) (ht : Trace t) (hi : t i = s) : ∃ n, i ≤ n ∧ ((P (t n) ∧ Own t On e a i n) ∨ Stp (t n)) := by
  induction h generalizing i with
  | done s h => exact ⟨i, Nat.le_refl _, .inl ⟨hi ▸ h, .refl _⟩⟩
  | step s mid hs _ ih =>
    subst hi
    rcases hs with ⟨hOn, hs⟩ | ⟨ha, Q, hQ, hq⟩
    · obtain ⟨-, h⟩ := (ht i).resolve_right fun h ↦ h.1 ⟨_, hs⟩
      obtain ⟨n, h1, h2⟩ := ih _ (h mid hs) rfl
      exact ⟨n, by omega, h2.imp_left fun h ↦ ⟨h.1, .step hOn h.2⟩⟩
    · obtain ⟨j, h1, h2⟩ := hQ.along_trace ht rfl
      rcases hq _ h2 with ⟨hb, hm⟩ | hb
      · obtain ⟨n, h3, h4⟩ := ih _ hm rfl
        have hne : i ≠ j := fun e ↦ back_ne hb (e ▸ rfl)
        exact ⟨n, by omega, h4.imp_left fun h ↦ ⟨h.1, .call (by omega) ha.1 ha.2 hb h.2⟩⟩
      · exact ⟨j, h1, .inr hb⟩

/-- **A call of `e` with return address `a` is one step** of the function that makes it. -/
theorem callsIn_body {T : MachineState → Prop} (hT : ∀ st, T st → Stp st) : CallsIn (bodyStep On e a Stp) e a T := fun _ hT' s P he ha h ↦
  .step _ (fun q ↦ q.pc = retOf s.data ∧ rspOf q.data = rspOf s.data + 8#64 ∧ P q) (.inr ⟨⟨he, ha⟩, _, h, fun q h ↦ h.imp (fun h ↦ ⟨⟨h.1, h.2.1⟩, h⟩) fun h ↦ hT q (hT' q h)⟩) fun _ h ↦ .done _ (.inl h)

/-- A directive with an instruction is at no address of a later directive. -/
private theorem addr_ne {a b : Nat} (hz : 0 < Host.layout.size a) (h : a < b) : Host.addrOf a ≠ Host.addrOf b := fun e ↦ by
  obtain ⟨d, ha⟩ : ∃ d, Host.prog[a]? = some d := by
    cases hd : Host.prog[a]? with
    | some d => exact ⟨d, rfl⟩
    | none => simp [Kraken.Layout.size, hd] at hz
  have hc : Host.exe.program[a]? = some {directive := d, size := Host.layout.size a} := by rw [Host.exe_getElem?, ha]; rfl
  have h1 := Host.sizeBefore_eq_of_addrOf_eq e
  have h2 := Host.exe.sizeBefore_mono (Nat.le_succ a)
  have h3 := Host.exe.sizeBefore_mono (Nat.succ_le_of_lt h)
  have h4 : Host.exe.sizeBefore (a + 1) = Host.exe.sizeBefore a := by simp only [Nat.succ_eq_add_one] at h2 h3; omega
  grind

/-- **The address of a later directive** is not that of an instruction among the first `n`. -/
theorem not_inBody {k n i : Nat} (h : n ≤ i) : ¬ InBody k n (Host.addrOf (k + i)) := fun ⟨_, hj, hz, e⟩ ↦ addr_ne hz (by omega) e.symm

end

/-- **The first directives of a placed function** are placed where it is. -/
theorem _root_.NativeRustcX64.Placed.take [Host] {F : List Directive} {k : Nat} (h : Placed F k) (n : Nat) : Placed (F.take n) k := by
  refine ⟨List.isInfixAt_iff_getElem?.2 fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [List.length_take] at hi
    rw [List.isInfixAt_iff_getElem?.1 h.1 i (by omega), List.getElem_take]
  · rw [List.length_take] at hj
    rw [List.getElem_take]
    exact h.2 j (by omega)

section
variable [H : Host] {On : Int64 → Prop} {e a : Int64} {Stp : MachineState → Prop} {env : Env} {code : List Directive} {k n i : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {S : SState} {lv lv' : List Leaf}

/-- A run at the host with all code but the first `n` directives at `k` masked is a run of steps from these directives. -/
theorem unmask_body {P : MachineState → Prop} {s : MachineState} (h : Eventually (step1 (@Host.exe (H.mask (OffBody k n)))) P s) : Eventually (stepOn (InBody k n)) P s := by
  refine (eventually_unmask h).of_imp fun s P ⟨hx, hs⟩ ↦ ⟨?_, hs⟩
  refine Classical.byContradiction fun hn ↦ hx fun a _ ha hz ⟨j, hj, e⟩ ↦ hn ⟨j, hj, e ▸ hz, ?_⟩
  rw [← ha, e]

private theorem holds_mask {M : Nat → Prop} [DecidablePred M] {lf : Leaf} {st : MachineState} : @Leaf.Holds (H.mask M) env k lf st ↔ lf.Holds env k st := by
  unfold Leaf.Holds
  rw [mask_inst]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  cases lf.stop with
  | call l i =>
    simp only [Stop.Ok, mask_addrOf]
    rw [mask_inst]
  | «at» i => simp only [Stop.Ok, mask_addrOf]
  | stuck i => simp only [Stop.Ok, mask_addrOf]
  | _ =>
    simp only [Stop.Ok, mask_addrOf]
    rw [mask_inst]

/-- **A walk within the first `n` directives of a placed function**, by steps from these directives: `hw` is the executor's walk on them alone. The leaves are those of the whole function (`Leaf.back`). -/
theorem run_body (hp : Placed code k) (hw : run (code.take n) jt cuts i S = some lv') (hb : lv'.map (·.back code) = lv) (hwf : env.WFRo) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) : Eventually (stepOn (InBody k n)) (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st') st := by
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := hpc
  have hp' : @Placed (H.mask (OffBody k n)) (code.take n) k := (hp.take n).mask fun j hj _ h ↦ h ⟨j, by rw [List.length_take] at hj; omega, rfl⟩
  have h := @run_reaches (H.mask (OffBody k n)) env (code.take n) k jt cuts hp' i S lv' _ hw hwf (fun lf hlf ↦ ?_) d (by rw [mask_inst]; exact hm)
  · rw [mask_addrOf] at h
    refine Eventually.monoR (unmask_body h) fun st' ⟨lf, hlf, hh⟩ ↦ ⟨lf.back code, hb ▸ List.mem_map_of_mem hlf, ?_⟩
    replace hh := holds_mask.1 hh
    unfold Leaf.back
    split
    · next l hl =>
      split
      · next j hj =>
        obtain ⟨hj1, hj2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hj
        refine ⟨hh.1, hh.2.1, ?_⟩
        have h3 := hh.2.2
        rw [hl] at h3
        exact (show st'.pc = Kraken.Labels.label! l from h3).trans (hp.label (List.getElem?_eq_getElem hj1 |>.trans (congrArg some (of_decide_eq_true hj2))))
      · exact hh
    · exact hh
  · have h1 := hret (lf.back code) (hb ▸ List.mem_map_of_mem hlf)
    unfold Leaf.back at h1
    cases hs : lf.stop with
    | call l j => rw [hs] at h1; simpa only [Stop.RetOk, hs, mask_addrOf] using h1
    | callAt l j => rw [hs] at h1; simpa only [Stop.RetOk, hs, mask_addrOf] using h1
    | _ => trivial

/-- **The walks of a placed function that stay in its first `n` directives**, by a function's own steps. `hC`: the environment excludes the conditions `out`, on which the walk leaves them. -/
theorem walks_body {A : Cut2} {out : List (SBool × Bool)} {C : Env → Prop} (h : bodyOk code n jt cuts A out = true) (hC : ∀ env, C env → ∀ c ∈ out, c.1.eval env ≠ c.2) (hOn : ∀ a, InBody k n a → On a) (hp : Placed code k) :
    WalksAt (bodyStep On e a Stp) C code k jt cuts A := fun env lv st hc hw hwf hret hpc hm ↦ by
  unfold bodyOk at h
  split at h
  · next lv' lv₀ h' h₀ =>
    obtain rfl := Option.some.inj (h₀.symm.trans hw)
    have key : ∀ lf ∈ lv'.map (·.back code), lf ∈ lv₀ ∨ (∃ c ∈ lf.conds, c ∈ out) ∧ lf.stop.RetOk env k := fun lf hlf ↦ by
      have h1 := List.all_eq_true.1 h lf hlf
      rw [Bool.or_eq_true, Bool.and_eq_true] at h1
      refine h1.imp (fun h ↦ by simpa using h) fun ⟨h1, h2⟩ ↦ ⟨by simpa using h1, ?_⟩
      revert h2
      cases lf.stop <;> simp [Stop.RetOk]
    refine Eventually.of_imp (fun _ _ h ↦ .inl ⟨hOn _ h.1, h.2⟩) (Eventually.monoR (run_body hp h' rfl hwf (fun lf hlf ↦ (key lf hlf).elim (hret lf) (·.2)) hpc hm) fun st' ⟨lf, hlf, hh⟩ ↦ (key lf hlf).elim (fun h ↦ ⟨lf, h, hh⟩) fun ⟨⟨c, h1, h2⟩, _⟩ ↦ ?_)
    exact absurd (mem_of_allOf hh.2.1 h1) (hC env hc c h2)
  · cases h

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.Own.between
#guard_axioms ProverX64V3Clmul.DispKit.along_body
#guard_axioms ProverX64V3Clmul.DispKit.run_body
