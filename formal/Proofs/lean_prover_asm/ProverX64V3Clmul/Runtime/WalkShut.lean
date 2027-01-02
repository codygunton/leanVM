module

public import ProverX64V3Clmul.Runtime.BodyStep
public import ProverX64V3Clmul.Runtime.FirstArrival
import ProverAsm.Runtime.X64.HostStep
import ProverAsm.Heavy

/-!
# A walk does not pass a cut (x86-64)

The theorem of a stretch that ends at a place inside a function asks for the whole function (`Placed`). The host with data at this place has not the whole function, so the theorem can not be taken there as it stands. But the symbolic executor stops at each cut of its list. So what it found
on the function holds as well where the code at a cut is data:

- **`walk_agree`**: the executor finds the same leaves on two codes that differ at instructions at a cut only (`ShutAt`). No walk is computed again;
- **`walks_shut`**: so a walk of a placed function, from a place that is not at such an instruction, makes no step from an address of `Bad`, if each instruction of the function that is at such an address is at a cut of the walk. This is the premise `Walks` of the proofs that are written for
  any step relation;
- `walks_shut_more`: the same for a walk whose list of cuts has not this place, as the walk does not come there;
- `ShutAt.of_mem`, `ShutAt.of_label`: an instruction at a cut: the cut itself, or the instruction after the label that is the cut.

A call inside the stretch needs its contract at that host (`firstAt_of_hosts`): the callee is another function, and its code is there.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **Directive `c` is an instruction at a cut**: it is no label, and it is a cut or the directive before it is a cut and a label. -/
def ShutAt (cuts : List Nat) (code : List Directive) (c : Nat) : Prop :=
  (∀ l, code[c]? ≠ some (.label l)) ∧ (c ∈ cuts ∨ ∃ a l, c = a + 1 ∧ a ∈ cuts ∧ code[a]? = some (.label l))

/-- **A walk may start at directive `i`**: it is not in `C`, and if it is a label then the next directive is not in `C`, or is a cut itself. -/
def OpenAt (C : Nat → Prop) (cuts : List Nat) (code : List Directive) (i : Nat) : Prop := ¬ C i ∧ ∀ l, code[i]? = some (.label l) → C (i + 1) → i + 1 ∈ cuts

/-- **`code'` is `code` but at the directives `C`**, where neither is a label of `code'`. -/
structure AgreeOff (C : Nat → Prop) (code code' : List Directive) : Prop where
  length : code'.length = code.length
  same : ∀ j, ¬ C j → code'[j]? = code[j]?
  off : ∀ j, C j → ∀ l, code'[j]? ≠ some (.label l)

end

public section

section
variable {C : Nat → Prop} {code code' : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {i j : Nat}

theorem ShutAt.of_mem (h : ∀ l, code[j]? ≠ some (.label l)) (hj : j ∈ cuts) : ShutAt cuts code j := ⟨h, .inl hj⟩

theorem ShutAt.of_label {l : Label} (h : ∀ l, code[j + 1]? ≠ some (.label l)) (hj : j ∈ cuts) (hl : code[j]? = some (.label l)) : ShutAt cuts code (j + 1) := ⟨h, .inr ⟨j, l, rfl, hj, hl⟩⟩

private theorem drop_some {xs : List Directive} {d : Directive} (h : xs[i]? = some d) : xs.drop i = d :: xs.drop (i + 1) := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.drop_eq_getElem_cons hl

private theorem drop_none {xs : List Directive} (h : xs[i]? = none) : xs.drop i = [] := List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 h)

/-- The next directive, where it is no cut. -/
private theorem OpenAt.next (hC : ∀ c, C c → ShutAt cuts code c) (h : OpenAt C cuts code i) (hi : i + 1 ∉ cuts) : OpenAt C cuts code (i + 1) := by
  refine ⟨fun hc ↦ ?_, fun _ _ hc ↦ ?_⟩
  · rcases (hC _ hc).2 with h1 | ⟨a, l, e, h1, h2⟩
    · exact hi h1
    · obtain rfl : i = a := Nat.succ.inj e
      exact hi (h.2 l h2 hc)
  · rcases (hC _ hc).2 with h1 | ⟨a, l, e, h1, h2⟩
    · exact h1
    · obtain rfl : i + 1 = a := Nat.succ.inj e
      exact absurd h1 hi

/-- A label, where it is no cut. -/
private theorem OpenAt.label (hC : ∀ c, C c → ShutAt cuts code c) {l : Label} (hl : code[j]? = some (.label l)) (hj : j ∉ cuts) : OpenAt C cuts code j := by
  refine ⟨fun hc ↦ (hC _ hc).1 l hl, fun _ _ hc ↦ ?_⟩
  rcases (hC _ hc).2 with h1 | ⟨a, _, e, h1, _⟩
  · exact h1
  · obtain rfl : j = a := Nat.succ.inj e
    exact absurd h1 hj

private theorem AgreeOff.label (hA : AgreeOff C code code') (hC : ∀ c, C c → ShutAt cuts code c) (l : Label) (j : Nat) : code'[j]? = some (.label l) ↔ code[j]? = some (.label l) := by
  by_cases h : C j
  · exact ⟨fun h' ↦ absurd h' (hA.off j h l), fun h' ↦ absurd h' ((hC j h).1 l)⟩
  · rw [hA.same j h]

private theorem AgreeOff.find (hA : AgreeOff C code code') (hC : ∀ c, C c → ShutAt cuts code c) (l : Label) : code'.findIdx? (· = .label l) = code.findIdx? (· = .label l) := by
  have e : code'.map (fun d ↦ decide (d = .label l)) = code.map fun d ↦ decide (d = .label l) := by
    refine List.ext_getElem? fun j ↦ ?_
    rw [List.getElem?_map, List.getElem?_map]
    have h := hA.label hC l j
    have hn : code'[j]? = none ↔ code[j]? = none := by rw [List.getElem?_eq_none_iff, List.getElem?_eq_none_iff, hA.length]
    cases h1 : code'[j]? with
    | none => rw [hn.1 h1]
    | some d =>
      cases h2 : code[j]? with
      | none => rw [hn.2 h2] at h1; cases h1
      | some d' =>
        rw [h1, h2, Option.some.injEq, Option.some.injEq] at h
        simp only [Option.map_some, decide_eq_decide.2 h]
  have h1 := List.findIdx?_map (f := fun d : Directive ↦ decide (d = .label l)) (p := id) (l := code')
  have h2 := List.findIdx?_map (f := fun d : Directive ↦ decide (d = .label l)) (p := id) (l := code)
  rw [e] at h1
  exact h1.symm.trans h2

/-- **The executor finds the same leaves on two codes that differ at instructions at a cut only.** -/
theorem walk_agree (hA : AgreeOff C code code') (hC : ∀ c, C c → ShutAt cuts code c) : ∀ (fuel : Nat) (cs : List (SBool × Bool)) (i : Nat) (S : SState), OpenAt C cuts code i →
    walk code' jt cuts fuel cs i (code'.drop i) S = walk code jt cuts fuel cs i (code.drop i) S := by
  intro fuel
  induction fuel with
  | zero => exact fun _ _ _ _ ↦ rfl
  | succ fuel ih =>
    intro cs i S hi
    have hs := hA.same i hi.1
    cases hd : code[i]? with
    | none => rw [drop_none hd, drop_none (hs.trans hd)]; rfl
    | some d =>
      have go : ∀ (j : Nat), (j ∉ cuts → OpenAt C cuts code j) → ∀ cs S, goOn cuts (walk code' jt cuts fuel) cs j (code'.drop j) S = goOn cuts (walk code jt cuts fuel) cs j (code.drop j) S := fun j hj cs S ↦ by
        unfold goOn
        split
        · rfl
        · next h => exact ih cs j S (hj fun hm ↦ h (List.contains_iff_mem.2 hm))
      have next := go (i + 1) (hi.next hC)
      have jump : ∀ {l : Label} {j : Nat}, code[j]? = some (.label l) → ∀ cs S, goOn cuts (walk code' jt cuts fuel) cs j (code'.drop j) S = goOn cuts (walk code jt cuts fuel) cs j (code.drop j) S :=
        fun {l j} hl ↦ go j (.label hC hl)
      have at_ : ∀ (xs : List Directive) (j : Nat), (if i + 1 ≤ j then dropN (j - (i + 1)) (xs.drop (i + 1)) else dropN j xs) = xs.drop j := fun xs j ↦ by
        split
        · rw [dropN_eq, List.drop_drop]
          congr 1
          omega
        · rw [dropN_eq]
      have jumps : ∀ cs (l : Label) S, goTo code' jt cuts (walk code' jt cuts fuel) cs i (code'.drop (i + 1)) l S = goTo code jt cuts (walk code jt cuts fuel) cs i (code.drop (i + 1)) l S := fun cs l S ↦ by
        unfold goTo
        cases jt.lookup i with
        | none => rfl
        | some j =>
          dsimp only
          rw [at_, at_]
          by_cases hl : ∃ l', code[j]? = some (.label l')
          · obtain ⟨l', hl⟩ := hl
            have hg := jump hl cs S
            rw [drop_some hl, drop_some ((hA.label hC l' j).2 hl)] at hg ⊢
            dsimp only
            rw [hg]
          · have none_ : ∀ (xs : List Directive) (r : List Directive → Option (List Leaf)), (¬ ∃ l', xs[j]? = some (.label l')) → (match xs.drop j with | .label l' :: rest => if l' = l then r (.label l' :: rest) else none | _ => none) = none := fun xs r h ↦ by
              split
              · next l' rest e => exact absurd ⟨l', by rw [← List.head?_drop, e]; rfl⟩ h
              · rfl
            exact (none_ code' (fun ds ↦ goOn cuts (walk code' jt cuts fuel) cs j ds S) fun ⟨l', h⟩ ↦ hl ⟨l', (hA.label hC l' j).1 h⟩).trans (none_ code (fun ds ↦ goOn cuts (walk code jt cuts fuel) cs j ds S) hl).symm
      have fork : ∀ (t : Sym) S (ls : List Label) cs, jmpFork code' cuts (walk code' jt cuts fuel) t S cs ls = jmpFork code cuts (walk code jt cuts fuel) t S cs ls := fun t S ls ↦ by
        induction ls with
        | nil => exact fun _ ↦ rfl
        | cons l ls ihl =>
          intro cs
          simp only [jmpFork, hA.find hC l]
          split
          · next j _ =>
            by_cases hl : code[j]? = some (.label l)
            · rw [ite_eq_left hl, ite_eq_left ((hA.label hC l j).2 hl), jump hl, ihl]
            · rw [ite_eq_right hl, ite_eq_right fun h ↦ hl ((hA.label hC l j).1 h), ihl]
          · exact ihl cs
      rw [drop_some hd, drop_some (hs.trans hd)]
      simp only [walk, next, jumps, fork]

end

section
variable [H : Host] {Bad : Int64 → Prop} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **The instructions of the function at an address of `Bad`.** -/
@[expose] def BadIn (Bad : Int64 → Prop) (code : List Directive) (k c : Nat) : Prop := c < code.length ∧ 0 < Host.layout.size (k + c) ∧ Bad (Host.addrOf (k + c))

/-- The function with data at `Bad`. -/
private noncomputable def shutCode (Bad : Int64 → Prop) (code : List Directive) (k : Nat) : List Directive := code.mapIdx fun j d ↦ maskAt (AtBad Bad) (Host.layout.size (k + j)) (k + j) d

private theorem shut_get (j : Nat) : (shutCode Bad code k)[j]? = code[j]?.map (maskAt (AtBad Bad) (Host.layout.size (k + j)) (k + j)) := by
  unfold shutCode
  rw [List.getElem?_mapIdx]

private theorem shut_agree : AgreeOff (BadIn Bad code k) code (shutCode Bad code k) where
  length := List.length_mapIdx
  same j hj := by
    rw [shut_get]
    cases hd : code[j]? with
    | none => rfl
    | some d =>
      have hl := (List.getElem?_eq_some_iff.1 hd).1
      rw [Option.map_some]
      unfold maskAt
      rw [ite_eq_right fun h ↦ hj ⟨hl, h.2, h.1⟩]
  off j hj l h := by
    rw [shut_get, List.getElem?_eq_getElem hj.1, Option.map_some] at h
    unfold maskAt at h
    rw [ite_eq_left ⟨hj.2.2, hj.2.1⟩] at h
    cases h

private theorem size_label {i : Nat} {l : Label} (h : Host.prog[i]? = some (.label l)) : Host.layout.size i = 0 := by simp [Kraken.Layout.size, h]

/-- It is placed at the host with data at `Bad`. -/
private theorem shut_placed (hp : Placed code k) : @Placed (H.mask (AtBad Bad)) (shutCode Bad code k) k := by
  have hlen : (shutCode Bad code k).length = code.length := List.length_mapIdx
  have get : ∀ j < code.length, Host.prog[k + j]? = code[j]? := fun j hj ↦ by rw [List.isInfixAt_iff_getElem?.1 hp.1 j hj, List.getElem?_eq_getElem hj]
  refine ⟨List.isInfixAt_iff_getElem?.2 fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [show (H.mask (AtBad Bad)).prog[k + j]? = _ from maskProg_getElem? (k + j), get j (hlen ▸ hj), ← shut_get, List.getElem?_eq_getElem hj]
  · have hj' : j < code.length := hlen ▸ hj
    have e := shut_get (Bad := Bad) (code := code) (k := k) j
    rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj', Option.map_some, Option.some.injEq] at e
    rw [e]
    unfold maskAt
    split
    · exact trivial
    · cases hd : code[j] with
      | label l =>
        -- a label of the function is placed by itself
        have h1 : Placed [Kraken.Directive.label l] (k + j) := by
          have h0 : Host.prog[k + j]? = some (.label l) := by rw [get j hj', List.getElem?_eq_getElem hj', hd]
          refine ⟨List.isInfixAt_iff_getElem?.2 fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
          · exact h0
          · have h2 := hp.2 j hj'
            rw [hd] at h2
            exact h2
        exact (h1.mask (M := AtBad Bad) fun i hi hz ↦ by
          obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
          rw [size_label (List.isInfixAt_iff_getElem?.1 h1.1 0 hi)] at hz
          exact absurd hz (Nat.lt_irrefl 0)).2 0 Nat.one_pos
      | _ => exact trivial

/-- `run_shut` in the host's thread, where no address of `Bad` is an entry of the library. -/
private theorem run_shut_tp (hL : ∀ a, Bad a → ¬ Host.library.entry a) (hp : Placed code k) (hC : ∀ c, BadIn Bad code k c → ShutAt cuts code c) {i : Nat} (hi : OpenAt (BadIn Bad code k) cuts code i) {env : Env} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hb : st.data.fsBase = Host.tp) (hm : Match env S st.data) : FirstAt Bad (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st') st := by
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = _ := hpc
  have hw' : run (shutCode Bad code k) jt cuts i S = some lv := by
    unfold run at hw ⊢
    rw [dropN_eq] at hw ⊢
    exact (walk_agree shut_agree hC _ _ i S hi).trans hw
  have h := @run_reaches (H.mask (AtBad Bad)) env (shutCode Bad code k) k jt cuts (shut_placed hp) i S lv _ hw' hwf (fun lf hlf ↦ by
    have h := hret lf hlf
    cases hs : lf.stop with
    | call l j => rw [hs] at h; simpa only [Stop.RetOk, hs, mask_addrOf] using h
    | callAt l j => rw [hs] at h; simpa only [Stop.RetOk, hs, mask_addrOf] using h
    | _ => trivial) d (by rw [mask_inst]; exact hm)
  rw [mask_addrOf] at h
  exact ((firstAt_iff hL hb).2 h).mono fun _ ⟨lf, hlf, hh⟩ ↦ ⟨lf, hlf, holds_mask.1 hh⟩

/-- A run of the program with no library beside it, in any thread, is one of the host: it calls no library. -/
theorem firstAt_of_alone {b : UInt64} {G : MachineState → Prop} {s : MachineState} (h : @FirstAt (H.bodyAt b) Bad G s) : FirstAt Bad G s :=
  eventually_beside (I := fun a ↦ ¬ Bad a.pc) (h.of_imp fun _ _ h ↦ ⟨h.1, (h.2.resolve_left fun h ↦ False.elim h.1).2⟩)

/-- **A walk that stops at each instruction of the function at an address of `Bad` makes no step from `Bad`.** `hC`: these instructions are at cuts of the walk. `hi`: it does not start at one. The leaves are those that the executor found on the whole function.
A walk calls no library, so it is taken at the host with none, in the thread of `st`. -/
theorem run_shut (hp : Placed code k) (hC : ∀ c, BadIn Bad code k c → ShutAt cuts code c) {i : Nat} (hi : OpenAt (BadIn Bad code k) cuts code i) {env : Env} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) : FirstAt Bad (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st') st :=
  firstAt_of_alone (b := st.data.fsBase) (@run_shut_tp (H.bodyAt st.data.fsBase) Bad code k jt cuts (fun _ _ h ↦ False.elim h) hp hC i hi env S lv hw hwf hret st hpc rfl hm)

/-- **The walks of a placed function make no step from `Bad`**, if its instructions there are at cuts of the walks, and the cut `A` is not at one. -/
theorem walks_shut (hp : Placed code k) (hC : ∀ c, BadIn Bad code k c → ShutAt cuts code c) {A : Cut2} (hi : OpenAt (BadIn Bad code k) cuts code A.i) : Walks (stepOn fun a ↦ ¬ Bad a) code k jt cuts A :=
  fun _ _ _ _ hw hwf hret hpc hm ↦ run_shut hp hC hi hw hwf hret hpc hm

/-- **The same for a walk whose cuts leave out the place**, if it finds the same leaves where it also stops there (`cuts'`). So it does not come there. `he` is a check of the kernel, as dear as the walk. -/
theorem walks_shut_more {cuts' : List Nat} (hp : Placed code k) (hC : ∀ c, BadIn Bad code k c → ShutAt cuts' code c) {A : Cut2} (hi : OpenAt (BadIn Bad code k) cuts' code A.i) (he : run code jt cuts' A.i A.S = run code jt cuts A.i A.S) :
    Walks (stepOn fun a ↦ ¬ Bad a) code k jt cuts A :=
  fun _ _ _ _ hw hwf hret hpc hm ↦ run_shut hp hC hi (he.trans hw) hwf hret hpc hm

/-- **An instruction of the function at the address of directive `c`** is directive `c`, if that is an instruction. -/
theorem badIn_one {c j : Nat} (hz : 0 < Host.layout.size (k + c)) (h : BadIn (· = Host.addrOf (k + c)) code k j) : j = c := Nat.add_left_cancel (addr_unique h.2.1 hz h.2.2)

end

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.walk_agree
#guard_axioms ProverX64V3Clmul.DispKit.run_shut
#guard_axioms ProverX64V3Clmul.DispKit.walks_shut
