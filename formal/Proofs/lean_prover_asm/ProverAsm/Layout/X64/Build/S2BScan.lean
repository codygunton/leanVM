module

public import ProverAsm.Layout.X64.Build.S2BPl

/-!
# `split_stack` (S2), its placements' scan: the kit

From `c829` the scan reads the layout's `210` placements (ghost 171, `g 40` the start's pointer) and pushes `(i, p)`
for each `Some p` onto the pairs' `Vec` (ghosts 166 to 168). The placements' bytes are the start's at every cut
(`plAt_now`, `Quiet`), so a leaf's test of placement `k`'s tag word reads
the model's `pl[k]` (`tag_eval`, `plWord_eval`).

- `σIs_gOf`: an edge's ghosts from a leaf `σIs` checks;
- `walkStepB`: a walk whose every leaf `walkOkBG` checks;
- `plAt_now`: the placements at a cut of the placements;
- `start_g41`, `at2_c829P`: the placements' count `210`, `c829` as `c829P`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Contract.Bus.Callees (OptPlacementAt)
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution
open LeanVM.Protocol.Verifier (Placement)

set_option Elab.async false

@[expose] public section

/-! ## A leaf's ghosts -/

theorem lookup_mem {α : Type} {σ : List (Nat × α)} {j : Nat} {s : α} (h : σ.lookup j = some s) : (j, s) ∈ σ := by
  induction σ with
  | nil => cases h
  | cons q σ ih =>
    simp only [List.lookup] at h
    split at h
    · rename_i he
      cases h
      rw [show j = q.1 from beq_iff_eq.mp he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_ne_none {α : Type} {l : List (Nat × α)} {q : Nat × α} (hq : q ∈ l) : l.lookup q.1 ≠ none := by
  induction l with
  | nil => cases hq
  | cons x l ih =>
    simp only [List.lookup]
    split
    · exact fun h => by cases h
    · rename_i hne
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [beq_self_eq_true] at hne
        cases hne
      · exact ih hq

section
variable [Kraken.Labels]

/-- **The ghosts `σIs σ l` gives**: `l`'s entries, the others kept. -/
theorem σIs_gOf {σ l : List (Nat × Sym)} (h : σIs σ l = true) (env : Env) (j : Nat) :
    gOf σ env j = ((l.lookup j).getD (.var j)).eval env := by
  unfold σIs at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hl, hσ⟩ := h
  unfold gOf sv
  cases hj : l.lookup j with
  | some v =>
    have := hl _ (lookup_mem hj)
    rw [beq_iff_eq] at this
    rw [this]
  | none =>
    cases hs : σ.lookup j with
    | none => rfl
    | some s =>
      have := hσ _ (lookup_mem hs)
      rw [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with h1 | h1
      · obtain ⟨q, hq, hq1⟩ := List.any_eq_true.mp h1
        rw [beq_iff_eq] at hq1
        have := lookup_ne_none hq
        rw [hq1] at this
        exact absurd hj this
      · simp only at h1
        rw [h1]
        rfl

/-- An edge's ghosts below its new ones, from `n` on, are the source's. -/
theorem g_low (n : Nat) {σ l : List (Nat × Sym)} {env : Env} (hσ : σIs σ l = true) (hl : (l.all fun q => decide
    (n ≤ q.1)) = true) :
    ∀ j < n, gOf σ env j = env.vars j := fun j hj => by
  rw [σIs_gOf hσ env j]
  cases hq : l.lookup j with
  | none => rfl
  | some v =>
    have := of_decide_eq_true (List.all_eq_true.mp hl _ (lookup_mem hq))
    exact absurd this (by show ¬ n ≤ j; omega)

omit [Kraken.Labels] in
theorem ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (BitVec.ofNat 64 x).ult
    (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- `σIs σ []`: the ghosts kept. -/
theorem σIs_nil {σ : List (Nat × Sym)} (h : σIs σ [] = true) (env : Env) : gOf σ env = env.vars :=
  funext fun j => σIs_gOf h env j

end

/-! ## A walk -/

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {rel
    : Option (BitVec 64 → Prop)}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A walk of the placements** whose leaves pass `leafOkB` and `f` (`walkOkBG`). -/
theorem walkStepB (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hA : At2 k m0 8 Out H A P g st rel) {tgt : Nat → Option EdgeB}
    {f : Leaf → Bool} (hw : walkOkBG A tgt f = true) {Q : MachineState → Prop}
    (cont : ∀ lf, leafOkB A tgt (limS2 A) lf = true → f lf = true → ∀ st',
      lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) Q st')
    (hi : A.i ∉ (fenceB).B := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) Q st :=
  At2.walkOk (hp.walkFrom hi) hA (walkOkBG_leaves hw) (fun _ hl => leafOkB_ret (Bool.and_eq_true _ _ |>.mp hl).1)
    fun lf hl => cont lf (Bool.and_eq_true _ _ |>.mp hl).1 (Bool.and_eq_true _ _ |>.mp hl).2

/-- **A leaf at a failed allocation's call** (`failLf`) that `leafOkB` accepts: the run comes to `handle_error`
(`FailStop`). -/
theorem fail_leafB_raw (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs[0]? = some (17, 2896)) {tgt : Nat → Option EdgeB}
    {lim : List (Nat × Nat × Nat)} {lf : Leaf} (hl : leafOkB A tgt lim lf = true) (hf : failLf lf = true)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 lf.stop) : Eventually (step1 Host.exe) FailStop st1 := by
  obtain ⟨d, hd, hc⟩ := failLf_at hf
  rcases leafOkB_cases hl with ⟨i, hs, -, hrsp⟩ | ⟨i, e, hs, hi, -⟩ | ⟨l, e, hs, -⟩
  · rw [hs] at hpc
    exact fail_leaf_rawB hp hA hrs hm hrsp hf hs hpc
  · rw [hd] at hs
    cases hs
    rw [hc] at hi
    cases hi
  · rw [hd] at hs
    rcases hs with hs | hs <;> cases hs

/-- **A leaf at a failed allocation's call** (`failLf`) that `leafOkB` accepts: the run is in `Stp`. -/
theorem fail_leafB (a : BuildArgs) {Stp : MachineState → Prop} [StopOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (hA : At2 k m0 8 Out H A P g st rel) (hrs : A.rs[0]? = some (17, 2896)) {tgt : Nat → Option EdgeB}
    {lim : List (Nat × Nat × Nat)} {lf : Leaf} (hl : leafOkB A tgt lim lf = true) (hf : failLf lf = true)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 lf.stop) : Eventually (step1 Host.exe) Stp st1 :=
  (fail_leafB_raw hp hA hrs hl hf hm hpc).mono fun s h => StopOk.fail (a := a) s h

end

/-! ## A walk's edge -/

/-- **A walk to one edge** (`edgeTo A tgt lf i l n`, `tgt i` the edge `e`): its parts. -/
theorem edge_parts {A : Cut2} {tgt : Nat → Option EdgeB} {lf : Leaf} {i : Nat} {e : EdgeB} {l : List (Nat × Sym)}
    {n : Nat} (htgt : tgt i = some e) (hl : leafOkB A tgt (limS2 A) lf = true)
    (hE : edgeTo A tgt lf i l n = true) (hst : stopSites.contains i = false) :
    lf.stop = .at i ∧ σIs (σB e lf.S) l = true ∧ pB (σB e lf.S) [] A e.B = n ∧
      edgeOk2 (σB e lf.S) A e.B (pB (σB e lf.S) [] A e.B) lf.S (limS2 A) = true ∧
      (covL A (pB (σB e lf.S) [] A e.B) A.dirty).all (covered (σB e lf.S) [] A e.B) = true := by
  unfold edgeTo atI at hE
  simp only [Bool.and_eq_true, beq_iff_eq] at hE
  obtain ⟨⟨hs, hσ⟩, hpB⟩ := hE
  unfold σAt at hσ
  unfold pAt at hpB
  rw [hs] at hσ hpB
  simp only [htgt, Option.map_some, Option.getD_some] at hσ hpB
  rcases leafOkB_cases hl with ⟨i', hs', hi, -⟩ | ⟨i', e', hs', hi, he, hok, hcov⟩ | ⟨l', e', hs', -⟩
  · rw [hs] at hs'
    cases hs'
    rw [hst] at hi
    cases hi
  · rw [hs] at hs'
    cases hs'
    rw [htgt] at he
    cases he
    exact ⟨hs, hσ, hpB, hok, hcov⟩
  · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

/-- The writes of a walk whose leaf is an edge. -/
theorem edge_writes {A : Cut2} {tgt : Nat → Option EdgeB} {lf : Leaf} {i : Nat} {e : EdgeB} {l : List
    (Nat × Sym)} {n : Nat}
    (htgt : tgt i = some e) (hl : leafOkB A tgt (limS2 A) lf = true) (hE : edgeTo A tgt lf i l n = true)
        (hst : stopSites.contains i = false) :
    writesWithin lf.S (limS2 A) = true := writes_of_edgeOk2 (edge_parts htgt hl hE hst).2.2.2.1

/-! ## Addresses -/

theorem off_back (b : BitVec 64) {x y : Nat} (h : y ≤ x) : b + BitVec.ofNat 64 x - BitVec.ofNat 64 y = b + BitVec.ofNat
    64 (x - y) := by
  rw [← Nat.sub_add_cancel h, ← addr_add, BitVec.add_sub_cancel, Nat.sub_add_cancel h]

theorem ofNat_sub {x y : Nat} (h : y ≤ x) : BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  rw [← Nat.sub_add_cancel h, BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.sub_add_cancel h]

theorem ofNat_back {x y : Nat} (h : y ≤ x) (hy : y < 2 ^ 64) : BitVec.ofNat 64 x + BitVec.ofNat 64
    (2 ^ 64 - y) = BitVec.ofNat 64 (x - y) := by
  rw [← BitVec.ofNat_add, show x + (2 ^ 64 - y) = (x - y) + 2 ^ 64 by omega, BitVec.ofNat_add]
  simp

theorem ofNat_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : BitVec.ofNat 64 x = BitVec.ofNat 64 y ↔ x = y :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this, fun h => by rw [h]⟩

/-! ## The placements at a cut -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {A : Cut2} {X : (Nat → BitVec 64) → RtState → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The placements at a cut of the placements**: the start's, at `g 40`. -/
theorem plAt_now (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 A X g st) : PlAt a m0 (g 40) a.layout.placements st.data.dmem :=
    by
  obtain ⟨⟨hB, -⟩, -, σ, P, -⟩ := id hA.p
  exact (start_pl h hB).keep fun q hq => (quiet_pl h hS8 hq).same P

end

/-! ## Reading a placement -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem off_off (b : BitVec 64) (x y : Nat) : off (off b x) y = off b (x + y) := by
  unfold off
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A `usize` word at `off b o` read by a leaf at region `r`'s offset `o`, `b` the region's base. -/
theorem load_usize {env : Env} {r o n : Nat} {b : BitVec 64} (hb : env.base r = b)
    (h : UsizeAt env.mem0 (off b o) n) : (Sym.load r o 8).eval env = BitVec.ofNat 64 n := by
  show env.load r o 8 = _
  rw [NativeRustcProverX64.Transcript.load_word (w := n.toUInt64) (by rw [hb]; exact h.2)]
  rfl

/-- **Placement `i`'s tag test** reads the model: placement `i` is `None`. -/
theorem tag_eval {env : Env} {a : BuildArgs} {m0 : MachineData} {pl : List (Option Placement)} {i : Nat}
    (hi : i < pl.length) (hpl : PlAt a m0 (env.base (rD + 2)) pl env.mem0) :
    (tagC i).eval env = pl[i].isNone := by
  have hp := hpl.2.2 i hi
  unfold tagC
  cases hq : pl[i] with
  | none =>
    rw [hq] at hp
    rw [SBool.eval, SBool.eval, Sym.eval, load_usize rfl hp]
    decide
  | some p =>
    rw [hq] at hp
    rw [SBool.eval, SBool.eval, Sym.eval, load_usize rfl hp.1]
    rfl

/-- **Placement `i`'s words** as a leaf reads them: its `variables` and `index`. -/
theorem plWord_eval {env : Env} {a : BuildArgs} {m0 : MachineData} {pl : List (Option Placement)} {i : Nat}
    (hi : i < pl.length) (hpl : PlAt a m0 (env.base (rD + 2)) pl env.mem0) {p : Placement} (hp : pl[i] = some p) :
    (Sym.load (rD + 2) (24 * i + 8) 8).eval env = BitVec.ofNat 64 p.variableCount ∧
      (Sym.load (rD + 2) (24 * i + 16) 8).eval env = BitVec.ofNat 64 p.index := by
  have h := hpl.2.2 i hi
  rw [hp] at h
  exact ⟨load_usize rfl (by rw [← off_off]; exact h.2.1), load_usize rfl (by rw [← off_off]; exact h.2.2)⟩

end

end

end ProverAsm.Layout.X64.Build
