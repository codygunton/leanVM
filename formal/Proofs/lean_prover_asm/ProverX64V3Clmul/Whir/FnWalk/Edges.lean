module

public import ProverX64V3Clmul.Whir.FnWalk.Kit
public import ProverX64V3Clmul.Whir.ChunkWalk.Words

/-!
# A function's walk as a table of edges

- `Ed`: an edge of a cut: the conditions of its path, the directive that it ends at, and the check of the walk's state there. `okL`: each leaf of a walk is one
  of the edges, or its conditions are in `dead`: a panic's.
- `Ctx`: the code, the call and the constants that all steps of a proof share. `AtC`: the walk is at a cut.
- `Ctx.go`: a walk from a cut, one goal for each edge. `Ctx.to`: an edge's goal, by `FnWalk.step`. `loop`: a loop of `n` turns from its turn.
- `Has`: values of ghosts, as a list; `Has.gOf`: an edge that sets none of them keeps them.
- `WA`: words in memory. `word_keep`, `word_new`: a word after an edge that does not write it, or does.
-/

namespace ProverX64V3Clmul.Whir.FnWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_off noH gOf_low gOf_none leafAt leafAt_spec conds_mem load_word wordAt_of_bytes byte_of_word)

@[expose] public section

/-- **An edge**: a path's conditions, where it stops, and what its state has to pass. -/
structure Ed where
  cs : List (SBool × Bool)
  stp : Stop
  chk : SState → Bool

/-- The check of a walk's leaf. -/
def okL (dead : List (SBool × Bool)) (es : List Ed) (lf : Leaf) : Bool :=
  (es.any fun e ↦ lf.stop == e.stp && e.cs.all (fun c ↦ lf.conds.contains c) && e.chk lf.S) || (dead.any (fun c ↦ lf.conds.contains c) && match lf.stop with
    | .at _ | .stuck _ => true
    | _ => false)

/-- The edge from `A` to the cut `B`, which writes `lim` of `A`'s own regions, on a path with the conditions `cs`; `x`: what else its state passes. -/
def Ed.to (L : Lay) (A B : Cut2) (σ : List (Nat × Sym)) (cs : List (SBool × Bool) := []) (lim : List (Nat × Nat × Nat) := []) (x : SState → Bool := fun _ ↦ true) : Ed :=
  ⟨cs, .at B.i, fun S ↦ edge L σ A B S lim && x S⟩

/-- Both checks: the proof takes the one that it needs. -/
def Ed.and (a b : Ed) : Ed := ⟨a.cs, a.stp, fun S ↦ a.chk S && b.chk S⟩

/-- The value of the word `o` of region `r`, `n` bytes. -/
def lookW (r o n : Nat) : List Write → Option Sym
  | [] => none
  | w :: ws => if w.r == r && w.off == o && w.n == n then some w.v else lookW r o n ws
/-- The value of the ghost `j` of the cut `B`, as the walk's state `S` has it. -/
def grabOne (B : Cut2) (S : SState) (j : Nat) : Sym :=
  match B.regs.find? fun q ↦ q.2 == .var j with
  | some q => (S.reg q.1).getD (.var j)
  | none => match B.words.find? fun w ↦ w.v == .var j with
    | some w => ((lookW w.r w.off w.n S.mem).orElse fun _ ↦ lookW w.r w.off w.n S.known).getD (.var j)
    | none => .var j
def grab (B : Cut2) (js : List Nat) (S : SState) : List (Nat × Sym) := js.map fun j ↦ (j, grabOne B S j)
/-- An edge whose ghosts are read off the walk's state; `x`: what these have to pass. -/
def Ed.toG (L : Lay) (A B : Cut2) (js : List Nat) (τ : List (Nat × Sym)) (cs : List (SBool × Bool) := []) (lim : List (Nat × Nat × Nat) := [])
    (x : List (Nat × Sym) → Bool := fun _ ↦ true) : Ed := ⟨cs, .at B.i, fun S ↦ edge L (τ ++ grab B js S) A B S lim && x (grab B js S)⟩

/-- **What all steps of a proof share.** -/
structure Ctx [Host] (x : Fx) (L : Lay) (G : Nat → BitVec 64) (code : List Directive) (k : Nat) (tr : MachineState → (MachineState → Prop) → Prop) : Prop where
  hp : Placed code k
  hl : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P
  ok : Ok L.F x
  con : ConOk x L G

/-- **The walk is at the cut `A`**, with the facts `P`. -/
def AtC [Host] (x : Fx) (L : Lay) (G : Nat → BitVec 64) (k : Nat) (A : Cut2) (P : (Nat → BitVec 64) → DataMem → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st

/-- Values of ghosts. -/
def Has (l : List (Nat × BitVec 64)) (g : Nat → BitVec 64) : Prop := ∀ p ∈ l, g p.1 = p.2

/-- Memory holds the words `w` from `b`. -/
def WA (b : BitVec 64) (w : Nat → BitVec 64) (n : Nat) (d : DataMem) : Prop := ∀ i < n, WordAt d (b + BitVec.ofNat 64 (8 * i)) 8 (w i).toNat

/-- The words `o` to `o + n` of region `r` are `f`'s. -/
def stores (r o n : Nat) (f : Nat → Sym) (S : SState) : Bool :=
  (List.range n).all fun s ↦ (List.range 8).all fun b ↦ findWrite r (8 * (o + s) + b) S.mem == some (f s, b)

end

public section

/-! ## Ghosts -/

section
variable {l l' : List (Nat × BitVec 64)} {g : Nat → BitVec 64}

theorem Has.at (h : Has l g) {n : Nat} {v : BitVec 64} (hn : l.lookup n = some v) : g n = v := by
  induction l with
  | nil => cases hn
  | cons p l ih =>
    obtain ⟨m, u⟩ := p
    rw [List.lookup_cons] at hn
    by_cases e : n = m
    · subst e
      simp only [beq_self_eq_true] at hn
      exact (h (n, u) List.mem_cons_self).trans (Option.some.inj hn)
    · rw [show (n == m) = false by simpa using e] at hn
      exact ih (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)) hn

theorem Has.gOf [Kraken.Labels] (h : Has l g) {σ : List (Nat × Sym)} {env : Env} (he : env.vars = g) (hσ : (l.all fun p ↦ (σ.lookup p.1).isNone) = true) : Has l (gOf σ env) :=
  fun p hp ↦ by rw [gOf_none (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hσ p hp)), he]; exact h p hp

theorem Has.append (h : Has l g) (h' : Has l' g) : Has (l ++ l') g := fun p hp ↦ (List.mem_append.mp hp).elim (h p) (h' p)

theorem Has.left (h : Has (l ++ l') g) : Has l g := fun p hp ↦ h p (List.mem_append_left _ hp)

theorem Has.right (h : Has (l ++ l') g) : Has l' g := fun p hp ↦ h p (List.mem_append_right _ hp)

end

/-! ## Own regions -/

section
variable {x : Fx} {g : Nat → BitVec 64}

theorem own0 : OwnOk x [] g := ⟨by simp, .nil⟩

theorem own1 {j n : Nat} (h : Reg x.Own (g j) n) : OwnOk x [(j, n)] g :=
  ⟨fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact h, List.pairwise_singleton ..⟩

theorem own2 {j n j' n' : Nat} (h : Reg x.Own (g j) n) (h' : Reg x.Own (g j') n') (ha : Apart (g j) n (g j') n') : OwnOk x [(j, n), (j', n')] g :=
  ⟨fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h
    · exact h', List.pairwise_pair.mpr ha⟩

theorem rx1 {X : BitVec 64 → Prop} {j n : Nat} (h : Reg X (g j) n) : ∀ p ∈ [(j, n)], Reg X (g p.1) p.2 := fun p hp ↦ by
  rw [List.mem_singleton] at hp; subst hp; exact h

/-- A part of a range. -/
theorem regSub {X : BitVec 64 → Prop} {b : BitVec 64} {N o n : Nat} (hN : NoWrap b N) (ho : o + n ≤ N) (hn : 0 < n) (h : ∀ q, InRange b N q → X q) :
    Reg X (b + BitVec.ofNat 64 o) n := by
  have e : ∀ i < n, (b + BitVec.ofNat 64 (o + i)).toNat = b.toNat + (o + i) := fun i hi ↦ toNat_off hN (by omega)
  unfold NoWrap at hN
  refine ⟨?_, hn, fun i hi ↦ h _ ?_⟩
  · have := e 0 hn
    unfold NoWrap
    rw [show b + BitVec.ofNat 64 o = b + BitVec.ofNat 64 (o + 0) by rw [Nat.add_zero], this]; omega
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, Sym.inRange_iff hN, e i hi]
    omega

end

/-! ## The steps -/

section
variable [Host] {x : Fx} {L : Lay} {G : Nat → BitVec 64} {code : List Directive} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}
  {P P' : (Nat → BitVec 64) → DataMem → Prop} {st st' : MachineState} {A B : Cut2} {rxA ownA rx own : List (Nat × Nat)} {g : Nat → BitVec 64}

/-- **A walk from a cut, by its edges.** No path's condition in `dead` holds. -/
theorem Ctx.go (c : Ctx x L G code k tr) (hsA : Shape L rxA ownA A) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st)
    (hx : ∀ p ∈ rxA, Reg x.Fix (g p.1) p.2) (hw : OwnOk x ownA g) {jt : List (Nat × Nat)} {cuts : List Nat} {dead : List (SBool × Bool)} {es : List Ed}
    (hrun : leafAt (run code jt cuts A.i A.S) (okL dead es) = true) (hd : ∀ q ∈ dead, q.1.eval (A.envAt k g st.data) = !q.2)
    {R : MachineState → Prop}
    (hr : ∀ e ∈ es, e.stp.RetOk (A.envAt k g st.data) k)
    (he : ∀ e ∈ es, (∀ q ∈ e.cs, q.1.eval (A.envAt k g st.data) = q.2) → ∀ S st', Match (A.envAt k g st.data) S st'.data → e.chk S = true →
      e.stp.Ok (A.envAt k g st.data) k st' → Eventually tr R st') : Eventually tr R st := by
  have dd : ∀ lf : Leaf, CondsOk (A.envAt k g st.data) lf.conds → (dead.any fun c ↦ lf.conds.contains c) = true → False := fun lf hcs hk ↦ by
    obtain ⟨q, hq, hc⟩ := List.any_eq_true.mp hk
    have h1 := conds_mem hcs (c := q.1) (b := q.2) hc
    rw [hd q hq] at h1
    cases h2 : q.2 <;> rw [h2] at h1 <;> cases h1
  refine walkAt c.hl c.hp c.ok c.con hsA hA hx hw hrun (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_ <;> rw [okL, Bool.or_eq_true] at hk <;> rcases hk with hk | hk
  · obtain ⟨e, h1, h2⟩ := List.any_eq_true.mp hk
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    rw [h2.1.1]; exact hr e h1
  · rw [Bool.and_eq_true] at hk
    obtain ⟨-, hk⟩ := hk
    split at hk
    · rename_i i hs; rw [hs]; trivial
    · rename_i i hs; rw [hs]; trivial
    · cases hk
  · obtain ⟨e, h1, h2⟩ := List.any_eq_true.mp hk
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    obtain ⟨⟨h2, h3⟩, h4⟩ := h2
    exact he e h1 (fun q hq ↦ conds_mem hcs (c := q.1) (b := q.2) (List.all_eq_true.mp h3 q hq)) lf.S st' hm h4 (by rw [h2] at hpc; exact hpc)
  · rw [Bool.and_eq_true] at hk
    exact (dd lf hcs hk.1).elim

/-- **The goal of an edge to the cut `B`**, reached. -/
theorem Ctx.to (c : Ctx x L G code k tr) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) (hsA : Shape L rxA ownA A) (hoA : OwnOk x ownA g)
    (hsB : Shape L rx own B) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : edge L σ A B S lim = true) (hlim : ∀ r ∈ lim, ∀ b n, (A.regions g)[r.1]? = some (b, n) → r.2.2 ≤ n)
    (hx : ∀ p ∈ rx, Reg x.Fix (gOf σ (A.envAt k g st.data) p.1) p.2) (ho : OwnOk x own (gOf σ (A.envAt k g st.data)))
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hP : (∀ q, ¬ scratch x.m0 x.S q → ¬ InLim (A.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      P' (gOf σ (A.envAt k g st.data)) st'.data.dmem) : AtC x L G k B P' st' :=
  ⟨_, step c.ok c.con hA hsA hoA hsB hm hpc hok hlim hx ho hal hbd hP⟩

omit [Host] in
/-- **A loop of `n` turns.** -/
theorem loop {I : Nat → MachineState → Prop} {R : MachineState → Prop} {n : Nat}
    (turn : ∀ u < n, ∀ st, I u st → Eventually tr (fun st' ↦ (u + 1 = n ∧ R st') ∨ (u + 1 < n ∧ I (u + 1) st')) st) :
    ∀ u < n, ∀ st, I u st → Eventually tr R st := by
  suffices ∀ r u, u + r + 1 = n → ∀ st, I u st → Eventually tr R st from fun u hu ↦ this (n - u - 1) u (by omega)
  intro r
  induction r with
  | zero => exact fun u hu st h ↦ Eventually.bindR (turn u (by omega) st h) fun st1 h1 ↦ h1.elim (fun h ↦ .done _ h.2) fun h ↦ absurd h.1 (by omega)
  | succ r ih => exact fun u hu st h ↦ Eventually.bindR (turn u (by omega) st h) fun st1 h1 ↦ h1.elim (fun h ↦ absurd h.1 (by omega)) fun h ↦ ih (u + 1) (by omega) st1 h.2

/-- **The same state at a cut whose registers and words are written in another way**, with the bounds `bd`, which hold. -/
theorem rewrite (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) {regs : List (Reg64 × Sym)} {words : List Write} {al : List (Sym × Nat × Int)}
    {bd : List (Sym × Nat)} (hl : ∀ p ∈ A.labels, (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec)
    (hr : ∀ p ∈ regs, ∃ v, A.S.reg p.1 = some v ∧ v.eval (A.envAt k g st.data) = p.2.eval (A.envAt k g st.data))
    (hw : ∀ w ∈ words, ∃ v, (⟨w.r, w.off, w.n, v⟩ : Write) ∈ A.words ∧ v.eval (A.envAt k g st.data) = w.v.eval (A.envAt k g st.data))
    (ha : ∀ p ∈ al, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hb : ∀ p ∈ bd, (p.1.eval (A.envAt k g st.data)).toNat < p.2) :
    At2 k x.m0 L.F (x.Out L.F) noH { A with regs := regs, words := words, aliases := al, vregs := [], bounds := bd } (PB x L.N G P) g st :=
  { hA with
    m := Cut2.match_of (c := { A with regs := regs, words := words, aliases := al, vregs := [], bounds := bd })
      (fun p hp ↦ by obtain ⟨v, h1, h2⟩ := hr p hp; exact (hA.m.regs _ _ h1).trans h2)
      (fun w hw' i hi ↦ by obtain ⟨v, h1, h2⟩ := hw w hw'; exact (hA.m.known _ h1 i hi).trans (congrArg (fun v ↦ some (byteOf v i)) h2)) hl ha (fun _ hp ↦ by cases hp) hb }

end

/-! ## Words -/

section
variable [Kraken.Labels] {x : Fx} {F : Nat} {env : Env} {lim : List (Nat × Nat × Nat)} {d d' : DataMem} {b : BitVec 64} {i : Nat} {v : BitVec 64}

omit [Kraken.Labels] in
/-- **A word off an edge's writes.** -/
theorem word_keep (h : Ok F x) (hs : ∀ q, ¬ scratch x.m0 x.S q → ¬ InLim env lim q → d'.get? q = d.get? q) (hX : ∀ j < 8, x.Fix (b + BitVec.ofNat 64 j) ∨ x.Own (b + BitVec.ofNat 64 j))
    (hl : ∀ j < 8, ¬ InLim env lim (b + BitVec.ofNat 64 j)) (hW : WordAt d b 8 v.toNat) : WordAt d' b 8 v.toNat := by
  refine wordAt_of_bytes fun j hj ↦ ?_
  rw [hs _ (fun hsc ↦ ?_) (hl j hj)]
  · exact byte_of_word hW rfl hj
  · have := h.off _ (LibcWitness.scratch_scratchRet hsc)
    exact (hX j hj).elim this.1 this.2

/-- **A word that an edge writes.** -/
theorem word_new {S : SState} {r o n N : Nat} {f : Nat → Sym} {a : BitVec 64} {m : MachineData} (hm : Match env S m) (hr : env.regions[r]? = some (a, N))
    (hst : stores r o n f S = true) (hN : 8 * (o + n) ≤ N) {s : Nat} (hs : s < n) : WordAt m.dmem (a + BitVec.ofNat 64 (8 * (o + s))) 8 ((f s).eval env).toNat := by
  refine wordAt_of_bytes fun j hj ↦ ?_
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hst s (List.mem_range.mpr hs)) j (List.mem_range.mpr hj)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.mem r a N hr _ (by omega), memByte, beq_iff_eq.mp h1]

end

end

end ProverX64V3Clmul.Whir.FnWalk
