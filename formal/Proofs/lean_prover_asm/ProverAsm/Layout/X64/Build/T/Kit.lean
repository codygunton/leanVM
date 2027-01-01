module

public import ProverAsm.Layout.X64.Build.WalkFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.Cfg.RtKeep
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.PlacedBut

/-!
# Cuts of the build whose frame is in their facts (x86-64)

After the first parts of the build each cut's facts say themselves what memory has changed (`PastL.same`), so the
cut's
own frame is of no use.
`AtT … A P g st` is `At2` with all memory outer memory: all regions are born (`allBorn`) and the dirty ranges are
empty.

- `At2.toT`: a cut with a frame gives one without.
- `AtT.edge`, `AtT.call`: an edge and a call. What the target takes from the source (`carried`: aliases, bounds) is by
  a
check; the caller gives the
  new regions (`Fresh2`), the new aliases and bounds, and the target's facts from the memory that the walk or the
  callee
  leaves.
- `walkT`: a walk whose every leaf passes `leafT`: an edge or a call to its target, with a check of its own, or a
  stop,
or a `div`.
-/

namespace ProverAsm.Layout.X64.Build.T

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- What the walks write in the frame and in `IN_TASK`. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, 2896), (4, 0, 1)]

/-- All of the cut's regions are born, and it has no dirty range. -/
def allBorn (A : Cut2) : Prop := A.born = List.range A.rs.length ∧ A.dirty = []

instance (A : Cut2) : Decidable (allBorn A) := inferInstanceAs (Decidable (_ ∧ _))

/-- The cut without its frame. -/
def toT (A : Cut2) : Cut2 := { A with born := List.range A.rs.length, dirty := [] }

/-- **At the cut `A`, no frame said.** -/
abbrev AtT [Host] (k : Nat) (m0 : MachineData) (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat →
    BitVec 64) (st : MachineState) :
    Prop :=
  At2 k m0 8 (fun _ ↦ True) (fun _ _ ↦ False) A P g st (rtRel fun _ ↦ True)

/-! ## What an edge carries -/

/-- `s` has the same value at the target: its ghosts are not `σ`'s or results, its regions are inherited. -/
def carried (σ : List (Nat × Sym)) (ex : List Nat) (p : Nat) : Sym → Bool
  | .lit _ | .label _ => true
  | .var j => !(σ.any (·.1 == j)) && !ex.contains j
  | .ptr r _ => decide (r < p)
  | .bin _ _ a b => carried σ ex p a && carried σ ex p b
  | _ => false

/-- `B`'s aliases and bounds but the new ones `na`, `nb` are `A`'s, with the same values. -/
def carries (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (na : List (Sym × Nat × Int)) (nb : List (Sym × Nat)) :
    Bool :=
  let p := pB σ ex A B
  B.aliases.all (fun q ↦ na.contains q || A.aliases.lookup q.1 == some q.2 && carried σ ex p q.1 && decide (q.2.1 < p))
      &&
    B.bounds.all fun q ↦ nb.contains q || A.bounds.contains q && carried σ ex p q.1

/-- An edge of a walk: its target `e`, the new aliases and bounds. -/
structure Tgt where
  e : EdgeB
  na : List (Sym × Nat × Int) := []
  nb : List (Sym × Nat) := []

/-- **A leaf's edge to `t`**, the walk's writes in `lim`. -/
def edgeT (A : Cut2) (lim : List (Nat × Nat × Nat)) (t : Tgt) (S : SState) : Bool :=
  let σ := σB t.e S
  let p := pB σ [] A t.e.B
  (edgeOkF 93 σ A t.e.B p S lim || edgeOk2 σ A t.e.B p S lim) && carries σ [] A t.e.B t.na t.nb

/-- **A leaf's call to `t`**, the callee's ranges in the cut's regions `t.e.clim`. -/
def callT (A : Cut2) (lim : List (Nat × Nat × Nat)) (t : Tgt) (S : SState) : Bool :=
  let σ := σB t.e S
  let ex := exOf t.e.res t.e.resM
  let p := pB σ ex A t.e.B
  ((t.e.res.isEmpty && t.e.resM.isEmpty && callOkF 93 σ A t.e.B p S lim t.e.clim) || callOk2 σ t.e.res t.e.resM A t.e.B
      p S lim t.e.clim []) &&
    carries σ ex A t.e.B t.na t.nb

/-- **A leaf of a walk from `A`**: an edge or a call to the target at its directive, or a stop when `stp`; `chk` is
what
else the leaf has to pass. -/
def leafT (A : Cut2) (lim : List (Nat × Nat × Nat)) (stp : Bool) (tgt : Nat → Option Tgt) (chk : Leaf → Bool)
    (lf : Leaf) : Bool :=
  chk lf && match lf.stop with
    | .at i => if stopSites.contains i then stp && lf.S.reg .rsp == some (.ptr 0 8) else
        match tgt i with
        | some t => t.e.B.i == i && edgeT A lim t lf.S
        | none => false
    | .call l r => r == A.ret && match tgt r with
        | some t => t.e.B.i == r && t.e.call == some l && callT A lim t lf.S
        | none => false
    | .callAt (.label l) r => r == A.ret && match tgt r with
        | some t => t.e.B.i == r && t.e.call == some l && callT A lim t lf.S
        | none => false
    | _ => false

/-- The target of a leaf has no new region, and the edge gives no ghost below `n`. -/
def oldTo (n : Nat) (A : Cut2) (tgt : Nat → Option Tgt) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i | .call _ i | .callAt _ i => match tgt i with
      | some t => decide (t.e.B.rs.length ≤ pB (σB t.e lf.S) (exOf t.e.res t.e.resM) A t.e.B) && (σB t.e lf.S).all
          fun q ↦ decide (n ≤ q.1)
      | none => true
  | _ => true

/-- The walk from `A` ends, each leaf passing `leafT`. -/
def walkT (A : Cut2) (cuts : List Nat) (lim : List (Nat × Nat × Nat)) (stp : Bool) (tgt : Nat → Option Tgt)
    (chk : Leaf → Bool) (i : Nat) (S : SState) :
    Bool :=
  match run code jt cuts i S with
  | some lv => lv.all (leafT A lim stp tgt chk)
  | none => false

end

public section

/-! ## The ghosts and the regions that an edge keeps -/

theorem lookup_none {σ : List (Nat × Sym)} {j : Nat} (h : σ.any (·.1 == j) = false) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have h1 : (j == q.1) = false := by
      have := h.1
      simp only [beq_eq_false_iff_ne, ne_eq] at this ⊢
      exact fun e ↦ this e.symm
    obtain ⟨a, s⟩ := q
    simp only [List.lookup, h1]
    exact ih h.2

/-- What the first elements that pass `p` are. -/
theorem takeWhile_get {α : Type} {p : α → Bool} : ∀ {l : List α} {r : Nat}, r < (l.takeWhile p).length →
    ∃ x, l[r]? = some x ∧ p x = true
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: l, r, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at h
      cases r with
      | zero => exact ⟨a, rfl, ha⟩
      | succ r => exact takeWhile_get (l := l) (Nat.lt_of_succ_lt_succ h)
    · rw [List.takeWhile_cons_of_neg ha] at h
      exact absurd h (Nat.not_lt_zero _)

section
variable [Host] {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut2} {k : Nat} {g g' : Nat → BitVec 64}
    {d d' : MachineData}

omit [Host] in
/-- A ghost that neither `σ` nor the results give. -/
theorem gok_keep [Kraken.Labels] {E : Env} (hv : GOk σ ex E g') {j : Nat} (h1 : σ.any (·.1 == j) = false)
    (h2 : ex.contains j = false) : g' j = E.vars j := by
  rw [hv j h2]
  simp only [sv, lookup_none h1, Option.getD_none, Sym.eval]

/-- **The first `pB` regions of `B` are `A`'s.** -/
theorem pB_region (hv : GOk σ ex (A.envAt k g d) g') {r : Nat} (hr : r < pB σ ex A B) :
    (B.regions g')[r]? = (A.regions g)[r]? := by
  unfold pB at hr
  obtain ⟨⟨x, y⟩, hz, hx⟩ := takeWhile_get hr
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx
  obtain ⟨⟨hxy, h1⟩, h2⟩ := hx
  obtain ⟨ha, hb⟩ := List.getElem?_zip_eq_some.1 hz
  rw [Cut.regions_get, Cut.regions_get, ha, hb, Option.map_some, Option.map_some, gok_keep hv h1 h2, hxy]
  rfl

theorem pB_base (hv : GOk σ ex (A.envAt k g d) g') {r : Nat} (hr : r < pB σ ex A B) :
    (B.envAt k g' d').base r = (A.envAt k g d).base r := by
  show (((B.regions g')[r]?).map (·.1)).getD 0 = (((A.regions g)[r]?).map (·.1)).getD 0
  rw [pB_region hv hr]

theorem carried_eval (hv : GOk σ ex (A.envAt k g d) g') : ∀ s, carried σ ex (pB σ ex A B) s = true →
    s.eval (B.envAt k g' d') = s.eval (A.envAt k g d)
  | .lit _, _ => by simp only [Sym.eval]
  | .label _, _ => by simp only [Sym.eval]
  | .var j, h => by
    simp only [carried, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Sym.eval]
    exact gok_keep hv h.1 h.2
  | .ptr r o, h => by
    simp only [carried, decide_eq_true_eq] at h
    simp only [Sym.eval, pB_base hv h]
  | .bin _ _ a b, h => by
    simp only [carried, Bool.and_eq_true] at h
    simp only [Sym.eval, carried_eval hv a h.1, carried_eval hv b h.2]

variable {na : List (Sym × Nat × Int)} {nb : List (Sym × Nat)}

theorem carries_aliases (hA : ∀ q r z, A.aliases.lookup q = some (r, z) → q.eval (A.envAt k g d) = (A.envAt k g d).base
    r + BitVec.ofInt 64 z)
    (hv : GOk σ ex (A.envAt k g d) g') (hc : carries σ ex A B na nb = true)
    (hn : ∀ q ∈ na, q.1.eval (B.envAt k g' d') = (B.envAt k g' d').base q.2.1 + BitVec.ofInt 64 q.2.2) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d') = (B.envAt k g' d').base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  simp only [carries, Bool.and_eq_true] at hc
  have := List.all_eq_true.1 hc.1 q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with h | ⟨⟨h1, h2⟩, h3⟩
  · obtain ⟨x, hx, he⟩ := List.contains_iff_exists_mem_beq.1 h
    exact eq_of_beq he ▸ hn x hx
  · rw [carried_eval hv _ h2, pB_base hv h3]
    exact hA q.1 q.2.1 q.2.2 h1

theorem carries_bounds (hA : ∀ q ∈ A.bounds, (q.1.eval (A.envAt k g d)).toNat < q.2)
    (hv : GOk σ ex (A.envAt k g d) g') (hc : carries σ ex A B na nb = true)
    (hn : ∀ q ∈ nb, (q.1.eval (B.envAt k g' d')).toNat < q.2) :
    ∀ q ∈ B.bounds, (q.1.eval (B.envAt k g' d')).toNat < q.2 := fun q hq ↦ by
  simp only [carries, Bool.and_eq_true] at hc
  have := List.all_eq_true.1 hc.2 q hq
  simp only [Bool.or_eq_true, Bool.and_eq_true] at this
  rcases this with h | ⟨h1, h2⟩
  · obtain ⟨x, hx, he⟩ := List.contains_iff_exists_mem_beq.1 h
    exact eq_of_beq he ▸ hn x hx
  · obtain ⟨x, hx, he⟩ := List.contains_iff_exists_mem_beq.1 h1
    rw [carried_eval hv _ h2, eq_of_beq he]
    exact hA x hx

end

/-! ## At a cut -/

section
variable [Host] {k : Nat} {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st1 : MachineState}

/-- **A cut with a frame gives one without.** -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.toT {fsz : Nat} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 →
    Prop}
    {rel : Option (BitVec 64 → Prop)} (hf : fsz = 8) (hA : At2 k m0 fsz Out H A P g st rel) : AtT k m0 (toT A) P g st :=
    by
  subst hf
  refine ⟨hA.pc, hA.fixed, hA.wf, hA.m, KeptOff.rel fun _ h ↦ absurd trivial h, fun _ h ↦
      absurd (.inr (.inr (.inl trivial))) h, fun r b n h hr ↦ ?_,
    fun _ _ _ _ _ _ _ ↦ .inl trivial, hA.p⟩
  refine absurd (List.mem_range.2 ?_) hr
  have h : (A.regions g)[r]? = some (b, n) := h
  rw [Cut.regions_get] at h
  exact Nat.lt_of_not_le fun hx ↦ by rw [List.getElem?_eq_none hx] at h; cases h

/-- The cut's facts, weakened. -/
theorem AtT.imp {P' : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT k m0 A P g st) (h : P' g st.data) :
    AtT k m0 A P' g st :=
  { hA with p := h }

/-- **More aliases** at a cut, each true there. -/
theorem AtT.addAlias (hA : AtT k m0 A P g st) (na : List (Sym × Nat × Int))
    (h : ∀ q r z, na.lookup q = some (r, z) → q.eval (A.envAt k g st.data) = (A.envAt k g st.data).base r + BitVec.ofInt
    64 z) :
    AtT k m0 { A with aliases := A.aliases ++ na } P g st :=
  { hA with
    m := { hA.m with
      aliases := fun q r z hq ↦ by
        have hq : (A.aliases ++ na).lookup q = some (r, z) := hq
        rw [List.lookup_append] at hq
        cases hl : A.aliases.lookup q with
        | some x =>
          rw [hl, Option.some_or] at hq
          exact hA.m.aliases q r z (hl.trans hq)
        | none =>
          rw [hl, Option.none_or] at hq
          exact h q r z hq } }

/-- **More words** at a cut, each in memory there. -/
theorem AtT.addWords (hA : AtT k m0 A P g st) {ws : List Write} (h : ∀ w ∈ ws, ∀ i < w.n, st.data.dmem.get?
    ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (A.envAt k g st.data))
    i)) :
    AtT k m0 { A with words := A.words ++ ws } P g st :=
  { hA with m := { hA.m with known := fun w hw i hi ↦ (List.mem_append.1 hw).elim (fun hw ↦ hA.m.known w hw i hi)
                               fun hw ↦ h w hw i hi } }

/-- **Fewer words** at a cut. -/
theorem AtT.words (hA : AtT k m0 A P g st) {ws : List Write} (h : ∀ w ∈ ws, w ∈ A.words) :
    AtT k m0 { A with words := ws } P g st :=
  { hA with m := { hA.m with known := fun w hw ↦ hA.m.known w (h w hw) } }

/-- A leaf's edge or call keeps the source's facts at `A`'s environment. -/
theorem AtT.aliasA (hA : AtT k m0 A P g st) : ∀ q r z, A.aliases.lookup q = some (r, z) →
    q.eval (A.envAt k g st.data) = (A.envAt k g st.data).base r + BitVec.ofInt 64 z := fun q r z h ↦
        hA.m.aliases q r z h

theorem AtT.boundA (hA : AtT k m0 A P g st) : ∀ q ∈ A.bounds, (q.1.eval (A.envAt k g st.data)).toNat < q.2 := fun q hq ↦
    hA.m.bounds q.1 q.2 hq

/-- **An edge.** -/
theorem AtT.edge {P' : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT k m0 A P g st) {t : Tgt} {S : SState}
    {lim : List (Nat × Nat × Nat)}
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + t.e.B.i)) (hok : edgeT A lim t S =
    true)
    (hfr : Fresh2 m0 st1.data (fun _ ↦ True) t.e.B (gOf (σB t.e S) (A.envAt k g st.data)) (pB (σB t.e S) [] A t.e.B))
    (hna : ∀ q ∈ t.na, q.1.eval (t.e.B.envAt k (gOf (σB t.e S) (A.envAt k g st.data)) st1.data) =
      (t.e.B.envAt k (gOf (σB t.e S) (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hnb : ∀ q ∈ t.nb, (q.1.eval (t.e.B.envAt k (gOf (σB t.e S) (A.envAt k g st.data)) st1.data)).toNat < q.2)
    (hP : Kept st.data.dmem st1.data.dmem → SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) lim) →
      st1.data.df = st.data.df → P' (gOf (σB t.e S) (A.envAt k g st.data)) st1.data) :
    AtT k m0 t.e.B P' (gOf (σB t.e S) (A.envAt k g st.data)) st1 := by
  simp only [edgeT, Bool.and_eq_true, Bool.or_eq_true] at hok
  have h2 : edgeOk2 (σB t.e S) A t.e.B (pB (σB t.e S) [] A t.e.B) S lim = true := hok.1.elim edgeOk2_of_edgeOkF id
  have hw : writesWithin S lim = true := by
    simp only [edgeOk2, Bool.and_eq_true] at h2
    exact h2.1.1.2
  have hv : GOk (σB t.e S) [] (A.envAt k g st.data) (gOf (σB t.e S) (A.envAt k g st.data)) := fun _ _ ↦ rfl
  exact At2.next_out hA hm hpc h2 hfr (carries_aliases hA.aliasA hv hok.2 hna) (carries_bounds hA.boundA hv hok.2 hnb)
    (fun _ _ ↦ .inr (.inr trivial)) (hP (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) hm.df)

/-- **After a call's return**: the state `st2` at the return address is at the target, if memory is as it was but for
`W`, which holds no byte of the cut's regions but in `clim`. -/
theorem AtT.ret {P' : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT k m0 A P g st) {t : Tgt} {S : SState}
    {lim : List (Nat × Nat × Nat)} (hm : Match (A.envAt k g st.data) S st1.data) (hok : callT A lim t S = true)
    {st2 : MachineState} (hpc2 : st2.pc = Host.addrOf (k + t.e.B.i)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hQ : ∃ W : BitVec 64 → Prop, SameOutside st1.data.dmem st2.data.dmem W
    ∧
      KeptOff (fun a ↦ W a ∧ ¬ InLim (A.envAt k g st.data) t.e.clim a) st1.data.dmem st2.data.dmem ∧
      (∀ x, calleeSaved x = true → st2.data.regs.get64 x = st1.data.regs.get64 x) ∧
      (∀ (i : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[i]? = some (b, n) →
          ∀ j < n, W (b + BitVec.ofNat 64 j) →
        InLim (A.envAt k g st.data) t.e.clim (b + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data (fun _ ↦ True) t.e.B (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data)
        (pB (σB t.e S) (exOf t.e.res t.e.resM) A t.e.B) ∧
      (∀ q ∈ t.na, q.1.eval (t.e.B.envAt k (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data) st2.data) =
        (t.e.B.envAt k (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ t.nb, (q.1.eval (t.e.B.envAt k (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data)
          st2.data)).toNat < q.2) ∧
      P' (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data) st2.data) :
    AtT k m0 t.e.B P' (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data) st2 := by
  simp only [callT, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hok
  have h2 : callOk2 (σB t.e S) t.e.res t.e.resM A t.e.B (pB (σB t.e S) (exOf t.e.res t.e.resM) A t.e.B) S lim t.e.clim
      [] = true := by
    rcases hok.1 with ⟨⟨hr, hm⟩, hf⟩ | hc
    · rw [hr, hm] at hf ⊢
      exact callOk2_of_F hf
    · exact hc
  refine At2.call_result (P' := P') (H' := fun _ _ ↦ False) hA hm rfl h2 (Qc := fun _ d ↦ d = st2.data) (Rc := fun a ↦
      ¬ ∃ (i : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[i]? = some (b, n) ∧ InRange b n a) hpc2 hsp2 rfl fun st3 hq ↦ ?_
  rw [hq]
  obtain ⟨W, w1, w2, w3, w4, w5, w6, w7, w8⟩ := hQ
  have hv := gC_gok (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data
  have cls : ∀ a, W a → InLim (A.envAt k g st.data) t.e.clim a ∨ ¬ ∃ (i : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[i]? = some (b, n) ∧ InRange b n a := fun a ha ↦ by
    by_cases hx : ∃ (i : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[i]? = some (b, n) ∧ InRange b n a
    · obtain ⟨i, b, n, hr, hin⟩ := hx
      obtain ⟨j, hj, rfl⟩ : ∃ j < n, a = b + BitVec.ofNat 64 j :=
        ⟨(a - b).toNat, hin, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
      exact .inl (w4 i b n hr j hj ha)
    · exact .inr hx
  refine ⟨⟨fun a ha ↦ w1 a fun hw ↦ ha ((cls a hw).imp_right .inl), fun _ _ ↦ .inl trivial, fun i b n hr j hj hx ↦
      hx ⟨i, b, n, hr, ?_⟩, ?_, w3⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, w5, carries_aliases hA.aliasA hv hok.2 w6, carries_bounds hA.boundA hv hok.2
        w7,
    fun _ _ ↦ .inr (.inr (.inl trivial)), w8⟩
  · show (b + BitVec.ofNat 64 j - b).toNat < n
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj
  · exact KeptOff.map_rt w2 fun a ha ↦ ⟨(cls a ha.1).resolve_left ha.2, .inl trivial⟩

/-- **A call that may stop**, whose contract gives that memory is as it was but for `W`, which holds no byte of the
cut's regions but in `clim`. -/
theorem AtT.callS {Stp : MachineState → Prop} {P' : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT k m0 A P g st)
    {t : Tgt} {S : SState} {lim : List (Nat × Nat × Nat)}
    (hm : Match (A.envAt k g st.data) S st1.data) (hok : callT A lim t S = true) {l : Label} {r : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l r)) (hi : t.e.B.i = r) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    Qc m st.data) ∨ Stp st)
      ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data)
    (hQ : ∀ st2 : MachineState, Qc st1.data st2.data → ∃ W : BitVec 64 → Prop, SameOutside st1.data.dmem st2.data.dmem W
    ∧
      KeptOff (fun a ↦ W a ∧ ¬ InLim (A.envAt k g st.data) t.e.clim a) st1.data.dmem st2.data.dmem ∧
      (∀ x, calleeSaved x = true → st2.data.regs.get64 x = st1.data.regs.get64 x) ∧
      (∀ (i : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[i]? = some (b, n) →
          ∀ j < n, W (b + BitVec.ofNat 64 j) →
        InLim (A.envAt k g st.data) t.e.clim (b + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data (fun _ ↦ True) t.e.B (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data)
        (pB (σB t.e S) (exOf t.e.res t.e.resM) A t.e.B) ∧
      (∀ q ∈ t.na, q.1.eval (t.e.B.envAt k (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data) st2.data) =
        (t.e.B.envAt k (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ t.nb, (q.1.eval (t.e.B.envAt k (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data)
          st2.data)).toNat < q.2) ∧
      P' (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', (∃ d2, g' = gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) d2) ∧
        AtT k m0 t.e.B P' g' st2) ∨
      Stp st2) st1 :=
  call_leafS hpc hspec hPc (fun st2 h1 h2 hq ↦
      .done _ (.inl ⟨_, ⟨st2.data, rfl⟩, hA.ret hm hok (hi ▸ h1) h2 (hQ st2 hq)⟩))
    fun _ h ↦ .done _ (.inr h)

/-- **A call**, whose contract gives that memory is as it was but for `W`, which holds no byte of the cut's regions
but
in `clim`. -/
theorem AtT.call {P' : (Nat → BitVec 64) → MachineData → Prop} (hA : AtT k m0 A P g st) {t : Tgt} {S : SState}
    {lim : List (Nat × Nat × Nat)}
    (hm : Match (A.envAt k g st.data) S st1.data) (hok : callT A lim t S = true) {l : Label} {r : Nat}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l r)) (hi : t.e.B.i = r) {Pc : MachineData → Prop}
    {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    (hQ : ∀ st2 : MachineState, Qc st1.data st2.data → ∃ W : BitVec 64 → Prop, SameOutside st1.data.dmem st2.data.dmem W
    ∧
      KeptOff (fun a ↦ W a ∧ ¬ InLim (A.envAt k g st.data) t.e.clim a) st1.data.dmem st2.data.dmem ∧
      (∀ x, calleeSaved x = true → st2.data.regs.get64 x = st1.data.regs.get64 x) ∧
      (∀ (i : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[i]? = some (b, n) →
          ∀ j < n, W (b + BitVec.ofNat 64 j) →
        InLim (A.envAt k g st.data) t.e.clim (b + BitVec.ofNat 64 j)) ∧
      Fresh2 m0 st2.data (fun _ ↦ True) t.e.B (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data)
        (pB (σB t.e S) (exOf t.e.res t.e.resM) A t.e.B) ∧
      (∀ q ∈ t.na, q.1.eval (t.e.B.envAt k (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data) st2.data) =
        (t.e.B.envAt k (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
            BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ t.nb, (q.1.eval (t.e.B.envAt k (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data)
          st2.data)).toNat < q.2) ∧
      P' (gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', (∃ d2, g' = gC (σB t.e S) t.e.res t.e.resM (A.envAt k g st.data) d2) ∧
        AtT k m0 t.e.B P' g' st2) st1 :=
  (hA.callS (Stp := fun _ ↦ False) hm hok hpc hi (fun m hm ↦ (hspec m hm).mono fun _ h ↦ .inl h) hPc hQ).mono fun _ h ↦
      h.resolve_right id

omit [Host] in
/-- A call's leaf writes only `lim`. -/
theorem callT_writes {lim : List (Nat × Nat × Nat)} {t : Tgt} {S : SState} (hok : callT A lim t S = true) :
    writesWithin S lim = true := by
  simp only [callT, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at hok
  have h2 : callOk2 (σB t.e S) t.e.res t.e.resM A t.e.B (pB (σB t.e S) (exOf t.e.res t.e.resM) A t.e.B) S lim t.e.clim
      [] = true := by
    rcases hok.1 with ⟨⟨hr, hm⟩, hf⟩ | hc
    · rw [hr, hm] at hf ⊢
      exact callOk2_of_F hf
    · exact hc
  simp only [callOk2, Bool.and_eq_true] at h2
  exact h2.1.1.1.1.2

omit [Host] in
/-- A ghost that the edge gives. -/
theorem gOf_some [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} {v : Sym} (h : (σ.lookup j == some v) = true)
    {E : Env} : gOf σ E j = v.eval E := by
  simp only [gOf, sv, eq_of_beq h, Option.getD_some]

/-! ## Walks -/

/-- What a leaf that passes `leafT` is. -/
inductive LeafIs (A : Cut2) (lim : List (Nat × Nat × Nat)) (stp : Bool) (tgt : Nat → Option Tgt) (lf : Leaf) : Prop
  | stop (i : Nat) (h : lf.stop = .at i) (hs : i ∈ stopSites) (hp : stp = true) (hr : lf.S.reg .rsp = some (.ptr 0 8))
  | edge (t : Tgt) (h : lf.stop = .at t.e.B.i) (ht : tgt t.e.B.i = some t) (hok : edgeT A lim t lf.S = true)
  | call (t : Tgt) (l : Label) (h : lf.stop = .call l t.e.B.i ∨ lf.stop = .callAt (.label l) t.e.B.i)
      (hr : t.e.B.i = A.ret) (ht : tgt t.e.B.i = some t)
      (hl : t.e.call = some l) (hok : callT A lim t lf.S = true)

omit [Host] in
theorem leafT_is {lim : List (Nat × Nat × Nat)} {stp : Bool} {tgt : Nat → Option Tgt} {chk : Leaf → Bool} {lf : Leaf}
    (h : leafT A lim stp tgt chk lf = true) : chk lf = true ∧ LeafIs A lim stp tgt lf := by
  unfold leafT at h
  obtain ⟨hc, h⟩ := Bool.and_eq_true_iff.1 h
  refine ⟨hc, ?_⟩
  rcases lf with ⟨cs, S, stop⟩
  have cl : ∀ {l r}, (stop = .call l r ∨ stop = .callAt (.label l) r) → (r == A.ret && match tgt r with
        | some t => t.e.B.i == r && t.e.call == some l && callT A lim t S
        | none => false) = true → LeafIs A lim stp tgt ⟨cs, S, stop⟩ := fun {l r} hs h ↦ by
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rename_i t ht
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      exact .call t l (by rw [h1]; exact hs) h1 (by rw [h1]; exact ht) h2 h3
    · cases h
  cases stop with
  | «at» i =>
    simp only at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact .stop i rfl (List.contains_iff_mem.1 hs) h.1 h.2
    · split at h
      · rename_i t ht
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨h1, h2⟩ := h
        subst h1
        exact .edge t rfl ht h2
      · cases h
  | call l r => exact cl (.inl rfl) h
  | callAt x r =>
    cases x with
    | label l => exact cl (.inr rfl) h
    | _ => cases h
  | _ => cases h

omit [Host] in
/-- What `oldTo` says of an edge or a call. -/
theorem oldTo_spec {n : Nat} {tgt : Nat → Option Tgt} {lf : Leaf} {t : Tgt} (h : oldTo n A tgt lf = true)
    (hs : lf.stop = .at t.e.B.i ∨ (∃ l, lf.stop = .call l t.e.B.i) ∨ ∃ l, lf.stop = .callAt l t.e.B.i)
    (ht : tgt t.e.B.i = some t) :
    t.e.B.rs.length ≤ pB (σB t.e lf.S) (exOf t.e.res t.e.resM) A t.e.B ∧ ∀ q ∈ σB t.e lf.S, n ≤ q.1 := by
  unfold oldTo at h
  rcases hs with hs | ⟨l, hs⟩ | ⟨l, hs⟩ <;>
    (rw [hs] at h; simp only [ht, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h; exact h)

/-- **A walk that `walkT` accepts**, from the cut or from a state in the middle of its code. -/
theorem AtT.walkOf {cuts : List Nat} {i : Nat} (hp : WalkFrom code k jt cuts i) (hA : AtT k m0 A P g st) {lim : List (Nat × Nat × Nat)}
    {stp : Bool} {tgt : Nat → Option Tgt}
    {chk : Leaf → Bool} {S : SState} (hw : walkT A cuts lim stp tgt chk i S = true)
    (hpc : st1.pc = Host.addrOf (k + i))
    (hm : Match (A.envAt k g st.data) S st1.data) {R : MachineState → Prop}
    (cont : ∀ lf, chk lf = true → LeafIs A lim stp tgt lf → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
    Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st1 := by
  unfold walkT at hw
  split at hw
  swap
  · cases hw
  rename_i lv hr
  have hall := List.all_eq_true.1 hw
  refine hp hr hA.wf (fun lf hl ↦ ?_) hpc hm fun lf hl ↦ cont lf (leafT_is (hall lf hl)).1
      (leafT_is (hall lf hl)).2
  have key : ∀ {r : Nat}, r = A.ret → (A.envAt k g st.data).ret = (Host.addrOf (k + r)).toBitVec := fun h ↦
      by rw [h]; rfl
  have h2 := (leafT_is (hall lf hl)).2
  rcases lf with ⟨cs, S', stop⟩
  rcases h2 with ⟨i, h, -⟩ | ⟨t, h, -⟩ | ⟨t, l, h, h2, -⟩
  · have h : stop = _ := h
    subst h; trivial
  · have h : stop = _ := h
    subst h; trivial
  · rcases h with h | h <;> (have h : stop = _ := h; subst h; exact key h2)

/-- `AtT.walkOf` where the function is placed. -/
theorem AtT.walk (hp : Placed code k) (hA : AtT k m0 A P g st) {cuts : List Nat} {lim : List (Nat × Nat × Nat)}
    {stp : Bool} {tgt : Nat → Option Tgt}
    {chk : Leaf → Bool} {i : Nat} {S : SState} (hw : walkT A cuts lim stp tgt chk i S = true)
    (hpc : st1.pc = Host.addrOf (k + i))
    (hm : Match (A.envAt k g st.data) S st1.data) {R : MachineState → Prop}
    (cont : ∀ lf, chk lf = true → LeafIs A lim stp tgt lf → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
    Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st1 :=
  hA.walkOf (hp.walkFrom i) hw hpc hm cont

/-- `AtT.walkOf` where the function is placed but for the directive `c`, to which the walk does not come. -/
theorem AtT.walkB {c : Nat} (hp : PlacedBut c code k) (hA : AtT k m0 A P g st) {cuts : List Nat} [F : FenceAt c code jt cuts] {lim : List (Nat × Nat × Nat)}
    {stp : Bool} {tgt : Nat → Option Tgt}
    {chk : Leaf → Bool} {i : Nat} {S : SState} (hw : walkT A cuts lim stp tgt chk i S = true)
    (hpc : st1.pc = Host.addrOf (k + i))
    (hm : Match (A.envAt k g st.data) S st1.data) {R : MachineState → Prop}
    (cont : ∀ lf, chk lf = true → LeafIs A lim stp tgt lf → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
    Eventually (step1 Host.exe) R st')
    (hi : i ∉ F.B := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) R st1 :=
  hA.walkOf (hp.walkFrom hi) hw hpc hm cont

end

end

#guard_axioms ProverAsm.Layout.X64.Build.T.AtT.edge
#guard_axioms ProverAsm.Layout.X64.Build.T.AtT.call
#guard_axioms ProverAsm.Layout.X64.Build.T.AtT.walk

end ProverAsm.Layout.X64.Build.T
