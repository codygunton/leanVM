module

public import Elf.X64.Sym
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Cut

/-!
# Cuts over variables: a stretch of code walked from cut to cut

A long stretch of straight-line code with loops of constant trip count (`run_group`'s three loops)
is walked from cut to cut, each walk in the environment of the machine at its cut (`Layout.env`:
the layout's regions placed at the machine's registers and at labels, its variables `V`). What a
cut knows is a template `CutT`: registers, memory words and vector registers whose values are
*closed* (`closedB`): built from literals, variables, region bases and labels only, so that their
values do not depend on the cut's machine but through the variables and the regions' places
(`eval_closed`). `AtCut L T V m`: the machine `m` is at template `T`.

A walk from a cut ends in a leaf; the next cut's template is the leaf's state projected on the
layout's candidate words (`proj`: each word whose value is closed). `edgeOk` checks that a
template holds at a leaf, and `AtCut.edge` that the machine is then at the template. `runChain`
runs a list of walks from a template, each ending at a cut or in a jump through a jump table's
word (`Step.jmp`), and `chain_ok` takes the machine through all of them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-! ## Closed values -/

/-- A value built from literals, variables, region bases and labels only. -/
def closedB : Sym → Bool
  | .lit _ | .var _ | .ptr _ _ | .label _ => true
  | .bin _ _ a b => closedB a && closedB b
  | .un _ _ a => closedB a
  | .tern _ _ a b c => closedB a && closedB b && closedB c
  | _ => false

/-! ## Layouts and templates -/

/-- Where a region lies: at a register's value at the cut, at a label, or at a variable's value
(a region behind a pointer the cut's memory holds, the pointer's word a template's `.ptr`). -/
inductive Base
  | reg (r : Reg64)
  | label (l : Label)
  | var (i : Nat)
  deriving DecidableEq

/-- The address of a base in a machine state, with the variables `V`. -/
def Base.addr [Kraken.Labels] (m : MachineData) (V : Nat → BitVec 64) : Base → BitVec 64
  | .reg r => m.regs.get64 r
  | .label l => (Kraken.Labels.label! l).toBitVec
  | .var i => V i

/-- The regions of a stretch of code (each its base and size), the read-only ones, the regions'
alignments `(r, n)` (`n` a power of two) and the candidate words `(r, off, n)` of a projection. -/
structure Layout where
  regions : List (Base × Nat)
  ro : List Nat
  aligns : List (Nat × Nat)
  cands : List (Nat × Nat × Nat)

/-- The regions placed in a machine state, with the variables `V`. -/
def Layout.at [Kraken.Labels] (L : Layout) (m : MachineData) (V : Nat → BitVec 64) :
    List (BitVec 64 × Nat) :=
  L.regions.map fun p => (p.1.addr m V, p.2)

/-- The environment of a cut: the machine `m`, the regions placed in it, the variables `V`. -/
def Layout.env [Kraken.Labels] (L : Layout) (m : MachineData) (V : Nat → BitVec 64) : Env :=
  { Env.ofMachine m (L.at m V) V with roRegions := L.ro }

/-- The labels at regions' bases. -/
def Layout.labels (L : Layout) : List (Label × Nat) :=
  L.regions.zipIdx.filterMap fun p => match p.1.1 with
    | .label l => some (l, p.2)
    | _ => none

/-- What a cut knows: registers, memory words and vector registers, their values closed. -/
structure CutT where
  regs : List (Reg64 × Sym)
  words : List Write
  vregs : List (RegMm × List Sym)
  deriving DecidableEq

/-- The symbolic state of a template. -/
def Layout.S (L : Layout) (T : CutT) : SState :=
  { initRo L.ro (L.regions.map (·.2)) T.regs L.labels (L.aligns.map fun p => alignFact p.1 p.2) with
    known := T.words, vregs := T.vregs }

/-- **The machine `m` is at template `T`** of layout `L`, with the variables `V`. -/
def AtCut [Kraken.Labels] (L : Layout) (T : CutT) (V : Nat → BitVec 64) (m : MachineData) : Prop :=
  (L.env m V).WFRo ∧ Match (L.env m V) (L.S T) m

/-! ## The checks -/

/-- Each region at a register is at that register's value: the template knows it as the region's
base. -/
def Layout.basesOk (L : Layout) (B : CutT) : Bool :=
  L.regions.zipIdx.all fun p => match p.1.1 with
    | .reg r => B.regs.lookup r == some (.ptr p.2 0)
    | _ => true

/-- A register of a template at a leaf: closed, and the leaf's. -/
def regOk (S : SState) (p : Reg64 × Sym) : Bool := closedB p.2 && S.reg p.1 == some p.2

/-- A word of a template at a leaf: closed, inside its region, and what the leaf loads there. -/
def wordOk (L : Layout) (S : SState) (w : Write) : Bool :=
  closedB w.v && decide (w.n ≤ 8) && (L.regions[w.r]?.any fun p => decide (w.off + w.n ≤ p.2)) &&
    loadSym (S.mem ++ S.known) w.r w.off w.n == w.v

/-- A vector register of a template at a leaf: its lanes closed, and the leaf's. -/
def vregOk (S : SState) (p : RegMm × List Sym) : Bool := p.2.all closedB && S.vreg p.1 == some p.2

/-! A word check reads the leaf's memory (`loadSym`), a search of its writes and known words: on
thousands of words, quadratic. A word of eight bytes that the leaf knows (`S.known`) and that no
write of the walk overlaps holds without the search when the known words are in order and apart
(`before`): it is the first known word that overlaps it. `wordsOk` finds such words by one merge
of the template's words with the known ones, both in the layout's order, and checks the others by
`wordOk`. -/

/-- `a` ends before `b` starts: in an earlier region, or below it in the same one. -/
def before (a b : Write) : Bool := a.r < b.r || (a.r == b.r && decide (a.off + a.n ≤ b.off))

/-- The words in order and apart, each before the next. -/
def sortedB : List Write → Bool
  | a :: b :: l => before a b && sortedB (b :: l)
  | _ => true

/-- A word of a template, but its value: closed, of at most eight bytes, inside its region. -/
def wordBasic (L : Layout) (w : Write) : Bool :=
  closedB w.v && decide (w.n ≤ 8) && (L.regions[w.r]?.any fun p => decide (w.off + w.n ≤ p.2))

/-- The words `ws` at a leaf `S`, merged with the known words `ks` from the first that may be one
of them: a word that is the next known one, of eight bytes, that no write overlaps, holds;
another is checked by `wordOk`. -/
def fastWords (L : Layout) (S : SState) : List Write → List Write → Bool
  | [], _ => true
  | w :: ws, [] => wordOk L S w && fastWords L S ws []
  | w :: ws, k :: ks =>
    if k.r < w.r || (k.r == w.r && k.off < w.off) then fastWords L S (w :: ws) ks
    else if k == w && w.n == 8 && (firstOverlap w.r w.off 8 S.mem).isNone && wordBasic L w then
      fastWords L S ws ks
    else wordOk L S w && fastWords L S ws (k :: ks)
termination_by ws ks => ws.length + ks.length

/-- The words `ws` hold at the leaf `S`. -/
def wordsOk (L : Layout) (S : SState) (ws : List Write) : Bool :=
  if sortedB S.known then fastWords L S ws S.known else ws.all (wordOk L S)

/-- A leaf's writes are inside the layout's writable regions, and RBP is the cut's. -/
def leafOk (L : Layout) (S : SState) : Bool :=
  (S.mem.all fun w ↦ !(L.ro.contains w.r) && (L.regions[w.r]?.any fun p ↦ decide (w.off + w.n ≤ p.2))) &&
    S.reg .rbp == some (.reg .rbp)

/-- **Template `B` holds at a leaf `S`.** -/
def edgeOk (L : Layout) (S : SState) (B : CutT) : Bool :=
  L.basesOk B && B.regs.all (regOk S) && wordsOk L S B.words && B.vregs.all (vregOk S)

/-- The value of candidate `c` at a leaf `S`, the known words `ks` from the first that may be at
`c`: the known word's when it is at `c`, both of eight bytes, and no write overlaps `c`, else what
the leaf loads. -/
def projWords (S : SState) : List (Nat × Nat × Nat) → List Write → List Write
  | [], _ => []
  | c :: cs, ks =>
    let ks := ks.dropWhile fun k => k.r < c.1 || (k.r == c.1 && k.off < c.2.1)
    let v := match ks with
      | k :: _ =>
        if k.r == c.1 && k.off == c.2.1 && k.n == 8 && c.2.2 == 8 && (firstOverlap c.1 c.2.1 8 S.mem).isNone
        then k.v else loadSym (S.mem ++ S.known) c.1 c.2.1 c.2.2
      | [] => loadSym (S.mem ++ S.known) c.1 c.2.1 c.2.2
    (if closedB v then [⟨c.1, c.2.1, c.2.2, v⟩] else []) ++ projWords S cs ks

/-- A leaf's state projected on the layout: its closed registers, candidate words and vector
registers. Only an oracle: `edgeOk` checks it. -/
def proj (L : Layout) (S : SState) : CutT where
  regs := allRegs.filterMap fun r => match S.reg r with
    | some v => if closedB v then some (r, v) else none
    | none => none
  words := projWords S L.cands S.known
  vregs := S.vregs.filter fun p => p.2.all closedB

/-- How a walk of a chain ends: at a cut, or in a jump through the value `t`, to label `l` at
directive `j`. -/
inductive Step
  | at
  | jmp (t : Sym) (l : Label) (j : Nat)
  deriving DecidableEq

/-- **A chain of walks** of `code` from template `T` at directive `i`, one per step: each walk has
one leaf; the next template is its projection, which must hold there; a
`Step.jmp` leaf jumps through `t` to the label `l` at directive `j`. The last template and its
directive. -/
def runChain (L : Layout) (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) :
    CutT → Nat → List Step → Option (CutT × Nat)
  | T, i, [] => some (T, i)
  | T, i, s :: ss =>
    match run code jt cuts i (L.S T) with
    | some [lf] =>
      if edgeOk L lf.S (proj L lf.S) && leafOk L lf.S then
        match s, lf.stop with
        | .at, .at j => runChain L code jt cuts (proj L lf.S) j ss
        | .jmp t l j, .jmpAt t' =>
          if t' == t && decide (code[j]? = some (.label l)) then runChain L code jt cuts (proj L lf.S) j ss
          else none
        | _, _ => none
      else none
    | _ => none

/-- The jumps of a chain go where they say: each target value is its label's address, given the
variables. -/
def JumpsOk [Kraken.Labels] (V : Nat → BitVec 64) (ss : List Step) : Prop :=
  ∀ s ∈ ss, match s with
    | .at => True
    | .jmp t l _ => ∀ env : Env, env.vars = V → Int64.ofBitVec (t.eval env) = Kraken.Labels.label! l

end

/-! ## Soundness -/

public section

theorem eval_closed [Kraken.Labels] {e1 e2 : Env} (hv : e1.vars = e2.vars)
    (hr : e1.regions = e2.regions) : ∀ s : Sym, closedB s = true → s.eval e1 = s.eval e2
  | .lit _, _ => rfl
  | .var _, _ => by simp only [Sym.eval, hv]
  | .ptr _ _, _ => by simp only [Sym.eval, Env.base, hr]
  | .label _, _ => rfl
  | .bin _ _ a b, h => by
    simp only [closedB, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_closed hv hr a h.1, eval_closed hv hr b h.2]
  | .un _ _ a, h => by
    simp only [closedB] at h
    simp only [Sym.eval, eval_closed hv hr a h]
  | .tern _ _ a b c, h => by
    simp only [closedB, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_closed hv hr a h.1.1, eval_closed hv hr b h.1.2,
      eval_closed hv hr c h.2]
  | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h | .ite _ _ _, h => by
    simp [closedB] at h

theorem mem_of_lookup {α β : Type} [BEq α] (heq : ∀ a b : α, (a == b) = true → a = b) {a : α}
    {b : β} : ∀ {l : List (α × β)}, l.lookup a = some b → (a, b) ∈ l
  | [], h => by cases h
  | (a', b') :: l, h => by
    unfold List.lookup at h
    split at h
    · rename_i hab
      cases h
      rw [heq _ _ hab]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup heq h)

theorem vlaneAt_closed {ls : List Sym} (h : ls.all closedB = true) (j : Nat) :
    closedB (vlaneAt ls j) = true := by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD]
  cases hj : ls[j]? with
  | none => rfl
  | some v => exact List.all_eq_true.mp h v (List.mem_of_getElem? hj)

/-! ## The merged word check -/

theorem before_trans {a b c : Write} (h1 : before a b = true) (h2 : before b c = true) :
    before a c = true := by
  simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  omega

theorem sortedB_pairwise : ∀ {l : List Write}, sortedB l = true →
    l.Pairwise (fun a b ↦ before a b = true)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, h => by
    simp only [sortedB, Bool.and_eq_true] at h
    have ih := sortedB_pairwise h.2
    refine List.Pairwise.cons (fun c hc ↦ ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact before_trans h.1 (List.rel_of_pairwise_cons ih hc)

/-- In words in order and apart, a nonempty word is the first that overlaps it. -/
theorem firstOverlap_of_mem {w : Write} (hn : 0 < w.n) : ∀ {l : List Write},
    l.Pairwise (fun a b ↦ before a b = true) → w ∈ l → firstOverlap w.r w.off w.n l = some w
  | h :: l, hp, hw => by
    simp only [firstOverlap]
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, by omega, by omega⟩)]
    · have hb := List.rel_of_pairwise_cons hp hw
      simp only [before, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      exact firstOverlap_of_mem hn (List.Pairwise.of_cons hp) hw

theorem firstOverlap_append_none {r o n : Nat} {ks : List Write} :
    ∀ {ws : List Write}, firstOverlap r o n ws = none →
      firstOverlap r o n (ws ++ ks) = firstOverlap r o n ks
  | [], _ => rfl
  | w :: ws, h => by
    simp only [firstOverlap] at h
    split at h
    · cases h
    · rename_i hc
      simp only [List.cons_append, firstOverlap, ite_eq_right_of_eq_false _ _ (eq_false hc)]
      exact firstOverlap_append_none h

theorem bytesOf_08 (x : BitVec 64) : Sym.bytesOf x 0 8 = x := by
  unfold Sym.bytesOf
  rw [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt x.isLt, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- A known word of eight bytes that no write overlaps is what the leaf loads there. -/
theorem loadSym_known {mem known : List Write} {w : Write} (hov : firstOverlap w.r w.off 8 mem = none)
    (hk : w ∈ known) (h8 : w.n = 8) (hs : sortedB known = true) :
    loadSym (mem ++ known) w.r w.off w.n = mkBytes w.v 0 8 := by
  have h1 := firstOverlap_of_mem (by omega) (sortedB_pairwise hs) hk
  rw [h8] at h1 ⊢
  unfold loadSym
  rw [firstOverlap_append_none hov, h1]
  simp only [Nat.le_refl, h8, and_self, ite_true, Nat.sub_self]

theorem fastWords_sound {L : Layout} {S : SState} : ∀ (ws ks : List Write),
    fastWords L S ws ks = true → ∀ w ∈ ws, wordOk L S w = true ∨
      (w ∈ ks ∧ w.n = 8 ∧ firstOverlap w.r w.off 8 S.mem = none ∧ wordBasic L w = true)
  | [], _, _, _, hw => absurd hw List.not_mem_nil
  | w :: ws, [], h, x, hx => by
    simp only [fastWords, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl h.1
    · exact fastWords_sound ws [] h.2 x hx
  | w :: ws, k :: ks, h, x, hx => by
    simp only [fastWords] at h
    split at h
    · rcases fastWords_sound (w :: ws) ks h x hx with h' | ⟨hm, h'⟩
      · exact .inl h'
      · exact .inr ⟨List.mem_cons_of_mem _ hm, h'⟩
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
        obtain ⟨⟨⟨rfl, h8⟩, hov⟩, hb⟩ := hc
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inr ⟨List.mem_cons_self, h8, hov, hb⟩
        · rcases fastWords_sound ws ks h x hx with h' | ⟨hm, h'⟩
          · exact .inl h'
          · exact .inr ⟨List.mem_cons_of_mem _ hm, h'⟩
      · simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact .inl h.1
        · exact fastWords_sound ws (k :: ks) h.2 x hx
termination_by ws ks _ _ _ => ws.length + ks.length

/-- The words that `wordsOk` accepts: checked by `wordOk`, or known, of eight bytes, overlapped by
no write, the known words in order and apart. -/
theorem wordsOk_sound {L : Layout} {S : SState} {ws : List Write} (h : wordsOk L S ws = true)
    {w : Write} (hw : w ∈ ws) : wordOk L S w = true ∨ (w ∈ S.known ∧ w.n = 8 ∧
      firstOverlap w.r w.off 8 S.mem = none ∧ wordBasic L w = true ∧ sortedB S.known = true) := by
  unfold wordsOk at h
  split at h
  · rename_i hs
    rcases fastWords_sound _ _ h w hw with h' | ⟨h1, h2, h3, h4⟩
    · exact .inl h'
    · exact .inr ⟨h1, h2, h3, h4, hs⟩
  · exact .inl (List.all_eq_true.mp h w hw)

section
variable [Kraken.Labels] {L : Layout} {A B T : CutT} {V : Nat → BitVec 64} {S : SState}
  {mA mB : MachineData}

theorem Layout.env_regions (L : Layout) (m : MachineData) (V : Nat → BitVec 64) :
    (L.env m V).regions = L.at m V := rfl

theorem Layout.env_vars (L : Layout) (m : MachineData) (V : Nat → BitVec 64) :
    (L.env m V).vars = V := rfl

/-- A label region's base is its label. -/
theorem Layout.base_label (L : Layout) {m : MachineData} {V : Nat → BitVec 64} {p : Label × Nat}
    (hp : p ∈ L.labels) : (L.env m V).base p.2 = (Kraken.Labels.label! p.1).toBitVec := by
  obtain ⟨⟨⟨b, n⟩, i⟩, hmem, hq⟩ := List.mem_filterMap.mp hp
  cases b with
  | reg r => cases hq
  | var i => cases hq
  | label l =>
    cases hq
    have hi := List.mem_zipIdx_iff_getElem?.mp hmem
    simp only [Env.base, Layout.env_regions, Layout.at, List.getElem?_map, hi, Option.map_some,
      Option.getD_some, Base.addr]

/-- At a leaf where the template's bases hold, the regions are where they were. -/
theorem Layout.at_eq (hm : Match (L.env mA V) S mB) (hb : L.basesOk B = true)
    (hr : B.regs.all (regOk S) = true) : L.at mB V = L.at mA V := by
  unfold Layout.at
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.getElem_map]
  congr 1
  have hi : i < L.regions.length := by simpa using h1
  have hb' := List.all_eq_true.mp hb (L.regions[i], i) (List.mem_zipIdx_iff_getElem?.mpr (by simp [hi]))
  generalize hp : L.regions[i] = p at hb'
  obtain ⟨b, n⟩ := p
  cases b with
  | label l => rfl
  | var j => rfl
  | reg r =>
    simp only [beq_iff_eq] at hb'
    have hmem : (r, Sym.ptr i 0) ∈ B.regs := mem_of_lookup (fun _ _ ↦ Reg64.eq_of_beq) hb'
    have hok := List.all_eq_true.mp hr _ hmem
    simp only [regOk, Bool.and_eq_true, beq_iff_eq] at hok
    rw [Base.addr, hm.regs r _ hok.2]
    simp only [Sym.eval, Env.base, Layout.env_regions, Layout.at, List.getElem?_map,
      List.getElem?_eq_getElem hi, hp, Option.map_some, Option.getD_some, Base.addr]
    simp

/-- **A machine at a template**, from what the template says of it: its environment well formed,
the registers, the words, the vector registers and the regions' alignments. -/
theorem AtCut.of {T : CutT} {m : MachineData} (hwf : (L.env m V).WFRo)
    (hreg : ∀ p ∈ T.regs, m.regs.get64 p.1 = p.2.eval (L.env m V))
    (hword : ∀ w ∈ T.words, ∀ i < w.n, m.dmem.get? ((L.env m V).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (L.env m V)) i))
    (hvreg : ∀ p ∈ T.vregs, VecOk (L.env m V) p.2 (m.zmms.get512 p.1))
    (hal : ∀ q ∈ L.aligns, ((alignFact q.1 q.2).1.eval (L.env m V)).toNat < 1) :
    AtCut L T V m := by
  refine ⟨hwf, ?_⟩
  have h0 : Match (L.env m V) (initRo L.ro (L.regions.map (·.2)) T.regs L.labels
      (L.aligns.map fun p => alignFact p.1 p.2)) m := by
    refine match_ofMachine_ro ?_ (Cfg.allOf_of_forall hreg)
      (Cfg.allOf_of_forall fun p hp ↦ L.base_label hp) (Cfg.allOf_of_forall fun p hp ↦ ?_) trivial
    · show RegionsOk (L.regions.map (·.2)) (L.at m V)
      unfold Layout.at
      generalize L.regions = rs
      induction rs with
      | nil => trivial
      | cons p rs ih => exact ⟨rfl, ih⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hal q hq
  exact { h0 with
    known := hword
    vregs := fun r ls h ↦ hvreg (r, ls) (Cfg.vlookup_mem h) }

/-- A word of the template holds at the machine. -/
theorem AtCut.word {T : CutT} {m : MachineData} (h : AtCut L T V m) {w : Write} (hw : w ∈ T.words)
    {i : Nat} (hi : i < w.n) : m.dmem.get? ((L.env m V).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (L.env m V)) i) :=
  h.2.known w hw i hi

/-- A register of the template holds at the machine. -/
theorem AtCut.reg {T : CutT} {m : MachineData} (h : AtCut L T V m) {r : Reg64} {v : Sym}
    (hl : T.regs.lookup r = some v) : m.regs.get64 r = v.eval (L.env m V) := by
  refine h.2.regs r v ?_
  show ((initRo L.ro (L.regions.map (·.2)) T.regs L.labels
    (L.aligns.map fun p => alignFact p.1 p.2)).regs[r.idx]?).getD none = some v
  simp only [initRo, init]
  rw [allRegs_map_getElem?, hl]
  rfl

/-- A vector register of the template holds at the machine. -/
theorem AtCut.vreg {T : CutT} {m : MachineData} (h : AtCut L T V m) {r : RegMm} {ls : List Sym}
    (hl : vlookup r T.vregs = some ls) : VecOk (L.env m V) ls (m.zmms.get512 r) :=
  h.2.vregs r ls hl

/-- The regions' alignments hold at the machine. -/
theorem AtCut.align {T : CutT} {m : MachineData} (h : AtCut L T V m) {q : Nat × Nat}
    (hq : q ∈ L.aligns) : ((alignFact q.1 q.2).1.eval (L.env m V)).toNat < 1 :=
  h.2.bounds _ _ (List.mem_map.mpr ⟨q, hq, rfl⟩)

/-- Two machines whose regions are at the same places: closed values are the same in both. -/
theorem eval_closed_at {m m' : MachineData} (hat : L.at m' V = L.at m V) {s : Sym}
    (hs : closedB s = true) : s.eval (L.env m' V) = s.eval (L.env m V) :=
  eval_closed (e1 := L.env m' V) (e2 := L.env m V) rfl hat s hs

/-- **The edge**: at a leaf `S` of a walk from a cut, where `B` holds, the machine is at `B`. -/
theorem AtCut.edge (hA : AtCut L A V mA) (hm : Match (L.env mA V) S mB)
    (hck : edgeOk L S B = true) : AtCut L B V mB := by
  simp only [edgeOk, Bool.and_eq_true] at hck
  obtain ⟨⟨⟨hb, hr⟩, hw⟩, hvr⟩ := hck
  have hat := Layout.at_eq hm hb hr
  have hwfA := hA.1
  have hreg : (L.env mB V).regions = (L.env mA V).regions := hat
  have htr : ∀ s, closedB s = true → s.eval (L.env mB V) = s.eval (L.env mA V) :=
    fun _ ↦ eval_closed_at hat
  have hbase : ∀ r, (L.env mB V).base r = (L.env mA V).base r := fun r ↦ by
    simp only [Env.base, hreg]
  have hkept := hm.kept_ro hwfA
  have hmK := hm.withKnownMemory
  refine AtCut.of
    { noWrap := fun r b n h ↦ hwfA.noWrap r b n (hreg ▸ h)
      mapped := fun r b n h i hi ↦ hkept _ (hwfA.mapped r b n (hreg ▸ h) i hi)
      disjointOf := fun r r' b b' n n' hro hne h1 h2 ↦
        hwfA.disjointOf r r' b b' n n' hro hne (hreg ▸ h1) (hreg ▸ h2) }
    (fun p hp ↦ ?_) (fun w hwm i hi ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
  · have hok := List.all_eq_true.mp hr p hp
    simp only [regOk, Bool.and_eq_true, beq_iff_eq] at hok
    rw [hm.regs _ _ hok.2]
    exact (htr _ hok.1).symm
  · obtain ⟨hc, hn, hreg', hl⟩ : closedB w.v = true ∧ w.n ≤ 8 ∧
        (L.regions[w.r]?.any fun p => decide (w.off + w.n ≤ p.2)) = true ∧
        ∀ env : Env, (loadSym (S.mem ++ S.known) w.r w.off w.n).eval env = w.v.eval env := by
      rcases wordsOk_sound hw hwm with hok | ⟨hk, h8, hov, hb, hs⟩
      · simp only [wordOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        obtain ⟨⟨⟨hc, hn⟩, hreg'⟩, hl⟩ := hok
        exact ⟨hc, hn, hreg', fun _ ↦ by rw [hl]⟩
      · simp only [wordBasic, Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨hc, hn⟩, hreg'⟩ := hb
        exact ⟨hc, hn, hreg', fun _ ↦ by rw [loadSym_known hov hk h8 hs, eval_mkBytes, bytesOf_08]⟩
    cases hrw : L.regions[w.r]? with
    | none => simp [hrw] at hreg'
    | some p =>
    obtain ⟨bs, sz⟩ := p
    simp only [hrw, Option.any_some, decide_eq_true_eq] at hreg'
    have hR : (L.env mA V).regions[w.r]? = some (bs.addr mA V, sz) := by
      simp only [Layout.env_regions, Layout.at, List.getElem?_map, hrw, Option.map_some]
    show mB.dmem.get? _ = _
    rw [hbase, Env.base_eq hR, hmK.mem w.r _ sz hR (w.off + i) (by omega),
      memByte_eq_ro hwfA hR (by omega), ← Match.byteOf_loadSym hmK hwfA hR hreg' hn hi]
    simp only [hl, htr _ hc]
  · have hok := List.all_eq_true.mp hvr p hp
    simp only [vregOk, Bool.and_eq_true, beq_iff_eq] at hok
    intro j hj
    rw [hm.vregs p.1 p.2 hok.2 j hj]
    exact (htr _ (vlaneAt_closed hok.1 j)).symm
  · rw [htr _ (by simp [alignFact, closedB])]
    exact hA.align hq

end

section
variable [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
  {L : Layout} {V : Nat → BitVec 64}

/-- What a chain keeps from `m` to `m'`: the regions where they were, the memory outside them and
in the read-only regions, the mapped bytes, the direction flag and RBP. -/
@[expose] def Keeps (L : Layout) (V : Nat → BitVec 64) (m m' : MachineData) : Prop :=
  L.at m' V = L.at m V ∧ (∀ a, (L.env m V).Outside a → m'.dmem.get? a = m.dmem.get? a) ∧
    (∀ r b n, (L.env m V).regions[r]? = some (b, n) → r ∈ L.ro → ∀ i < n,
      m'.dmem.get? (b + BitVec.ofNat 64 i) = m.dmem.get? (b + BitVec.ofNat 64 i)) ∧
    Kept m.dmem m'.dmem ∧ m'.df = m.df ∧ m'.regs.get64 .rbp = m.regs.get64 .rbp

theorem Keeps.refl (m : MachineData) : Keeps L V m m :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl, fun _ h ↦ h, rfl, rfl⟩

theorem Keeps.trans {m m' m'' : MachineData} (h : Keeps L V m m') (h' : Keeps L V m' m'') :
    Keeps L V m m'' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := h'
  refine ⟨h1'.trans h1, fun a ha ↦ ?_, fun r b n hb hr i hi ↦ ?_, fun a ha ↦ h4' a (h4 a ha),
    h5'.trans h5, h6'.trans h6⟩
  · have ha' : (L.env m' V).Outside a := by
      unfold Env.Outside at ha ⊢
      rwa [Layout.env_regions, h1]
    rw [h2' a ha', h2 a ha]
  · have hb' : (L.env m' V).regions[r]? = some (b, n) := by rw [Layout.env_regions, h1]; exact hb
    rw [h3' r b n hb' hr i hi, h3 r b n hb hr i hi]

/-- **No write in a read-only region**: its bytes are the cut's. -/
theorem ro_kept {env : Env} {S : SState} {m' : MachineData} (hwf : env.WFRo)
    (hm : Match env S m')
    (hS : ∀ w ∈ S.mem, w.r ∉ env.roRegions ∧ ∃ b sz, env.regions[w.r]? = some (b, sz) ∧ w.off + w.n ≤ sz)
    {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) (hr : r ∈ env.roRegions)
    {i : Nat} (hi : i < n) : m'.dmem.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (b + BitVec.ofNat 64 i) := by
  refine hm.get?_mem0_ro hwf ?_
  rintro ⟨w, hw, b', sz', hR', h1, h2⟩
  obtain ⟨hro, b'', sz'', hR'', hle⟩ := hS w hw
  rw [hR'] at hR''
  cases hR''
  have hne : w.r ≠ r := fun h ↦ hro (h ▸ hr)
  have hd := hwf.disjointOf w.r r b' b sz' n hro hne hR' hb
  have hnb := hwf.noWrap r b n hb
  rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
  omega

theorem leafOk_mem {S : SState} {m : MachineData} (h : leafOk L S = true) :
    ∀ w ∈ S.mem, w.r ∉ (L.env m V).roRegions ∧
      ∃ b sz, (L.env m V).regions[w.r]? = some (b, sz) ∧ w.off + w.n ≤ sz := by
  intro w hw
  simp only [leafOk, Bool.and_eq_true] at h
  have h' := List.all_eq_true.mp h.1 w hw
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h'
  obtain ⟨hro, hreg⟩ := h'
  refine ⟨hro, ?_⟩
  cases hr : L.regions[w.r]? with
  | none => simp [hr] at hreg
  | some p =>
    simp only [hr, Option.any_some, decide_eq_true_eq] at hreg
    exact ⟨p.1.addr m V, p.2, by simp [Layout.env_regions, Layout.at, hr], hreg⟩

/-- **The edge's keeping**: at a leaf of a walk from a cut, whose writes are in writable regions, what
a chain keeps is kept. -/
theorem leaf_keeps {A B : CutT} {S : SState} {mA mB : MachineData}
    (hA : AtCut L A V mA) (hm : Match (L.env mA V) S mB) (hedge : edgeOk L S B = true)
    (hleaf : leafOk L S = true) : Keeps L V mA mB := by
  have hl := hleaf
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at hl
  simp only [edgeOk, Bool.and_eq_true] at hedge
  exact ⟨Layout.at_eq hm hedge.1.1.1 hedge.1.1.2, fun a ha ↦ (hm.outside a ha).trans rfl,
    fun r b n hb hr i hi ↦ ro_kept hA.1 hm (leafOk_mem hleaf) hb hr hi, hm.kept_ro hA.1, hm.df,
    hm.regs .rbp _ hl.2⟩

/-- **One walk of a chain**: a walk from template `T` at `i` with one leaf, at whose state the projection holds, and whose stop puts the machine at `j`. -/
theorem walk_one (hp : Placed code k) {T : CutT} {i j : Nat} {lf : Leaf}
    (hrun : run code jt cuts i (L.S T) = some [lf])
    (hedge : edgeOk L lf.S (proj L lf.S) = true) (hleaf : leafOk L lf.S = true)
    (hret : ∀ env, lf.stop.RetOk env k)
    (hstop : ∀ env st', env.vars = V → lf.stop.Ok env k st' → st'.pc = Host.addrOf (k + j))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hA : AtCut L T V st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧
      AtCut L (proj L lf.S) V st'.data ∧ Keeps L V st.data st'.data) st := by
  refine walk_then hp hrun hA.1 ⟨hret _, trivial⟩ hpc hA.2 ⟨fun st' ⟨hm, _, hok⟩ ↦ .done _ ?_, trivial⟩
  exact ⟨hstop _ _ rfl hok, hA.edge hm hedge, leaf_keeps hA hm hedge hleaf⟩

/-- **A chain of walks**: from template `T` at directive `i`, the machine reaches the chain's last
template at its directive, keeping the regions and the memory outside them. -/
theorem chain_ok (hp : Placed code k) :
    ∀ (ss : List Step) (T : CutT) (i : Nat) {Te : CutT} {ie : Nat} (st : MachineState),
      runChain L code jt cuts T i ss = some (Te, ie) → JumpsOk V ss →
      st.pc = Host.addrOf (k + i) → AtCut L T V st.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + ie) ∧
        AtCut L Te V st'.data ∧ Keeps L V st.data st'.data) st
  | [], T, i, Te, ie, st, h, _, hpc, hA => by
    simp only [runChain, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .done _ ⟨hpc, hA, Keeps.refl _⟩
  | s :: ss, T, i, Te, ie, st, h, hJ, hpc, hA => by
    unfold runChain at h
    split at h
    · rename_i lf hrun
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hedge, hleaf⟩ := hc
        -- The next walks, from the projection at `j`.
        have hnext : ∀ j, runChain L code jt cuts (proj L lf.S) j ss = some (Te, ie) →
            JumpsOk V ss → (∀ env, lf.stop.RetOk env k) →
            (∀ env st', env.vars = V → lf.stop.Ok env k st' → st'.pc = Host.addrOf (k + j)) →
            Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + ie) ∧
              AtCut L Te V st'.data ∧ Keeps L V st.data st'.data) st := by
          intro j hc hJ' hret hstop
          refine (walk_one hp hrun hedge hleaf hret hstop hpc hA).bind fun st1 ⟨hpc1, hA1, hk1⟩ ↦ ?_
          exact (chain_ok hp ss _ j st1 hc hJ' hpc1 hA1).mono fun st2 ⟨h1, h2, hk2⟩ ↦
            ⟨h1, h2, hk1.trans hk2⟩
        split at h
        · rename_i j hstop
          exact hnext j h (fun s hs ↦ hJ s (List.mem_cons_of_mem _ hs)) (fun env ↦ by rw [hstop]; trivial)
            fun env st' _ hok ↦ by rw [hstop] at hok; exact hok
        · rename_i t l j t' hstop
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨rfl, hl⟩ := hc
            exact hnext j h (fun s hs ↦ hJ s (List.mem_cons_of_mem _ hs))
              (fun env ↦ by rw [hstop]; trivial) fun env st' hv hok ↦ by
                rw [hstop] at hok
                exact (Stop.Ok.jmpAt_pc hok (hJ _ List.mem_cons_self env hv)).trans (hp.label hl)
          · cases h
        · cases h
      · cases h
    · cases h

end

end

end ProverX64V3Clmul.KeccakGkr.Skip
