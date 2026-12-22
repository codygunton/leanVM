module

public import Elf.X64.Sym
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Cut
meta import Lean.Elab.Deriving.ToExpr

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

/-- Where a region lies: at a register's value at the cut, or at a label. -/
inductive Base
  | reg (r : Reg64)
  | label (l : Label)
  deriving DecidableEq

/-- The address of a base in a machine state. -/
def Base.addr [Kraken.Labels] (m : MachineData) : Base → BitVec 64
  | .reg r => m.regs.get64 r
  | .label l => (Kraken.Labels.label! l).toBitVec

/-- The regions of a stretch of code (each its base and size), the read-only ones, the regions'
alignments `(r, n)` (`n` a power of two) and the candidate words `(r, off, n)` of a projection. -/
structure Layout where
  regions : List (Base × Nat)
  ro : List Nat
  aligns : List (Nat × Nat)
  cands : List (Nat × Nat × Nat)

/-- The regions placed in a machine state. -/
def Layout.at [Kraken.Labels] (L : Layout) (m : MachineData) : List (BitVec 64 × Nat) :=
  L.regions.map fun p => (p.1.addr m, p.2)

/-- The environment of a cut: the machine `m`, the regions placed in it, the variables `V`. -/
def Layout.env [Kraken.Labels] (L : Layout) (m : MachineData) (V : Nat → BitVec 64) : Env :=
  { Env.ofMachine m (L.at m) V with roRegions := L.ro }

/-- The labels at regions' bases. -/
def Layout.labels (L : Layout) : List (Label × Nat) :=
  L.regions.zipIdx.filterMap fun p => match p.1.1 with
    | .label l => some (l, p.2)
    | .reg _ => none

/-- What a cut knows: registers, memory words and vector registers, their values closed. -/
structure CutT where
  regs : List (Reg64 × Sym)
  words : List Write
  vregs : List (RegMm × List Sym)
  deriving DecidableEq, Lean.ToExpr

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
    | .label _ => true

/-- A register of a template at a leaf: closed, and the leaf's. -/
def regOk (S : SState) (p : Reg64 × Sym) : Bool := closedB p.2 && S.reg p.1 == some p.2

/-- A word of a template at a leaf: closed, inside its region, and what the leaf loads there. -/
def wordOk (L : Layout) (S : SState) (w : Write) : Bool :=
  closedB w.v && decide (w.n ≤ 8) && (L.regions[w.r]?.any fun p => decide (w.off + w.n ≤ p.2)) &&
    loadSym (S.mem ++ S.known) w.r w.off w.n == w.v

/-- A vector register of a template at a leaf: its lanes closed, and the leaf's. -/
def vregOk (S : SState) (p : RegMm × List Sym) : Bool := p.2.all closedB && S.vreg p.1 == some p.2

/-- **Template `B` holds at a leaf `S`.** -/
def edgeOk (L : Layout) (S : SState) (B : CutT) : Bool :=
  L.basesOk B && B.regs.all (regOk S) && B.words.all (wordOk L S) && B.vregs.all (vregOk S)

/-- A leaf's state projected on the layout: its closed registers, candidate words and vector
registers. -/
def proj (L : Layout) (S : SState) : CutT where
  regs := allRegs.filterMap fun r => match S.reg r with
    | some v => if closedB v then some (r, v) else none
    | none => none
  words := L.cands.filterMap fun c =>
    let v := loadSym (S.mem ++ S.known) c.1 c.2.1 c.2.2
    if closedB v then some ⟨c.1, c.2.1, c.2.2, v⟩ else none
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
      if edgeOk L lf.S (proj L lf.S) then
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

section
variable [Kraken.Labels] {L : Layout} {A B T : CutT} {V : Nat → BitVec 64} {S : SState}
  {mA mB : MachineData}

theorem Layout.env_regions (L : Layout) (m : MachineData) (V : Nat → BitVec 64) :
    (L.env m V).regions = L.at m := rfl

theorem Layout.env_vars (L : Layout) (m : MachineData) (V : Nat → BitVec 64) :
    (L.env m V).vars = V := rfl

/-- A label region's base is its label. -/
theorem Layout.base_label (L : Layout) {m : MachineData} {V : Nat → BitVec 64} {p : Label × Nat}
    (hp : p ∈ L.labels) : (L.env m V).base p.2 = (Kraken.Labels.label! p.1).toBitVec := by
  obtain ⟨⟨⟨b, n⟩, i⟩, hmem, hq⟩ := List.mem_filterMap.mp hp
  cases b with
  | reg r => cases hq
  | label l =>
    cases hq
    have hi := List.mem_zipIdx_iff_getElem?.mp hmem
    simp only [Env.base, Layout.env_regions, Layout.at, List.getElem?_map, hi, Option.map_some,
      Option.getD_some, Base.addr]

/-- At a leaf where the template's bases hold, the regions are where they were. -/
theorem Layout.at_eq (hm : Match (L.env mA V) S mB) (hb : L.basesOk B = true)
    (hr : B.regs.all (regOk S) = true) : L.at mB = L.at mA := by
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
    · show RegionsOk (L.regions.map (·.2)) (L.at m)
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
theorem eval_closed_at {m m' : MachineData} (hat : L.at m' = L.at m) {s : Sym}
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
  · have hok := List.all_eq_true.mp hw w hwm
    simp only [wordOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨hc, hn⟩, hreg'⟩, hl⟩ := hok
    cases hrw : L.regions[w.r]? with
    | none => simp [hrw] at hreg'
    | some p =>
    obtain ⟨bs, sz⟩ := p
    simp only [hrw, Option.any_some, decide_eq_true_eq] at hreg'
    have hR : (L.env mA V).regions[w.r]? = some (bs.addr mA, sz) := by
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

/-- What a chain keeps from `m` to `m'`: the regions where they were, the memory outside them. -/
@[expose] def Keeps (L : Layout) (V : Nat → BitVec 64) (m m' : MachineData) : Prop :=
  L.at m' = L.at m ∧ ∀ a, (L.env m V).Outside a → m'.dmem.get? a = m.dmem.get? a

theorem Keeps.trans {m m' m'' : MachineData} (h : Keeps L V m m') (h' : Keeps L V m' m'') :
    Keeps L V m m'' := by
  refine ⟨h'.1.trans h.1, fun a ha ↦ ?_⟩
  have ha' : (L.env m' V).Outside a := by
    unfold Env.Outside at ha ⊢
    rwa [Layout.env_regions, h.1]
  rw [h'.2 a ha', h.2 a ha]

/-- **One walk of a chain**: a walk from template `T` at `i` with one leaf, at whose state the projection holds, and whose stop puts the machine at `j`. -/
theorem walk_one (hp : Placed code k) {T : CutT} {i j : Nat} {lf : Leaf}
    (hrun : run code jt cuts i (L.S T) = some [lf])
    (hedge : edgeOk L lf.S (proj L lf.S) = true) (hret : ∀ env, lf.stop.RetOk env k)
    (hstop : ∀ env st', env.vars = V → lf.stop.Ok env k st' → st'.pc = Host.addrOf (k + j))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hA : AtCut L T V st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧
      AtCut L (proj L lf.S) V st'.data ∧ Keeps L V st.data st'.data) st := by
  refine walk_then hp hrun hA.1 ⟨hret _, trivial⟩ hpc hA.2 ⟨fun st' ⟨hm, _, hok⟩ ↦ .done _ ?_, trivial⟩
  have hB := hA.edge hm hedge
  simp only [edgeOk, Bool.and_eq_true] at hedge
  exact ⟨hstop _ _ rfl hok, hB, Layout.at_eq hm hedge.1.1.1 hedge.1.1.2,
    fun a ha ↦ (hm.outside a ha).trans rfl⟩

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
    exact .done _ ⟨hpc, hA, rfl, fun _ _ ↦ rfl⟩
  | s :: ss, T, i, Te, ie, st, h, hJ, hpc, hA => by
    unfold runChain at h
    split at h
    · rename_i lf hrun
      split at h
      · rename_i hedge
        -- The next walks, from the projection at `j`.
        have hnext : ∀ j, runChain L code jt cuts (proj L lf.S) j ss = some (Te, ie) →
            JumpsOk V ss → (∀ env, lf.stop.RetOk env k) →
            (∀ env st', env.vars = V → lf.stop.Ok env k st' → st'.pc = Host.addrOf (k + j)) →
            Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + ie) ∧
              AtCut L Te V st'.data ∧ Keeps L V st.data st'.data) st := by
          intro j hc hJ' hret hstop
          refine (walk_one hp hrun hedge hret hstop hpc hA).bind fun st1 ⟨hpc1, hA1, hk1⟩ ↦ ?_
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
