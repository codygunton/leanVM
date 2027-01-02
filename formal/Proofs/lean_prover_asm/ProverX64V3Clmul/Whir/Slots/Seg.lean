module

public import ProverX64V3Clmul.Whir.Slots.SegTerms
public import Elf.X64.Sym.Cfg.Acc

/-!
# A stretch of vector code, segment by segment (x86-64)

- `Ph`: what stays the same in a stretch: its regions, the registers that point into them, the words of read-only memory that the executor looks up,
  the registers that it does not change, and the ranges that it writes. `Ph.S`: the executor's state at a cut, with the vector registers that it still reads.
- `PSt`: the machine at a cut, `m0` the stretch's start: memory is as there but in the ranges, and each place of the table holds its terms.
- `PSt.walk`: a run from a cut. `PSt.leaf`: what a leaf says of memory and of the places that the next table names. `PSt.seg`: one segment, from cut to cut.
-/

namespace ProverX64V3Clmul.Whir.Slots

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT eq_of_addT expandT den_expandT)

@[expose] public section

/-- **A stretch of vector code.** -/
structure Ph where
  /-- The regions' sizes. -/
  sizes : List Nat
  /-- The regions that it only reads. -/
  ro : List Nat
  labels : List (Label × Nat) := []
  /-- The words that the executor looks up. -/
  words : List Write := []
  /-- The registers that hold an address in a region, or a number. -/
  regs : List (Reg64 × Sym)
  bounds : List (Sym × Nat) := []
  /-- The addresses that the code computes from an index. -/
  aliases : List (Sym × Nat × Int) := []
  /-- The registers that it does not change. -/
  keep : List Reg64 := []
  /-- The ranges that it writes. -/
  lim : List (Nat × Nat × Nat)

/-- The lanes of a vector register as its own places. -/
def own4 (r : RegMm) : List Sym := [.vreg r 0, .vreg r 1, .vreg r 2, .vreg r 3]

/-- The executor's state at a cut: `vl` the vector registers that the code still reads. -/
def Ph.S (p : Ph) (vl : List RegMm) : SState :=
  { initRo p.ro p.sizes p.regs p.labels p.bounds p.aliases with known := p.words, vregs := vl.map fun r ↦ (r, own4 r) }

/-- The environment of the machine `d`, `bs` the regions. -/
def Ph.env (p : Ph) (bs : List (BitVec 64 × Nat)) (d : MachineData) : Env :=
  { Env.ofMachine d bs with roRegions := p.ro }

/-- What a place holds. -/
def Ph.at (p : Ph) [Kraken.Labels] (bs : List (BitVec 64 × Nat)) (d : MachineData) (l : Loc) : BitVec 64 := l.sym.eval (p.env bs d)

/-- A table: places with their terms. -/
abbrev Tab := List (Loc × List Term)

/-- A symbolic value that the regions and labels give. -/
def closedV : Sym → Bool
  | .ptr _ _ | .lit _ | .label _ => true
  | .bin _ _ a b => closedV a && closedV b
  | _ => false

/-- A symbolic value that the regions, the labels and the registers `keep` give. -/
def stabV (keep : List Reg64) : Sym → Bool
  | .ptr _ _ | .lit _ | .label _ => true
  | .reg r => keep.any (· == r)
  | .bin _ _ a b => stabV keep a && stabV keep b
  | _ => false

/-- The executor's value of a place. -/
def symAt (S : SState) : Loc → Option Sym
  | .vr r j => if j < 8 then (S.vreg r).map fun ls ↦ vlaneAt ls j else none
  | .mem r o => match S.regions[r]? with
    | some n => if o + 8 ≤ n then some (loadSym S.mem r o 8) else none
    | none => none

/-- The table at a leaf, for the places `live`. -/
def tabAt (tab : Tab) (S : SState) : List Loc → Option Tab
  | [] => some []
  | l :: ls => match (symAt S l).bind (nfA fun g ↦ List.lookup g tab) with
    | some t => (tabAt tab S ls).map fun r ↦ (l, t) :: r
    | none => none

/-- The check of a cut's registers and words against a leaf. -/
def Ph.ok (p : Ph) (S : SState) (vl : List RegMm) : Bool :=
  p.regs.all (fun q ↦ stabV p.keep q.2 && decide (S.reg q.1 = some q.2)) && p.bounds.all (fun q ↦ stabV p.keep q.1) &&
    p.aliases.all (fun q ↦ stabV p.keep q.1) && p.words.all (fun w ↦ stabV p.keep w.v && decide (firstOverlap w.r w.off w.n S.mem = none) &&
      (match p.sizes[w.r]? with | some n => decide (w.off + w.n ≤ n) | none => false)) &&
    vl.all fun r ↦ match S.vreg r with | some ls => decide (ls.length ≤ 4) | none => false

/-- The check of what every leaf keeps. -/
def Ph.keeps (p : Ph) (S : SState) : Bool := writesWithin S p.lim && p.keep.all fun r ↦ decide (S.reg r = some (.reg r))

/-- The check that a leaf changes no register but `ch`. -/
def sameRegs (S0 S : SState) (ch : List Reg64) : Bool := allRegs.all fun r ↦ ch.any (· == r) ||
  (match S0.reg r, S.reg r with | some v, some v' => decide (v = v') | _, _ => false)

/-- **One segment**, from the directive `i` to `j`: the table at its end, when every check holds. -/
def Ph.segT (p : Ph) (code : List Directive) (i j : Nat) (vl vl' : List RegMm) (live : List Loc) (tab : Tab) : Option Tab :=
  match run code (jumpTable code) [j] i (p.S vl) with
  | some [⟨[], S, .at j'⟩] => if (decide (j' = j) && p.keeps S && p.ok S vl') = true then tabAt tab S live else none
  | _ => none

/-- Every place of `tab'` holds in `tab` terms of the same value. -/
def sameT (tab tab' : Tab) : Bool := tab'.all fun e ↦ match List.lookup e.1 tab with
  | some l => decide (addT l e.2 = [])
  | none => false

/-- The table of those of the places `cand` whose terms are known. -/
def tabAuto (tab : Tab) (S : SState) (cand : List Loc) : Tab :=
  cand.filterMap fun l ↦ ((symAt S l).bind (nfA fun g ↦ List.lookup g tab)).map fun t ↦ (l, t)

/-- One segment, of whose end the table says what it can of the places `cand`. -/
def Ph.segA (p : Ph) (code : List Directive) (i j : Nat) (vl vl' : List RegMm) (cand : List Loc) (tab : Tab) : Option Tab :=
  match run code (jumpTable code) [j] i (p.S vl) with
  | some [⟨[], S, .at j'⟩] => if (decide (j' = j) && p.keeps S && p.ok S vl') = true then some (tabAuto tab S cand) else none
  | _ => none

/-- **New names for computed words**: at the places of `xs` the table `tab` holds the terms that `D` gives the names of `xs`. -/
def nameT (D : Nat → List Term) (xs tab : Tab) : Option Tab :=
  if (xs.all fun e ↦ match List.lookup e.1 tab with
    | some l => decide (addT l (expandT D e.2) = [])
    | none => false) = true then some (tab.map fun e ↦ match List.lookup e.1 xs with
    | some l => (e.1, l)
    | none => e) else none

variable [Host]

/-- **What a machine of the stretch keeps of its start `m0`**, with its table. -/
structure Kept0 (p : Ph) (bs : List (BitVec 64 × Nat)) (m0 : MachineData) (b : Nat → BitVec 64) (tab : Tab) (d : MachineData) : Prop where
  kept : Kept m0.dmem d.dmem
  same : SameOutside m0.dmem d.dmem (InLim (p.env bs m0) p.lim)
  keep : ∀ r ∈ p.keep, d.regs.get64 r = m0.regs.get64 r
  df : d.df = m0.df
  tab : ∀ e ∈ tab, p.at bs d e.1 = den b e.2

/-- **The machine at a cut.** -/
structure PSt (p : Ph) (bs : List (BitVec 64 × Nat)) (k i : Nat) (m0 : MachineData) (vl : List RegMm) (b : Nat → BitVec 64) (tab : Tab) (st : MachineState) :
    Prop extends Kept0 p bs m0 b tab st.data where
  pc : st.pc = Host.addrOf (k + i)
  sz : RegionsOk p.sizes bs
  lab : ∀ q ∈ p.labels, (p.env bs st.data).base q.2 = (Kraken.Labels.label! q.1).toBitVec
  al : ∀ q ∈ p.aliases, q.1.eval (p.env bs st.data) = (p.env bs st.data).base q.2.1 + BitVec.ofInt 64 q.2.2
  wf : (p.env bs st.data).WFRo
  m : Match (p.env bs st.data) (p.S vl) st.data

/-- The regions are within the bytes that the code may read and write. -/
def Ph.In (p : Ph) (Rd Wr : BitVec 64 → Prop) (bs : List (BitVec 64 × Nat)) : Prop :=
  ∀ (r : Nat) (b : BitVec 64) (n : Nat), bs[r]? = some (b, n) → ∀ i < n, Rd (b + BitVec.ofNat 64 i) ∧ (r ∉ p.ro → Wr (b + BitVec.ofNat 64 i))

end

public section

theorem closedV_eval [Kraken.Labels] {env env' : Env} (h : env.regions = env'.regions) : ∀ {s : Sym}, closedV s = true → s.eval env = s.eval env'
  | .ptr _ _, _ => by simp only [Sym.eval, Env.base, h]
  | .lit _, _ | .label _, _ => rfl
  | .bin _ _ a b, hs => by
    simp only [closedV, Bool.and_eq_true] at hs
    simp only [Sym.eval, closedV_eval h hs.1, closedV_eval h hs.2]
  | .reg _, hs | .var _, hs | .load _ _ _, hs | .loadx _ _ _ _, hs | .retAddr, hs | .vreg _ _, hs | .un _ _ _, hs | .tern _ _ _ _ _, hs
  | .ite _ _ _, hs => by simp [closedV] at hs

theorem any_some {o : Option Tab} {f : Tab → Bool} (h : o.any f = true) : ∃ t, o = some t ∧ f t = true := by
  cases o with
  | none => cases h
  | some t => exact ⟨t, rfl, h⟩

theorem stabV_eval [Kraken.Labels] {env env' : Env} (h : env.regions = env'.regions) {keep : List Reg64} (hk : ∀ r ∈ keep, env.regs r = env'.regs r) :
    ∀ {s : Sym}, stabV keep s = true → s.eval env = s.eval env'
  | .ptr _ _, _ => by simp only [Sym.eval, Env.base, h]
  | .lit _, _ | .label _, _ => rfl
  | .reg r, hs => by
    obtain ⟨q, hq, he⟩ := List.any_eq_true.1 hs
    exact hk r (Reg64.eq_of_beq he ▸ hq)
  | .bin _ _ a b, hs => by
    simp only [stabV, Bool.and_eq_true] at hs
    simp only [Sym.eval, stabV_eval h hk hs.1, stabV_eval h hk hs.2]
  | .var _, hs | .load _ _ _, hs | .loadx _ _ _ _, hs | .retAddr, hs | .vreg _ _, hs | .un _ _ _, hs | .tern _ _ _ _ _, hs | .ite _ _ _, hs => by
    simp [stabV] at hs

/-- A mapped word of a region is the executor's load. -/
theorem load_word {env : Env} (hwf : env.WFRo) {r o n : Nat} {b : BitVec 64} (hb : env.regions[r]? = some (b, n)) (hle : o + 8 ≤ n) :
    env.load r o 8 = word env.mem0 (b + BitVec.ofNat 64 o) := by
  have hget : ∀ i < 8, env.mem0.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      some ((env.mem0.get? (env.base r + BitVec.ofNat 64 (o + i))).getD 0) := fun i hi ↦ by
    rw [addr_add, Env.base_eq hb]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hwf.mapped r b n hb (o + i) (by omega))
    rw [hy]
    rfl
  unfold word
  rw [loadInt_of_get? _ _ 8 _ hget]
  rfl

variable [Host] {p : Ph} {bs : List (BitVec 64 × Nat)} {k i : Nat} {m0 : MachineData} {vl : List RegMm} {b : Nat → BitVec 64} {tab : Tab}
  {st : MachineState} {Rd Wr : BitVec 64 → Prop} {tr : MachineState → (MachineState → Prop) → Prop} {code : List Directive}

/-- **A word of a region** at a machine of the stretch. -/
theorem Ph.at_mem {d : MachineData} (hwf : (p.env bs d).WFRo) {r o n : Nat} {a : BitVec 64} (hb : bs[r]? = some (a, n)) (hle : o + 8 ≤ n) :
    p.at bs d (.mem r o) = word d.dmem (a + BitVec.ofNat 64 o) := load_word hwf hb hle

/-- **A run from a cut.** -/
theorem PSt.walk (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k) (hin : p.In Rd Wr bs) (h : PSt p bs k i m0 vl b tab st)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts i (p.S vl) = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (p.env bs st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (p.env bs st.data) k st' → Eventually tr R st') lv) : Eventually tr R st :=
  walk_thenR (fun s P h ↦ .single (hlift s P h)) hp hw h.wf hret (fun r a n hb j hj ↦ (hin r a n hb j hj).1) (fun r a n hb hr j hj ↦ (hin r a n hb j hj).2 hr) h.pc h.m cont

theorem PSt.wf' (h : PSt p bs k i m0 vl b tab st) {S : SState} {d : MachineData} (hm : Match (p.env bs st.data) S d) : (p.env bs d).WFRo :=
  ⟨h.wf.noWrap, fun r a n hb j hj ↦ hm.kept_ro h.wf _ (h.wf.mapped r a n hb j hj), h.wf.disjointOf⟩

/-- **The executor's value of a place** is what the place holds. -/
theorem PSt.sym_eq (h : PSt p bs k i m0 vl b tab st) {S : SState} {d : MachineData} (hm : Match (p.env bs st.data) S d) {l : Loc} {s : Sym}
    (hs : symAt S l = some s) : p.at bs d l = s.eval (p.env bs st.data) := by
  cases l with
  | vr r j =>
    simp only [Slots.symAt] at hs
    split at hs
    · rename_i hj
      obtain ⟨ls, h1, rfl⟩ := Option.map_eq_some_iff.mp hs
      exact hm.vregs r ls h1 j (by simp only [AvxWidth.bits]; omega)
    · cases hs
  | mem r o =>
    simp only [Slots.symAt] at hs
    split at hs
    · rename_i n hn
      split at hs
      · rename_i hle
        cases hs
        obtain ⟨a, ha⟩ := hm.regions r n hn
        rw [Ph.at_mem (h.wf' hm) ha hle]
        have h1 := (hm.loadSym_ro h.wf ha hle (by omega)).1
        unfold word
        rw [h1]
        show BitVec.ofInt 64 ((BitVec.toNat _ : Nat) : Int) = _
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · cases hs
    · cases hs

omit [Host] in
theorem mem_lookup {l : Tab} {a : Loc} {c : List Term} (h : List.lookup a l = some c) : (a, c) ∈ l := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    rw [List.lookup_cons] at h
    split at h
    · rename_i he
      cases h
      rw [eq_of_beq he]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem PSt.tab_eq (h : PSt p bs k i m0 vl b tab st) {S : SState} {d : MachineData} (hm : Match (p.env bs st.data) S d) :
    ∀ {live : List Loc} {tab' : Tab}, tabAt tab S live = some tab' → ∀ e ∈ tab', p.at bs d e.1 = den b e.2
  | [], _, ht, e, he => by cases ht; cases he
  | l :: ls, tab', ht, e, he => by
    unfold Slots.tabAt at ht
    split at ht
    · rename_i t h1
      obtain ⟨r, h2, rfl⟩ := Option.map_eq_some_iff.mp ht
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨s, h3, h4⟩ := Option.bind_eq_some_iff.mp h1
        rw [h.sym_eq hm h3]
        exact nfA_sound (fun g l hl ↦ h.tab _ (mem_lookup hl)) h4
      · exact h.tab_eq hm h2 e he
    · cases ht

/-- **A machine that has a cut's registers, words and vector registers is described by it.** -/
theorem Ph.match_S {d : MachineData} (sz : RegionsOk p.sizes bs) (lab : ∀ q ∈ p.labels, (p.env bs d).base q.2 = (Kraken.Labels.label! q.1).toBitVec)
    (hr : ∀ q ∈ p.regs, d.regs.get64 q.1 = q.2.eval (p.env bs d)) (hb : ∀ q ∈ p.bounds, (q.1.eval (p.env bs d)).toNat < q.2)
    (ha : ∀ q ∈ p.aliases, q.1.eval (p.env bs d) = (p.env bs d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hk : ∀ w ∈ p.words, ∀ i < w.n, d.dmem.get? ((p.env bs d).base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval (p.env bs d)) i))
    (hv : ∀ r ∈ vl, ∀ j, 4 ≤ j → j < 8 → lane64 (d.zmms.get512 r) j = 0) : Match (p.env bs d) (p.S vl) d :=
  { match_ofMachine_ro (ro := p.ro) sz (allOf_of_forall hr) (allOf_of_forall lab) (allOf_of_forall hb) (allOf_of_forall ha) with
    known := hk
    vregs := fun r ls h ↦ by
      obtain ⟨r', hr', he⟩ := List.mem_map.mp (vlookup_mem h)
      cases he
      intro j hj
      simp only [AvxWidth.bits] at hj
      have hj : j < 8 := by omega
      by_cases h4 : 4 ≤ j
      · rw [hv r hr' j h4 hj]
        show _ = Sym.eval _ ((own4 r).getD j (.lit 0))
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [own4] using h4)]
        rfl
      · interval_cases j <;> rfl }

/-- **What a leaf keeps and holds.** -/
theorem PSt.leaf (h : PSt p bs k i m0 vl b tab st) {S : SState} {d : MachineData} (hm : Match (p.env bs st.data) S d) (hk : p.keeps S = true)
    {live : List Loc} {tab' : Tab} (ht : tabAt tab S live = some tab') : Kept0 p bs m0 b tab' d := by
  simp only [Ph.keeps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
  refine ⟨h.kept.trans (hm.kept_ro h.wf), (h.same.trans (hm.sameOutside_within h.wf hk.1)).mono fun a ha ↦ ha.elim id id, fun r hr ↦ ?_, hm.df.trans h.df,
    h.tab_eq hm ht⟩
  exact (hm.regs r _ (hk.2 r hr)).trans (h.keep r hr)

/-- **From a leaf to the next cut.** -/
theorem PSt.next (h : PSt p bs k i m0 vl b tab st) {S : SState} {st' : MachineState} (hm : Match (p.env bs st.data) S st'.data) {j : Nat}
    (hpc : st'.pc = Host.addrOf (k + j)) (hk : p.keeps S = true) {vl' : List RegMm} (ho : p.ok S vl' = true)
    {live : List Loc} {tab' : Tab} (ht : tabAt tab S live = some tab') : PSt p bs k j m0 vl' b tab' st' := by
  have hk' := hk
  simp only [Ph.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ho
  simp only [Ph.keeps, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk'
  obtain ⟨⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩, h4⟩ := ho
  have cl : ∀ {s : Sym}, stabV p.keep s = true → s.eval (p.env bs st.data) = s.eval (p.env bs st'.data) := fun hs ↦
    stabV_eval (env := p.env bs st.data) (env' := p.env bs st'.data) rfl (fun r hr ↦ (hm.regs r _ (hk'.2 r hr)).symm) hs
  have al : ∀ q ∈ p.aliases, q.1.eval (p.env bs st.data) = (p.env bs st.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := h.al
  refine { h.leaf hm hk ht with pc := hpc, sz := h.sz, lab := h.lab, al := fun q hq ↦ ?_, wf := h.wf' hm, m := ?_ }
  · rw [← cl (h2' q hq)]
    exact al q hq
  refine Ph.match_S h.sz h.lab (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun w hw t ht ↦ ?_) fun r hr t h5 h6 ↦ ?_
  · exact (hm.regs _ _ (h1 q hq).2).trans (cl (h1 q hq).1)
  · rw [← cl (h2 q hq)]
    exact h.m.bounds _ _ hq
  · rw [← cl (h2' q hq)]
    exact al q hq
  · obtain ⟨⟨h5, h6⟩, h7⟩ := h3 w hw
    rw [← cl h5, ← h.m.known w hw t ht]
    split at h7
    · rename_i n hn
      obtain ⟨a, ha⟩ := h.m.regions w.r n hn
      have ha : bs[w.r]? = some (a, n) := ha
      have h7 := of_decide_eq_true h7
      have e : ∀ d, (p.env bs d).base w.r = a := fun d ↦ Env.base_eq (env := p.env bs d) ha
      rw [e, e, hm.mem w.r a n ha (w.off + t) (by omega)]
      unfold memByte
      rw [findWrite_none h6 (by omega) (by omega)]
    · cases h7
  · have h7 := h4 r hr
    split at h7
    · rename_i ls hl
      have h7 := of_decide_eq_true h7
      rw [hm.vregs r ls hl t (by simp only [AvxWidth.bits]; omega)]
      unfold vlaneAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    · cases h7

/-- **One segment of the stretch.** -/
theorem PSt.seg (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k) (hin : p.In Rd Wr bs) (h : PSt p bs k i m0 vl b tab st)
    {j : Nat} {vl' : List RegMm} {live : List Loc} {tab' : Tab} (hc : p.segT code i j vl vl' live tab = some tab') {R : MachineState → Prop}
    (cont : ∀ st', PSt p bs k j m0 vl' b tab' st' → Eventually tr R st') : Eventually tr R st := by
  unfold Ph.segT at hc
  split at hc
  · rename_i S j' hw
    split at hc
    · rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h1
      exact h.walk hlift hp hin hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ cont st' (h.next hm hpc h1 h2 hc), trivial⟩
    · cases hc
  · cases hc

/-- **Another table** of the same values. -/
theorem Kept0.same_tab {d : MachineData} (h : Kept0 p bs m0 b tab d) {tab' : Tab} (ht : sameT tab tab' = true) : Kept0 p bs m0 b tab' d :=
  ⟨h.kept, h.same, h.keep, h.df, fun e he ↦ by
    have h1 := List.all_eq_true.mp ht e he
    split at h1
    · rename_i l hl
      rw [h.tab _ (mem_lookup hl)]
      exact eq_of_addT (of_decide_eq_true h1)
    · cases h1⟩

/-- **New names** stand for what the code computed. -/
theorem PSt.name {st0 : MachineData} (h : PSt p bs k i st0 vl b tab st) {D : Nat → List Term} (hD : ∀ n, den b (D n) = b n) {xs tab' : Tab} (ht : nameT D xs tab = some tab') :
    PSt p bs k i st0 vl b tab' st := by
  unfold nameT at ht
  split at ht
  · rename_i hx
    cases ht
    refine { h with tab := fun e he ↦ ?_ }
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 he
    split
    · rename_i l hl
      have h1 := List.all_eq_true.mp hx _ (mem_lookup hl)
      split at h1
      · rename_i l' hl'
        rw [h.tab _ (mem_lookup hl'), eq_of_addT (of_decide_eq_true h1), den_expandT hD]
      · cases h1
    · exact h.tab q hq
  · cases ht

/-- **One segment**, with the table that it finds. -/
theorem PSt.segA (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k) (hin : p.In Rd Wr bs) (h : PSt p bs k i m0 vl b tab st)
    {j : Nat} {vl' : List RegMm} {cand : List Loc} {tab' : Tab} (hc : p.segA code i j vl vl' cand tab = some tab') {R : MachineState → Prop}
    (cont : ∀ st', PSt p bs k j m0 vl' b tab' st' → Eventually tr R st') : Eventually tr R st := by
  unfold Ph.segA at hc
  split at hc
  · rename_i S j' hw
    split at hc
    · rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h1
      cases hc
      refine h.walk hlift hp hin hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ cont st' { h.next hm hpc h1 h2 (live := []) (tab' := []) rfl with tab := fun e he ↦ ?_ }, trivial⟩
      obtain ⟨l, -, hl⟩ := List.mem_filterMap.1 he
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hl
      obtain ⟨s, h3, h4⟩ := Option.bind_eq_some_iff.1 ht
      exact (h.sym_eq hm h3).trans (nfA_sound (fun g l hl ↦ h.tab _ (mem_lookup hl)) h4)
    · cases hc
  · cases hc

/-- The vector registers of a cut are four lanes long. -/
theorem PSt.hi {st0 : MachineData} (h : PSt p bs k i st0 vl b tab st) {r : RegMm} (hr : (p.S vl).vreg r = some (own4 r)) {j : Nat} (h4 : 4 ≤ j) (h8 : j < 8) :
    lane64 (st.data.zmms.get512 r) j = 0 := by
  rw [h.m.vregs r _ hr j (by simp only [AvxWidth.bits]; omega)]
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa [own4] using h4)]
  rfl

theorem PSt.regs_same (h : PSt p bs k i m0 vl b tab st) {S : SState} {d : MachineData} (hm : Match (p.env bs st.data) S d) {ch : List Reg64}
    (hc : sameRegs (p.S vl) S ch = true) {r : Reg64} (hn : r ∉ ch) : d.regs.get64 r = st.data.regs.get64 r := by
  have h1 := List.all_eq_true.mp hc r (by cases r <;> simp [allRegs])
  rcases Bool.or_eq_true _ _ ▸ h1 with h1 | h1
  · obtain ⟨q, hq, he⟩ := List.any_eq_true.1 h1
    exact absurd (Reg64.eq_of_beq he ▸ hq) hn
  · split at h1
    · rename_i v v' h2 h3
      rw [hm.regs r _ h3, h.m.regs r _ h2, of_decide_eq_true h1]
    · cases h1

/-- **A segment with branches**, of which the machine takes only the one to `j`. -/
theorem PSt.segIf (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) (hp : Placed code k) (hin : p.In Rd Wr bs) (h : PSt p bs k i m0 vl b tab st)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts i (p.S vl) = some lv) {S : SState} {j : Nat}
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (p.env bs st.data) k) lv)
    (hsel : AllOf (fun lf ↦ CondsOk (p.env bs st.data) lf.conds → lf.S = S ∧ lf.stop = .at j) lv) {R : MachineState → Prop}
    (cont : ∀ st', Match (p.env bs st.data) S st'.data → st'.pc = Host.addrOf (k + j) → Eventually tr R st') : Eventually tr R st :=
  h.walk hlift hp hin hw hret (allOf_of_forall fun lf hlf st' ⟨hm, hcs, hpc⟩ ↦ by
    obtain ⟨h1, h2⟩ := mem_of_allOf hsel hlf hcs
    rw [h1] at hm
    rw [h2] at hpc
    exact cont st' hm hpc)

end

end ProverX64V3Clmul.Whir.Slots
