module

public import ProverAsm.Bus.X64.Sort.Cells.Ctx
import ProverAsm.Heavy

/-!
# A walk over cells

`Rel`: a machine state is the abstract one: its registers, its cells, the direction flag clear, and memory as at the function's entry `m0` outside what the sort may write.
`go`: a walk of the executor from a state that `Rel` describes, its regions at cells that are there and apart, reaches one of its leaves, and `Rel` describes the state there
by the abstract state after the walk (`next`). The side conditions are arithmetic on indices (`OkAll`, `ApAll`) and equations of addresses (`AlAll`).
-/

namespace ProverAsm.Bus.X64.Sort.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **The machine state `d` is the abstract state `A`**, memory outside `Y.W` as in `m0`. -/
structure Rel (Y : Ctx) (A : Abs) (m0 d : MachineData) : Prop where
  regs : ∀ r, d.regs.get64 r = A.r r
  mem : ∀ l, Y.OkR l 1 → ∀ i < l.sz, d.dmem.get? (Y.addr l + BitVec.ofNat 64 i) = some (byteOf (A.M l) i)
  df : d.df = false
  same : SameOutside m0.dmem d.dmem Y.W
  kept : ∀ p, (m0.dmem.get? p).isSome → (d.dmem.get? p).isSome

/-- The regions' cells are there, those that a store may write writable. -/
def OkAll (Y : Ctx) : List Loc → List Rg → Prop
  | [], [] => True
  | l :: ls, r :: rs => (l.sz = r.s ∧ 0 < r.c ∧ (r.ro = true ∨ l.wr = true)) ∧ Y.OkR l r.c ∧ OkAll Y ls rs
  | _, _ => False

/-- One region's cells are apart from the others', unless both are only read. -/
def ApOne (l : Loc) (r : Rg) : List Loc → List Rg → Prop
  | l' :: ls, r' :: rs => (if r.ro && r'.ro then True else l.Apart r.c l' r'.c) ∧ ApOne l r ls rs
  | _, _ => True

/-- The regions' cells are apart, unless both are only read. -/
def ApAll : List Loc → List Rg → Prop
  | l :: ls, r :: rs => ApOne l r ls rs ∧ ApAll ls rs
  | _, _ => True

/-- The values `al` are addresses in the region at the cell `l`. -/
def AlOne [Kraken.Labels] (Y : Ctx) (A : Abs) (ls : List Loc) (l : Loc) : List (Sym × Int) → Prop
  | [] => True
  | x :: al => ev A ls x.1 = Y.addr l + BitVec.ofInt 64 x.2 ∧ AlOne Y A ls l al

/-- The walk's aliases hold. -/
def AlAll [Kraken.Labels] (Y : Ctx) (A : Abs) (ls : List Loc) : List Loc → List Rg → Prop
  | l :: ls', r :: rs => AlOne Y A ls l r.al ∧ AlAll Y A ls ls' rs
  | _, _ => True

/-- The conditions of a path. -/
def CondsA [Kraken.Labels] (A : Abs) (ls : List Loc) : List (SBool × Bool) → Prop
  | [] => True
  | c :: cs => evB A ls c.1 = c.2 ∧ CondsA A ls cs

/-- Where a path stops. -/
def StopA [Host] (A : Abs) (ls : List Loc) (k : Nat) (st : MachineState) : Stop → Prop
  | .at i => st.pc = Host.addrOf (k + i)
  | .call l i => st.pc = Kraken.Labels.label! l ∧ retOf st.data = Host.addrOf (k + i)
  | .callAt t i => st.pc = Int64.ofBitVec (ev A ls t) ∧ retOf st.data = Host.addrOf (k + i)
  | .jmpAt t => st.pc = Int64.ofBitVec (ev A ls t)
  | .ret a => st.pc = Int64.ofBitVec (ev A ls a)
  | .out l => st.pc = Kraken.Labels.label! l
  | .stuck i => st.pc = Host.addrOf (k + i)

/-- The walk's check: its values are known, and a call returns to directive `ri`. -/
def okWalk (rs : List Rg) (ri : Nat) (lv : List Leaf) : Bool :=
  lv.all (fun lf ↦ okLeaf rs lf && match lf.stop with | .call _ i | .callAt _ i => i == ri | _ => true) && (aliasOf 0 rs).all fun x ↦ okS (shape rs) x.1

end

public section

theorem okAll_get {Y : Ctx} : ∀ {ls : List Loc} {rs : List Rg}, OkAll Y ls rs → ls.length = rs.length ∧ ∀ {r : Nat} {l : Loc} {g : Rg}, ls[r]? = some l → rs[r]? = some g →
    (l.sz = g.s ∧ 0 < g.c ∧ (g.ro = true ∨ l.wr = true)) ∧ Y.OkR l g.c
  | [], [], _ => ⟨rfl, fun h ↦ by simp at h⟩
  | l :: ls, r :: rs, ⟨h1, h2, h3⟩ => by
    obtain ⟨i1, i2⟩ := okAll_get h3
    refine ⟨by simp [i1], fun {n l' g} e1 e2 ↦ ?_⟩
    match n with
    | 0 => simp at e1 e2; subst e1 e2; exact ⟨h1, h2⟩
    | n + 1 => exact i2 (by simpa using e1) (by simpa using e2)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem apOne_get {l : Loc} {r : Rg} : ∀ {ls : List Loc} {rs : List Rg}, ApOne l r ls rs → ∀ {n : Nat} {l' : Loc} {g : Rg}, ls[n]? = some l' → rs[n]? = some g →
    (r.ro = true ∧ g.ro = true) ∨ l.Apart r.c l' g.c
  | l1 :: ls, r1 :: rs, ⟨h1, h2⟩, n, l', g, e1, e2 => by
    match n with
    | 0 =>
      simp at e1 e2; subst e1 e2
      split at h1
      · rename_i h; exact .inl (by simpa using h)
      · exact .inr h1
    | n + 1 => exact apOne_get h2 (by simpa using e1) (by simpa using e2)
  | [], _, _, _, _, _, e1, _ => by simp at e1
  | _ :: _, [], _, _, _, _, _, e2 => by simp at e2

theorem apAll_get : ∀ {ls : List Loc} {rs : List Rg}, ApAll ls rs → ∀ {n n' : Nat} {l l' : Loc} {g g' : Rg}, n ≠ n' → ls[n]? = some l → rs[n]? = some g → ls[n']? = some l' → rs[n']? = some g' →
    (g.ro = true ∧ g'.ro = true) ∨ l.Apart g.c l' g'.c
  | l1 :: ls, r1 :: rs, ⟨h1, h2⟩, n, n', l, l', g, g', hne, e1, e2, e3, e4 => by
    match n, n' with
    | 0, 0 => exact absurd rfl hne
    | 0, n' + 1 => simp at e1 e2; subst e1 e2; exact apOne_get h1 (by simpa using e3) (by simpa using e4)
    | n + 1, 0 => simp at e3 e4; subst e3 e4; exact (apOne_get h1 (by simpa using e1) (by simpa using e2)).imp And.symm Loc.Apart.symm
    | n + 1, n' + 1 => exact apAll_get (n := n) (n' := n') h2 (by omega) (by simpa using e1) (by simpa using e2) (by simpa using e3) (by simpa using e4)
  | [], _, _, _, _, _, _, _, _, _, e1, _, _, _ => by simp at e1
  | _ :: _, [], _, _, _, _, _, _, _, _, _, e2, _, _ => by simp at e2

theorem mem_roOf : ∀ {rs : List Rg} {n m : Nat}, m ∈ roOf n rs ↔ ∃ i g, m = n + i ∧ rs[i]? = some g ∧ g.ro = true
  | [], n, m => by simp [roOf]
  | r :: rs, n, m => by
    have ih := mem_roOf (rs := rs) (n := n + 1) (m := m)
    have key : (∃ i g, m = n + i ∧ (r :: rs)[i]? = some g ∧ g.ro = true) ↔ (m = n ∧ r.ro = true) ∨ ∃ i g, m = n + 1 + i ∧ rs[i]? = some g ∧ g.ro = true := by
      constructor
      · rintro ⟨i, g, h1, h2, h3⟩
        match i with
        | 0 => simp at h2; subst h2; exact .inl ⟨h1, h3⟩
        | i + 1 => exact .inr ⟨i, g, by omega, by simpa using h2, h3⟩
      · rintro (⟨h1, h2⟩ | ⟨i, g, h1, h2, h3⟩)
        · exact ⟨0, r, h1, rfl, h2⟩
        · exact ⟨i + 1, g, by omega, by simpa using h2, h3⟩
    rw [key, roOf]
    split
    · rename_i h; rw [List.mem_cons, ih]; simp [h]
    · rename_i h; rw [ih]; simp [h]

theorem alOne_get [Kraken.Labels] {Y : Ctx} {A : Abs} {ls : List Loc} {l : Loc} : ∀ {al : List (Sym × Int)}, AlOne Y A ls l al → ∀ x ∈ al, ev A ls x.1 = Y.addr l + BitVec.ofInt 64 x.2
  | y :: al, ⟨h1, h2⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact alOne_get h2 x hx

theorem alAll_get [Kraken.Labels] {Y : Ctx} {A : Abs} {L : List Loc} : ∀ {ls : List Loc} {rs : List Rg}, ls.length = rs.length → AlAll Y A L ls rs → ∀ n, ∀ y ∈ aliasOf n rs,
    ∃ i l, y.2.1 = n + i ∧ ls[i]? = some l ∧ ev A L y.1 = Y.addr l + BitVec.ofInt 64 y.2.2
  | [], [], _, _, _, y, hy => by simp [aliasOf] at hy
  | l :: ls, r :: rs, hl, ⟨h1, h2⟩, n, y, hy => by
    rw [aliasOf, List.mem_append] at hy
    rcases hy with hy | hy
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      exact ⟨0, l, rfl, rfl, alOne_get h1 x hx⟩
    · obtain ⟨i, l', e1, e2, e3⟩ := alAll_get (by simpa using hl) h2 (n + 1) y hy
      exact ⟨i + 1, l', by omega, by simpa using e2, e3⟩

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {x : α} {y : β} : ∀ {l : List (α × β)}, l.lookup x = some y → (x, y) ∈ l
  | (a, b) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      have e := eq_of_beq e
      subst e
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

section
variable [Host] {Y : Ctx} {A : Abs} {m0 : MachineData} {ls : List Loc} {rs : List Rg}

/-- The walk's environment. -/
private def envOf (Y : Ctx) (A : Abs) (ls : List Loc) (rs : List Rg) (d : MachineData) : Env :=
  { Env.ofMachine d ((ls.zip rs).map fun x ↦ (Y.addr x.1, x.2.s * x.2.c)) (ret := A.x) with roRegions := roOf 0 rs }

omit [Host] in
private theorem envOf_get {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat} : (envOf Y A ls rs d).regions[r]? = some (b, n) ↔ ∃ l g, ls[r]? = some l ∧ rs[r]? = some g ∧ b = Y.addr l ∧ n = g.s * g.c := by
  show ((ls.zip rs).map fun x ↦ (Y.addr x.1, x.2.s * x.2.c))[r]? = _ ↔ _
  rw [List.getElem?_map, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨l, g⟩, h1, h2⟩
    obtain ⟨h3, h4⟩ := List.getElem?_zip_eq_some.mp h1
    cases h2
    exact ⟨l, g, h3, h4, rfl, rfl⟩
  · rintro ⟨l, g, h1, h2, rfl, rfl⟩
    exact ⟨(l, g), List.getElem?_zip_eq_some.mpr ⟨h1, h2⟩, rfl⟩

omit [Host] in
private theorem envOf_base {d : MachineData} {r : Nat} {l : Loc} {g : Rg} (h1 : ls[r]? = some l) (h2 : rs[r]? = some g) : (envOf Y A ls rs d).base r = Y.addr l :=
  Env.base_eq (envOf_get.mpr ⟨l, g, h1, h2, rfl, rfl⟩)

omit [Host] in
private theorem load_cell {d : MachineData} {i : Nat → BitVec 64} {n : Nat} {x : BitVec 64} (hn : n ≤ 8) (h : ∀ j < n, d.dmem.get? (i j) = some (byteOf x j)) :
    BitVec.ofInt 64 (Int.ofBytes ((List.range n).map fun j ↦ (d.dmem.get? (i j)).getD 0)) = lowB n x := by
  rw [show ((List.range n).map fun j ↦ (d.dmem.get? (i j)).getD 0) = (List.range n).map fun j ↦ byteOf x (0 + j) from
    List.map_congr_left fun j hj ↦ by rw [h j (List.mem_range.mp hj), Nat.zero_add]; rfl, ofBytes_byteOf]
  unfold lowB
  split
  · rename_i h8
    subst h8
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  · rw [BitVec.ofInt_natCast]; rfl

private theorem envOf_is {d : MachineData} (hR : Rel Y A m0 d) (hok : OkAll Y ls rs) : Env.Is (envOf Y A ls rs d) A ls (shape rs) where
  regs r := hR.regs r
  ret := rfl
  load r o n s c h1 h2 h3 h4 h5 := by
    obtain ⟨hl, hget⟩ := okAll_get hok
    unfold shape at h1
    rw [List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨g, hg, e⟩ := h1
    cases e
    obtain ⟨l, hl'⟩ : ∃ l, ls[r]? = some l := by
      have := (List.getElem?_eq_some_iff.mp hg).1
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨⟨e1, e2, -⟩, e3⟩ := hget hl' hg
    have hc : cell ls r o = l.add (o / l.sz) := by unfold cell; rw [List.getD_eq_getElem?_getD, hl']; rfl
    rw [hc, e1]
    unfold Env.load
    rw [envOf_base hl' hg]
    refine load_cell (by omega) fun j hj ↦ ?_
    have hsz : (l.add (o / g.s)).sz = l.sz := by cases l <;> rfl
    have := hR.mem _ (Ctx.okR_add e3 h4) j (by omega)
    rw [Ctx.addr_add e3 h4, BitVec.add_assoc, ← BitVec.ofNat_add, e1] at this
    rwa [show g.s * (o / g.s) + j = o + j by have := Nat.div_add_mod o g.s; omega] at this

omit [Host] in
private theorem byte_toNat (hY : Y.Ok) {l : Loc} {c i : Nat} (h : Y.OkR l c) (hc : 0 < c) (hi : i < l.sz * c) : (Y.addr l + BitVec.ofNat 64 i).toNat = (Y.addr l).toNat + i := by
  have := Ctx.wrap_of hY h hc
  exact toNat_add_ofNat _ _ (by omega)

omit [Host] in
private theorem wf (hY : Y.Ok) {d : MachineData} (hR : Rel Y A m0 d) (hok : OkAll Y ls rs) (hap : ApAll ls rs) : (envOf Y A ls rs d).WFRo := by
  obtain ⟨hl, hget⟩ := okAll_get hok
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hro hne h h' ↦ ?_⟩
  · obtain ⟨l, g, h1, h2, rfl, rfl⟩ := envOf_get.mp h
    obtain ⟨⟨e1, e2, -⟩, e3⟩ := hget h1 h2
    rw [← e1]
    exact Ctx.wrap_of hY e3 e2
  · obtain ⟨l, g, h1, h2, rfl, rfl⟩ := envOf_get.mp h
    obtain ⟨⟨e1, e2, -⟩, e3⟩ := hget h1 h2
    have hs : 0 < g.s := by rw [← e1]; cases l <;> exact Nat.succ_pos _
    have hj : i / g.s < g.c := by rw [Nat.div_lt_iff_lt_mul hs, Nat.mul_comm]; exact hi
    have hsz : (l.add (i / g.s)).sz = l.sz := by cases l <;> rfl
    have := hR.mem _ (Ctx.okR_add e3 hj) (i % g.s) (by rw [hsz, e1]; exact Nat.mod_lt _ hs)
    rw [Ctx.addr_add e3 hj, BitVec.add_assoc, ← BitVec.ofNat_add, e1, Nat.div_add_mod] at this
    show (d.dmem.get? _).isSome
    rw [this]; rfl
  · obtain ⟨l, g, h1, h2, rfl, rfl⟩ := envOf_get.mp h
    obtain ⟨l', g', h1', h2', rfl, rfl⟩ := envOf_get.mp h'
    obtain ⟨⟨e1, e2, e4⟩, e3⟩ := hget h1 h2
    obtain ⟨⟨e1', e2', -⟩, e3'⟩ := hget h1' h2'
    have hro' : g.ro ≠ true := fun h ↦ hro (mem_roOf.mpr ⟨r, g, by omega, h2, h⟩)
    have := (apAll_get hap hne h1 h2 h1' h2').resolve_left fun h ↦ hro' h.1
    rw [← e1, ← e1']
    exact Ctx.apart_of hY e3 e3' e2 e2' (.inl (e4.resolve_left hro')) this

omit [Host] in
/-- A write of the walk, by its region. -/
private theorem okW_get {w : Write} (h : okW rs w = true) : ∃ g, rs[w.r]? = some g ∧ g.ro = false ∧ w.n = g.s ∧ w.off % g.s = 0 ∧ w.off / g.s < g.c ∧ 0 < g.s ∧ okS (shape rs) w.v = true := by
  unfold okW at h
  split at h
  · rename_i g hg
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨g, hg, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · cases h

private theorem memByte_cell {E : Env} (hE : Env.Is E A ls (shape rs)) (hok : OkAll Y ls rs) (hap : ApAll ls rs) {r j i : Nat} {l : Loc} {g : Rg} {b : BitVec 64} (h1 : ls[r]? = some l) (h2 : rs[r]? = some g)
    (hj : j < g.c) (hi : i < g.s) (h0 : E.mem0.get? (b + BitVec.ofNat 64 (g.s * j + i)) = some (byteOf (A.M (l.add j)) i)) :
    ∀ ws : List Write, (∀ w ∈ ws, okW rs w = true) → memByte E ws r b (g.s * j + i) = some (byteOf (memUpd A ls ws (l.add j)) i)
  | [], _ => h0
  | w :: ws, hw => by
    obtain ⟨-, hget⟩ := okAll_get hok
    have ih := memByte_cell hE hok hap h1 h2 hj hi h0 ws fun w h ↦ hw w (List.mem_cons_of_mem _ h)
    obtain ⟨g', f1, f2, f3, f4, f5, f6, f7⟩ := okW_get (hw w List.mem_cons_self)
    obtain ⟨⟨e1, e2, -⟩, e3⟩ := hget h1 h2
    have hq := Nat.div_add_mod w.off g'.s
    rw [f4, Nat.add_zero] at hq
    unfold memByte at ih ⊢
    rw [findWrite_cons]
    by_cases hr : w.r = r
    · subst hr
      rw [h2] at f1
      cases f1
      have hc : cell ls w.r w.off = l.add (w.off / g.s) := by unfold cell; rw [List.getD_eq_getElem?_getD, h1]; simp only [Option.getD_some, e1]
      by_cases hjj : w.off / g.s = j
      · have hof : w.off = g.s * j := by rw [← hjj]; omega
        rw [ite_eq_left ⟨rfl, by omega, by omega⟩, memUpd, ite_eq_left (by rw [hc, hjj]), ev_eq hE _ f7]
        simp only
        rw [show g.s * j + i - w.off = i by omega]
      · rw [ite_eq_right (fun h ↦ hjj ?_), memUpd, ite_eq_right (fun h ↦ hjj ?_)]
        · exact ih
        · rw [hc] at h; exact (Loc.add_inj e3 hj f5 h).symm
        · obtain ⟨-, a1, a2⟩ := h
          rw [f3] at a2
          rcases Nat.lt_trichotomy (w.off / g.s) j with h | h | h
          · have := Nat.mul_le_mul_left g.s (show w.off / g.s + 1 ≤ j from h); rw [Nat.mul_succ] at this; omega
          · exact h
          · have := Nat.mul_le_mul_left g.s (show j + 1 ≤ w.off / g.s from h); rw [Nat.mul_succ] at this; omega
    · rw [ite_eq_right (fun h ↦ hr h.1), memUpd, ite_eq_right ?_]
      · exact ih
      · obtain ⟨l', h1'⟩ : ∃ l', ls[w.r]? = some l' := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp f1).1; have := (okAll_get hok).1; omega)⟩
        have hap' := (apAll_get hap hr h1' f1 h1 h2).resolve_left fun h ↦ by rw [f2] at h; cases h.1
        have e1' := (hget h1' f1).1.1
        have hc : cell ls w.r w.off = l'.add (w.off / g'.s) := by unfold cell; rw [List.getD_eq_getElem?_getD, h1']; simp only [Option.getD_some, e1']
        rw [hc]
        exact (hap'.ne f5 hj).symm

/-- **A byte in no region that may be written is as before.** -/
private theorem unchanged {d d' : MachineData} {S : SState} (hm : Match (envOf Y A ls rs d) S d') (hw : ∀ w ∈ S.mem, okW rs w = true) {p : BitVec 64}
    (hp : ∀ (r : Nat) (l : Loc) (g : Rg), ls[r]? = some l → rs[r]? = some g → g.ro = false → ¬((Y.addr l).toNat ≤ p.toNat ∧ p.toNat < (Y.addr l).toNat + g.s * g.c)) : d'.dmem.get? p = d.dmem.get? p := by
  by_cases ho : (envOf Y A ls rs d).Outside p
  · exact hm.outside p ho
  · simp only [Env.Outside, Classical.not_forall, Classical.not_not] at ho
    obtain ⟨r, b, n, hr, h1, h2⟩ := ho
    obtain ⟨l, g, e1, e2, rfl, rfl⟩ := envOf_get.mp hr
    have hro : g.ro = true := by
      cases h : g.ro
      · exact absurd ⟨h1, h2⟩ (hp r l g e1 e2 h)
      · rfl
    have he : p = Y.addr l + BitVec.ofNat 64 (p.toNat - (Y.addr l).toNat) := by
      apply BitVec.eq_of_toNat_eq
      have := p.isLt
      rw [toNat_add_ofNat _ _ (by omega)]; omega
    have hno : ∀ i ws, (∀ w ∈ ws, okW rs w = true) → findWrite r i ws = none := fun i ws h ↦ by
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        rw [findWrite_cons, ite_eq_right ?_, ih fun w hw ↦ h w (List.mem_cons_of_mem _ hw)]
        rintro ⟨rfl, -⟩
        obtain ⟨g', f1, f2, -⟩ := okW_get (h w List.mem_cons_self)
        rw [e2] at f1
        cases f1
        rw [hro] at f2
        cases f2
    have := hm.mem r _ _ hr (p.toNat - (Y.addr l).toNat) (by omega)
    rw [← he] at this
    rw [this, memByte, hno _ _ hw]
    exact congrArg d.dmem.get? he.symm

/-- **After a leaf** the machine is the abstract state after the walk. -/
private theorem rel_next (hY : Y.Ok) {d d' : MachineData} (hR : Rel Y A m0 d) (hok : OkAll Y ls rs) (hap : ApAll ls rs) {lf : Leaf} (hlf : okLeaf rs lf = true) (hm : Match (envOf Y A ls rs d) lf.S d') :
    Rel Y (next A ls lf.S) m0 d' := by
  have hE := envOf_is hR hok
  obtain ⟨hlen, hget⟩ := okAll_get hok
  simp only [okLeaf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hlf
  obtain ⟨⟨⟨⟨h16, hregs⟩, hws⟩, -⟩, -⟩ := hlf
  have inW : ∀ (r : Nat) (l : Loc) (g : Rg), ls[r]? = some l → rs[r]? = some g → g.ro = false → ∀ p : BitVec 64, (Y.addr l).toNat ≤ p.toNat ∧ p.toNat < (Y.addr l).toNat + g.s * g.c → Y.W p := fun r l g h1 h2 h3 p hp ↦ by
    obtain ⟨⟨e1, e2, e4⟩, e3⟩ := hget h1 h2
    exact Ctx.W_of hY e3 e2 (e4.resolve_left (by rw [h3]; decide)) hp.1 (by rw [e1]; exact hp.2)
  refine ⟨fun r ↦ ?_, fun l hl i hi ↦ ?_, hm.df.trans hR.df, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hr : r.idx < lf.S.regs.length := by rw [h16]; cases r <;> decide
    have h1 := hregs _ (List.getElem_mem hr)
    have h2 : lf.S.reg r = lf.S.regs[r.idx] := by unfold SState.reg; rw [List.getElem?_eq_getElem hr]; rfl
    show _ = regOf A ls lf.S r
    cases h3 : lf.S.regs[r.idx] with
    | none => rw [h3] at h1; cases h1
    | some v =>
      rw [h3] at h1 h2
      rw [hm.regs r v h2, regOf, h2, Option.map_some, Option.getD_some, ev_eq hE v h1]
  · show _ = some (byteOf (memUpd A ls lf.S.mem l) i)
    by_cases hin : ∃ (r : Nat) (l0 : Loc) (g : Rg) (j : Nat), ls[r]? = some l0 ∧ rs[r]? = some g ∧ j < g.c ∧ l0.add j = l
    · obtain ⟨r, l0, g, j, h1, h2, hj, rfl⟩ := hin
      obtain ⟨⟨e1, e2, e4⟩, e3⟩ := hget h1 h2
      have hsz : (l0.add j).sz = l0.sz := by cases l0 <;> rfl
      rw [hsz, e1] at hi
      have h0 := hR.mem _ hl i (by rw [hsz, e1]; exact hi)
      rw [Ctx.addr_add e3 hj, BitVec.add_assoc, ← BitVec.ofNat_add, e1] at h0 ⊢
      have hlt : g.s * j + i < g.s * g.c := by have := Nat.mul_le_mul_left g.s (show j + 1 ≤ g.c from hj); rw [Nat.mul_succ] at this; omega
      rw [hm.mem r _ _ (envOf_get.mpr ⟨l0, g, h1, h2, rfl, rfl⟩) _ hlt]
      exact memByte_cell hE hok hap h1 h2 hj hi h0 _ hws
    · have hno : ∀ (r : Nat) (l0 : Loc) (g : Rg), ls[r]? = some l0 → rs[r]? = some g → ∀ j < g.c, l0.add j ≠ l := fun r l0 g h1 h2 j hj h ↦ hin ⟨r, l0, g, j, h1, h2, hj, h⟩
      have hM : ∀ ws : List Write, (∀ w ∈ ws, okW rs w = true) → memUpd A ls ws l = A.M l := fun ws h ↦ by
        induction ws with
        | nil => rfl
        | cons w ws ih =>
          rw [memUpd, ite_eq_right ?_, ih fun w hw ↦ h w (List.mem_cons_of_mem _ hw)]
          intro e
          obtain ⟨g', f1, f2, f3, f4, f5, f6, -⟩ := okW_get (h w List.mem_cons_self)
          obtain ⟨l', h1'⟩ : ∃ l', ls[w.r]? = some l' := ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp f1).1; omega)⟩
          refine hno _ _ _ h1' f1 _ f5 ?_
          rw [e]; unfold cell; rw [List.getD_eq_getElem?_getD, h1']; simp only [Option.getD_some, (hget h1' f1).1.1]
      rw [hM _ hws, unchanged hm hws fun r l0 g h1 h2 h3 ↦ ?_]
      · exact hR.mem l hl i hi
      · obtain ⟨⟨e1, e2, e4⟩, e3⟩ := hget h1 h2
        have hwr := e4.resolve_left (by rw [h3]; decide)
        have := Ctx.apart_of hY hl e3 (by decide) e2 (.inr hwr) (Loc.apart_of_not hl e3 hwr (hno r l0 g h1 h2))
        have hb := byte_toNat hY hl (by decide) (i := i) (by omega)
        rw [hb, ← e1]; omega
  · rw [unchanged hm hws fun r l g h1 h2 h3 h ↦ hp (inW r l g h1 h2 h3 p h)]
    exact hR.same p hp
  · by_cases hp' : ∀ (r : Nat) (l : Loc) (g : Rg), ls[r]? = some l → rs[r]? = some g → g.ro = false → ¬((Y.addr l).toNat ≤ p.toNat ∧ p.toNat < (Y.addr l).toNat + g.s * g.c)
    · rw [unchanged hm hws hp']
      exact hR.kept p hp
    · simp only [Classical.not_forall, Classical.not_not] at hp'
      obtain ⟨r, l, g, h1, h2, -, h4, h5⟩ := hp'
      have he : p = Y.addr l + BitVec.ofNat 64 (p.toNat - (Y.addr l).toNat) := by
        apply BitVec.eq_of_toNat_eq
        have := p.isLt
        rw [toNat_add_ofNat _ _ (by omega)]; omega
      have hr : (envOf Y A ls rs d).regions[r]? = some (Y.addr l, g.s * g.c) := envOf_get.mpr ⟨l, g, h1, h2, rfl, rfl⟩
      rw [he, hm.mem r _ _ hr _ (by omega), memByte]
      split
      · rfl
      · exact (wf hY hR hok hap).mapped r _ _ hr _ (by omega)

/-- **A walk over cells.** -/
theorem go {k : Nat} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {i ri : Nat} {lv : List Leaf} (hp : Placed code k) (hw : run code jt cuts i (S0 rs) = some lv) (hc : okWalk rs ri lv = true)
    (hY : Y.Ok) {st : MachineState} (hx : A.x = (Host.addrOf (k + ri)).toBitVec) (hR : Rel Y A m0 st.data) (hpc : st.pc = Host.addrOf (k + i)) (hok : OkAll Y ls rs) (hap : ApAll ls rs) (hal : AlAll Y A ls ls rs)
    {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', Rel Y (next A ls lf.S) m0 st'.data → CondsA A ls lf.conds → StopA A ls k st' lf.stop → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  simp only [okWalk, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨hc1, hc2⟩ := hc
  obtain ⟨hlen, hget⟩ := okAll_get hok
  have hE := envOf_is hR hok
  have hm : Match (envOf Y A ls rs st.data) (S0 rs) st.data := by
    refine Match.mk (fun r v h ↦ ?_) ⟨fun b h ↦ ?_, fun b h ↦ ?_, fun b h ↦ ?_, fun b h ↦ ?_⟩ (fun r n h ↦ ?_) (fun _ _ _ _ _ _ ↦ rfl) (fun l r h ↦ ?_) (fun x n h ↦ ?_) (fun x r o h ↦ ?_)
      (fun _ _ ↦ rfl) (fun w hw ↦ ?_) rfl (fun r ls h ↦ ?_) rfl
    · cases r <;> (cases h; rfl)
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · have h : (rs.map fun r ↦ r.s * r.c)[r]? = some n := h
      rw [List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨g, hg, rfl⟩ := h
      have := (List.getElem?_eq_some_iff.mp hg).1
      exact ⟨_, envOf_get.mpr ⟨_, g, List.getElem?_eq_getElem (show r < ls.length by omega), hg, rfl, rfl⟩⟩
    · cases h
    · cases h
    · have hmem := lookup_mem h
      obtain ⟨j, l, e1, e2, e3⟩ := alAll_get hlen hal 0 _ hmem
      have hj : rs[j]? = some (rs[j]'(by have := (List.getElem?_eq_some_iff.mp e2).1; omega)) := List.getElem?_eq_getElem _
      simp only [Nat.zero_add] at e1
      subst e1
      rw [ev_eq hE _ (hc2 _ hmem)] at e3
      rw [envOf_base e2 hj]
      exact e3
    · cases hw
    · cases h
  refine walk_cases hp hw (wf hY hR hok hap) (fun lf hlf ↦ ?_) hpc hm fun lf hlf st' ⟨h1, h2, h3⟩ ↦ ?_
  · have := (hc1 lf hlf).2
    cases hs : lf.stop <;> rw [hs] at this <;> first | trivial | (simp only [beq_iff_eq] at this; subst this; exact hx)
  · have hl := (hc1 lf hlf).1
    have hl' := hl
    simp only [okLeaf, Bool.and_eq_true] at hl'
    refine mem_of_allOf cont hlf st' (rel_next hY hR hok hap hl h1) ?_ ?_
    · have h4 := hl'.1.2
      rw [List.all_eq_true] at h4
      generalize lf.conds = cs at h2 h4
      induction cs with
      | nil => trivial
      | cons c cs ih => exact ⟨(evB_eq hE _ (h4 c List.mem_cons_self)).trans h2.1, ih h2.2 fun c hc ↦ h4 c (List.mem_cons_of_mem _ hc)⟩
    · have h4 := hl'.2
      generalize lf.stop = s at h3 h4
      cases s <;> simp only [StopA] <;> first | exact h3 | (rw [ev_eq hE _ h4]; exact h3)

end

end

#guard_axioms go

end ProverAsm.Bus.X64.Sort.Cells
