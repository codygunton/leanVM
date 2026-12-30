module

public import ProverAsm.Commit.X64.RebuildNext.Contract
public import ProverAsm.Commit.X64.RebuildNext.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Term.Alloc
public import ProverAsm.Commit.X64.Mem

/-!
# `Rebuild::new`'s iterator: the regions and the memory along `next`

The regions of a standard cut (`Std`) are `Rg a m0`: the frame, the item, the iterator, `malloc`'s slot, the counter and
the words `g`, `g` and `rows`. `std_cut` gives them to the kit of functions that allocate
(`ProverAsm/Bus/X64/LayoutTables/Term`), with an empty list of regions for the callees. `SrcBlk` is a part of the
slice: only read (`src_kept`). `dirt` says what a cut's dirty bytes are.
-/

namespace ProverAsm.Commit.X64.RebuildNext

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir (UsizesAt)
open ProverAsm.Bus.X64.LayoutTables (NewBlk RtOk rsp_sub apart_of_pt bytes_of_usizeAt)
open ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- The ghosts every cut has. -/
def fixA [Kraken.Labels] (a : NextArgs) : List (Nat × BitVec 64) :=
  [(18, gotAddr "malloc"), (20, a.pn), (23, a.pg), (24, a.pg'), (25, a.pr), (21, a.p),
    (22, BitVec.ofNat 64 a.subs.length), (26, BitVec.ofNat 64 a.n0), (27, BitVec.ofNat 64 a.g),
    (28, BitVec.ofNat 64 (2 ^ a.g))]

/-- Element `i`. -/
abbrev NextArgs.el (a : NextArgs) (i : Nat) : Nat := a.subs.getD i 0

/-- The regions of a standard cut. -/
def Rg [Kraken.Labels] (a : NextArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(rspOf m0 - BitVec.ofNat 64 80, 88), (a.out, 48), (a.it, 48), (gotAddr "malloc", 8), (a.pn, 8), (a.pg, 8),
    (a.pg', 8), (a.pr, 8)]

/-- A cut whose first regions are `rs0`. -/
def Std (c : Cut2) : Bool := c.rs.take 8 == rs0

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {a : NextArgs} {m0 : MachineData} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
  {rel : Option (BitVec 64 → Prop)}

omit [Host] in
theorem ghost [Kraken.Labels] (hx : ∀ p ∈ fixA a, g p.1 = p.2) :
    g 18 = gotAddr "malloc" ∧ g 20 = a.pn ∧ g 23 = a.pg ∧ g 24 = a.pg' ∧ g 25 = a.pr ∧ g 21 = a.p ∧
      g 22 = BitVec.ofNat 64 a.subs.length ∧ g 26 = BitVec.ofNat 64 a.n0 ∧ g 27 = BitVec.ofNat 64 a.g ∧
      g 28 = BitVec.ofNat 64 (2 ^ a.g) := by
  have h : ∀ (i : Nat) (p : Nat × BitVec 64), (fixA a)[i]? = some p → g p.1 = p.2 :=
    fun _ p hp => hx p (List.mem_of_getElem? hp)
  exact ⟨h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl, h 4 _ rfl, h 5 _ rfl, h 6 _ rfl, h 7 _ rfl, h 8 _ rfl,
    h 9 _ rfl⟩

/-- The bases of the frame, the item and the iterator. -/
def Base (a : NextArgs) (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 17 = rspOf m0 - BitVec.ofNat 64 80 ∧ g 5 = a.out ∧ g 4 = a.it

omit [Host] in
theorem base_of [Kraken.Labels] (hpre : NextPre rt S σ0 a m0) (hF : Fixed m0 80 g) : Base a m0 g :=
  ⟨by rw [← hF.base, BitVec.add_sub_cancel], (hF.regs .rdi).trans hpre.2.2.1, (hF.regs .rsi).trans hpre.2.2.2.1⟩

omit [Host] in
/-- **The regions of a standard cut**, from its bases. -/
theorem regions_base [Kraken.Labels] (hb : Base a m0 g) (hx : ∀ p ∈ fixA a, g p.1 = p.2) (hc : Std c = true) {i : Nat}
    (hi : i < 8) : (c.regions g)[i]? = (Rg a m0)[i]? := by
  obtain ⟨h17, h5, h4⟩ := hb
  obtain ⟨h18, h20, h23, h24, h25, -⟩ := ghost hx
  have hr : c.rs[i]? = rs0[i]? := by
    simp only [Std, beq_iff_eq] at hc
    rw [← hc, List.getElem?_take_of_lt hi]
  have he : rs0.map (fun p => (g p.1, p.2)) = Rg a m0 := by
    simp only [rs0, List.map_cons, List.map_nil, Rg, h17, h5, h4, h18, h20, h23, h24, h25]
  rw [Cut.regions_get, hr, ← he, List.getElem?_map]

omit [Host] in
/-- **The regions of a standard cut.** -/
theorem regions8 [Kraken.Labels] (hpre : NextPre rt S σ0 a m0) (hF : Fixed m0 80 g) (hx : ∀ p ∈ fixA a, g p.1 = p.2)
    (hc : Std c = true) {i : Nat} (hi : i < 8) : (c.regions g)[i]? = (Rg a m0)[i]? :=
  regions_base (base_of hpre hF) hx hc hi

/-- The frame's context. -/
theorem ctx (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) : Ctx 80 S [] σ0 m0 :=
  Ctx.of_pre hpre.1 hS fun _ h => absurd h not_inRegions_nil

/-! ## The regions the entry state gives -/

/-- What the entry state says of a region that is not the stack's. -/
def Mem8 [Kraken.Labels] (S : Nat) (σ0 : RtState) (m0 : MachineData) (x : BitVec 64 × Nat) : Prop :=
  Mapped m0.dmem x.1 x.2 ∧ OffStack m0 S x.1 x.2 ∧ (∀ i < x.2, ¬σ0.own (off x.1 i)) ∧ GotApart x.1 x.2

omit [Host] in
theorem usizeAt_mapped {d : DataMem} {p : BitVec 64} {n : Nat} (h : UsizeAt d p n) : Mapped d p 8 := fun i hi => by
  rw [bytes_of_usizeAt h i hi]; rfl

omit [Host] in
theorem list_mapped {d : DataMem} {p : BitVec 64} {xs : List Nat} (h : UsizesAt d p xs) :
    Mapped d p (8 * xs.length) := fun i hi => by
  have := usizeAt_mapped (h.2 (i / 8) (by omega)) (i % 8) (by omega)
  rwa [off, addr_add, Nat.div_add_mod] at this

omit [Host] in
/-- The regions a call writes and the ones it reads. -/
theorem mem_rw_ro [Kraken.Labels] (hpre : NextPre rt S σ0 a m0) :
    (∀ x ∈ a.rw, Mem8 S σ0 m0 x) ∧ (∀ x ∈ a.ro, Mem8 S σ0 m0 x) ∧ (∀ t ∈ a.ro, ∀ r ∈ a.rw, Apart t.1 t.2 r.1 r.2) ∧
      Apart a.out 48 a.it 48 ∧ Apart a.out 48 a.pn 8 ∧ Apart a.it 48 a.pn 8 := by
  obtain ⟨-, -, -, -, hmo, h0, h1, h2, h3, h4, h5, hl, hn, hg, hg', hr, -, -, ⟨hrw, hp⟩, hro, hap⟩ := hpre
  have hit : Mapped m0.dmem a.it 48 := fun i hi => by
    have key : ∀ o n, i / 8 = o → UsizeAt m0.dmem (off a.it (8 * o)) n →
        (m0.dmem.get? (a.it + BitVec.ofNat 64 i)).isSome := fun o n ho hu => by
      have := usizeAt_mapped hu (i % 8) (by omega)
      rwa [off, addr_add, ← ho, Nat.div_add_mod] at this
    have h : i / 8 < 6 := by omega
    match hq : i / 8, h with
    | 0, _ => exact key 0 _ hq (by simpa [off] using h0)
    | 1, _ => exact key 1 _ hq h1
    | 2, _ => exact key 2 _ hq h2
    | 3, _ => exact key 3 _ hq h3
    | 4, _ => exact key 4 _ hq h4
    | 5, _ => exact key 5 _ hq h5
  simp only [NextArgs.rw, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hp
  refine ⟨fun x hx => ⟨?_, hrw x hx⟩, fun x hx => ⟨?_, hro x hx⟩, hap, hp.1.1, hp.1.2, hp.2.1⟩
  · simp only [NextArgs.rw, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hmo
    · exact hit
    · exact usizeAt_mapped hn
  · simp only [NextArgs.ro, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact list_mapped hl
    · exact usizeAt_mapped hg
    · exact usizeAt_mapped hg'
    · exact usizeAt_mapped hr

theorem Mem8.mine (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) {x : BitVec 64 × Nat} (h : Mem8 S σ0 m0 x) {i : Nat}
    (hi : i < x.2) : Mine [] σ0 S m0 (x.1 + BitVec.ofNat 64 i) :=
  mine_of_region (ctx hpre hS) h.1 h.2.1 h.2.2.1 (fun _ _ => not_inRegions_nil) hi

omit [Host] in
theorem mal_sym : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]

omit [Host] in
/-- `malloc`'s slot is apart from the regions. -/
theorem Mem8.got [Kraken.Labels] {x : BitVec 64 × Nat} (h : Mem8 S σ0 m0 x) (hn : 0 < x.2) :
    Apart (gotAddr "malloc") 8 x.1 x.2 :=
  apart_of_pt (by decide) hn fun i hi j hj he => h.2.2.2 _ mal_sym i hi (by rw [he]; exact inRange_add _ hj)

theorem Mem8.frame (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) {x : BitVec 64 × Nat} (h : Mem8 S σ0 m0 x) :
    Apart x.1 x.2 (rspOf m0 - BitVec.ofNat 64 80) 88 :=
  apart_frame (ctx hpre hS) h.2.1.2

/-- **A standard cut, for the kit.** -/
theorem std_cut (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) (hF : Fixed m0 80 g) (hx : ∀ p ∈ fixA a, g p.1 = p.2)
    (hc : Std c = true) : StdCut 80 8 [1, 2, 4] [] σ0 S m0 c g := by
  obtain ⟨hrw, hro, -⟩ := mem_rw_ro hpre
  have hgs := hpre.1.2.2.2.2.1
  have hgo := hpre.1.2.2.2.2.2
  have hm : ∀ x, Mem8 S σ0 m0 x → 0 < x.2 →
      0 < x.2 ∧ NoWrap x.1 x.2 ∧ ∀ j < x.2, Mine [] σ0 S m0 (x.1 + BitVec.ofNat 64 j) := fun x h hn =>
    ⟨hn, h.2.1.1, fun j hj => h.mine hpre hS hj⟩
  refine ⟨by rw [regions8 hpre hF hx hc (by decide)]; rfl, fun i b n hi0 hi h => ?_, fun i hi b n h => ?_,
    fun i hi => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega⟩
  · rw [regions8 hpre hF hx hc hi] at h
    match i, hi0, hi with
    | 1, _, _ => cases h; exact hm (a.out, 48) (hrw _ (by simp [NextArgs.rw])) (by simp)
    | 2, _, _ => cases h; exact hm (a.it, 48) (hrw _ (by simp [NextArgs.rw])) (by simp)
    | 3, _, _ =>
      cases h
      refine ⟨by decide, (hgs.1 _ mal_sym).2.1, fun j hj =>
        ⟨by rw [ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgs mal_sym hj]; rfl, (hgs.1 _ mal_sym).2.2 j hj,
          hgo _ mal_sym j hj, not_inRegions_nil⟩⟩
    | 4, _, _ => cases h; exact hm (a.pn, 8) (hrw _ (by simp [NextArgs.rw])) (by simp)
    | 5, _, _ => cases h; exact hm (a.pg, 8) (hro _ (by simp [NextArgs.ro])) (by simp)
    | 6, _, _ => cases h; exact hm (a.pg', 8) (hro _ (by simp [NextArgs.ro])) (by simp)
    | 7, _, _ => cases h; exact hm (a.pr, 8) (hro _ (by simp [NextArgs.ro])) (by simp)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rw [regions8 hpre hF hx hc (by omega)] at h
    rcases hi with rfl | rfl | rfl <;> cases h
    · exact (hrw (a.out, 48) (by simp [NextArgs.rw])).2.2.2
    · exact (hrw (a.it, 48) (by simp [NextArgs.rw])).2.2.2
    · exact (hrw (a.pn, 8) (by simp [NextArgs.rw])).2.2.2

/-- **A region a call writes, or the frame, is apart from every other region.** -/
theorem rg_apart (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) {i j : Nat} (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4)
    (hj : j < 8) (hne : i ≠ j) {b b' : BitVec 64} {n n' : Nat} (h : (Rg a m0)[i]? = some (b, n))
    (h' : (Rg a m0)[j]? = some (b', n')) : Apart b n b' n' := by
  obtain ⟨hrw, hro, hap, h12, h14, h24⟩ := mem_rw_ro hpre
  have m1 := hrw (a.out, 48) (by simp [NextArgs.rw])
  have m2 := hrw (a.it, 48) (by simp [NextArgs.rw])
  have m4 := hrw (a.pn, 8) (by simp [NextArgs.rw])
  have m5 := hro (a.pg, 8) (by simp [NextArgs.ro])
  have m6 := hro (a.pg', 8) (by simp [NextArgs.ro])
  have m7 := hro (a.pr, 8) (by simp [NextArgs.ro])
  have f1 := m1.frame hpre hS
  have f2 := m2.frame hpre hS
  have f4 := m4.frame hpre hS
  have f5 := m5.frame hpre hS
  have f6 := m6.frame hpre hS
  have f7 := m7.frame hpre hS
  have f3 : Apart (gotAddr "malloc") 8 (rspOf m0 - BitVec.ofNat 64 80) 88 :=
    apart_of_pt (by decide) (by decide) fun i hi j hj he =>
      frame_not_got (ctx hpre hS) (j := j) (by omega) mal_sym hi he.symm
  have g1 := m1.got (by simp)
  have g2 := m2.got (by simp)
  have g4 := m4.got (by simp)
  have q : ∀ t ∈ a.ro, Apart t.1 t.2 a.out 48 ∧ Apart t.1 t.2 a.it 48 ∧ Apart t.1 t.2 a.pn 8 := fun t ht =>
    ⟨hap t ht (a.out, 48) (by simp [NextArgs.rw]), hap t ht (a.it, 48) (by simp [NextArgs.rw]),
      hap t ht (a.pn, 8) (by simp [NextArgs.rw])⟩
  have q5 := q (a.pg, 8) (by simp [NextArgs.ro])
  have q6 := q (a.pg', 8) (by simp [NextArgs.ro])
  have q7 := q (a.pr, 8) (by simp [NextArgs.ro])
  match j, hj with
  | 0, _ => rcases hi with rfl | rfl | rfl | rfl <;> cases h <;> cases h' <;>
      first | exact absurd rfl hne | exact f1 | exact f2 | exact f4
  | 1, _ => rcases hi with rfl | rfl | rfl | rfl <;> cases h <;> cases h' <;>
      first | exact absurd rfl hne | exact Apart.symm f1 | exact Apart.symm h12 | exact Apart.symm h14
  | 2, _ => rcases hi with rfl | rfl | rfl | rfl <;> cases h <;> cases h' <;>
      first | exact absurd rfl hne | exact Apart.symm f2 | exact h12 | exact Apart.symm h24
  | 3, _ => rcases hi with rfl | rfl | rfl | rfl <;> cases h <;> cases h' <;>
      first | exact Apart.symm f3 | exact Apart.symm g1 | exact Apart.symm g2 | exact Apart.symm g4
  | 4, _ => rcases hi with rfl | rfl | rfl | rfl <;> cases h <;> cases h' <;>
      first | exact absurd rfl hne | exact Apart.symm f4 | exact h14 | exact h24
  | 5, _ => rcases hi with rfl | rfl | rfl | rfl <;> cases h <;> cases h' <;>
      first | exact Apart.symm f5 | exact Apart.symm q5.1 | exact Apart.symm q5.2.1 | exact Apart.symm q5.2.2
  | 6, _ => rcases hi with rfl | rfl | rfl | rfl <;> cases h <;> cases h' <;>
      first | exact Apart.symm f6 | exact Apart.symm q6.1 | exact Apart.symm q6.2.1 | exact Apart.symm q6.2.2
  | 7, _ => rcases hi with rfl | rfl | rfl | rfl <;> cases h <;> cases h' <;>
      first | exact Apart.symm f7 | exact Apart.symm q7.1 | exact Apart.symm q7.2.1 | exact Apart.symm q7.2.2

/-! ## The slice -/

/-- `n` elements of the slice from element `i`, at `b`. -/
def SrcBlk (a : NextArgs) (i n : Nat) (b : BitVec 64) : Prop :=
  0 < n ∧ i + n ≤ a.subs.length ∧ b = a.p + BitVec.ofNat 64 (8 * i)

omit [Host] in
theorem SrcBlk.toNat [Kraken.Labels] (hpre : NextPre rt S σ0 a m0) {i n : Nat} {b : BitVec 64} (h : SrcBlk a i n b) :
    b.toNat = a.p.toNat + 8 * i ∧ a.p.toNat + 8 * a.subs.length ≤ 2 ^ 64 := by
  have hnw : NoWrap a.p (8 * a.subs.length) := hpre.2.2.2.2.2.2.2.2.2.2.2.1.1
  unfold NoWrap at hnw
  obtain ⟨h0, h1, rfl⟩ := h
  exact ⟨toNat_add_ofNat _ _ (by omega), hnw⟩

omit [Host] in
/-- A part of the slice is a region of the entry state, apart from the regions a call writes. -/
theorem SrcBlk.mem [Kraken.Labels] (hpre : NextPre rt S σ0 a m0) {i n : Nat} {b : BitVec 64} (h : SrcBlk a i n b) :
    Mem8 S σ0 m0 (b, 8 * n) ∧ ∀ r ∈ a.rw, Apart b (8 * n) r.1 r.2 := by
  obtain ⟨-, hro, hap, -⟩ := mem_rw_ro hpre
  obtain ⟨hm, ⟨hnw, hs⟩, ho, hg⟩ := hro (a.p, 8 * a.subs.length) (by simp [NextArgs.ro])
  obtain ⟨hb, hle⟩ := h.toNat hpre
  obtain ⟨h0, h1, rfl⟩ := h
  dsimp only at hm hnw hs ho hg
  have hsub : ∀ {c : BitVec 64} {m : Nat}, Apart a.p (8 * a.subs.length) c m →
      Apart (a.p + BitVec.ofNat 64 (8 * i)) (8 * n) c m := fun h => Apart.sub h (by omega) (by omega)
  refine ⟨⟨fun j hj => ?_, ⟨by unfold NoWrap; dsimp only; omega, hsub hs⟩, fun j hj => ?_, fun l hl t ht hin => ?_⟩,
    fun r hr => hsub (hap (a.p, 8 * a.subs.length) (by simp [NextArgs.ro]) r hr)⟩
  · dsimp only at hj ⊢; rw [addr_add]; exact hm _ (by omega)
  · dsimp only at hj ⊢; rw [off, addr_add]; exact ho _ (by omega)
  · refine hg l hl t ht (inRange_sub hin (by dsimp only; omega) (by dsimp only; omega))

/-! ## Dirty bytes -/

/-- The ranges `lim` are on the frame below the return address, on what `next` writes, or on a born region. -/
def LimN (c : Cut2) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => ((q.1 == 0 && decide (q.2.2 ≤ 80)) || (q.1 == 1 && decide (q.2.2 ≤ 48)) ||
    (q.1 == 2 && decide (q.2.2 ≤ 16)) || (q.1 == 4 && decide (q.2.2 ≤ 8))) ||
      (c.born.contains q.1 && decide (q.2.2 ≤ sizeAt c.toCut q.1))

/-- **What a cut's dirty bytes are**: the scratch stack, what `next` writes, or the runtime's. -/
theorem dirt (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c P g st rel) (hx : ∀ p ∈ fixA a, g p.1 = p.2)
    (hc : Std c = true) {lim : List (Nat × Nat × Nat)} (hl : LimN c lim = true) {x : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim x) : σ0.own x ∨ scratch m0 S x ∨ NextMem a x ∨ Unm m0 x := by
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hnw := hA.wf.noWrap q.1 b sz hb
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  simp only [LimN, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.contains_eq_mem] at hl
  have hr : ∀ {n : Nat}, q.2.2 ≤ n → b.toNat + n ≤ 2 ^ 64 → InRange b n x := fun h3 h4 =>
    (inRange_iff h4).mpr ⟨by omega, by omega⟩
  rcases hl q hq with (((⟨h0, hs⟩ | ⟨h0, hs⟩) | ⟨h0, hs⟩) | ⟨h0, hs⟩) | ⟨h0, hs⟩
  · rw [h0, regions8 hpre hA.fixed hx hc (by decide)] at hb'
    cases hb'
    rw [rsp_sub (by omega)] at h1 h2
    refine .inr (.inl ?_)
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
    omega
  · rw [h0, regions8 hpre hA.fixed hx hc (by decide)] at hb'
    cases hb'
    exact .inr (.inr (.inl (.inl (hr hs hnw))))
  · rw [h0, regions8 hpre hA.fixed hx hc (by decide)] at hb'
    cases hb'
    exact .inr (.inr (.inl (.inr (.inl (hr hs (by omega))))))
  · rw [h0, regions8 hpre hA.fixed hx hc (by decide)] at hb'
    cases hb'
    exact .inr (.inr (.inl (.inr (.inr (hr hs hnw)))))
  · rw [sizeAt_of hb'] at hs
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := x) (n := sz) (by omega) (by omega)
    rcases hA.born q.1 h0 b sz hb' i hi with h | h
    · rcases out_scratch hC h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact absurd h not_inRegions_nil
    · exact .inr (.inr (.inr (by unfold Unm; rw [h]; rfl)))

/-- **The slice is as at the entry.** -/
theorem src_kept (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c P g st rel) (hx : ∀ p ∈ fixA a, g p.1 = p.2)
    (hc : Std c = true) (hd : LimN c c.dirty = true) {i : Nat} (hi : i < a.subs.length) :
    UsizeAt st.data.dmem (a.p + BitVec.ofNat 64 (8 * i)) (a.el i) := by
  have hsb : SrcBlk a i 1 (a.p + BitVec.ofNat 64 (8 * i)) := ⟨by decide, by omega, rfl⟩
  obtain ⟨hm, hap⟩ := hsb.mem hpre
  have hC := ctx hpre hS
  obtain ⟨hS0, hS1⟩ := hC.stack
  have hu : UsizeAt m0.dmem (a.p + BitVec.ofNat 64 (8 * i)) (a.el i) := by
    have := hpre.2.2.2.2.2.2.2.2.2.2.2.1.2 i hi
    rwa [show a.subs[i] = a.el i by simp [NextArgs.el, hi]] at this
  refine ProverAsm.Bus.X64.LayoutTables.UsizeAt.of_eq hu fun j hj => ?_
  have hmi : Mine [] σ0 S m0 (a.p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := hm.mine hpre hS (i := j) hj
  have hin : InRange (a.p + BitVec.ofNat 64 (8 * i)) 8 (a.p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) :=
    inRange_add _ hj
  have hno : ∀ r ∈ a.rw, ¬InRange r.1 r.2 (a.p + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := fun r hr =>
    not_inRange_of_apart' (hap r hr) hm.2.1.1 ((mem_rw_ro hpre).1 r hr).2.1.1 hin
  refine hA.frame _ fun h => ?_
  rcases h with h | h | h | h
  · rcases dirt hpre hS hA hx hc hd h with h | h | h | h
    · exact hmi.2.1 h
    · refine hmi.2.2.1 ?_
      unfold scratch at h
      unfold scratchRet
      rw [inRange_iff (by rw [rsp_sub hS0]; omega)] at h ⊢
      omega
    · have hit := hno (a.it, 48) (by simp [NextArgs.rw])
      rcases h with h | h | h
      · exact hno (a.out, 48) (by simp [NextArgs.rw]) h
      · refine hit ?_
        unfold InRange at h ⊢
        dsimp only
        omega
      · exact hno (a.pn, 8) (by simp [NextArgs.rw]) h
    · exact hmi.not_unm h
  · exact h.elim hmi.2.1 hmi.not_unm
  · exact hmi.not_out hC h
  · exact hmi.not_unm h

/-! ## New regions -/

/-- What a region from index `8` on is: elements of the slice, or a part of the block, at index `9`. -/
def Tail (σ0 : RtState) (a : NextArgs) (m0 d : MachineData) (B : Cut2) (r : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  (r ∈ B.ro ∧ r ∉ B.born ∧ ∃ i m, SrcBlk a i m b ∧ n = 8 * m) ∨
    (r = 9 ∧ r ∉ B.ro ∧ r ∈ B.born ∧ 0 < n ∧ Mapped d.dmem b n ∧ NoWrap b n ∧
      ∀ i < n, σ0.own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i))

/-- The regions below `8` that a cut may write are the frame and those of a call. -/
def Ro8 (B : Cut2) : Bool := (List.range 8).all fun r => B.ro.contains r || r == 0 || r == 1 || r == 2 || r == 4

/-- **The regions from index `8` on are new regions of a cut.** -/
theorem fresh_tail (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) {B : Cut2} {d : MachineData} (hb : Base a m0 g)
    (hx : ∀ p ∈ fixA a, g p.1 = p.2) (hc : Std B = true) (hro : Ro8 B = true)
    (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem)
    (hT : ∀ r b n, 8 ≤ r → (B.regions g)[r]? = some (b, n) → Tail σ0 a m0 d B r b n) :
    Fresh2 m0 d (Out 80 [] σ0 S m0) B g 8 := by
  have hC := ctx hpre hS
  have hro' : ∀ r < 8, r ∉ B.ro → r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 := fun r hr h => by
    have := List.all_eq_true.mp hro r (List.mem_range.mpr hr)
    simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at this
    rcases this with (((h' | h') | h') | h') | h'
    · exact absurd h' h
    all_goals simp [h']
  -- the regions below `8` are data memory at the entry, none of them the runtime's
  have hold : ∀ r < 8, ∀ b n, (B.regions g)[r]? = some (b, n) → 0 < n ∧ ∀ j < n,
      (m0.dmem.get? (b + BitVec.ofNat 64 j)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 j) := fun r hr b n h => by
    have hfr : ∀ j < 88, (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 j)).isSome ∧
        ¬σ0.own (rspOf m0 - BitVec.ofNat 64 80 + BitVec.ofNat 64 j) := fun j hj =>
      ⟨(frame_ok hC (frame_in hC hj).1 (frame_in hC hj).2).1, (frame_ok hC (frame_in hC hj).1 (frame_in hC hj).2).2.1⟩
    obtain ⟨hrw, hro, -⟩ := mem_rw_ro hpre
    have hm : ∀ x, Mem8 S σ0 m0 x → 0 < x.2 → 0 < x.2 ∧ ∀ j < x.2, (m0.dmem.get? (x.1 + BitVec.ofNat 64 j)).isSome ∧
        ¬σ0.own (x.1 + BitVec.ofNat 64 j) := fun x h hn => ⟨hn, fun j hj => ⟨h.1 j hj, h.2.2.1 j hj⟩⟩
    rw [regions_base hb hx hc hr] at h
    match r, hr with
    | 0, _ => cases h; exact ⟨by decide, hfr⟩
    | 1, _ => cases h; exact hm (a.out, 48) (hrw _ (by simp [NextArgs.rw])) (by simp)
    | 2, _ => cases h; exact hm (a.it, 48) (hrw _ (by simp [NextArgs.rw])) (by simp)
    | 3, _ =>
      cases h
      have hgs := hpre.1.2.2.2.2.1
      exact ⟨by decide, fun j hj =>
        ⟨by rw [ProverAsm.Bus.X64.LayoutTables.GotSlots.byte hgs mal_sym hj]; rfl, (hgs.1 _ mal_sym).2.2 j hj⟩⟩
    | 4, _ => cases h; exact hm (a.pn, 8) (hrw _ (by simp [NextArgs.rw])) (by simp)
    | 5, _ => cases h; exact hm (a.pg, 8) (hro _ (by simp [NextArgs.ro])) (by simp)
    | 6, _ => cases h; exact hm (a.pg', 8) (hro _ (by simp [NextArgs.ro])) (by simp)
    | 7, _ => cases h; exact hm (a.pr, 8) (hro _ (by simp [NextArgs.ro])) (by simp)
  have hsrc : ∀ {b n}, (∃ i m, SrcBlk a i m b ∧ n = 8 * m) → 0 < n ∧ ∀ j < n,
      (m0.dmem.get? (b + BitVec.ofNat 64 j)).isSome ∧ ¬σ0.own (b + BitVec.ofNat 64 j) := fun ⟨i, m, h, hn⟩ => by
    subst hn
    exact ⟨by have := h.1; omega, fun j hj => ⟨(h.mem hpre).1.1 j hj, (h.mem hpre).1.2.2.1 j hj⟩⟩
  intro r hr b n h
  rcases hT r b n hr h with ⟨h1, h2, hs⟩ | ⟨h9, h1, h2, hn, hm, hnw, hnew⟩
  · obtain ⟨-, hs2⟩ := hsrc hs
    obtain ⟨i, m, hb', rfl⟩ := hs
    obtain ⟨hmem, hap⟩ := hb'.mem hpre
    refine ⟨fun j hj => hk.getRt (hs2 j hj).2 (hs2 j hj).1, hmem.2.1.1, fun r2 b2 n2 hne h' hor => ?_,
      fun _ j hj => (hmem.mine hpre hS hj).not_out hC, fun h => absurd h h2⟩
    have hr2 : r2 ∉ B.ro := hor.resolve_left (absurd h1)
    rcases Nat.lt_or_ge r2 8 with h8 | h8
    · rw [regions_base hb hx hc h8] at h'
      rcases hro' r2 h8 hr2 with rfl | rfl | rfl | rfl <;> cases h'
      · exact hmem.frame hpre hS
      · exact hap (a.out, 48) (by simp [NextArgs.rw])
      · exact hap (a.it, 48) (by simp [NextArgs.rw])
      · exact hap (a.pn, 8) (by simp [NextArgs.rw])
    · rcases hT r2 b2 n2 h8 h' with ⟨h1', -⟩ | ⟨-, -, -, hn2, -, -, hnew⟩
      · exact absurd h1' hr2
      · exact Apart.symm (apart_of_new hn2 hnew (by have := hb'.1; omega) hs2)
  · refine ⟨hm, hnw, fun r2 b2 n2 hne h' _ => ?_, fun h => absurd h2 h,
      fun _ j hj => (hnew j hj).imp .inl fun h => Option.isNone_iff_eq_none.mp h⟩
    rcases Nat.lt_or_ge r2 8 with h8 | h8
    · obtain ⟨hn2, he⟩ := hold r2 h8 b2 n2 h'
      exact apart_of_new hn hnew hn2 he
    · rcases hT r2 b2 n2 h8 h' with ⟨-, -, hs⟩ | ⟨h9', -⟩
      · obtain ⟨hn2, he⟩ := hsrc hs
        exact apart_of_new hn hnew hn2 he
      · exact absurd (h9'.trans h9.symm) hne

/-- A part of the slice: its size, apart from the runtime's GOT slots, none of the runtime's. -/
theorem SrcBlk.safe (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S) {i m : Nat} {b : BitVec 64} (hs : SrcBlk a i m b)
    {σ : RtState} {d : MachineData} (hrt : RtOk rt σ0 m0 σ d) :
    8 * m < 2 ^ 64 ∧ GotApart b (8 * m) ∧ ∀ j < 8 * m, ¬σ.own (b + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := (ctx hpre hS).stack
  obtain ⟨hmem, -⟩ := hs.mem hpre
  refine ⟨?_, hmem.2.2.2, fun j hj => mine_not_own hrt (hmem.mine hpre hS hj)⟩
  obtain ⟨-, ⟨hnw, hap⟩, -⟩ := hmem
  unfold NoWrap at hnw
  unfold Apart at hap
  dsimp only at hnw hap
  rw [rsp_sub hS0] at hap
  omega

/-- **The runtime across a leaf** whose cut has only elements of the slice from region `8` on. -/
theorem alloc_leaf (hpre : NextPre rt S σ0 a m0) (hS : 80 ≤ S)
    (hA : At2 k m0 80 (Out 80 [] σ0 S m0) (Hp σ0 m0) c P g st rel) {fix fix' : List (Nat × BitVec 64)}
    (hP : Allocd rt σ0 m0 [] [] fix g st.data) (hx : ∀ p ∈ fixA a, g p.1 = p.2) (hc : Std c = true)
    (hT : ∀ r b n, 8 ≤ r → (c.regions g)[r]? = some (b, n) → ∃ i m, SrcBlk a i m b ∧ n = 8 * m)
    {Sy : SState} {st' : MachineState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : WriteOk 8 [1, 2, 4] c lim = true)
    {g' : Nat → BitVec 64} (hfx : ∀ p ∈ fix', g' p.1 = p.2) : Allocd rt σ0 m0 [] [] fix' g' st'.data := by
  obtain ⟨hdf, -, -, σ, hrt, hlv, -⟩ := hP
  have hC := ctx hpre hS
  refine ⟨(df_leaf hm).trans hdf, fun _ h => absurd h not_inRegions_nil, hfx, σ,
    rtOk_leaf hC hA (std_cut hpre hS hA.fixed hx hc) hm hw hl hrt fun r hr b n hb => ?_, hlv, fun b hb => by cases hb⟩
  obtain ⟨i, m, hs, rfl⟩ := hT r b n hr hb
  exact hs.safe hpre hS hrt

end

end

end ProverAsm.Commit.X64.RebuildNext
