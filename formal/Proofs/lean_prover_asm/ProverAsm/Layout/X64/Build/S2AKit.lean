module

public import ProverAsm.Layout.X64.Build.S2Call
public import ProverAsm.Layout.X64.Build.Named

/-!
# `split_stack` (S2), its allocations: the steps' kit (x86-64)

The allocations' cuts have the regions `rsS2`: the dispatch's, the output words' `Vec` buffer (region `rD`, ghost 98)
and the input words' (region `rD + 1`, ghost 99) once allocated (`VecBlks`).

- `σOfX_ge`: an edge's ghosts are from 93 on;
- `leafOkS_cases`: a leaf of `walkOkS` is a stop, an edge to its target or `malloc`'s call;
- `runS2_walk`, `edgeS2`, `mallocS2`: the kit's forms (`S2Kit`, `S2Call`) at these cuts.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The ghosts of an edge -/

/-- `σOfX`'s fold keeps entries of its list. -/
theorem mem_of_dedup {l : List (Nat × Sym)} {q : Nat × Sym}
    (h : q ∈ l.foldr (fun p acc => if acc.any (·.1 == p.1) then acc else p :: acc) []) : q ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    simp only [List.foldr_cons] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- **An edge's ghosts are from 93 on.** -/
theorem σOfX_ge (ex : List Nat) (B : Cut2) (S : SState) : ∀ q ∈ σOfX ex B S, 93 ≤ q.1 := by
  intro q hq
  have hq' := mem_of_dedup hq
  simp only [List.mem_append, List.mem_filterMap, List.mem_flatMap] at hq'
  rcases hq' with (⟨x, -, hx⟩ | ⟨x, -, hx⟩) | ⟨x, -, hx⟩
  · split at hx
    · split at hx
      · rename_i hj
        cases h : S.reg x.1 with
        | none => rw [h] at hx; cases hx
        | some v =>
          rw [h] at hx
          simp only [Option.bind_some] at hx
          split at hx
          · cases hx
          · cases hx
            exact hj.1
      · cases hx
    · split at hx
      · split at hx
        · rename_i hj
          cases h : S.reg x.1 with
          | none => rw [h] at hx; cases hx
          | some v =>
            rw [h] at hx
            simp only [Option.bind_some] at hx
            split at hx
            · cases hx
            · cases hx
              exact hj.1
        · cases hx
      · cases hx
    · cases hx
  · split at hx
    · obtain ⟨y, -, hy⟩ := List.mem_filterMap.mp hx
      split at hy
      · split at hy
        · rename_i hj
          cases hy
          exact hj.1
        · cases hy
      · cases hy
    · cases hx
  · split at hx
    · split at hx
      · rename_i hj
        split at hx
        · split at hx
          · cases hx
          · cases hx
            exact hj.1
        · cases hx
      · cases hx
    · cases hx

/-! ## A walk's leaves -/

/-- **A leaf `leafOkS` accepts**: a stop call, RSP 8 into the frame; an edge to the cut `tgt` gives; or `malloc`'s
call returning to `A.ret`, the cut there. -/
theorem leafOkS_cases {A : Cut2} {tgt : Nat → Option Cut2} {res : Nat} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : leafOkS A tgt res lim lf = true) :
    (∃ i, lf.stop = .at i ∧ stopSites.contains i = true ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
    (∃ i B, lf.stop = .at i ∧ stopSites.contains i = false ∧ tgt i = some B ∧
      edgeOk2 (σOfX [] B lf.S) A B (pOf A B) lf.S lim = true ∧
      (A.dirty ++ lim).all (covered (σOfX [] B lf.S) [] A B) = true) ∨
    (∃ B, lf.stop = .call "malloc" A.ret ∧ tgt A.ret = some B ∧
      callOk2 (σOfX [res] B lf.S) [(.rax, res)] [] A B (pOf A B) lf.S lim [] [] = true ∧
      (A.dirty ++ lim).all (covered (σOfX [res] B lf.S) [res] A B) = true) := by
  rcases lf with ⟨cs, S, stop⟩
  unfold leafOkS at h
  cases stop with
  | «at» i =>
    simp only at h
    split at h
    · rename_i hs
      exact .inl ⟨i, rfl, hs, by simpa using h⟩
    · rename_i hs
      split at h
      · rename_i B hB
        simp only [Bool.and_eq_true] at h
        exact .inr (.inl ⟨i, B, rfl, by simpa using hs, hB, h.1, h.2⟩)
      · cases h
  | call l r =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    split at h
    · rename_i B hB
      simp only [Bool.and_eq_true] at h
      exact .inr (.inr ⟨B, rfl, hB, h.1, h.2⟩)
    · cases h
  | _ => cases h

/-! ## The walks' writes -/

/-- The allocations' walks' writes: the frame, `IN_TASK`, the output and input words' `Vec` buffers when allocated. -/
theorem limS2_eq (A : Cut2) {o i : Bool} (hAd : A.dirty = dirtyS2 o i) :
    limS2 A = dirtyB ++ [(4, 0, 1)] ++ (if o then [(rD, 0, 864)] else []) ++ (if i then [(rD + 1, 0,
        648)] else []) := hAd

theorem rsS2_0 (o i : Bool) : (rsS2 o i)[0]? = some (17, 2896) := by cases o <;> cases i <;> rfl

theorem rsS2_eq (o i : Bool) : rsS2 o i = rsD ++ (rsS2 o i).drop rD := by cases o <;> cases i <;> rfl

/-- The regions past the dispatch's at a cut of the allocations. -/
theorem rsS2_hi {o i : Bool} {r j n : Nat} (hr : rD ≤ r) (h : (rsS2 o i)[r]? = some (j, n)) :
    o = true ∧ (j, n) = (98, 864) ∨ i = true ∧ (j, n) = (99, 648) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hr
  have hl : rsD.length = rD := rfl
  unfold rsS2 at h
  rw [List.append_assoc, List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left] at h
  have := List.mem_of_getElem? h
  cases o <;> cases i <;> simp_all

/-- A byte of an environment's region `r` at `(b, n)`, in its range `(r, lo, hi)`. -/
theorem inRange_of_inLim {env : Env} {r lo hi : Nat} {b : BitVec 64} {n : Nat}
    (hb : env.regions[r]? = some (b, n)) (hnw : NoWrap b n) (hhi : hi ≤ n) {q : BitVec 64}
    (h : InLim env [(r, lo, hi)] q) : InRange b n q := by
  obtain ⟨q', hq', b', sz, hb', h1, h2⟩ := h
  rw [List.mem_singleton] at hq'
  subst hq'
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  unfold NoWrap at hnw
  rw [inRange_iff hnw]
  simp only at h1 h2
  omega

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {rel : Option (BitVec 64 → Prop)}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
  {S' : SState} {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop}

/-- The allocated `Vec` buffers of a cut of the allocations: blocks handed out along the fragment, apart from
`g_powers`' buffer. -/
def VecBlks (σs : RtState) (m0 : MachineData) (o i : Bool) (g : Nat → BitVec 64) (σ : RtState)
    (d : MachineData) : Prop :=
  (o = true → Blk σs m0 (gbOf g) (g 98, 864) σ d) ∧ (i = true → Blk σs m0 (gbOf g) (g 99, 648) σ d)

omit [Host] in
theorem VecBlks.keep {o i : Bool} {σ σ' : RtState} {d d' : MachineData} (hb : VecBlks σs m0 o i g σ d)
    (hkb : KeepsB σs m0 σ σ' d d') (hl : ∀ y ∈ σ.live, y ∈ σ'.live) : VecBlks σs m0 o i g σ' d' :=
  ⟨fun ho => (hb.1 ho).keep hkb (hl _ (hb.1 ho).1.1.1), fun hi => (hb.2 hi).keep hkb (hl _ (hb.2 hi).1.1.1)⟩

/-- **A byte a walk of the allocations writes** (`limS2`). -/
theorem limS2_blk (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hA : At2 k m0 8 Out H A P g st
    rel)
    {o i : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hb : VecBlks σs m0 o i g σ st.data) {q : BitVec 64} (hq : InLim (A.envAt k g st.data) (limS2 A) q) :
    Wr σs σ (tb + addrOf inTaskDtpoffLabel) m0 g st.data q := by
  rw [limS2_eq A hAd] at hq
  have hreg : ∀ r : Nat, (A.envAt k g st.data).regions[r]? = ((rsS2 o i)[r]?).map fun p : Nat × Nat => (g p.1,
      p.2) := fun r => by
    show (A.regions g)[r]? = _
    rw [Cut.regions_get, hAr]
  have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
    rw [hreg, show (rsS2 o i)[4]? = some (56, 1) by cases o <;> cases i <;> rfl, Option.map_some, hg56]
  rcases inLim_append.mp hq with hq | hq
  · rcases inLim_append.mp hq with hq | hq
    · exact (inLim_append.mp hq).imp
        (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; exact rsS2_0 _ _) _) h.frame.noWrap (by decide))
        fun hq => .inl (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hq)
    · cases o
      · obtain ⟨_, hm, -⟩ := hq
        cases hm
      · exact .inr (.inr ⟨_, hb.1 rfl, inRange_of_inLim (by rw [hreg]; cases i <;> rfl) (hb.1 rfl).1.1.2.2.2.1
          (Nat.le_refl _) hq⟩)
  · cases i
    · obtain ⟨_, hm, -⟩ := hq
      cases hm
    · have hB := hb.2 rfl
      obtain ⟨t, ht, b, sz, hbr, h1, h2⟩ := hq
      have ht := List.mem_singleton.mp ht
      subst ht
      rw [hreg] at hbr
      obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp hbr
      cases o
      · cases hp
      · cases hp
        cases he
        exact .inr (.inr ⟨_, hB, (inRange_iff hB.1.1.2.2.2.1).mpr ⟨by simpa using h1, by simpa using h2⟩⟩)

/-- **A walk of the allocations** (its writes in `limS2`) keeps the runtime and the blocks handed out. -/
theorem runS2_walk (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st rel)
    {o i : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hr : PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st.data)
    (hD : Done g st.data (nOf g))
    (hbuf : g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st.data) (hb : VecBlks σs m0 o i g σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' (limS2 A) = true) :
    PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data ∧ KeepsB σs m0 σ σ st.data
        st1.data ∧
      Kept st.data.dmem st1.data.dmem :=
  have hk := hm.kept_ro hA.wf
  have hx := writeP h hS8 hr hD hbuf hk (hm.sameOutside_within hA.wf hw) fun _ hq => limS2_blk h hA hAr hAd hg56 hb hq
  ⟨hx.1, hx.2.2.2, hk⟩

/-- The allocated `Vec` buffers are off the runtime and the callees' stack. -/
theorem extraS2 (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {o i : Bool}
    (hAr : A.rs = rsS2 o i)
    {σ : RtState} {d : MachineData} (hla : LiveApart σ d.dmem) {d' : MachineData} (hb : VecBlks σs m0 o i g σ d') :
    ExtraOff S m0 (A.envAt k g st.data) σ := fun r hr b n hrb j hj => by
  have hrb : (A.regions g)[r]? = some (b, n) := hrb
  rw [Cut.regions_get, hAr] at hrb
  obtain ⟨⟨q, m⟩, hq, he⟩ := Option.map_eq_some_iff.mp hrb
  have key : ∀ {x : BitVec 64 × Nat}, Blk σs m0 (gbOf g) x σ d' → (b,
      n) = x → ¬ σ.own (b + BitVec.ofNat 64 j) ∧ ¬ Below S m0 (b + BitVec.ofNat 64 j) := by
    rintro _ hx rfl
    exact ⟨hla.1 _ hx.1.1.1 j hj, fun hs => (fresh_byte h hS8 hx.1.1 (inR _ hj)).1 (below_ret hs)⟩
  rcases rsS2_hi hr hq with ⟨ho, e⟩ | ⟨hi, e⟩ <;> cases e
  · exact key (hb.1 ho) he.symm
  · exact key (hb.2 hi) he.symm

/-- **A byte of the dispatch's regions** at a cut that has them first. -/
theorem rsD_start (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st rel)
    {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h87 : g 87 = addrOf ".LCPI325_0") {r : Nat} (hr : r < rD) {b : BitVec 64} {n : Nat}
    (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ σs.own (b + BitVec.ofNat 64 i) ∧ (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
  let hx := (kept_start h hS8 (rsD_mem hA hAr hAl hg h87 hr hrb hi)).1
  ⟨hx.1, hx.2.1⟩

omit [Host] in
/-- **A block handed out along the fragment, born at a cut** as its last region `p`: data memory, not wrapping, outer
memory or unmapped at the start, and apart from the cut's other regions, each of start's bytes or another live block.
-/
theorem fresh2_freshB {Out : BitVec 64 → Prop} (hO : OutOk S σs m0 Out) {B : Cut2} {g' : Nat → BitVec 64}
    {p : Nat} (hlen : B.rs.length = p + 1) (hborn : p ∈ B.born) {x : BitVec 64 × Nat}
        (hb : (B.regions g')[p]? = some x) {σ : RtState} {d : MachineData}
    (hf : FreshB σs σ m0 x d) (hla : LiveApart σ d.dmem)
    (hreg : ∀ r2 b2 n2, r2 ≠ p → (B.regions g')[r2]? = some (b2, n2) →
      (0 < n2 ∧ ∀ j < n2, ¬ σs.own (b2 + BitVec.ofNat 64 j) ∧ (m0.dmem.get? (b2 + BitVec.ofNat 64 j)).isSome) ∨ ((b2,
          n2) ∈ σ.live ∧ (b2, n2) ≠ x)) :
    Fresh2 m0 d Out B g' p := by
  obtain ⟨⟨hl, -, hmap, hnw, hsrc⟩, hpos⟩ := hf
  refine fresh2_new hlen hborn hb hmap hnw (fun r2 b2 n2 hne hb2 _ => ?_) fun i hi => .inl (hO.own _ (hsrc i hi))
  refine Classical.byContradiction fun hap => ?_
  have hn2 : 0 < n2 := (hreg r2 b2 n2 hne hb2).elim (·.1) fun hx => (hla.2.2 _ hx.1).2.2.2.2.1
  obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos hn2 hap
  obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
  obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
  rcases hreg r2 b2 n2 hne hb2 with ⟨-, hs⟩ | ⟨hl2, hne2⟩
  · obtain ⟨ho, hsome⟩ := hs j hj
    rw [← hj'] at ho hsome
    exact (hsrc i hi).elim ho fun hu => unm_none hu hsome
  · exact live_disj hla hl hl2 (Ne.symm hne2) (inR _ hi) (by rw [hj']; exact inR _ hj)

/-- **An edge between two cuts of the allocations**: the target's regions past the source's `Fresh2`, `X` to `X'`
across the walk. -/
theorem edgeS2 (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {B : Cut2}
    {o i o' i' : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i) (hAa : A.aliases = aliasD)
    (hBr : B.rs = rsS2 o' i') (hBb : B.bounds = boundsD) (hBa : B.aliases = aliasD)
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hb : ∀ σ, X g σ st.data → VecBlks σs m0 o i g σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 (σOfX [] B S') A B (pOf A B) S' (limS2 A) = true)
    (hcov : (A.dirty ++ limS2 A).all (covered (σOfX [] B S') [] A B) = true)
    (hfr : Fresh2 m0 st1.data (OutA (tb + addrOf inTaskDtpoffLabel) m0) B (gOf (σOfX [] B S') (A.envAt k g st.data))
        (pOf A B))
    (hX : ∀ σ, PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data → X g σ st.data →
      KeepsB σs m0 σ σ st.data st1.data → Kept st.data.dmem st1.data.dmem →
      X' (gOf (σOfX [] B S') (A.envAt k g st.data)) σ st1.data) :
    AtP cold rt S σs T pool wp cell sc a k tb m0 B X' (gOf (σOfX [] B S') (A.envAt k g st.data)) st1 :=
  edgeP h hS8 (by rw [hAr]; exact rsS2_eq _ _) (by rw [hAa]; rfl) (by rw [hBr]; exact rsS2_eq _ _) (hBb.trans
      (List.append_nil _).symm)
    (hBa.trans (List.append_nil _).symm) hA hm hpc (σOfX_ge _ _ _) hok
    (fun σ hx _ hq => limS2_blk h hA hAr hAd hA.p.1.1.2.2.2.1 (hb σ hx) hq)
    (fun _ hq => .inl (covered_all (fun _ _ => rfl) hcov hq)) hfr (fun _ hq => absurd hq List.not_mem_nil)
    (fun _ hq => absurd hq List.not_mem_nil) hX

/-- **`malloc`'s call from a cut of the allocations**, of `n > 0` bytes, returning at `B` (`A.ret`) with the result
ghost `res`: null, or a block of `n` bytes handed out along the fragment, and not live before; with the run from the
call to its return, RSP 8 above. -/
theorem mallocS2R (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) {Sr : Nat} (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr)
    {B : Cut2} {o i o' i' : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i) (hAl : A.labels = labs1)
    (hAa : A.aliases = aliasD) (hBr : B.rs = rsS2 o' i') (hBb : B.bounds = boundsD) (hBa : B.aliases = aliasD)
    (hBi : B.i = A.ret) (hlen : B.rs.length ≤ A.rs.length) {res : Nat} (hres : 93 ≤ res)
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hb : ∀ σ, X g σ st.data → VecBlks σs m0 o i g σ st.data) {lf : Leaf}
    (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" A.ret)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    {n : Nat} (hrdi : (reg st1.data .rdi).toNat = n) (hn : 0 < n)
    (hok : callOk2 (σOfX [res] B lf.S) [(.rax, res)] [] A B (pOf A B) lf.S (limS2 A) [] [] = true)
    (hcov : (A.dirty ++ limS2 A).all (covered (σOfX [res] B lf.S) [res] A B) = true)
    (hX : ∀ σ σ' (st2 : MachineState), rspOf st2.data = rspOf st1.data + 8#64 →
      ProverX64V3Clmul.DispKit.Runs Host.exe ⟨st1.data, Kraken.label! "malloc"⟩ ⟨st2.data, retOf st1.data⟩ →
      X g σ st.data →
      PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data → KeepsB σs m0 σ σ' st.data
          st2.data →
      LiveApart σ' st2.data.dmem → (∀ y ∈ σ.live, y ∈ σ'.live) →
      (reg st2.data .rax = 0 ∨ (Blk σs m0 (gbOf g) (reg st2.data .rax, n) σ' st2.data ∧ (reg st2.data .rax,
          n) ∉ σ.live)) →
      X' (gC (σOfX [res] B lf.S) [(.rax, res)] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) st1 := by
  have hS8 : 8 ≤ S := by omega
  exact allocPR h hSr (outA_ok h (by omega)) (fun σ => Spec.runs (hmal σ)) (by rw [hAr]; exact rsS2_eq _ _) hAl
      (by rw [hAa]; rfl) (by rw [hBr]; exact rsS2_eq _ _) hBb
    (hBa.trans (List.append_nil _).symm) hBi hres (σOfX_ge _ _ _) (fun _ _ hq => absurd hq List.not_mem_nil) hA
    (fun σ hx _ hq => limS2_blk h hA hAr hAd hA.p.1.1.2.2.2.1 (hb σ hx) hq)
    (fun σ hP hx => extraS2 h hS8 hAr hP.rt.1.2.1 (hb σ hx)) hm hpc hrsp (fun σ hp hdf => ⟨hp, by rw [hrdi]; exact hn,
        hdf⟩) hrdi hn
    (fun p hal => al8_malloc (by rwa [hrdi] at hal)) (by unfold pOf; omega) hok
    (fun d2 q hq => .inl (covered_all (gC_gok _ _ _ _ d2) hcov (inLim_append.mpr (.inl hq))))
    fun σ σ' st2 ⟨hr8, hruns⟩ hx _ hR hkb hla hkl _ _ _ _ hr => hX σ σ' st2 hr8 hruns hx hR hkb hla hkl hr

/-- **`malloc`'s call from a cut of the allocations**, of `n > 0` bytes, returning at `B` (`A.ret`) with the result
ghost `res`: null, or a block of `n` bytes handed out along the fragment, and not live before. -/
theorem mallocS2 (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) {Sr : Nat} (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr)
    {B : Cut2} {o i o' i' : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i) (hAl : A.labels = labs1)
    (hAa : A.aliases = aliasD) (hBr : B.rs = rsS2 o' i') (hBb : B.bounds = boundsD) (hBa : B.aliases = aliasD)
    (hBi : B.i = A.ret) (hlen : B.rs.length ≤ A.rs.length) {res : Nat} (hres : 93 ≤ res)
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hb : ∀ σ, X g σ st.data → VecBlks σs m0 o i g σ st.data) {lf : Leaf}
    (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "malloc" A.ret)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    {n : Nat} (hrdi : (reg st1.data .rdi).toNat = n) (hn : 0 < n)
    (hok : callOk2 (σOfX [res] B lf.S) [(.rax, res)] [] A B (pOf A B) lf.S (limS2 A) [] [] = true)
    (hcov : (A.dirty ++ limS2 A).all (covered (σOfX [res] B lf.S) [res] A B) = true)
    (hX : ∀ σ σ' (st2 : MachineState), X g σ st.data →
      PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data → KeepsB σs m0 σ σ' st.data
          st2.data →
      LiveApart σ' st2.data.dmem → (∀ y ∈ σ.live, y ∈ σ'.live) →
      (reg st2.data .rax = 0 ∨ (Blk σs m0 (gbOf g) (reg st2.data .rax, n) σ' st2.data ∧ (reg st2.data .rax,
          n) ∉ σ.live)) →
      X' (gC (σOfX [res] B lf.S) [(.rax, res)] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) st1 :=
  mallocS2R h hSr hmal hAr hAd hAl hAa hBr hBb hBa hBi hlen hres hA hb hm hpc hrsp hrdi hn hok hcov
    fun σ σ' st2 _ _ => hX σ σ' st2

end

end

end ProverAsm.Layout.X64.Build
