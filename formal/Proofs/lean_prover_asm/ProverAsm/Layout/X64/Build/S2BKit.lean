module

public import ProverAsm.Layout.X64.Build.S2Chain
public import ProverAsm.Layout.X64.Build.WalkOk
public import ProverAsm.Layout.X64.Build.S2BChk

/-!
# `split_stack` (S2), its placements: the steps' kit (x86-64)

The placements' cuts (`S2BCuts`) have the allocations' regions (`rsS2 true true`) and more past them (`rsB xs`): the
placements, the pairs at hand, `.LCPI325_1`, the windows. The extra dirty ranges `dx` lie in blocks handed out along
the fragment (`BlksB`), so a walk keeps the runtime (`runB_walk`). An edge (`leafOkB`) drops the born regions that the
target does not inherit: their bytes are outer memory or were not data memory at the start (`At2.born`), so the frame
need not cover them (`covL`).

- `leafOkB_cases`: a leaf of `walkOkB` is a stop, an edge to its target or a call of the edge's label;
- `edgeB`, `allocB`, `freeB`: the kit's forms (`S2Kit`, `S2Call`) at these cuts;
- `wordsIn_bytes`: a leaf's words in a region, the memory's bytes after the walk.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## A walk's leaves -/

/-- **A leaf `leafOkB` accepts**: a stop call, RSP 8 into the frame; an edge to the cut `tgt` gives; or a call of the
label the edge at `A.ret` names, returning there. -/
theorem leafOkB_cases {A : Cut2} {tgt : Nat → Option EdgeB} {lim : List (Nat × Nat × Nat)} {lf : Leaf}
    (h : leafOkB A tgt lim lf = true) :
    (∃ i, lf.stop = .at i ∧ stopSites.contains i = true ∧ lf.S.reg .rsp = some (.ptr 0 8)) ∨
    (∃ i e, lf.stop = .at i ∧ stopSites.contains i = false ∧ tgt i = some e ∧
      edgeOk2 (σB e lf.S) A e.B (pB (σB e lf.S) [] A e.B) lf.S lim = true ∧
      (covL A (pB (σB e lf.S) [] A e.B) A.dirty).all (covered (σB e lf.S) [] A e.B) = true) ∨
    (∃ l e, (lf.stop = .call l A.ret ∨ lf.stop = .callAt (.label l) A.ret) ∧ tgt A.ret = some e ∧
      e.call = some l ∧
      callOk2 (σB e lf.S) e.res e.resM A e.B (pB (σB e lf.S) (exOf e.res e.resM) A e.B) lf.S lim e.clim [] = true ∧
      (covL A (pB (σB e lf.S) (exOf e.res e.resM) A e.B) (A.dirty ++ e.clim)).all
        (covered (σB e lf.S) (exOf e.res e.resM) A e.B) = true) := by
  rcases lf with ⟨cs, S, stop⟩
  have hcall : ∀ {l r}, callOkB A tgt lim l r S = true → r = A.ret ∧ ∃ e, tgt A.ret = some e ∧ e.call = some l ∧
      callOk2 (σB e S) e.res e.resM A e.B (pB (σB e S) (exOf e.res e.resM) A e.B) S lim e.clim [] = true ∧
      (covL A (pB (σB e S) (exOf e.res e.resM) A e.B) (A.dirty ++ e.clim)).all
        (covered (σB e S) (exOf e.res e.resM) A e.B) = true := fun {l r} h => by
    unfold callOkB at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨rfl, ?_⟩
    split at h
    · rename_i e he
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨e, he, h⟩
    · cases h
  unfold leafOkB at h
  cases stop with
  | «at» i =>
    simp only at h
    split at h
    · rename_i hs
      exact .inl ⟨i, rfl, hs, by simpa using h⟩
    · rename_i hs
      split at h
      · rename_i e he
        simp only [Bool.and_eq_true] at h
        exact .inr (.inl ⟨i, e, rfl, by simpa using hs, he, h.1, h.2⟩)
      · cases h
  | call l r =>
    obtain ⟨rfl, e, he, hl, hok, hcov⟩ := hcall h
    exact .inr (.inr ⟨l, e, .inl rfl, he, hl, hok, hcov⟩)
  | callAt t r =>
    cases t with
    | label l =>
      obtain ⟨rfl, e, he, hl, hok, hcov⟩ := hcall h
      exact .inr (.inr ⟨l, e, .inr rfl, he, hl, hok, hcov⟩)
    | _ => cases h
  | _ => cases h

/-! ## The walks' writes -/

/-- The regions of a cut of the placements: the allocations', then `xs`. -/
theorem rsB_eq (xs : List (Nat × Nat)) : rsB xs = rsD ++ ((rsS2 true true).drop rD ++ xs) := by
  unfold rsB
  rw [rsS2_eq true true, List.append_assoc]
  rfl

theorem rsB_lt (xs : List (Nat × Nat)) {r : Nat} (hr : r < rD + 2) : (rsB xs)[r]? = (rsS2 true true)[r]? := by
  unfold rsB
  exact List.getElem?_append_left (by have : (rsS2 true true).length = rD + 2 := rfl; omega)

/-! ## The frame across an edge -/

/-- `A`'s ranges whose regions lie in bounds. -/
def dirtyIn (A : Cut2) : Bool := A.dirty.all fun t => decide (t.2.2 ≤ sizeAt A.toCut t.1)

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st : MachineState} {rel : Option
      (BitVec 64 → Prop)}
  {d' : MachineData}

/-- **A byte of a range `covL` leaves out** (a born region the target does not inherit) is outer memory or was not
data memory at the start. -/
theorem born_out (hA : At2 k m0 8 Out H A P g st rel) (hin : dirtyIn A = true) {t : Nat × Nat × Nat}
    (ht : t ∈ A.dirty) (hb : A.born.contains t.1 = true) {q : BitVec 64}
    (hq : InLim (A.envAt k g st.data) [t] q) : Out q ∨ Unm m0 q := by
  obtain ⟨t', ht', b, sz, hbr, h1, h2⟩ := hq
  rw [List.mem_singleton] at ht'
  subst ht'
  have hsz : t'.2.2 ≤ sz := by
    have := List.all_eq_true.mp hin t' ht
    rw [decide_eq_true_eq, sizeAt_of (c := A.toCut) (g := g) hbr] at this
    exact this
  have hnw := hA.wf.noWrap _ _ _ hbr
  have hq' : InRange b sz q := by
    rw [inRange_iff hnw]
    omega
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq'
  rcases hA.born t'.1 (List.contains_iff_mem.mp hb) b sz hbr j hj with h | h
  · exact .inl h
  · exact .inr (by unfold Unm; rw [h]; rfl)

/-- **`A`'s ranges across an edge**: each covered by `B`'s dirty ranges, or `covL` leaves it out. -/
theorem covL_spec (hA : At2 k m0 8 Out H A P g st rel) (hin : dirtyIn A = true) {σ : List (Nat × Sym)}
    {ex : List Nat} (hv : GOk σ ex (A.envAt k g st.data) g') {p : Nat} {l : List (Nat × Nat × Nat)}
    (hl : ∀ t ∈ l, t ∈ A.dirty) (hcov : (covL A p l).all (covered σ ex A B) = true) {q : BitVec 64}
    (hq : InLim (A.envAt k g st.data) l q) :
    InLim (B.envAt k g' d') B.dirty q ∨ Out q ∨ Unm m0 q := by
  obtain ⟨t, ht, hrest⟩ := hq
  by_cases hc : (decide (t.1 < p) || !A.born.contains t.1) = true
  · exact .inl (covered_spec hv (List.all_eq_true.mp hcov t (List.mem_filter.mpr ⟨ht, hc⟩))
      ⟨t, List.mem_singleton_self _, hrest⟩)
  · have hb : A.born.contains t.1 = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or] at hc
      simpa using hc.2
    exact .inr (born_out hA hin (hl t ht) hb ⟨t, List.mem_singleton_self _, hrest⟩)

end

/-! ## An edge -/

/-- An edge's ghosts are from 93 on, its extra ones so. -/
theorem σB_ge {e : EdgeB} {S : SState} (hx : ∀ q ∈ e.extra S, 93 ≤ q.1) : ∀ q ∈ σB e S, 93 ≤ q.1 := by
  intro q hq
  unfold σB at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hx q hq
  · exact σOfX_ge _ _ _ q (List.mem_filter.mp hq).1

theorem aliasD_lookup (al : List (Sym × Nat × Int)) : (aliasD ++ al).lookup inTaskS = some (4, 0) := by
  simp only [aliasD, List.cons_append, List.lookup]
  rfl

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {rel : Option (BitVec 64 → Prop)}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}
  {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop} {xs ys : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)}
  {ax : List (Sym × Nat × Int)}

/-- What a cut of the placements asks of its blocks: the allocated `Vec` buffers, and the extra dirty ranges in blocks
handed out along the fragment. -/
def BlksB (σs : RtState) (m0 : MachineData) (env : Env) (dx : List (Nat × Nat × Nat)) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) :
    Prop :=
  VecBlks σs m0 true true g σ d ∧ ∀ q, InLim env dx q → ∃ b, Blk σs m0 (gbOf g) b σ d ∧ InRange b.1 b.2 q

/-- **A byte a walk of the placements writes** (`limS2`). -/
theorem limB_blk (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hA : At2 k m0 8 Out H A P g st
    rel)
    (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hb : BlksB σs m0 (A.envAt k g st.data) dx g σ st.data) {q : BitVec 64} (hq : InLim
        (A.envAt k g st.data) (limS2 A) q) :
    Wr σs σ (tb + addrOf inTaskDtpoffLabel) m0 g st.data q := by
  rw [show limS2 A = _ from hAd] at hq
  rcases inLim_append.mp hq with hq | hq
  · have hreg : ∀ r < rD + 2, (A.envAt k g st.data).regions[r]? = ((rsS2 true true)[r]?).map fun p : Nat × Nat =>
      (g p.1, p.2) :=
      fun r hr => by
        show (A.regions g)[r]? = _
        rw [Cut.regions_get, hAr, rsB_lt xs hr]
    have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
      rw [hreg 4 (by decide), show (rsS2 true true)[4]? = some (56, 1) from rfl, Option.map_some, hg56]
    rcases inLim_append.mp hq with hq | hq
    · rcases inLim_append.mp hq with hq | hq
      · exact (inLim_append.mp hq).imp
          (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; rfl) _) h.frame.noWrap (by decide))
          fun hq => .inl (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hq)
      · have hB := hb.1.1 rfl
        exact .inr (.inr ⟨_, hB, inRange_of_inLim (by rw [hreg _ (by omega)]; rfl) hB.1.1.2.2.2.1 (Nat.le_refl _) hq⟩)
    · have hB := hb.1.2 rfl
      exact .inr (.inr ⟨_, hB, inRange_of_inLim (by rw [hreg _ (by omega)]; rfl) hB.1.1.2.2.2.1 (Nat.le_refl _) hq⟩)
  · exact .inr (.inr (hb.2 q hq))

/-- **A walk of the placements** (its writes in `limS2`) keeps the runtime and the blocks handed out. -/
theorem runB_walk (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st rel)
    (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hr : PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st.data)
    (hD : Done g st.data (nOf g))
    (hbuf : g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st.data) (hb : BlksB σs m0
        (A.envAt k g st.data) dx g σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' (limS2 A) = true) :
    PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data ∧ KeepsB σs m0 σ σ st.data
        st1.data ∧ Kept st.data.dmem st1.data.dmem :=
  have hk := hm.kept_ro hA.wf
  have hx := writeP h hS8 hr hD hbuf hk (hm.sameOutside_within hA.wf hw) fun _ hq => limB_blk h hA hAr hAd hg56 hb hq
  ⟨hx.1, hx.2.2.2, hk⟩

/-- **The regions past the allocations' are off the runtime and the callees' stack.** -/
def ExtraOffB (S : Nat) (m0 : MachineData) (env : Env) (σ : RtState) : Prop :=
  ∀ r, rD + 2 ≤ r → ∀ b n, env.regions[r]? = some (b, n) → ∀ i < n,
    ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ Below S m0 (b + BitVec.ofNat 64 i)

theorem extraB (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hAr : A.rs = rsB xs)
    {σ : RtState}
    {d d' : MachineData} (hla : LiveApart σ d.dmem) (hb : VecBlks σs m0 true true g σ d') (hx : ExtraOffB S m0
        (A.envAt k g st.data) σ) :
    ExtraOff S m0 (A.envAt k g st.data) σ := fun r hr b n hrb j hj => by
  by_cases h2 : rD + 2 ≤ r
  · exact hx r h2 b n hrb j hj
  · refine extraS2 (k := k) (A := { A with rs := rsS2 true true }) (st := st) h hS8 (o := true)
      (i := true) rfl hla hb r hr b n ?_ j hj
    have hrb : (A.regions g)[r]? = some (b, n) := hrb
    show (({ A with rs := rsS2 true true } : Cut2).regions g)[r]? = _
    rw [Cut.regions_get, hAr, rsB_lt xs (by omega)] at hrb
    rw [Cut.regions_get]
    exact hrb

/-- **An edge between two cuts of the placements**: the target's regions from `pB` on `Fresh2`, its extra aliases and
bounds, `X` to `X'` across the walk. -/
theorem edgeB (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {e : EdgeB}
    {bx : List (Sym × Nat)} (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hin : dirtyIn A = true) (hBr : e.B.rs = rsB ys)
    (hBb : e.B.bounds = boundsD ++ bx) (hBa : e.B.aliases = aliasD ++ ax)
    (hA : AtO Out cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hb : ∀ σ, X g σ st.data → BlksB σs m0 (A.envAt k g st.data) dx g σ st.data)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hpc : st1.pc = Host.addrOf (k + e.B.i))
    (hσ : ∀ q ∈ e.extra S', 93 ≤ q.1)
    (hok : edgeOk2 (σB e S') A e.B (pB (σB e S') [] A e.B) S' (limS2 A) = true)
    (hcov : (covL A (pB (σB e S') [] A e.B) A.dirty).all (covered (σB e S') [] A e.B) = true)
    (hfr : Fresh2 m0 st1.data Out e.B (gOf (σB e S') (A.envAt k g st.data)) (pB (σB e S') [] A e.B))
    (hax : ∀ q ∈ ax, q.1.eval (e.B.envAt k (gOf (σB e S') (A.envAt k g st.data)) st1.data) =
      (e.B.envAt k (gOf (σB e S') (A.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbx : ∀ q ∈ bx, (q.1.eval (e.B.envAt k (gOf (σB e S') (A.envAt k g st.data)) st1.data)).toNat < q.2)
    (hX : ∀ σ, PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data → X g σ st.data →
    KeepsB σs m0 σ σ st.data st1.data →
      Kept st.data.dmem st1.data.dmem → X' (gOf (σB e S') (A.envAt k g st.data)) σ st1.data) :
    AtO Out cold rt S σs T pool wp cell sc a k tb m0 e.B X' (gOf (σB e S') (A.envAt k g st.data)) st1 :=
  edgeP h hS8 (by rw [hAr]; exact rsB_eq xs) hAa (by rw [hBr]; exact rsB_eq ys) hBb hBa hA hm hpc (σB_ge hσ) hok
    (fun σ hx _ hq => limB_blk h hA hAr hAd hA.p.1.1.2.2.2.1 (hb σ hx) hq)
    (fun _ hq => covL_spec hA hin (fun _ _ => rfl) (fun _ h => h) hcov ((inLim_append.mp hq).elim id id)) hfr hax hbx hX

/-- **An allocator's call from a cut of the placements**, `E` of the call's entry and return: `allocPR`. -/
theorem allocBR (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hO : OutOk S σs m0 Out) {l : Label}
    {Pre : RtState → MachineData → Prop} {al : MachineData → BitVec 64 → Prop} {E : MachineData → MachineData → Prop}
    (hspec : ∀ σ, Spec (Kraken.label! l) (Pre σ) (fun m m' => ((∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax)
      (reg m .rdi).toNat (al m) Host.refuses) ∧ m'.df = false) ∧ E m m')) {B : Cut2}
    (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx) (hAl : A.labels = labs1)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hin : dirtyIn A = true) (hBr : B.rs = rsB ys)
    (hBb : B.bounds = boundsD ++ []) (hBa : B.aliases = aliasD ++ ax)
    (hBi : B.i = A.ret) {res : Nat} (hres : 93 ≤ res) {lf : Leaf} {σl : List (Nat × Sym)}
    (hσ : ∀ q ∈ σl, 93 ≤ q.1)
    (hax : ∀ (d2 : MachineData), ∀ q ∈ ax, q.1.eval (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2) =
      (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hA : AtO Out cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hb : ∀ σ, X g σ st.data → BlksB σs m0 (A.envAt k g st.data) dx g σ st.data)
    (hxo : ∀ σ, PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data → X g σ st.data →
    ExtraOffB S m0 (A.envAt k g st.data) σ)
    (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l A.ret)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hpre : ∀ σ, RtPre rt Sr σ st1.data → CallRule st1.data → Pre σ st1.data)
    {n : Nat} (hrdi : (reg st1.data .rdi).toNat = n) (hn : 0 < n) (hal8 : ∀ p, al st1.data p → Al8 (p, n))
    {p : Nat} (hp : B.rs.length ≤ p)
    (hok : callOk2 σl [(.rax, res)] [] A B p lf.S (limS2 A) [] [] = true)
    (hcov : (covL A p (A.dirty ++ [])).all (covered σl (exOf [(.rax, res)] []) A B) = true)
    (hX : ∀ σ σ' (st2 : MachineState), E st1.data st2.data → X g σ st.data → (g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st.data) →
      PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data → KeepsB σs m0 σ σ' st.data
          st2.data →
      LiveApart σ' st2.data.dmem → (∀ y ∈ σ.live, y ∈ σ'.live) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) →
      LiveApart σ st1.data.dmem → Kept st.data.dmem st1.data.dmem → rspOf st1.data = Fragment.fragBase m0 →
      (reg st2.data .rax = 0 ∨ (Blk σs m0 (gbOf g) (reg st2.data .rax, n) σ' st2.data ∧ (reg st2.data .rax,
          n) ∉ σ.live)) →
      X' (gC σl [(.rax, res)] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtO Out cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) st1 := by
  have hS8 : 8 ≤ S := by omega
  exact allocPR h hSr hO hspec (by rw [hAr]; exact rsB_eq xs) hAl hAa (by rw [hBr]; exact rsB_eq ys) (hBb.trans
      (List.append_nil _)) hBa hBi hres hσ hax hA
    (fun σ hx _ hq => limB_blk h hA hAr hAd hA.p.1.1.2.2.2.1 (hb σ hx) hq)
    (fun σ hP hx => extraB h hS8 hAr hP.rt.1.2.1 (hb σ hx).1 (hxo σ hP hx)) hm hpc hrsp hpre hrdi hn hal8 hp hok
    (fun d2 q hq => covL_spec hA hin (gC_gok _ _ _ _ d2) (fun t ht => by rwa [List.append_nil] at ht) hcov
        (by rwa [List.append_nil])) hX

/-- **An allocator's call from a cut of the placements**: `allocP`. -/
theorem allocB (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hO : OutOk S σs m0 Out) {l : Label}
    {Pre : RtState → MachineData → Prop} {al : MachineData → BitVec 64 → Prop}
    (hspec : ∀ σ, Spec (Kraken.label! l) (Pre σ) (fun m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax)
      (reg m .rdi).toNat (al m) Host.refuses) ∧ m'.df = false)) {B : Cut2}
    (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx) (hAl : A.labels = labs1)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hin : dirtyIn A = true) (hBr : B.rs = rsB ys)
    (hBb : B.bounds = boundsD ++ []) (hBa : B.aliases = aliasD ++ ax)
    (hBi : B.i = A.ret) {res : Nat} (hres : 93 ≤ res) {lf : Leaf} {σl : List (Nat × Sym)}
    (hσ : ∀ q ∈ σl, 93 ≤ q.1)
    (hax : ∀ (d2 : MachineData), ∀ q ∈ ax, q.1.eval (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2) =
      (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hA : AtO Out cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hb : ∀ σ, X g σ st.data → BlksB σs m0 (A.envAt k g st.data) dx g σ st.data)
    (hxo : ∀ σ, PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data → X g σ st.data →
    ExtraOffB S m0 (A.envAt k g st.data) σ)
    (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l A.ret)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hpre : ∀ σ, RtPre rt Sr σ st1.data → CallRule st1.data → Pre σ st1.data)
    {n : Nat} (hrdi : (reg st1.data .rdi).toNat = n) (hn : 0 < n) (hal8 : ∀ p, al st1.data p → Al8 (p, n))
    {p : Nat} (hp : B.rs.length ≤ p)
    (hok : callOk2 σl [(.rax, res)] [] A B p lf.S (limS2 A) [] [] = true)
    (hcov : (covL A p (A.dirty ++ [])).all (covered σl (exOf [(.rax, res)] []) A B) = true)
    (hX : ∀ σ σ' (st2 : MachineState), X g σ st.data → (g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st.data) →
      PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data → KeepsB σs m0 σ σ' st.data
          st2.data →
      LiveApart σ' st2.data.dmem → (∀ y ∈ σ.live, y ∈ σ'.live) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) →
      LiveApart σ st1.data.dmem → Kept st.data.dmem st1.data.dmem → rspOf st1.data = Fragment.fragBase m0 →
      (reg st2.data .rax = 0 ∨ (Blk σs m0 (gbOf g) (reg st2.data .rax, n) σ' st2.data ∧ (reg st2.data .rax,
          n) ∉ σ.live)) →
      X' (gC σl [(.rax, res)] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtO Out cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) st1 :=
  allocBR (E := fun _ _ => True) h hSr hO (fun σ m hm => (hspec σ m hm).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, trivial⟩)
    hAr hAd hAl hAa hin hBr hBb hBa hBi hres hσ hax hA hb hxo hm hpc hrsp hpre hrdi hn hal8 hp hok hcov
    fun σ σ' st2 _ => hX σ σ' st2

/-- **`free` of a block `y` from a cut of the placements**: `freeP`. -/
theorem freeB (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hO : OutOk S σs m0 Out) (hfree : FreeSpec rt Sr) {B : Cut2}
    (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx) (hAl : A.labels = labs1)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hin : dirtyIn A = true) (hBr : B.rs = rsB ys)
    (hBb : B.bounds = boundsD ++ []) (hBa : B.aliases = aliasD ++ ax)
    (hBi : B.i = A.ret) {lf : Leaf} {σl : List (Nat × Sym)} (hσ : ∀ q ∈ σl, 93 ≤ q.1)
    (hax : ∀ (d2 : MachineData), ∀ q ∈ ax, q.1.eval (B.envAt k (gC σl [] [] (A.envAt k g st.data) d2) d2) =
      (B.envAt k (gC σl [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hA : AtO Out cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hb : ∀ σ, X g σ st.data → BlksB σs m0 (A.envAt k g st.data) dx g σ st.data)
    (hxo : ∀ σ, PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data → X g σ st.data →
    ExtraOffB S m0 (A.envAt k g st.data) σ)
    (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" A.ret)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    {y : BitVec 64 × Nat} (hrdi : reg st1.data .rdi = y.1)
    (hy : ∀ σ, X g σ st.data → Blk σs m0 (gbOf g) y σ st.data ∧ (g 26 = 0 ∨ y ≠ (g 22, 8 * (g 26).toNat)) ∧
      ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬ InRange y.1 y.2 (b + BitVec.ofNat 64 i))
    {p : Nat} (hfr : ∀ σ σ' (st2 : MachineState), X g σ st.data → PastAt cold rt S σs T pool wp cell sc a
    (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data →
      KeepsB σs m0 σ σ' st.data st2.data → σ'.live = σ.live.erase y → Fresh2 m0 st2.data Out B (gC σl [] []
          (A.envAt k g st.data) st2.data) p)
    (hok : callOk2 σl [] [] A B p lf.S (limS2 A) [] [] = true)
    (hcov : (covL A p (A.dirty ++ [])).all (covered σl (exOf [] []) A B) = true)
    (hX : ∀ σ σ' (st2 : MachineState), X g σ st.data → PastAt cold rt S σs T pool wp cell sc a
    (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data →
      KeepsB σs m0 σ σ' st.data st2.data → σ'.live = σ.live.erase y →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone) →
      SameOutside st1.data.dmem st2.data.dmem (fun q =>
        σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone) →
      LiveApart σ st1.data.dmem → Kept st.data.dmem st1.data.dmem → rspOf st1.data = Fragment.fragBase m0 →
      X' (gC σl [] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtO Out cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) st1 := by
  have hS8 : 8 ≤ S := by omega
  exact freeP h hSr hO hfree (by rw [hAr]; exact rsB_eq xs) hAl hAa (by rw [hBr]; exact rsB_eq ys) (hBb.trans
      (List.append_nil _)) hBa hBi hσ hax hA
    (fun σ hx _ hq => limB_blk h hA hAr hAd hA.p.1.1.2.2.2.1 (hb σ hx) hq)
    (fun σ hP hx => extraB h hS8 hAr hP.rt.1.2.1 (hb σ hx).1 (hxo σ hP hx)) hm hpc hrsp hrdi hy hfr hok
    (fun d2 q hq => covL_spec hA hin (gC_gok _ _ _ _ d2) (fun t ht => by rwa [List.append_nil] at ht) hcov
        (by rwa [List.append_nil])) hX

end

/-! ## A leaf's words -/

theorem wordsIn_bytes [Kraken.Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d)
    {r off : Nat} {v : Sym} (h : wordsIn S r off v = true) {b : BitVec 64} {n : Nat}
    (hr : env.regions[r]? = some (b, n)) (hn : off + 8 ≤ n) :
    ∀ i < 8, d.dmem.get? (b + BitVec.ofNat 64 (off + i)) = some (Sym.byteOf (v.eval env) i) := by
  intro i hi
  rw [hm.withKnownMemory.mem r b n hr (off + i) (by omega)]
  unfold memByte
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [beq_iff_eq] at this
  rw [this]

end

end ProverAsm.Layout.X64.Build
