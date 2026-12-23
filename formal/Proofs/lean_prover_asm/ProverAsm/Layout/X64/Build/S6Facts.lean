module

public import ProverAsm.Layout.X64.Build.End
public import ProverAsm.Layout.X64.Build.RunG

/-!
# The build's end (S6): the runtime across its `free`s

S6 gives back the start's blocks that the fragment frees (`a.taken`): the memory's pages, their `Vec`'s buffer and
the unconstrained reads' buffer, after S4 gave back the `Blocks`' buffer (`tkB`). Each such `free` takes the
runtime along the fragment `RunD tk` to `RunD (b :: tk)` (`freesTo_taken`): the block is live, none of the
scratches' lines and none of `TABLES`' buffers, as `freesTo_runD` shows for the `Blocks`' buffer.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64

@[expose] public section

/-- Two distinct members of a list pairwise related by a symmetric relation are related. -/
theorem pairwise_of_ne {α : Type} {R : α → α → Prop} (hR : ∀ {x y}, R x y → R y x) :
    ∀ {l : List α}, l.Pairwise R → ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → R x y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | a :: l, h, x, y, hx, hy, hne => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hx with e1 | hx' <;> rcases List.mem_cons.mp hy with e2 | hy'
    · exact absurd (e1.trans e2.symm) hne
    · subst e1
      exact h.1 y hy'
    · subst e2
      exact hR (h.1 x hx')
    · exact pairwise_of_ne hR h.2 hx' hy' hne

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **Two distinct blocks of `a.taken` are apart.** -/
theorem taken_apart (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {x y : BitVec 64 × Nat}
    (hx : x ∈ a.taken) (hy : y ∈ a.taken) (hne : x ≠ y) : Apart x.1 x.2 y.1 y.2 := by
  have hp := h.regions.2
  have hsub : a.taken.Sublist (buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) :=
    (List.sublist_append_right _ _).trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)
  exact pairwise_of_ne (fun h => Or.comm.mp h) (hp.sublist hsub) hx hy hne

/-- **`free` of a block `b` of `a.taken`** not yet given back takes `RunD tk` to `RunD (b :: tk)`, keeping the
blocks handed out. -/
theorem freesTo_taken (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS : 8 ≤ S)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {b : BitVec 64 × Nat} (hbt : b ∈ a.taken)
    (hnt : b ∉ tk) :
    FreesTo rt S σs T sc m0 b (RunD rt σs T pool wp cell sc m0 tk) (RunD rt σs T pool wp cell sc m0 (b :: tk)) := by
  intro σ σ' d d' Sr hSr hr hk hrsp hbl hpost hlive
  obtain ⟨⟨lines, hD⟩, -⟩ := id hr
  have hla := hD.1.2.1
  have hpos : 0 < b.2 := (hla.2.2 b hbl).2.2.2.2.1
  have htk' : ∀ x ∈ b :: tk, x ∈ a.taken := fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hbt) (htk x)
  have hbs : b ∈ σs.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hbt)
  have hr1 := RunD.mono (tk := tk) (tk' := b :: tk) (fun x hx => List.mem_cons_of_mem _ hx) hr
  have hbm : b ∈ sc.blocks T ++ b :: tk := List.mem_append_right _ List.mem_cons_self
  -- a byte of `b` in a block of `tk`: none, the blocks of `a.taken` apart
  have notTk : ∀ {x : BitVec 64 × Nat} {q : BitVec 64}, x ∈ tk → InRange x.1 x.2 q → ¬ InRange b.1 b.2 q :=
    fun {x q} hx hin hq => by
      have hne : x ≠ b := fun e => hnt (e ▸ hx)
      have hap := taken_apart h (htk x hx) hbt hne
      have hnwx := (h.regions.1 x (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (htk x hx))))).1.1
      have hnwb := (h.regions.1 b (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hbt)))).1.1
      rw [inRange_iff hnwx] at hin
      rw [inRange_iff hnwb] at hq
      unfold Apart at hap
      omega
  have hbr : b ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
      traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) :=
    List.mem_append_left _ (List.mem_append_right _ hbt)
  -- `b` is a block handed back, apart from the scratches' lines now
  have hf : FreshB σs T sc (b :: tk) σ m0 b d := by
    refine ⟨⟨hbl, fun _ => hbm, (hla.2.2 b hbl).1, (hla.2.2 b hbl).2.1,
      fun i hi => .inr (.inr ⟨b, hbm, inR _ hi⟩)⟩, hpos, fun i hi n p h8 h16 q hq hl => ?_⟩
    obtain ⟨rfl, rfl⟩ := cell_line hD.2.2.1.2.2.2.1 hi h8 h16
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rcases src_line hD hi hl with ho | hu | ⟨x, hx, hin⟩
    · exact h.rtPre.2.2.1.1 b hbs j hj ho
    · have := (h.rtPre.2.2.1.2.2 b hbs).1 j hj
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
    · rcases List.mem_append.mp hx with hx | hx
      · exact notTk hx hin hq
      · exact h.scratchPre _ ⟨x, line_reg hx, hin⟩
          ⟨b, List.mem_append_left _ hbr, hq⟩
  -- `b` is none of `TABLES`' buffers: those of the start are apart from `a.taken`, the others of the sources
  have hbg : b ∉ gPowBlocks d.dmem := fun hb => by
    have hq := inR b.1 hpos
    rcases hr.2.2.2 b hb with hb0 | hs
    · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨b, hb0, hq⟩
        ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hbr)), hq⟩
    · rcases hs _ hq with ho | hu | ⟨x, hx, hin⟩
      · exact h.rtPre.2.2.1.1 b hbs 0 hpos ho
      · have := (h.rtPre.2.2.1.2.2 b hbs).1 0 hpos
        unfold Unm at hu
        rw [Option.isNone_iff_eq_none.mp hu] at this
        cases this
      · rcases List.mem_append.mp hx with hx | hx
        · exact notTk hx hin hq
        · exact h.scratchPre _ ⟨x, line_reg hx, hin⟩ ⟨b, List.mem_append_left _ hbr, hq⟩
  exact runD_free h hS htk' hr1 hk hSr hrsp hf hbg hpost hlive

/-- **A byte of a block of `a.taken` is no outer memory before S6** (`OutB`): off the stack, none of the
runtime's, data memory, none of the pool's memory or of the workers' scratches. -/
theorem taken_notOutB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {x : BitVec 64 × Nat}
    (hx : x ∈ a.taken) {q : BitVec 64} (hq : InRange x.1 x.2 q) :
    ¬ OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 q := by
  rintro ⟨hd, -⟩
  have hxL : x ∈ readsB tb a m0 :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))
  obtain ⟨hoff, hno, -⟩ := h.regions.1 x hxL
  have hs : x ∈ σs.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hx)
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  have hm : (m0.dmem.get? (x.1 + BitVec.ofNat 64 j)).isSome := (h.rtPre.2.2.1.2.2 x hs).1 j hj
  have hsc : ∀ {q : BitVec 64}, InRegions (sc.regions T) q → ¬ InRange x.1 x.2 q := fun hr hin =>
    h.scratchPre _ hr ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)), hin⟩
  rcases hd with hs' | ho | hn | hp | hsf
  · exact off_notScratch h.rtPre.1 hoff hq (Nat.lt_of_lt_of_le hs' (Nat.le_add_right _ _))
  · exact hno j hj ho
  · rw [Option.isNone_iff_eq_none.mp hn] at hm; cases hm
  · exact taken_shared h hx (.inl hp) hq
  · rcases hsf with ⟨i, hiT, hc | hl⟩ | ho | hn
    · exact hsc (cell_reg hiT hc) hq
    · exact hsc ⟨_, line_reg (List.mem_map.mpr ⟨i, List.mem_range.mpr hiT, rfl⟩), hl⟩ hq
    · exact hno j hj ho
    · rw [Option.isNone_iff_eq_none.mp hn] at hm; cases hm

/-- The pages' `Vec`'s buffer, `8` bytes a page. -/
def pagesB (a : BuildArgs) : BitVec 64 × Nat := (a.pagesBuf, 8 * a.pagesCap)

omit [Kraken.Labels] in
/-- The pages' buffer, if any, is a block of `a.taken`. -/
theorem pagesB_taken (hc : a.pagesCap ≠ 0) : pagesB a ∈ a.taken := by
  unfold BuildArgs.taken
  simp [hc, pagesB]

/-- **The pages' buffer is apart from the `Blocks`' buffer**, both blocks of `a.taken`. -/
theorem pagesB_tkB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hc : a.pagesCap ≠ 0)
    {y : BitVec 64 × Nat} (hy : y ∈ tkB a) {q : BitVec 64} (h1 : InRange (pagesB a).1 (pagesB a).2 q)
    (h2 : InRange y.1 y.2 q) : False := by
  have hp := h.regions.2.sublist (show a.taken.Sublist (readsB tb a m0) from
    (List.sublist_append_right _ _).trans (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _))
  have hap : Apart (pagesB a).1 (pagesB a).2 y.1 y.2 := by
    unfold BuildArgs.taken at hp
    refine (List.pairwise_append.mp hp).2.2 _ ?_ y hy
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp [hc, pagesB]
  have mem : ∀ {z}, z ∈ a.taken → NoWrap z.1 z.2 := fun hz =>
    (h.regions.1 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))).1.1
  exact Fragment.not_apart (mem (pagesB_taken hc)) (mem (tkB_sub hy)) h1 h2 hap

/-- **The pages' buffer holds its bytes of the start**: S6 reads each page's address from it. -/
def PagesKept (a : BuildArgs) (m0 d : MachineData) : Prop :=
  a.pagesCap ≠ 0 → ∀ i < 8 * a.pagesCap,
    d.dmem.get? (a.pagesBuf + BitVec.ofNat 64 i) = m0.dmem.get? (a.pagesBuf + BitVec.ofNat 64 i)

end

/-- Each dirty range of S3's lies in its region. -/
theorem dirty3_ok : (dirty3.all fun e => match rs3[e.1]? with
    | some jn => decide (e.2.2 ≤ jn.2)
    | none => false) = true := by decide

theorem dirty3_sz {e : Nat × Nat × Nat} (he : e ∈ dirty3) : ∃ j n, rs3[e.1]? = some (j, n) ∧ e.2.2 ≤ n := by
  have h := List.all_eq_true.mp dirty3_ok e he
  revert h
  cases rs3[e.1]? with
  | none => intro h; cases h
  | some jn => intro h; exact ⟨jn.1, jn.2, rfl, of_decide_eq_true h⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

omit [Host] in
/-- **A call into the runtime after a region's block was given back** is a `CallEff`: as `CallEff.of_rtpost_in`,
the footprint the runtime's memory, the scratch stack and the bytes that were not data memory, but the callee's
ranges `clim` (the freed region, which the runtime may now own and write); the caller's regions apart from the
footprint off `clim`. -/
theorem callEff_lim [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop}
    {d1 d2 m0 : MachineData} {E : Env} {Out : BitVec 64 → Prop} {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    (hpost : RtPost rt S σ σ' G d1 d2) (hk0 : Kept m0.dmem d1.dmem)
    (hown : ∀ a, σ.own a → Out a ∨ Unm m0 a) (hscr : ∀ a, scratch d1 S a → Out a ∨ Unm m0 a)
    (hG : ∀ a, G a → InLim E clim a)
    (hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, (d1.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    (happ : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, ¬ InLim E clim (b + BitVec.ofNat 64 i) →
        ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch d1 S (b + BitVec.ofNat 64 i))) :
    CallEff E Out m0 B g' p clim
      (fun a => (σ.own a ∨ scratch d1 S a ∨ (d1.dmem.get? a).isNone) ∧ ¬ InLim E clim a) d1 d2 where
  frame := hpost.2.2.2.1.mono fun a h => by
    by_cases hl : InLim E clim a
    · exact .inl hl
    rcases h with h | h | h | h
    · exact .inr (.inl ⟨.inl h, hl⟩)
    · exact .inr (.inl ⟨.inr (.inl h), hl⟩)
    · exact .inl (hG a h)
    · exact .inr (.inl ⟨.inr (.inr h), hl⟩)
  rc a h := by
    rcases h.1 with h | h | h
    · exact hown a h
    · exact hscr a h
    · refine .inr ?_
      unfold Unm
      cases h0 : m0.dmem.get? a with
      | none => rfl
      | some _ =>
        have := hk0 a (by rw [h0]; rfl)
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  apart r b n hr i hi h := by
    rcases h.1 with h' | h' | h'
    · exact happ r b n hr i hi h.2 (.inl h')
    · exact happ r b n hr i hi h.2 (.inr h')
    · have := hmapped r b n hr i hi
      rw [Option.isNone_iff_eq_none.mp h'] at this
      cases this
  kept := hpost.1.2
  saved := hpost.1.1

/-- **The pages' buffer holds its bytes of the start** at a cut of S3's regions with S4's outer memory (`OutF`):
it is none of the cut's regions, of the outer memory or of memory unmapped at the start. -/
theorem pagesKept_at {k : Nat} (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A P g st)
    (hAr : A.rs = rs3) (hAl : A.labels = labs1) (hAd : A.dirty = dirty3) {R : RtState → MachineData → Prop}
    {M : Model4} (hP : ∀ g d, P g d → ∃ X b, P4B R X σs T sc pool wp k tb m0 M b g d) :
    PagesKept a m0 st.data := by
  intro hc i hi
  obtain ⟨X, b, hPB⟩ := hP _ _ hA.p
  obtain ⟨⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, -⟩, -⟩, h83, -, -, h87⟩, h165⟩ := hPB
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hx := pagesB_taken (a := a) hc
  have hq : InRange (pagesB a).1 (pagesB a).2 (a.pagesBuf + BitVec.ofNat 64 i) := inR _ hi
  have hs : pagesB a ∈ σs.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_append_left _ hx)
  refine hA.frame _ fun hw => ?_
  rcases hw with ⟨e, he, bb, sz, hbb, h1, h2⟩ | hw | ((ho | ⟨y, hy, hin⟩ | ht) | hu)
  · rw [hAd] at he
    obtain ⟨j, n, hjn, hsz⟩ := dirty3_sz he
    have hbb' : (A.envAt k g st.data).regions[e.1]? = some (bb, n) := by
      have e1 := hbb
      rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr, hjn] at e1 ⊢
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1 ⊢
      simp only [e1.1, and_self]
    have hpb := eq_add_sub bb (a.pagesBuf + BitVec.ofNat 64 i)
    have hlt : ((a.pagesBuf + BitVec.ofNat 64 i) - bb).toNat < n := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
      omega
    have hn := taken_off3 h hS8 hA hAr hAl hg h83 h87 h165 hb3 hx hbb' hlt
    rw [← hpb] at hn
    exact hn hq
  · exact hw
  · exact taken_notOutB h hx hq ho
  · exact pagesB_tkB h hc hy hq hin
  · exact tables_taken h hx hq ht
  · have : (m0.dmem.get? (a.pagesBuf + BitVec.ofNat 64 i)).isSome := (h.rtPre.2.2.1.2.2 _ hs).1 i hi
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

end

end ProverAsm.Layout.X64.Build
