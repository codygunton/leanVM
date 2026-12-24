module

public import ProverAsm.Layout.X64.Build.S4Free

/-!
# The memory's bytes kept since the start

D4 reads the memory image from the start's bytes: the execution's 296 (the memory's length and its pages' `Vec`),
the pages' buffer and the pages (`ArgBytes`). None is outer memory past S4 (`OutF`): a block of `a.taken` is off
the stack, none of the runtime's, data memory, apart from the pool, the scratches and `TABLES` (`taken_notOutF`),
and the memory's blocks are not the `Blocks`' buffer (`mem_notTkB`). At a cut of S3's regions with S4's buffers
(`P4B`) none is one of the cut's dirty bytes either, so each is as at the start (`argBytes_kept`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64

@[expose] public section

/-- The memory's blocks among `a.taken`: its pages and their `Vec`'s buffer. -/
def memBlocks (a : BuildArgs) : List (BitVec 64 × Nat) :=
  (List.range a.mem.pages.size).map (fun p ↦ (a.pages p, 32 * 2 ^ 16)) ++
    (if a.pagesCap = 0 then [] else [(a.pagesBuf, 8 * a.pagesCap)])

/-- **The bytes D4 reads of the build's arguments**: the execution's 296 and the memory's blocks. -/
def ArgBytes (a : BuildArgs) (m0 : MachineData) (q : BitVec 64) : Prop :=
  InRange (proveBuildLoc.exec m0) 296 q ∨ InRegions (memBlocks a) q

theorem memBlocks_taken {a : BuildArgs} {x : BitVec 64 × Nat} (hx : x ∈ memBlocks a) : x ∈ a.taken :=
  List.mem_append_left _ (List.mem_append_left _ hx)

section
variable [Host] {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData}

/-- A block of `a.taken`, one of `BuildPre`'s regions. -/
theorem taken_readsB {x : BitVec 64 × Nat} (hx : x ∈ a.taken) : x ∈ readsB tb a m0 :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx))

/-- **A byte of a block of `a.taken`, none of the `Blocks`' buffer's, is no outer memory past S4.** -/
theorem taken_notOutF (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {x : BitVec 64 × Nat}
    (hx : x ∈ a.taken) {q : BitVec 64} (hq : InRange x.1 x.2 q) (htk : ¬ InRegions (tkB a) q) :
    ¬ OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a q := by
  have hxL := taken_readsB (tb := tb) (m0 := m0) hx
  obtain ⟨⟨hnw, hap⟩, hno, -⟩ := h.regions.1 x hxL
  have hstk := h.rtPre.1
  have hsub := Fragment.sub_toNat hstk.1
  have := hstk.1
  have := hstk.2.1
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by unfold NoWrap; rw [hsub]; omega
  have hlive : x ∈ σs.live := h.2.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ hx)
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  have hsome : (m0.dmem.get? (x.1 + BitVec.ofNat 64 j)).isSome := (h.rtPre.2.2.1.2.2 x hlive).1 j hj
  have hline : ∀ r ∈ sc.regions T, ¬ InRange r.1 r.2 (x.1 + BitVec.ofNat 64 j) := fun r hr hin =>
    h.scratchPre _ ⟨r, hr, hin⟩ ⟨x, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hx)), hq⟩
  rintro (⟨hd, -⟩ | ht | hT)
  · rcases hd with hs | ho | hn | hp | (⟨i, hi, hin | hin⟩ | ho | hn)
    · exact Fragment.not_apart hnw hnwS hq (scratchRet_of_scratch hs) hap
    · exact hno j hj ho
    · rw [Option.isNone_iff_eq_none.mp hn] at hsome
      cases hsome
    · exact taken_shared h hx (.inl hp) hq
    · exact hline _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩) hin
    · exact hline _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩) hin
    · exact hno j hj ho
    · rw [Option.isNone_iff_eq_none.mp hn] at hsome
      cases hsome
  · exact htk ht
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨_, List.mem_singleton_self _, hT⟩
      ⟨x, List.mem_cons_of_mem _ hxL, hq⟩

/-- **The memory's blocks are not the `Blocks`' buffer**: `a.taken`'s blocks are pairwise apart. -/
theorem mem_notTkB (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {x : BitVec 64 × Nat}
    (hx : x ∈ memBlocks a) {q : BitVec 64} (hq : InRange x.1 x.2 q) : ¬ InRegions (tkB a) q := by
  rintro ⟨y, hy, hin⟩
  have hL := h.regions
  have hpt : a.taken.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 :=
    (List.pairwise_append.mp (List.pairwise_append.mp (List.pairwise_append.mp hL.2).1).1).2.1
  unfold BuildArgs.taken at hpt
  unfold tkB at hy
  have hap := (List.pairwise_append.mp hpt).2.2 x (List.mem_append_left _ hx) y hy
  exact Fragment.not_apart (hL.1 x (taken_readsB (memBlocks_taken hx))).1.1
    (hL.1 y (taken_readsB (tkB_sub hy))).1.1 hq hin hap

/-- The execution's 296 bytes are none of outer memory past S4: one of S1's regions, apart from the `Blocks`' buffer
and `TABLES`. -/
theorem exec_notOutF (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : InRange (proveBuildLoc.exec m0) 296 q) :
    ¬ OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a q := by
  have hr : (proveBuildLoc.exec m0, 296) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_left _ List.mem_cons_self
  rintro (⟨-, hnr⟩ | ⟨y, hy, hin⟩ | hT)
  · exact hnr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  · exact taken_read h (tkB_sub hy) hr hin hq
  · have hrL : (proveBuildLoc.exec m0, 296) ∈ readsB tb a m0 :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr))
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨_, List.mem_singleton_self _, hT⟩
      ⟨_, List.mem_cons_of_mem _ hrL, hq⟩

/-- **A byte D4 reads of the arguments is no outer memory past S4.** -/
theorem argBytes_notOutF (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : ArgBytes a m0 q) : ¬ OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a q := by
  rcases hq with hq | ⟨x, hx, hin⟩
  · exact exec_notOutF h hq
  · exact taken_notOutF h (memBlocks_taken hx) hin (mem_notTkB h hx hin)

/-- A byte D4 reads of the arguments is data memory at the start. -/
theorem argBytes_some (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) {q : BitVec 64}
    (hq : ArgBytes a m0 q) : (m0.dmem.get? q).isSome := by
  rcases hq with hq | ⟨x, hx, hin⟩
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact execAt_mapped h.args.1 j hj
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    exact (h.rtPre.2.2.1.2.2 x (h.2.2.2.2.2.2.2.2.2.2.2.2.1 x (List.mem_append_left _ (memBlocks_taken hx)))).1 j hj

end

/-! ## At a cut of S3's regions -/

/-- **Ranges of S3's regions but the execution's**, none read-only, each within its region. -/
def Ranges3 (l : List (Nat × Nat × Nat)) : Prop :=
  ∀ t ∈ l, t.1 ≠ 1 ∧ t.1 ∉ c3.ro ∧ ∃ p, rs3[t.1]? = some p ∧ t.2.2 ≤ p.2

theorem dirty3_ranges : Ranges3 dirty3 := by
  unfold Ranges3
  decide

theorem lim4_ranges : Ranges3 lim4 := by
  unfold Ranges3
  decide

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
  {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

/-- **A byte of ranges of S3's regions** (`Ranges3`) at a cut with S3's regions first is a byte of one of those
regions, none read-only (the cut's own read-only regions past S3's) or the execution's. -/
theorem ranges3_byte {l : List (Nat × Nat × Nat)} (hl : Ranges3 l) {A : Cut2} {ex : List (Nat × Nat)}
    (hAr : A.rs = rs3 ++ ex) {g : Nat → BitVec 64} {d : MachineData} {q : BitVec 64} (hq : InLim (A.envAt k g d) l q) :
    ∃ r b n, r ≠ 1 ∧ r ∉ c3.ro ∧ r < rs3.length ∧ (A.envAt k g d).regions[r]? = some (b, n) ∧
      ∃ i < n, q = b + BitVec.ofNat 64 i := by
  obtain ⟨t, ht, b, sz, hb, h1, h2⟩ := hq
  obtain ⟨hn1, hro, p, hp, hle⟩ := hl t ht
  have hlt : t.1 < rs3.length := (List.getElem?_eq_some_iff.mp hp).1
  have hb' : (A.regions g)[t.1]? = some (b, sz) := hb
  rw [Cut.regions_get, hAr, List.getElem?_append_left hlt, hp, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hb'
  obtain ⟨-, rfl⟩ := hb'
  refine ⟨t.1, b, p.2, hn1, hro, hlt, hb, q.toNat - b.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by have := q.isLt; omega),
    Nat.mod_eq_of_lt (by have := q.isLt; omega)]
  omega

/-- **No byte D4 reads of the arguments is in ranges of S3's regions** at a cut with S3's regions first and S4's
buffers (`P4B`), its own read-only regions past S3's. -/
theorem args_notRanges3 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {ex : List (Nat × Nat)}
    (hAr : A.rs = rs3 ++ ex) (hAl : A.labels = labs1) {rex : List Nat} (hAo : A.ro = c3.ro ++ rex)
    (hrex : ∀ r ∈ rex, rs3.length ≤ r)
    {R : RtState → MachineData → Prop} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4}
    {b : ProverAsm.Model.Witness.Columns.Bufs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 Out H A (P4B R X σs T sc pool wp k tb m0 M b) g st) {l : List (Nat × Nat × Nat)}
    (hl : Ranges3 l) {d : MachineData} {q : BitVec 64} (hq : ArgBytes a m0 q) (hin : InLim (A.envAt k g d) l q) :
    False := by
  obtain ⟨⟨⟨hB, σ, ⟨-, hb3, -⟩, -⟩, -⟩, h83, -, -, h87⟩ := hA.p.1
  have h165 : g 165 = addrOf ".LCPI325_1" := hA.p.2
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel :=
    ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  obtain ⟨r, bb, n, hr1, hro, hr25, hrb, i, hi, rfl⟩ := ranges3_byte hl hAr hin
  have hrb0 : (A.envAt k g st.data).regions[r]? = some (bb, n) := hrb
  rcases hq with hq | ⟨x, hx, hin⟩
  · have h1 : (A.envAt k g st.data).regions[1]? = some (proveBuildLoc.exec m0, 296) := by
      show (A.regions g)[1]? = _
      rw [Cut.regions_get, hAr, List.getElem?_append_left (by decide), show rs3[1]? = some (18, 296) from rfl,
        Option.map_some, hg.1]
      rfl
    have hro' : r ∉ (A.envAt k g st.data).roRegions := by
      show r ∉ A.ro
      rw [hAo]
      intro hm
      rcases List.mem_append.mp hm with hm | hm
      · exact hro hm
      · exact absurd (hrex r hm) (by omega)
    have hd := hA.wf.disjointOf r 1 bb _ n 296 hro' hr1 hrb0 h1
    have hnw := hA.wf.noWrap 1 _ _ h1
    have hnw' := hA.wf.noWrap r _ _ hrb0
    rw [inRange_iff hnw] at hq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega)] at hq
    omega
  · exact taken_off3X h hS8 hA hAr hAl hg h83 h87 h165 hb3 (memBlocks_taken hx) hr25 hrb0 hi hin

/-- **The bytes D4 reads of the arguments are the start's** at a cut of S3's regions and dirty ranges with S4's
buffers (`P4B`), its outer memory `OutF`. -/
theorem argBytes_kept (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    {ex : List (Nat × Nat)} (hAr : A.rs = rs3 ++ ex) (hAl : A.labels = labs1) (hAd : A.dirty = dirty3)
    {rex : List Nat} (hAo : A.ro = c3.ro ++ rex) (hrex : ∀ r ∈ rex, rs3.length ≤ r)
    {R : RtState → MachineData → Prop} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4}
    {b : ProverAsm.Model.Witness.Columns.Bufs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutF S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a) (fun _ _ => False) A
      (P4B R X σs T sc pool wp k tb m0 M b) g st) {q : BitVec 64} (hq : ArgBytes a m0 q) :
    st.data.dmem.get? q = m0.dmem.get? q := by
  refine hA.frame q fun hw => ?_
  rcases hw with hw | hw | hw | hw
  · rw [hAd] at hw
    exact args_notRanges3 h hS8 hAr hAl hAo hrex hA dirty3_ranges hq hw
  · exact hw
  · exact argBytes_notOutF h hq hw
  · have := argBytes_some h hq
    unfold Unm at hw
    rw [Option.isNone_iff_eq_none.mp hw] at this
    cases this

/-- **The bytes D4 reads of the arguments are kept by a walk that writes only `lim4`** from a cut with S3's
regions first and S4's buffers. -/
theorem args_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {ex : List (Nat × Nat)}
    (hAr : A.rs = rs3 ++ ex) (hAl : A.labels = labs1) {rex : List Nat} (hAo : A.ro = c3.ro ++ rex)
    (hrex : ∀ r ∈ rex, rs3.length ≤ r)
    {R : RtState → MachineData → Prop} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4}
    {b : ProverAsm.Model.Witness.Columns.Bufs} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}
    (hA : At2 k m0 8 Out H A (P4B R X σs T sc pool wp k tb m0 M b) g st)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true)
    (hK : ∀ q, ArgBytes a m0 q → st.data.dmem.get? q = m0.dmem.get? q) :
    ∀ q, ArgBytes a m0 q → st1.data.dmem.get? q = m0.dmem.get? q := fun q hq =>
  (hm.sameOutside_within hA.wf hw q fun hl => args_notRanges3 h hS8 hAr hAl hAo hrex hA lim4_ranges hq hl).trans
    (hK q hq)

end

end

end ProverAsm.Layout.X64.Build
