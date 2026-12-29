module

public import ProverAsm.Layout.X64.Build.T.Kit
public import ProverAsm.Layout.X64.Build.PastL
public import ProverAsm.Layout.X64.Build.S2Kit
public import ProverAsm.Layout.X64.Build.T.Base

/-!
# The runtime across the walks and the calls of a cut without a frame (x86-64)

- `Own`: a byte that the fragment's own code, or a callee that is not the runtime, may write: of the frame, of
`IN_TASK`, on the callees' stack, or in a live block of loose bytes. `PastLAt.own_write`: `PastL` across such writes.
- `inLimF`: what a walk writes in the frame and in `IN_TASK`. `reg_cls`: what a byte of a cut's regions is, from S2's
end on.
- `loose_off`: a loose byte is none of the frame, of `IN_TASK` and of the stack; `fresh_ne`: a block handed out along
the fragment is no line of the start.
-/

namespace ProverAsm.Layout.X64.Build.T

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)

@[expose] public section

/-- The blocks of the build that are no buffer of the model's. -/
def keptB (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := [gbOf g, (g 98, 864), (g 99, 648), (g 173, 16 * nCols)]

/-- **A byte that the fragment's own code may write.** -/
def Own (S : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (fr : List (BitVec 64 × Nat)) (Ex : BitVec 64 → Prop)
    (it : BitVec 64) (m0 : MachineData)
    (σ : RtState) (q : BitVec 64) : Prop :=
  Fragment.InFrag m0 2888 q ∨ InRange it 1 q ∨ scratchRet m0 S q ∨ Ex q ∨
    ∃ b ∈ σ.live, InRange b.1 b.2 q ∧ Loose σ0 T sc.lines fr m0.dmem q

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 d d1 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex Ex2 : BitVec 64 → Prop}
      {q : BitVec 64}

/-- A loose byte is none of the frame's, of `IN_TASK`'s and of the stack's. -/
theorem loose_off (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hs : ∀ b ∈ fr, b ∈ a.taken)
    (hq : LooseF σ0 T sc fr m0 q) : ¬ Fragment.InFrag m0 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧
    ¬ scratchRet m0 S q :=
  ⟨fun hx ↦ (frame_firm h hS8 (.inl hx)).2 (loose_mono hs hq), fun hx ↦ (frame_firm h hS8 (.inr hx)).2
      (loose_mono hs hq),
    fun hx ↦ (stack_firm h hx).2 (loose_mono hs hq)⟩

/-- A byte of `TABLES` is data memory at the start and not loose. -/
theorem tab_firm (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hq : TabB q) :
    (m0.dmem.get? q).isSome ∧ ¬ LooseA σ0 T sc a m0 q := by
  have hr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (addrOf gPowTablesLabel, 56)
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self))))
  have hm := BarFix.mapped hr.1 hq
  refine ⟨hm, ?_⟩
  rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨b, hb, h1⟩)
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact (hr.2 j hj).1 h1
  · exact unm_none h1 hm
  · exact h.scratchTables ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩,
      h1⟩ hq
  · refine h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨_, List.mem_cons_self, hq⟩
      ⟨b, List.mem_cons_of_mem _ ?_, h1⟩
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))

/-- **A block handed out along the fragment is no line of the start.** -/
theorem fresh_ne (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) {b : BitVec 64 × Nat}
    (hf : FreshK σ0 σ m0 b d) (h0 : 0 < b.2) {i : Nat}
    (hi : i < T) : b ≠ lineBlock (sc.lines i) := fun he ↦
  hf.2.1 (he ▸ (lines0 h i hi).2.1 (Nat.pos_of_ne_zero fun hz ↦ by
    rw [he] at h0
    simp only [lineBlock, hz, Nat.mul_zero] at h0
    exact absurd h0 (Nat.lt_irrefl _)))

/-- **`PastL` across the fragment's own writes**, and those of a callee that is not the runtime. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.own_write (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc
    proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) (hEx : ∀ q, Ex q → Ex2 q)
    (htab : ∀ q, Ex2 q → TabB q)
    (hk : Kept d.dmem d1.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d1.dmem W)
    (hW : ∀ q, W q → Own S σ0 T sc fr Ex2 (tb + addrOf inTaskDtpoffLabel) m0 σ q) :
    PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex2 σ d1 := by
  have firm : ∀ {q}, (m0.dmem.get? q).isSome ∧ ¬ LooseA σ0 T sc a m0 q → ¬ σ.own q ∧ (d.dmem.get? q).isSome := fun hx ↦
    ⟨fun ho ↦ hx.2 (loose_mono P.sub (P.own _ ho)), P.kept _ (fun hy ↦ hx.2 (loose_mono P.sub hy)) hx.1⟩
  have key : ∀ q, W q → ¬ σ.own q ∧ GotApart q 1 := fun q hq ↦ by
    rcases hW q hq with hx | hx | hx | hx | ⟨b, hb, hin, -⟩
    · exact ⟨(P.inFrag h hS8 hx).1, (P.inFrag h hS8 hx).2.1⟩
    · exact ⟨(P.inTask h hS8 hx).1, (P.inTask h hS8 hx).2.1⟩
    · exact ⟨(firm (stack_firm h hx)).1, fun x hy i hi hz ↦ h.rtPre.2.2.2.2.2 x hy i hi (BarFix.one hz ▸ hx)⟩
    · exact ⟨(firm (tab_firm h (htab q hx))).1, gotApart_byte h.gotTables (htab q hx)⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hin
      exact ⟨P.rt.1.2.1.1 b hb i hi, gotApart_byte (P.rt.1.2.2.2.1 _ hb) hin⟩
  refine P.step h rfl P.sub (fun _ h ↦ h) hEx htab (ProverX64V3Clmul.Runtime.RtAt.of_same P.rt.1 hk hs (fun q hq ↦
      (key q hq).1) fun x hx i hi hq ↦
      (key _ hq).2 x hx i hi (BarFix.self _)) P.live (fun i hi h0 ↦ (P.tls i hi).2.1 h0) P.own (fun b hb hn ↦
          absurd hb hn) ⟨rfl, rfl⟩
    (fun q hh hn ↦ ?_) (fun q _ hm ↦ hk q hm) fun q hm hn hst hf hi he ↦ hs q fun hw ↦ ?_
  · rw [hs q fun hw ↦ ?_]
    · exact hn
    · have hsm : (d.dmem.get? q).isSome := by
        rcases hW q hw with hx | hx | hx | hx | ⟨b, hb, hin, -⟩
        · exact (P.inFrag h hS8 hx).2.2
        · exact (P.inTask h hS8 hx).2.2
        · exact (firm (stack_firm h hx)).2
        · exact (firm (tab_firm h (htab q hx))).2
        · exact BarFix.mapped (P.rt.1.2.1.2.2 b hb).1 hin
      rw [Option.isNone_iff_eq_none.mp hn] at hsm
      cases hsm
  · rcases hW q hw with hx | hx | hx | hx | ⟨b, hb, hin, hx⟩
    · exact hf hx
    · exact hi hx
    · exact hst hx
    · exact he hx
    · exact hn hx

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 : MachineData} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
      {q : BitVec 64}

/-- **What a walk writes** in the frame and in `IN_TASK`. -/
theorem inLimF (h : BuildPreAt cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hA : AtT k m0 A P g st)
    (h0 : A.rs[0]? = some (17, 2896))
    (h4 : A.rs[4]? = some (56, 1)) (h56 : g 56 = tb + addrOf inTaskDtpoffLabel) (hq : InLim (A.envAt k g st.data) limF
    q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  obtain ⟨x, hx, b, n, hb, h1, h2⟩ := hq
  simp only [limF, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA h0 st.data) h.frame.noWrap (lim := [(0, 0, 2896)]) (by
      decide)
      ⟨_, List.mem_cons_self, b, n, hb, h1, h2⟩)
  · right
    have hb' : (A.regions g)[4]? = some (b, n) := hb
    rw [Cut.regions_get, h4, Option.map_some, h56] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have hnw := hA.wf.noWrap 4 _ _ hb
    rw [Sym.inRange_iff hnw]
    simp only at h1 h2
    omega

/-- The regions of the build's blocks at a cut from S2's end on: the two arrays of `Vec`s and the windows. -/
@[expose] def blkR : List Nat := [20, 21, 23]

/-- **A byte of a cut's regions** from S2's end on, but for the blocks', is of the start's regions. -/
theorem reg_kept (hA : AtT k m0 A P g st) (hAr : A.rs = rsE) (hAl : A.labels = labs1)
    (H : BaseK (threadsOf cold T) k a tb (tb + addrOf inTaskDtpoffLabel) m0 g st.data)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) (hb : r ∉ blkR) {i : Nat}
    (hi : i < n) :
    InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) := by
  obtain ⟨⟨-, h18, h19, h56, -, -⟩, -, -, h87, h165, -, -, -⟩ := H.toBaseE
  by_cases hlt : r < rD
  · exact rsD_mem (tb := tb) hA (rest := [(98, 864), (99, 648), (165, 16), (173, 16 * nCols)]) hAr hAl ⟨h18, h19, h56⟩
      h87 hlt hr hi
  · have hr' : (A.regions g)[r]? = some (b, n) := hr
    rw [Cut.regions_get, hAr] at hr'
    have hlen : r < 24 := by
      rcases Nat.lt_or_ge r 24 with h | h
      · exact h
      · rw [List.getElem?_eq_none (show rsE.length ≤ r from h)] at hr'
        cases hr'
    have h20 : rD = 20 := rfl
    simp only [blkR, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    obtain rfl : r = 22 := by omega
    have hr' : some (g 165, 16) = some (b, n) := hr'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
    rw [h165]
    exact ⟨(addrOf ".LCPI325_1", 16), by simp [keptRegions], inR _ hi⟩

/-- **A byte of a cut's regions** from S2's end on is of the start's regions or of a kept block. -/
theorem reg_cls (hA : AtT k m0 A P g st) (hAr : A.rs = rsE) (hAl : A.labels = labs1)
    (H : BaseK (threadsOf cold T) k a tb (tb + addrOf inTaskDtpoffLabel) m0 g st.data)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) ∨ ∃ x ∈ keptB g, InRange x.1 x.2
        (b + BitVec.ofNat 64 i) := by
  by_cases hb : r ∈ blkR
  · have hr' : (A.regions g)[r]? = some (b, n) := hr
    rw [Cut.regions_get, hAr] at hr'
    simp only [blkR, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · have hr' : some (g 98, 864) = some (b, n) := hr'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
      exact .inr ⟨(g 98, 864), by simp [keptB], inR _ hi⟩
    · have hr' : some (g 99, 648) = some (b, n) := hr'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
      exact .inr ⟨(g 99, 648), by simp [keptB], inR _ hi⟩
    · have hr' : some (g 173, 16 * nCols) = some (b, n) := hr'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
      exact .inr ⟨(g 173, 16 * nCols), by simp [keptB], inR _ hi⟩
  · exact .inl (reg_kept hA hAr hAl H hr hb hi)

end

end

#guard_axioms ProverAsm.Layout.X64.Build.T.inLimF

end ProverAsm.Layout.X64.Build.T
