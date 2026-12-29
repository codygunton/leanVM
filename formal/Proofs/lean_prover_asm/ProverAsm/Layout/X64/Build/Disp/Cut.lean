module

public import ProverAsm.Layout.X64.Build.Disp.End
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.Front

/-!
# A dispatch between two cuts of the build (x86-64)

- `kept_same`: two states along the build agree on the start's regions, but for the frame, the slot below it,
  `IN_TASK`
and what the build gave back.
- `site_keep`: a dispatch keeps the bytes of the start's regions, but for the slot below the frame and the site's own
frame writes (`FrW`).
- `site_cut`: from the cut `A` at a dispatch's start to the cut `B` at its end, with `A`'s words, regions and aliases.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ σ' σ1 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec
    64} {sc : Scratches}
    {a : BuildArgs} {k : Nat}
  {m0 d d' : MachineData} {l l' l1 : Nat → BitVec 64 × Nat} {fr fr' : List (BitVec 64 × Nat)}
      {Ex Ex' : BitVec 64 → Prop} {q : BitVec 64}

/-- **Two states along the build agree** on a byte of the start's regions that is none of the frame, of the slot below
it, of `IN_TASK`, and of what the build gave back. -/
theorem kept_same (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d)
    (P' : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l' fr' Ex' σ' d')
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) (hfr : ¬ InRegions fr q ∧ ¬ InRegions fr' q)
    (hEx : ¬ Ex q ∧ ¬ Ex' q)
      (hf : ¬ Fragment.InFrag m0 2888 q)
    (hit : ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q) : d'.dmem.get? q = d.dmem.get? q := by
  have hs : ¬ scratch m0 S q := fun hs ↦ by
    have hb := (keep_off h hS8 hq).2.2
    have h1 := h.rtPre.1.1
    have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
    have hsb := Fragment.sub_toNat (x := rspOf m0) h1
    rw [h.frame.inFrag_iff] at hf
    unfold scratch at hs
    rw [Sym.inRange_iff (by rw [hsb]; omega), hsb] at hs hb
    omega
  have hx : ∀ {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}, ¬ InRegions fr q → ¬ Ex q →
      ¬ (DispatchMem S σ0 pool wp T sc m0 q ∨ Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
          InRegions fr q ∨ Ex q) :=
    fun hfr hEx hx ↦ hx.elim (keep_dispatch h hS8 hq hs) fun hx ↦ hx.elim hf fun hx ↦ hx.elim hit fun hx ↦
        hx.elim hfr hEx
  exact (P'.same q (hx hfr.2 hEx.2)).trans (P.same q (hx hfr.1 hEx.1)).symm

/-- **`IN_TASK`'s byte** is a job's byte. -/
theorem JobByte.inTask (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d)
    (hq : InRange (tb + addrOf inTaskDtpoffLabel) 1 q) :
    JobByte S σ0 T pool wp cell sc m0 l σ d q := by
  obtain ⟨-, h2, h3⟩ := P.inTask h hS8 hq
  have hf := frame_firm h hS8 (.inr hq)
  refine ⟨h3, fun hb ↦ (pool_byte h hb).2.2.2.1 hq, P.offRt (fun hx ↦ hf.2 (loose_mono P.sub hx)) h2 fun hr ↦
      ?_, fun hx ↦ ?_⟩
  · exact h.scratchPre q hr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ List.mem_cons_self))), hq⟩
  · refine Fragment.not_scratchRet_of_offStack h.rtPre.1 (h.read (List.mem_append_right _ List.mem_cons_self)).1 hq ?_
    have h1 := h.rtPre.1.1
    have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
    unfold scratchRet
    rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
    omega

/-- **A dispatch keeps the start's regions**, but for the slot below the frame and the site's own frame writes. -/
theorem site_keep (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) {C : SiteC} {Sd : Nat}
    {job : Job} {J : BitVec 64 → Prop}
    {eff : Claim → DataMem → DataMem} {Wr : BitVec 64 → Prop} {st : MachineState}
    (E : SiteEnd C k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ Sd job J eff Wr d σ1 l1
    st)
    (hWr : ∀ q, Wr q → LooseF σ0 T sc fr m0 q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q)
    (hq : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q) (hfr : ¬ InRegions fr q) (hEx : ¬ Ex q)
    (hsl : ¬ InRange (Fragment.fragBase m0) 8 q) (hfw : ¬ FrW C (rspOf m0) q) : st.data.dmem.get? q = d.dmem.get? q :=
    by
  have cell' : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q → InRegions (sc.regions T) q →
      Fragment.InFrag m0 2888 q ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 q → False := fun _ hr hx ↦ hx.elim (fun hx ↦ (h.frame.byte hx).2 hr)
          fun hx ↦
    h.scratchPre q hr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right
        _ List.mem_cons_self))), hx⟩
  have nw : Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q → ¬ Wr q := fun hx hw ↦ by
    rcases hWr q hw with hw | ⟨i, hi, hw⟩
    · exact (frame_firm h hS8 hx).2 (loose_mono P.sub hw)
    · exact cell' hq ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hw⟩ hx
  by_cases hf : Fragment.InFrag m0 2888 q
  · refine E.same q (JobByte.frame h hS8 P ?_) (nw (.inl hf)) hfw
    have h8 := h.frame.1
    have hb := Fragment.fragBase_toNat (m := m0) h8
    have := h.frame.inFrag_iff.1 hf
    have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
    rw [Sym.inRange_iff (by rw [hb]; omega), hb] at hsl
    exact (frame_iff h).2 (by omega)
  · by_cases hit : InRange (tb + addrOf inTaskDtpoffLabel) 1 q
    · exact E.same q (JobByte.inTask h hS8 P hit) (nw (.inr hit)) hfw
    · exact kept_same h hS8 P E.past hq ⟨hfr, hfr⟩ ⟨hEx, hEx⟩ hf hit

/-- The ranges of region 0 that a dispatch changes: the slot below the frame, the site's own writes. -/
@[expose] def chgS (C : SiteC) : List (Nat × Nat × Nat) := (0, 0, 8) :: C.frW.map fun s ↦ (0, s.1 + 8, s.1 + 8 + s.2)

/-- **From the cut `A` at a dispatch's start to the cut `B` at its end.** Each byte of `A`'s regions is of the start's
regions or one that the job leaves. -/
theorem site_cut (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A B : Cut2}
    {PA PB : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s st : MachineState}
    (hA : AtT k m0 A PA g s)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s.data) {C : SiteC} {Sd : Nat}
    {job : Job}
    {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {Wr : BitVec 64 → Prop}
    (E : SiteEnd C k rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ Sd job J eff Wr s.data σ1
    l1 st)
    (hWr : ∀ q, Wr q → LooseF σ0 T sc fr m0 q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q)
    (hB : B.i = C.fin ∧ B.rs = A.rs ∧ B.ro = A.ro ∧ B.born = A.born ∧ B.labels = A.labels ∧ B.aliases = A.aliases ∧
    B.bounds = A.bounds ∧ B.vregs =
      [] ∧
      B.words = A.words) (h0 : A.rs[0]? = some (17, 2888 + 8)) (hro : 0 ∉ A.ro) (hfw : ∀ s ∈ C.frW, s.1 + s.2 ≤ 2888)
          (hok : moveOk A (chgS C) = true)
    (hregs : ∀ p ∈ B.regs, reg st.data p.1 = p.2.eval (B.envAt k g st.data))
    (hcl : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → ∀ i < n,
      InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) ∧
          ¬ InRegions fr (b + BitVec.ofNat 64 i) ∧
        ¬ Ex (b + BitVec.ofNat 64 i) ∨
      JobByte S σ0 T pool wp cell sc m0 l σ s.data (b + BitVec.ofNat 64 i) ∧ ¬ Wr (b + BitVec.ofNat 64 i))
    (hPB : PB g st.data) : AtT k m0 B PB g st := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hB
  have h8 := h.frame.1
  have hfb := Fragment.fragBase_toNat (m := m0) h8
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hr0 : (A.regions g)[0]? = some (Fragment.fragBase m0, 2888 + 8) := Fragment.region0 hA h0 s.data
  refine At2.move hA b1 b2 b3 b4 b5 b6 b7 b8 hok (by rw [b0]; exact E.pc) hregs (fun r b n hb i hi hC ↦ ?_)
      (fun r b n hb i hi ↦ ?_)
    (KeptOff.rel fun _ hx _ ↦ absurd trivial hx) (fun q hq ↦ absurd (.inr (.inr (.inl trivial))) hq) hPB
  · have hnwb := hA.wf.noWrap r b n hb
    have hbi : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
    have key : ∀ {lo hi' : Nat}, (0, lo, hi') ∈ chgS C → hi' ≤ 2896 → (rspOf m0).toNat - 8 + lo ≤ b.toNat + i →
        b.toNat + i < (rspOf m0).toNat - 8 + hi' → False := by
      intro lo hi' hm hle h1 h2
      by_cases hr : r = 0
      · subst hr
        rw [hr0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact hC _ hm rfl ⟨show lo ≤ i by omega, show i < hi' by omega⟩
      · have := hA.wf.disjointOf 0 r _ _ _ _ hro (Ne.symm hr) hr0 hb
        rw [hfb] at this
        omega
    have hsl : ¬ InRange (Fragment.fragBase m0) 8 (b + BitVec.ofNat 64 i) := fun hx ↦ by
      rw [Sym.inRange_iff (by rw [hfb]; omega), hfb, hbi] at hx
      exact key List.mem_cons_self (by decide) (by omega) (by omega)
    have hfr : ¬ FrW C (rspOf m0) (b + BitVec.ofNat 64 i) := fun ⟨s, hs, hx⟩ ↦ by
      have hle := hfw s hs
      by_cases hz : s.2 = 0
      · rw [hz] at hx
        exact absurd hx (Nat.not_lt_zero _)
      have e : (rspOf m0 + BitVec.ofNat 64 s.1).toNat = (rspOf m0).toNat + s.1 := toNat_add_ofNat _ _ (by omega)
      rw [Sym.inRange_iff (by rw [e]; omega), e, hbi] at hx
      exact key (List.mem_cons_of_mem _ (List.mem_map_of_mem hs)) (by omega) (by omega) (by omega)
    rcases hcl r b n hb i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact site_keep h hS8 P E hWr h1 h2 h3 hsl hfr
    · exact E.same _ h1 h2 hfr
  · rcases hcl r b n hb i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact E.past.kept _ (fun hx ↦ keep_loose h hS8 h1 (loose_mono P.sub hx)) (keep_off h hS8 h1).2.1
    · exact E.mapped _ h1

end

end

#guard_axioms ProverAsm.Layout.X64.Build.Disp.site_cut

end ProverAsm.Layout.X64.Build.Disp
