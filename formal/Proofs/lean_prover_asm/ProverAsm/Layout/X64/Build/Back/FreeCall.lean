module

public import ProverAsm.Layout.X64.Build.Back.EndCuts
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.PastStep
public import ProverAsm.Layout.X64.Build.Disp.Cut
public import ProverAsm.Runtime.X64.CallRule

/-!
# A `free` between two cuts of the back part (x86-64)

- `regF_cls`: what a byte of the regions `rsF` is.
- `free_call`: `free` of a live block that is no worker's line and holds no byte of the cut's regions: the runtime takes
it back, and each other live byte stays.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.S3

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches}
    {a : BuildArgs} {cd : Nat}
  {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr fr2 : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}
      {g : Nat → BitVec 64}
  {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {st st1 : MachineState} {q : BitVec 64}

/-- **A byte of the regions `rsF`** is of the start's regions or of an array of `Vec`s. -/
theorem regF_cls (hA : AtT cd m0 A P g st) {rest : List (Nat × Nat)} (hAr : A.rs = rsF ++ rest) (hAl : A.labels = labs1)
    (hb : PB cd (tb + addrOf inTaskDtpoffLabel) m0 g st.data) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf
    ".LCPI325_1") {r : Nat}
    {b : BitVec 64} {n : Nat} (hr : (A.envAt cd g st.data).regions[r]? = some (b, n)) (hlt : r < 23) {i : Nat}
    (hi : i < n) :
    InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) ∨
      ∃ x ∈ [(g 98, 864), (g 99, 648)], InRange x.1 x.2 (b + BitVec.ofNat 64 i) := by
  obtain ⟨-, h18, h19, h56, -, -⟩ := hb
  have h20 : rD = 20 := rfl
  by_cases hrl : r < rD
  · exact .inl (rsD_mem (tb := tb) hA (rest := [(98, 864), (99, 648), (165, 16)] ++ rest) hAr hAl ⟨h18, h19, h56⟩ h87
      hrl hr hi)
  · have hr' : (A.regions g)[r]? = some (b, n) := hr
    rw [Cut.regions_get, hAr] at hr'
    rcases (show r = 20 ∨ r = 21 ∨ r = 22 by omega) with rfl | rfl | rfl
    · have hr' : some (g 98, 864) = some (b, n) := hr'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
      exact .inr ⟨(g 98, 864), List.mem_cons_self, inR _ hi⟩
    · have hr' : some (g 99, 648) = some (b, n) := hr'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
      exact .inr ⟨(g 99, 648), List.mem_cons_of_mem _ List.mem_cons_self, inR _ hi⟩
    · have hr' : some (g 165, 16) = some (b, n) := hr'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
      rw [h165]
      exact .inl ⟨(addrOf ".LCPI325_1", 16), by simp [keptRegions], inR _ hi⟩

/-- **`free` of the live block `y`** from a leaf of a walk from `A` that writes in `lim`, to the cut `B`. -/
theorem free_call (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hfree : FreeSpec rt Sr)
    (hA : AtT cd m0 A P g st) (h0 : A.rs[0]? = some (17, 2888 + 8)) (hdf : st.data.df = false)
    {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ q, InLim (A.envAt cd g st.data) lim q → Fragment.InFrag m0 2888 q ∨
    InRange (tb + addrOf inTaskDtpoffLabel) 1 q)
    {lf : Leaf} (hstop : lf.stop = .call "free" B.i ∨ lf.stop = .callAt (.label "free") B.i)
    (hok : callT A lim { e := { B := B, call := some "free" } } lf.S = true) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hrs : B.rs.length ≤ pB (σB { B := B, call := some "free" } lf.S) [] A B) (hl : lf.Holds (A.envAt cd g st.data) cd
    st1)
    (P0 : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ st.data)
    {y : BitVec 64 × Nat}
      (hrdi : reg st1.data .rdi = y.1)
    (hy : y ∈ σ.live) (hyl : ∀ q, InRange y.1 y.2 q → LooseF σ0 T sc fr2 m0 q) (hsub : ∀ b ∈ fr2, b ∈ a.taken)
    (hfr : ∀ b ∈ fr, b ∈ fr2)
    (hy0 : y ∈ σ0.live → y ∉ sc.blocks T → y ∈ fr2) (hline : ∀ i < T, y ≠ lineBlock (l i))
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt cd g st.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) ∨
        ¬ scratch m0 S (b + BitVec.ofNat 64 i) ∧ ∃ x ∈ σ.live, InRange x.1 x.2 (b + BitVec.ofNat 64 i) ∧ x ≠ y)
    (hP : ∀ (σ2 : RtState) (st2 : MachineState), PastLAt cold rt S σ0 T pool wp cell sc a
    (tb + addrOf inTaskDtpoffLabel) m0 l
    fr2 Ex σ2 st2.data →
      σ2.live = σ.live.erase y → st2.data.df = false →
      (∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ scratch m0 S q → ¬ InLim (A.envAt cd g st.data) lim q →
          ¬ InRange y.1 y.2 q →
        st2.data.dmem.get? q = st.data.dmem.get? q) →
      P' (gC (σB { B := B, call := some "free" } lf.S) [] [] (A.envAt cd g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtT cd m0 B P' g' st2) st1 := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨hm, -, hpc⟩ := hl
  have hpc' : Stop.Ok (A.envAt cd g st.data) cd st1 (.call "free" B.i) := by
    rcases hstop with hs | hs <;> rw [hs] at hpc
    · exact hpc
    · refine ⟨hpc.1.trans ?_, hpc.2⟩
      show Int64.ofBitVec (Kraken.Labels.label! "free").toBitVec = _
      exact Int64.ofBitVec_toBitVec _
  have hk := hm.kept_ro hA.wf
  have hso := hm.sameOutside_within hA.wf (callT_writes hok)
  have P1 := P0.own_write h hS8 (fun _ h ↦ h) P0.tab hk hso fun q hq ↦ (hlim q hq).imp_right .inl
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA h0 hm hrsp
  have hla := P1.rt.1.2.1
  have hyn := hla.2.2 _ hy
  have hsc : ∀ {q}, scratch st1.data Sr q → scratch m0 S q := fun hq ↦ by
    have := (Fragment.callee_scratch h.rtPre.1 hSr hrsp1 hq).1
    unfold scratch
    exact Nat.lt_of_lt_of_le this (Nat.sub_le _ _)
  have hPc : FreePre rt Sr σ y.2 st1.data ∧ CallRule st1.data :=
    ⟨⟨P1.pre h hSr hrsp1, .inr (hrdi ▸ ⟨hy, hyn.1, hyn.2.1, fun i hi hs ↦
      (loose_off h hS8 hsub (hyl _ (inR _ hi))).2.2 (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp1 hs)⟩)⟩,
          .of (by rw [hrsp1, Fragment.fragBase_toNat h.2.2.1.1]; have : (rspOf m0).toNat % 16 = 0 := h.2.1; have := h.2.2.1.1; omega) (hm.df.trans hdf)⟩
  refine (hA.call (P' := P') hm hok hpc' rfl (hfree σ y.2) hPc fun st2 hq ↦ ?_).mono fun _ ⟨g', _, hA'⟩ ↦ ⟨g', hA'⟩
  obtain ⟨⟨σ2, hpost, hh⟩, hdf2⟩ := hq
  rcases hpost with ⟨hz, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (hrdi ▸ hz) hyn.2.2.1
  rw [hrdi] at hpost hlive
  have hlive : σ2.live = σ.live.erase y := hlive
  have hkeep : ∀ x ∈ σ.live, x ≠ y → x ∈ σ2.live := fun x hx hne ↦ by
    rw [hlive]
    exact (List.mem_erase_of_ne hne).2 hx
  have P2 := P1.call h hsub hfr hSr hrsp1 hpost (fun q hq ↦ .inr (hyl q hq)) hyl (fun q hq ↦
      (hpost.2.2.2.2.1 q hq).imp_right (.imp_right (hyl q)))
    (fun b hb hnb hnf ↦ hkeep b (P1.live b hb hnb fun hx ↦ hnf (hfr b hx)) fun e ↦ hnf (e ▸ hy0 (e ▸ hb) (e ▸ hnb)))
    (fun i hi hp ↦ hkeep _ ((P1.tls i hi).2.1 hp) fun e ↦ hline i hi e.symm)
    (fun b hb hnb ↦ absurd (List.mem_of_mem_erase (hlive ▸ hb)) hnb) hh
  have hown1 : ∀ {x : BitVec 64 × Nat} {q}, x ∈ σ.live → InRange x.1 x.2 q → ¬ σ.own q := fun hx hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_eq hq
    exact hla.1 _ hx i hi
  refine ⟨fun q ↦ σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone, hpost.2.2.2.1,
      fun q hq hmq ↦ ?_,
    hpost.1.1, fun r b n hr i hi hW ↦ ?_, fresh2_none hrs, fun _ hq ↦ absurd hq List.not_mem_nil, fun _ hq ↦
        absurd hq List.not_mem_nil, ?_⟩
  · exact hpost.1.2 q (fun ho ↦ hq ⟨ho.imp_right fun ho ↦ .inr (.inl ho), fun ⟨x, hx, _⟩ ↦ absurd hx List.not_mem_nil⟩)
      hmq
  · exfalso
    have hmq : (st1.data.dmem.get? (b + BitVec.ofNat 64 i)).isSome := hk _ (hA.wf.mapped r b n hr i hi)
    have hno : ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ scratch st1.data Sr (b + BitVec.ofNat 64 i) ∧
        ¬ InRange y.1 y.2 (b + BitVec.ofNat 64 i) := by
      rcases hreg r b n hr i hi with hx | ⟨h1, x, hx, hin, hne⟩
      · have hnl := keep_loose h hS8 hx
        exact ⟨fun ho ↦ hnl (loose_mono P1.sub (P1.own _ ho)), fun hs ↦ (keep_off h hS8 hx).2.2 (Fragment.callee_scratch
            h.rtPre.1 hSr hrsp1 hs).1,
          fun hy ↦ hnl (loose_mono hsub (hyl _ hy))⟩
      · exact ⟨hown1 hx hin, fun hs ↦ h1 (hsc hs), fun hy' ↦ live_not_both hla hx hy hne hin hy'⟩
    rcases hW with hW | hW | hW | hW
    · exact hno.1 hW
    · exact hno.2.1 hW
    · exact hno.2.2 hW
    · rw [Option.isNone_iff_eq_none.mp hW] at hmq
      cases hmq
  · refine hP σ2 st2 P2 hlive hdf2 fun q hmq ho hs hil hyq ↦ (hpost.2.2.2.1 q fun hx ↦ ?_).trans (hso q hil)
    rcases hx with hx | hx | hx | hx
    · exact ho hx
    · exact hs (hsc hx)
    · exact hyq hx
    · have := hk q hmq
      rw [Option.isNone_iff_eq_none.mp hx] at this
      cases this

end

end

#guard_axioms free_call

end ProverAsm.Layout.X64.Build.Back
