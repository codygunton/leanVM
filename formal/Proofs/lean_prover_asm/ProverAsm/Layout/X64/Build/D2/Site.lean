module

public import ProverAsm.Layout.X64.Build.D2.Cuts
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.T.Base
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Bufs
public import ProverAsm.Commit.X64.Keep.Inv
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.LeafHash.Basic
public import ProverAsm.Layout.X64.Build.Disp.Cut
public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Trampoline
public import ProverAsm.Runtime.Sites.WitnessBuild
public import ProverAsm.Layout.X64.Build.D2.Run
public import ProverAsm.Layout.X64.Build.Disp.Cut
public import ProverAsm.Layout.X64.Build.Disp.Sites
public import ProverAsm.Layout.X64.Build.Disp.SitesOn
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Local
public import ProverAsm.Runtime.X64.DispSite.End

/-!
# The pad tail's dispatch (D2), 1038 to 1552 (x86-64)

- `padInv`: the job's invariant at the publication's start; `padJob`: its `JobAt` for the generic site (`site_run`).
- `pub_step`: the publication, the dispatch and the release, to D2's end with the rest zeroed.
- `d2_run`: **from S2's end to S3's start**, for every thread count and every length.
-/

namespace ProverAsm.Layout.X64.Build.D2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns (fillChunk)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Jobs.PadTail
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S Sr Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc
    : Scratches}
    {a : BuildArgs} {k kt : Nat}
  {tb : BitVec 64} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState} {q : BitVec 64}

/-- The job's three objects in the frame at `F`. -/
abbrev padReads (F : BitVec 64) : List (BitVec 64 × Nat) :=
  padTailReads (F + BitVec.ofNat 64 320) (F + BitVec.ofNat 64 2192) (F + BitVec.ofNat 64 1344)

theorem padReads_frame (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hq : InRegions (padReads (rspOf m0)) q) :
    InRange (rspOf m0) 2888 q ∧ ¬ FrW site2 (rspOf m0) q := by
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e : ∀ {x}, x < 2888 → (rspOf m0 + BitVec.ofNat 64 x).toNat = (rspOf m0).toNat + x := fun hx ↦
      toNat_add_ofNat _ _ (by omega)
  have key : ∃ c, 320 ≤ c ∧ c < 2888 ∧ q = rspOf m0 + BitVec.ofNat 64 c := by
    obtain ⟨r, hr, hin⟩ := hq
    simp only [padReads, padTailReads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> obtain ⟨i, hi, rfl⟩ := inRange_eq hin
    · exact ⟨320 + i, by omega, by simp only at hi; omega, add_ofNat_add _ _ _⟩
    · exact ⟨2192 + 8 + i, by omega, by simp only at hi; omega, by rw [← add_ofNat_add, ← add_ofNat_add]⟩
    · exact ⟨1344 + i, by omega, by simp only at hi; omega, add_ofNat_add _ _ _⟩
  obtain ⟨c, h1, h2, rfl⟩ := key
  refine ⟨(frame_iff h).2 (by rw [e h2]; omega), fun ⟨s, hs, hx⟩ ↦ ?_⟩
  simp only [site2, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> rw [Sym.inRange_iff (by rw [e (by decide)]; omega), e (by decide), e h2] at hx <;> omega

/-- **The job's invariant** at the publication's start. -/
theorem padInv (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : AtT k m0 c1066
    (TailT none rt S σ0 T pool wp cell sc a k tb m0 0) g st)
    (h0 : 0 < (g 183).toNat) :
    PadTailInv (rspOf m0 + BitVec.ofNat 64 320) (rspOf m0 + BitVec.ofNat 64 2192) (rspOf m0 + BitVec.ofNat 64 1344)
        (g 182)
      (g 183).toNat st.data.dmem := by
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have e : ∀ {x}, x < 2888 → (rspOf m0 + BitVec.ofNat 64 x).toNat = (rspOf m0).toNat + x := fun hx ↦
      toNat_add_ofNat _ _ (by omega)
  have r0 : (c1066.envAt k g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl st.data
  have wd : ∀ {c : Nat} {v : Sym} {x : BitVec 64}, (⟨0, c + 8, 8, v⟩ : Write) ∈ c1066.words →
      v.eval (c1066.envAt k g st.data) = x →
      WordAt st.data.dmem (rspOf m0 + BitVec.ofNat 64 c) 8 x.toNat := fun {c v x} hw hv ↦ by
    have := D1.word_at hA hw r0 hv
    rwa [Fragment.fragBase_add m0 (by omega), Nat.add_sub_cancel] at this
  have pt : ∀ {c : Nat}, (Sym.ptr 0 ((c + 8 : Nat) : Int)).eval (c1066.envAt k g st.data) = rspOf m0 + BitVec.ofNat 64
      c := fun {c} ↦ by
    show (c1066.envAt k g st.data).base 0 + BitVec.ofInt 64 ((c + 8 : Nat) : Int) = _
    rw [r0, BitVec.ofInt_natCast, Fragment.fragBase_add m0 (by omega), Nat.add_sub_cancel]
  obtain ⟨placed, h1, h2, σ, P, hl, ho⟩ := hA.p.word h0
  have hqm := P.rt.1.2.1.2.2 _ hl
  have hnw : (g 95).toNat + 8 * (g 94).toNat ≤ 2 ^ 64 := hqm.2.1
  have hb : (g 182).toNat = (g 95).toNat + 8 * placed := by rw [h1]; exact toNat_add_ofNat _ _ (by omega)
  have hin : ∀ {q}, InRange (g 182) (8 * (g 183).toNat) q → InRange (g 95) (8 * (g 94).toNat) q := fun hq ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    rw [h1, add_ofNat_add]
    exact inR _ (by omega)
  refine ⟨wd (c := 320) (v := .ptr 0 2200) (by decide +kernel) (pt (c := 2192)), ?_, ⟨?_, ?_, ?_, ?_⟩, fun c hc ↦
      ?_, List.pairwise_singleton _ _,
    fun q ⟨r, hr, hq⟩ hx ↦ ?_, fun r hr ↦ ?_⟩
  · have := wd (c := 2200) (v := .ptr 0 1352) (by decide +kernel) (pt (c := 1344))
    rwa [show (2200 : Nat) = 2192 + 8 from rfl, ← add_ofNat_add] at this
  · exact wd (c := 1344) (v := .var 182) (by decide +kernel) rfl
  · have := wd (c := 1352) (v := .lit 65536) (by decide +kernel) rfl
    rwa [show (1352 : Nat) = 1344 + 8 from rfl, ← add_ofNat_add] at this
  · have := wd (c := 1360) (v := .var 183) (by decide +kernel) rfl
    rwa [show (1360 : Nat) = 1344 + 16 from rfl, ← add_ofNat_add] at this
  · unfold NoWrap
    rw [e (by decide)]
    omega
  · obtain rfl := List.mem_singleton.1 hc
    exact ⟨fun i hi ↦ BarFix.mapped hqm.1 (hin (inR _ hi)), by unfold NoWrap; omega⟩
  · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hr
    subst hr
    have hl := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil)
      (looseF_own (sc := sc) (T := T) (ho q (hin hq)))
    refine hl.1 (h.frame.inFrag_iff.2 ?_)
    have := (frame_iff h).1 (padReads_frame h hx).1
    omega
  · simp only [padTailReads, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · unfold NoWrap; rw [e (by decide)]; omega
    · unfold NoWrap; rw [show rspOf m0 + BitVec.ofNat 64 2192 + 8#64 = rspOf m0 + BitVec.ofNat 64 2200 from
        add_ofNat_add _ 2192 8, e (by decide)];
        omega
    · unfold NoWrap; rw [e (by decide)]; omega

/-- `RSP` at a cut whose first register is the frame's. -/
theorem rsp_cut {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtT k m0 A P g st) (h0 : A.rs[0]? = some (17, 2888 + 8)) (hr : A.S.reg .rsp = some (.ptr 0 8)) :
    rspOf st.data = rspOf m0 := by
  refine (hA.m.regs _ _ hr).trans ?_
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [ProverAsm.Commit.X64.Keep.base0 hA h0 st.data, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl,
      Fragment.fragBase_add m0 (Nat.le_refl 8)]
  exact BitVec.add_zero _

/-- The rest is in `q`'s block. -/
theorem rest_sub {J : Nat} (H : TailT none rt S σ0 T pool wp cell sc a k tb m0 J g st.data) (h0 : 0 < (g 183).toNat)
    (hq : InRange (g 182) (8 * (g 183).toNat) q) : InRange (g 95) (8 * (g 94).toNat) q ∧ (σ0.own q ∨ Unm m0 q) := by
  obtain ⟨placed, h1, h2, σ, P, hl, ho⟩ := H.word h0
  obtain ⟨j, hj, rfl⟩ := inRange_eq hq
  have : InRange (g 95) (8 * (g 94).toNat) (g 182 + BitVec.ofNat 64 j) := by
    rw [h1, add_ofNat_add]
    exact inR _ (by omega)
  exact ⟨this, ho _ this⟩

/-- **The job at the generic site.** -/
theorem padJob {i : Nat} (hok : SiteB (site2At i)) (hpT : Placed
    ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kt) (h : BuildPreAt .none rt₀ S σ0
    T pool
    wp cell tb sc proveBuildLoc a
    m0)
    (hS8 : 8 ≤ S) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget + 48 ≤ Sd)
    (hA : AtT k m0 c1066 (TailT none rt S σ0 T pool wp cell sc a k tb m0 0) g st) (h0 : 0 < (g 183).toNat)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦ False) σ st.data)
    (hl : (g 95, 8 * (g 94).toNat) ∈ σ.live) (hf : ∃ dc σc, FreshK σ0 σc m0 (g 95, 8 * (g 94).toNat) dc) :
    Disp.JobAt (site2At i) rt S σ0 T pool wp cell sc m0 sc.lines [] σ Sd (padTailJob (rspOf m0 + BitVec.ofNat 64 320)
        (addrOf splitStackVtableLabel)
      (g 183).toNat)
      (PadTailJ (rspOf m0 + BitVec.ofNat 64 320) (rspOf m0 + BitVec.ofNat 64 2192) (rspOf m0 + BitVec.ofNat 64 1344)
          (g 182) (g 183).toNat)
      (fun _ q ↦ InRegions (padReads (rspOf m0)) q ∨ CallGot q) (wordsW [g 182] fillChunk (g 183).toNat)
      (wordsEff [g 182] fillChunk (g 183).toNat zero) (InRange (g 182) (8 * (g 183).toNat)) (fun _ ↦ False) st.data :=
          by
  have hn := rest_le hA.p
  have h94 : 0 < 8 * (g 94).toNat := by obtain ⟨_, -, h2, -⟩ := hA.p.word h0; omega
  have hinv := padInv h hS8 hA h0
  obtain ⟨dc, σc, hf⟩ := hf
  have hby : ∀ q, PadTailJ (rspOf m0 + BitVec.ofNat 64 320) (rspOf m0 + BitVec.ofNat 64 2192)
      (rspOf m0 + BitVec.ofNat 64 1344) (g 182)
    (g 183).toNat q →
      JobByte S σ0 T pool wp cell sc m0 sc.lines σ st.data q ∧ ¬ FrW (site2At i) (rspOf m0) q := fun q ⟨r, hr, hin⟩ ↦ by
    rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨x1, x2⟩ := rest_sub hA.p h0 hin
      have hlo := looseF_own (sc := sc) (T := T) (fr := []) x2
      refine ⟨JobByte.fresh h P hl (fun i hi ↦ fresh_ne h hf h94 hi) x1 hlo, fun hx ↦ ?_⟩
      refine (loose_off h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) hlo).1 (h.frame.inFrag_iff.2 ?_)
      have := (frame_iff h).1 (frW_frame hok hx)
      omega
    · have := padReads_frame h ⟨r, hr, hin⟩
      exact ⟨JobByte.frame h hS8 P this.1, this.2⟩
  have hinvm : ∀ {m : MachineData}, (∀ q, PadTailJ (rspOf m0 + BitVec.ofNat 64 320) (rspOf m0 + BitVec.ofNat 64 2192)
    (rspOf m0 + BitVec.ofNat 64 1344)
      (g 182) (g 183).toNat q → m.dmem.get? q = st.data.dmem.get? q) → PadTailInv (rspOf m0 + BitVec.ofNat 64 320)
          (rspOf m0 + BitVec.ofNat 64 2192)
      (rspOf m0 + BitVec.ofNat 64 1344) (g 182) (g 183).toNat m.dmem := fun hag ↦
    padTailInv_of_mapped hinv (fun q hq ↦ hag q (Ctx.readsJ hq)) fun q hq ↦ by rw [hag q hq]; exact (hby q hq).1.mapped
  have hrbx : reg st.data .rbx = BitVec.ofNat 64 (nT (g 183).toNat) :=
    (hA.m.regs .rbx tasks2 rfl).trans (tasks2_eval (self_ofNat _) hn)
  have ht : ((g 183).toNat + fillChunk - 1) / fillChunk = nT (g 183).toNat := by unfold nT fillChunk; rfl
  have hlt : nT (g 183).toNat < 2 ^ 62 := by unfold nT; omega
  have hw : ∀ c q, wordsW [g 182] fillChunk (g 183).toNat c q → InRange (g 182) (8 * (g 183).toNat) q :=
      fun c q ⟨j, h1, h2, h3⟩ ↦ by
    obtain rfl : j = 0 := Nat.lt_one_iff.1 h1
    have h3 : (q - g 182).toNat < 8 * min (c.stop * fillChunk) (g 183).toNat := h3
    show (q - g 182).toNat < _
    omega
  exact
    { data := rfl
      vtable := rfl
      tasks := by
        rw [show reg st.data (site2At i).tk = _ from hrbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact ht
      small := by
        show ((g 183).toNat + fillChunk - 1) / fillChunk < _
        rw [ht]
        exact hlt
      byte := hby
      reads := fun c q _ hq ↦ hq.imp_left Ctx.readsJ
      writes := fun c q _ hq ↦ ⟨Ctx.colJ (hw c q hq), hw c q hq⟩
      wr := fun q hq ↦ .inl (looseF_own (rest_sub hA.p h0 hq).2)
      run := fun hDA hag _ hJ ↦ padTail_dispatch hpT hd hbud hDA (hinvm hag) hJ
      loc := fun hend hag q h1 h2 ↦ (padTail_end (hinvm hag) hend).2 q h1 h2 }

/-- **The publication, the dispatch and the release**, to D2's end, from the test of `POOL` or, with the pool there,
from the instruction after it: the code goes on at `i`, with the test's state `st`. -/
theorem pub_at {i : Nat} (hok : SiteB (site2At i)) (hX : ∀ d, ((site2At i).on (List.set code 1856 d)).Ok) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (hpT : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kt)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T) (hd : DrainSpecMachine rt Sd
    cell
    sc.off) (hbud : rt.budget + 48 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hA : AtT k m0 c1066 (TailT none rt S σ0 T pool wp cell sc a k tb m0 0) g st)
    (h0 : 0 < (g 183).toNat) :
    Eventually (step1 Host.exe) (EndAt none rt S σ0 T pool wp cell sc a k tb m0) ⟨st.data, Host.addrOf (k + i)⟩ := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨σ, P, hlv, K⟩ := hA.p.open
  have h94 : 0 < 8 * (g 94).toNat := by obtain ⟨_, -, h2, -⟩ := hA.p.word h0; omega
  obtain ⟨hl, hf⟩ := hlv _ (.inr rfl) h94
  have hJ := padJob hok hpT h hS8 hd hbud hA h0 P hl hf
  have hinv := padInv h hS8 hA h0
  have hrsp := rsp_cut hA rfl rfl
  have hdf : st.data.df = false := hA.p.base.base.1
  have nil : ∀ {q}, ¬ InRegions ([] : List (BitVec 64 × Nat)) q := fun ⟨_, hb, _⟩ ↦ absurd hb List.not_mem_nil
  refine (site_runB hok hX hp h hT (tr := padTailTrampoline)
    (show (splitStackVtableLabel, padTailTrampoline) ∈ buildJobVtables from by decide +kernel) (s := ⟨st.data,
        Host.addrOf (k + i)⟩) P rfl hrsp hdf hSd (by omega)
    ProverX64V3Clmul.Trace.Append.Body.stopsOk_false rfl hJ).mono fun e he ↦ ?_
  rcases he with hx | ⟨σ1, l1, E⟩
  · exact hx.elim
  have hl1 := E.lines fun i hi q hq hw ↦ (word_firm h hi (.inl hq)).2 (loose_mono (rs := []) (fun _ hb ↦
      absurd hb List.not_mem_nil)
    (looseF_own (rest_sub hA.p h0 hw).2))
  have hP1 := E.past.congr_lines h fun i hi ↦ (hl1 i hi).symm
  have hkb : ∀ {x}, x ∈ keptB g → ∀ {q}, InRange x.1 x.2 q → JobByte S σ0 T pool wp cell sc m0 sc.lines σ st.data q ∧
      ¬ InRange (g 182) (8 * (g 183).toNat) q ∧ ¬ FrW (site2At i) (rspOf m0) q := fun {x} hx {q} hq ↦ by
    obtain ⟨b1, b2⟩ := hA.p.blocks hx hq
    have hx0 : 0 < x.2 := Nat.pos_of_ne_zero fun hz ↦ by rw [hz] at hq; exact absurd hq (Nat.not_lt_zero _)
    obtain ⟨y1, dc, σc, y2⟩ := hlv x (.inl hx) hx0
    have hlo := looseF_own (sc := sc) (T := T) (fr := []) b1
    refine ⟨JobByte.fresh h P y1 (fun i hi ↦ fresh_ne h y2 hx0 hi) hq hlo, fun hw ↦ b2 (rest_sub hA.p h0 hw).1, fun hw ↦
        ?_⟩
    refine (loose_off h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) hlo).1 (h.frame.inFrag_iff.2 ?_)
    have := (frame_iff h).1 (frW_frame hok hw)
    omega
  have hz : ∀ i < (g 183).toNat, WordAt e.data.dmem (g 182 + BitVec.ofNat 64 (8 * i)) 8 0 := fun i hi ↦ by
    obtain ⟨m, m', hend, hag, hho, hst⟩ := E.ends
    have hin : ∀ j < 8, PadTailJ (rspOf m0 + BitVec.ofNat 64 320) (rspOf m0 + BitVec.ofNat 64 2192)
        (rspOf m0 + BitVec.ofNat 64 1344) (g 182)
        (g 183).toNat (g 182 + BitVec.ofNat 64 (8 * i + j)) := fun j hj ↦ Ctx.colJ (inR _ (by omega))
    have hm := padTailInv_of_mapped hinv (fun q hq ↦ hag q (Ctx.readsJ hq)) fun q hq ↦
        by rw [hag q hq]; exact (hJ.byte q hq).1.mapped
    refine ((padTail_end hm hend).1 i hi fun j hj ↦ hho _ (hin j hj)).of_agree fun j hj ↦ ?_
    rw [add_ofNat_add]
    exact hst _ (hin j hj)
  have hN := K (J' := (g 183).toNat) (fun _ _ ↦ rfl) (E.df.trans hdf.symm) ⟨σ1, hP1, fun b hb ⟨dc, σc, hf⟩ hb0 ↦
      E.live b hb fun i hi ↦
    fresh_ne h hf hb0 hi⟩
    (fun x hx q hq ↦ E.same q (hkb hx hq).1 (hkb hx hq).2.1 (hkb hx hq).2.2) hz
  refine ⟨g, site_cut h hS8 (B := c1552) (hA.words (ws := c1552.words) (by decide +kernel)) P E hJ.wr ⟨rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl (by decide) (show ∀ s ∈ site2.frW, s.1 + s.2 ≤ 2888 from by decide)
    (show moveOk _ (chgS site2) = true from by decide +kernel) (fun p hp ↦ ?_) (fun r b n hb i hi ↦ ?_)
        (hN.done h (Nat.le_refl _))⟩
  · simp only [c1552, cutD2, toT, cutB, List.mem_cons, List.not_mem_nil, or_false] at hp
    have r13 := E.regs (.r13, .kept) (by simp [site2At, site2])
    have r12 := E.regs (.r12, .wait 0) (by simp [site2At, site2])
    rcases hp with rfl | rfl | rfl
    · refine E.rsp.trans (hrsp.symm.trans ?_)
      exact hA.m.regs .rsp (.ptr 0 8) rfl
    · exact r13.trans (hA.m.regs .r13 (.var 96) rfl)
    · refine r12.trans ?_
      have r0 : (c1066.envAt k g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl
          st.data
      have hw := D1.word_at hA (r := 0) (o := 80) (v := .ptr rD 0) (by decide +kernel) r0 rfl
      rw [Fragment.fragBase_add m0 (by decide)] at hw
      exact (congrArg (BitVec.ofNat 64) hw.2).trans (self_ofNat _).symm
  · rcases reg_cls hA rfl rfl hA.p.base hb hi with hx | ⟨x, hx, hin⟩
    · exact .inl ⟨hx, nil, id⟩
    · exact .inr ⟨(hkb hx hin).1, (hkb hx hin).2.1⟩

/-- `pub_at` from the test. -/
theorem pub_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hpT : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kt)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T) (hd : DrainSpecMachine rt Sd
    cell sc.off) (hbud : rt.budget + 48 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hA : AtT k m0 c1066 (TailT none rt S σ0 T pool wp cell sc a k tb m0 0) g st) (h0 : 0 < (g 183).toNat) :
    Eventually (step1 Host.exe) (EndAt none rt S σ0 T pool wp cell sc a k tb m0) st := by
  have hx := pub_at (i := 1066) site2_ok site2_on hp hpT h hT hd hbud hSd hA h0
  rwa [show (⟨st.data, Host.addrOf (k + 1066)⟩ : MachineState) = st from by
    rw [← show st.pc = Host.addrOf (k + 1066) from hA.pc]] at hx

/-- **D2: from S2's end (1038) to S3's start (1552)**, for every thread count and every length of the rest: the inline
path and the dispatch. -/
theorem d2_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (hpT : Placed ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code kt)
    (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S) (hms : MemsetSpec rt Sr)
    (hd : DrainSpecMachine rt Sd cell sc.off)
    (hbud : rt.budget + 48 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S)
    (hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038 (PE rt S σ0 T pool wp cell sc a k tb
    (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (EndAt none rt S σ0 T pool wp cell sc a k tb m0) st :=
  Eventually.bind (start_step hp h hSr hms hA) fun _ hs ↦ hs.elim (fun ⟨hT, _, h0, hA⟩ ↦ pub_step hp hpT h hT hd hbud
      hSd hA h0) fun hx ↦ .done _ hx

end

end

#guard_axioms ProverAsm.Layout.X64.Build.D2.d2_run

end ProverAsm.Layout.X64.Build.D2
