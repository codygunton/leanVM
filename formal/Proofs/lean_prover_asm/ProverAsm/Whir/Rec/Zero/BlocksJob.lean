module

public import ProverAsm.Whir.Rec.Zero.BasisData
public import ProverAsm.Whir.Rec.Zero.JobBody
public import ProverAsm.Whir.Rec.Zero.Sizes
public meta import ProverAsm.Whir.Rec.Zero.Sites
public meta import ProverX64V3Clmul.Whir.BasisTerms.Contract
import all ProverAsm.Whir.Rec.Zero.JobWalks
import ProverX64V3Clmul.Whir.BasisTerms.Lift
import ProverAsm.Whir.Rec.Weights.GlueMem
import ProverAsm.Whir.Open.Free
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Model.Whir.StackOpen.LiftEq
import ProverAsm.Whir.Rec.Zero.FoldedJob
import ProverAsm.Heavy

/-!
# The lifted weight (x86-64)

`blocks_job`: from the job's layout (directive 1593, `AtBlocks`) each run comes to directive 1725 (`AtLifted`): the buffer holds `Terms::lift` of the last row, and word 88 its length.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.Open (itAt Lead GotRun)
open ProverX64V3Clmul.Whir.Chunks (ChunkJob shuffle)
open ProverX64V3Clmul.Whir.FnDisp (tasks)
open ProverX64V3Clmul.Whir.BasisTerms (basisTermsLabel datOf Shape)
open ProverAsm.Model.RingSwitch (splitNLo)
open ProverAsm.Commit.X64.Keep (add_nat ult_nat)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

public section

theorem tab56 : (".LCPI668_0", shuffle ++ shuffle) ∈ recTables := by heavy_decide
theorem vt56 : (site56.vt, basisTermsLabel) ∈ whirVtables := by heavy_decide

theorem basisQ_tasks [Kraken.Labels] (A : ProverX64V3Clmul.Whir.BasisTerms.BasisTermsAt) (D : ProverX64V3Clmul.Whir.BasisTerms.Dat) (n : Nat) : tasks (basisQ A D n) = n := by
  have e : tasks (basisQ A D n) = (1024 * n + 1024 - 1) / 1024 := rfl
  rw [e]
  omega

theorem nBlocks_eq {a : RecArgs} {threads : Nat} (h : TermsShape a.μ a.B.terms) (Z : ZeroSizes a threads) : 1024 * a.B.terms.nBlocks = 2 ^ a.laneVars := by
  have h1 := Z.mu.1
  rw [ProverAsm.Model.Whir.StackOpen.Terms.nBlocks, h.low, Z.terms.1, show (1024 : Nat) = 2 ^ 10 from by decide, ← Nat.pow_add, show 10 + (a.laneVars - 10) = a.laneVars by omega]

theorem basisQ_env [Kraken.Labels] (m0 : MachineData) (d : DataMem) (x g w : BitVec 64) (D : ProverX64V3Clmul.Whir.BasisTerms.Dat) (n : Nat) :
    (basisQ (at56 m0 d x g w) D n).toChunkEnv = ⟨fr m0 752, fr m0 288, fr m0 136, fr m0 960, w⟩ := rfl

/-- Two blocks in front. -/
theorem app2 {α : Type} (x y : α) (A B C : List α) : [x, y] ++ A ++ B ++ C = x :: y :: (A ++ B ++ C) := rfl

section
variable [Host] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k kj threads : Nat} {w g x : BitVec 64} {st s0 : MachineState}

/-- **The job is one of the body's**, from the cut on. -/
theorem blocks_body (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hS8 : recFrame + 8 ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : RecShape a)
    {m1 m : MachineData} {own rest : List (BitVec 64 × Nat)} (h : AtBlocks rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w g m1) (hx : FrWords m0 1504 [a.B.terms.rings.length, x.toNat] m1) (hxr : RingsAt a threads x m1)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m1) (hbm : (w, 24 * 2 ^ a.laneVars) ∈ own) (hgr : (g, 24 * a.weights) ∈ rest) (hrr : ∀ b ∈ ringsBlocks a m0 1504 m1, b ∈ rest)
    (hstay : ∀ b ∈ stayBlocks a m0.dmem, b ∈ rest) (hne : ∀ c ∈ rest, c ∈ own ∧ c.1 ≠ w) {F' : Nat} (hF : F' ≤ S) (hL : Lead m0 F' tb m1 m) (hf : FrSame m0 recFrame frN [(88, 96)] m1.dmem m.dmem) :
    ProverAsm.Whir.Open.ChunkBody site56 m0 recFrame own ro56 (basisQ (at56 m0 m1.dmem x g w) (datOf a.B.terms (lastRow a threads) splitNLo) a.B.terms.nBlocks) m := by
  have hrf : recFrame = 7816 := rfl
  have hr := H.rsp
  have Z := zero_sizes hE threads
  have nw : ∀ o n, o + n ≤ recFrame → NoWrap (fr m0 o) n := fun o n ho ↦ by
    unfold NoWrap fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
    omega
  have hshp := lift_shape2 hsh (y := lastRow a threads) Z.row Z.mu.1
  have hT := (terms_now hE h.base h.lanes.terms).mono hstay
  have hg : ∀ q, InRange w (24 * (1024 * a.B.terms.nBlocks)) q → ¬ InRange (gotAddr "memset") 8 q := fun q hq hx ↦ by
    obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hx
    rw [nBlocks_eq hsh.1 Z] at hq
    exact (hk.mine H (by omega) (.inr (.inr ⟨_, hbm, hq⟩))).2.2.1 "memset" (by simp [runtimeSyms]) j hj e
  have hlen : (a.B.terms.patternWeights (lastRow a threads)).size = a.weights := ProverAsm.Model.Whir.StackOpen.size_patternWeights _ _
  obtain ⟨-, g1, g2⟩ := frWords3 h.gs
  obtain ⟨hhr, -⟩ := rings_held hx
  have hh : Held rest x (176 * a.B.terms.rings.length) := hhr.mono fun b hb _ _ ↦ hrr b (List.mem_append_right _ hb)
  have hwr : NoWrap x (176 * a.B.terms.rings.length) := by
    rcases hhr with h0 | ⟨b, hb, he, hn⟩
    · rw [h0]; unfold NoWrap; have := x.isLt; omega
    · have := (ProverAsm.Whir.Open.own_live hk (hne b (hrr b (List.mem_append_right _ hb))).1).2.1
      unfold NoWrap at this ⊢
      rw [← he]
      omega
  have h336 : FrWord m0 336 1024 m1 := by have := h.size; rw [hsh.1.low] at this; exact this
  have hrow : NoWrap (addrOf ".LCPI668_0") 32 := ((ro_of hE hI).off _ (table_ro tab56)).1.1
  have htab := table_at (t := (".LCPI668_0", shuffle ++ shuffle)) hE hI htb hk tab56 (by decide +kernel)
  obtain ⟨o1, o2, o3⟩ := basis_ok (b := w) (x := x) (g := g) nw hT hshp hwr hh (fun i r hi ↦ (entries_of hx hxr hi).mono hrr) h.closure.2 h.closure.1 g1 (by rw [hlen]; exact g2) h.pats (frWords2 hx).2 h.ringsLen h336 h.weights
    (.inr ⟨_, hgr, rfl, by rw [Array.length_toList, hlen]⟩) htab hrow
  have hsrc : (basisQ (at56 m0 m1.dmem x g w) (datOf a.B.terms (lastRow a threads) splitNLo) a.B.terms.nBlocks).Src m1.dmem :=
    ⟨fun o ho ↦ ⟨(o1 o ho).1, (o1 o ho).2.1⟩, fun y hy ↦ ⟨(o2 y hy).1, (o2 y hy).2.1⟩, htab.2, o3, hshp, hg⟩
  have hn24 : a.B.terms.nBlocks < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hsh.1.pats) hsh.1.small.1
  have hro := (ro_of hE hI).sub (ts' := ro56) fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact table_ro tab56
  have c3 : FrWords m0 960 [w.toNat, 1024, 1024 * a.B.terms.nBlocks] m1 := by
    have := h.chain.1
    rw [hsh.1.low, ← nBlocks_eq hsh.1 Z] at this
    exact this
  exact body_of (o1 := 752) (o2 := 288) (o3 := 136) (o4 := 960) (Fr := fr56) (old := rest) (bb := (w, 24 * 2 ^ a.laneVars)) H hk hro hS8 hbm (basisQ_env _ _ _ _ _ _ _) rfl h.chain.2.2 h.chain.2.1 c3 (basisQ_ok _ _ _) (by show 0 < 1024; decide)
    (by show 0 < 1024 * a.B.terms.nBlocks; exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)) (by rw [basisQ_tasks]; omega) (by show 24 * (1024 * a.B.terms.nBlocks) ≤ 24 * 2 ^ a.laneVars; rw [nBlocks_eq hsh.1 Z])
    hsrc (fun q hq ↦ hq.elim (fun ⟨o, ho, hq⟩ ↦ (o1 o ho).2.2 q hq) fun ⟨y, hy, hq⟩ ↦ (o2 y hy).2.2 q hq) hne (by decide +kernel) hF hL hf

/-- The job's elements are the model's. -/
theorem blocks_values {A : ProverX64V3Clmul.Whir.BasisTerms.BasisTermsAt} {d d' : DataMem} {b : BitVec 64} (Z : ZeroSizes a threads) (hsh : TermsShape a.μ a.B.terms) (hbw : NoWrap b (24 * 2 ^ a.laneVars))
    (hnew : ∀ j < 2 ^ a.laneVars, ∀ i < 24, d'.get? (b + BitVec.ofNat 64 (24 * j + i)) = some ((basisQ A (datOf a.B.terms (lastRow a threads) splitNLo) a.B.terms.nBlocks).new d j i)) :
    EsAt d' b (a.B.terms.lift (lastRow a threads)).toList := by
  have hl : (a.B.terms.lift (lastRow a threads)).toList.length = 2 ^ a.laneVars := by rw [Array.length_toList, size_lift _ _ (by rw [Z.terms.1, hsh.low]; exact Z.mu.1), Z.terms.1]
  refine es_of (by rw [hl]; exact hbw) fun j hj i hi ↦ ?_
  rw [hl] at hj
  refine (hnew j hj i hi).trans ?_
  have hN := ProverX64V3Clmul.Whir.BasisTerms.basisTerms_new a.B.terms (lastRow a threads) hsh.low (by rw [Z.terms.1]; exact Z.mu.1) (x := j) (by rw [Z.terms.1]; exact hj)
  have e : (basisQ A (datOf a.B.terms (lastRow a threads) splitNLo) a.B.terms.nBlocks).new d j i = (((datOf a.B.terms (lastRow a threads) splitNLo).elemAt j).toBytes.getD i 0) := rfl
  rw [e, ← hN, getD_toL]

/-- **From directive 1593 to 1725.** -/
theorem blocks_job (hp : Placed recCode k) (hpj : Placed ProverX64V3Clmul.Whir.BasisTermsClosure02.code kj) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ Sd + drainFrame) (hmem : MemSpecs rt rt.budget)
    (hSd : ProverX64V3Clmul.Whir.BasisTerms.frame + rt.budget ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : RecShape a)
    (h : AtBlocks rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w g st.data) (hpc : st.pc = Host.addrOf (k + 1593)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1725) ∧ (∃ σ2 l2, AtLifted rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp threads w g st'.data) ∧ Reaches s0 st') st := by
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  obtain ⟨x, hx, hxr⟩ := h.rings
  have hn58 : a.B.terms.nBlocks < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hsh.1.pats) hsh.1.small.1
  have hn24 : 2 ^ a.laneVars ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) Z.mu.2.1
  -- The held blocks: the output, then the rest.
  obtain ⟨rest, hrest⟩ : ∃ rest, rest = (g, 24 * a.weights) :: (ringsBlocks a m0 1504 st.data ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks)) := ⟨_, rfl⟩
  obtain ⟨own, hown⟩ : ∃ own, own = (w, 24 * 2 ^ a.laneVars) :: rest := ⟨_, rfl⟩
  have hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own st.data := by rw [hown, hrest, ← app2]; exact h.base.kept
  have hnd := own_nodup hk.own hk.la
  have hbm : (w, 24 * 2 ^ a.laneVars) ∈ own := hown ▸ List.mem_cons_self
  have hsub : ∀ b ∈ rest, b ∈ own := fun b hb ↦ hown ▸ List.mem_cons_of_mem _ hb
  have hne : ∀ b ∈ rest, b ∈ own ∧ b.1 ≠ w := fun b hb ↦ ⟨hsub b hb, fun he ↦ by
    have := own_inj hk.own hk.la (hsub b hb) hbm he
    rw [hown] at hnd
    exact (List.nodup_cons.mp hnd).1 (this ▸ hb)⟩
  have hgr : (g, 24 * a.weights) ∈ rest := hrest ▸ List.mem_cons_self
  have hR : ∀ b ∈ ringsBlocks a m0 1504 st.data ++ laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks), b ∈ rest := fun b hb ↦ hrest ▸ List.mem_cons_of_mem _ hb
  -- The job.
  obtain ⟨J, hJ⟩ : ∃ J, J = basisQ (at56 m0 st.data.dmem x g w) (datOf a.B.terms (lastRow a threads) splitNLo) a.B.terms.nBlocks := ⟨_, rfl⟩
  have htasks : tasks J = a.B.terms.nBlocks := by rw [hJ, basisQ_tasks]
  have hbody : ∀ {m : MachineData} {F' : Nat}, F' ≤ S → Lead m0 F' tb st.data m → FrSame m0 recFrame frN [(88, 96)] st.data.dmem m.dmem → ProverAsm.Whir.Open.ChunkBody site56 m0 recFrame own ro56 J m := fun hF hL hf ↦
    hJ ▸ blocks_body H hS8 hE hI htb hsh h hx hxr hk hbm hgr (fun b hb ↦ hR b (List.mem_append_left _ (List.mem_append_left _ hb))) (fun b hb ↦ hR b (List.mem_append_right _ (List.mem_append_left _ hb))) hne hF hL hf
  -- `IN_TASK` is set.
  have Ro := site_ro (sc := sc) hE hI vt56
  have hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb) := fun hx ↦ Ro.off H (.inl (.inr (.inl hx)))
  let y : Nat → BitVec 64 := fun i ↦ if i = 20 then BitVec.ofNat 64 a.B.terms.nBlocks else BitVec.ofNat 64 (2 ^ a.laneVars)
  refine start_step H hAr hS8 hto hp hk (x := y) (ok := fun S' ↦ (S'.reg .r14 == some (.var 20) && S'.reg .r13 == some (.ptr 2 0) && hasWord atA56 S' 0 (88 + 8) (.var 21)) = true)
    (lim := [(0, 96, 104), (2, 0, 1)]) wA56 rfl rfl rfl rfl rfl rfl (fun _ _ w hw ↦ absurd hw List.not_mem_nil) (fun perf eff p hp' ↦ ?_) (fun p hp' ↦ ?_) (by decide +kernel) (fun perf eff hTT hc ↦ two_threads hTT hE.few.2.2 hc.1) hpc hr
    fun s1 S' perf eff hok hL hf rg wg hpc1 hr1 ↦ ?_
  · simp only [atA56, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (h.r13.trans (ptr20 m0 tb perf eff _ st.data).symm)
    · exact .inr h.r14
    · exact .inr h.rbx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl ⟨rfl, by decide, by decide⟩
    · exact .inr rfl
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨g14, g13⟩, g88⟩ := hok
  have q14 : reg s1.data .r14 = BitVec.ofNat 64 (tasks J) := by rw [htasks]; exact rg .r14 g14
  have q13 : reg s1.data .r13 = itAt tb := (rg .r13 g13).trans (ptr20 m0 tb perf eff _ st.data)
  have q88 : FrWord m0 88 (2 ^ a.laneVars) s1.data := by
    have h1 : FrWord m0 88 (BitVec.ofNat 64 (2 ^ a.laneVars)).toNat s1.data := wg g88
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  have hf' : FrSame m0 recFrame frN [(88, 96)] st.data.dmem s1.data.dmem := hf
  have hT0 : 0 < T := by
    obtain ⟨⟨_, _, -, -, -, -, t⟩, -⟩ := topo_readOk H hAr hk
    exact t
  have h8 : FrWord m0 8 (itAt tb).toNat st.data := h.more (8, _) List.mem_cons_self
  refine job_go H hAr hp site56_ok rfl Ro ((ro_of hE hI).sub fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact table_ro tab56) hd hbud hS hT0 hmem (fun T cell ↦ hJ ▸ basisQ_run hpj hSd) hk hL hf'
    ⟨by decide, by decide, rfl, rfl⟩ (fun {m F'} hF _ hL' hf2 ↦ hbody hF hL' (by have := hf'.trans hf2; exact this)) (by rw [hJ]; show 0 < 1024; decide) (fun _ _ _ _ ↦ by rw [hJ]; rfl) q14 (AL := atB 1716 1723) (AX := atClr 1723) hpc1 hr1 (kr := [.r13]) ?_ wB56 rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (.inr ⟨_, _, _, rfl, fun hc ↦ ?_⟩) (by decide +kernel) wE56 (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl ?_ (fun w hw ↦ absurd hw List.not_mem_nil) h8 (by decide) (own2 := rest) hsub
    (fun z hz q hq ho ↦ (hne z hz).2 (by rw [ProverAsm.Whir.Open.own_eq hk (hsub z hz) hbm hq (by
      rw [hJ] at ho
      have ho : InRange w (24 * (1024 * a.B.terms.nBlocks)) q := ho
      rw [nBlocks_eq hsh.1 Z] at ho
      exact ho)])) fun s2 σ2 l2 hM hnew hwd hkr hpc2 hr2 ↦ ?_
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    refine ⟨by simp [calleeRegs], .rel 8, by simp [site56], ?_⟩
    have w8 : FrWord m0 8 (itAt tb).toNat s1.data := hf'.frWord h8 (by decide) (by decide)
    show BitVec.ofNat 64 (wordOf s1.data.dmem (fr m0 8) 8) = _
    rw [w8.2, BitVec.ofNat_toNat, BitVec.setWidth_eq, q13]
  · have h1 := ofNat_inj64 (by omega) (by decide) (BitVec.and_self.symm.trans ((is_eq hc.1).mpr rfl) : BitVec.ofNat 64 (tasks J) = BitVec.ofNat 64 0)
    rw [htasks] at h1
    have := Nat.two_pow_pos (a.B.terms.laneVars - a.B.terms.lowVars)
    unfold ProverAsm.Model.Whir.StackOpen.Terms.nBlocks at h1
    omega
  · intro p hp'
    simp only [atClr, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨rfl, by simp, q13⟩
  have hX : LiftBase rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp threads 1504 [(w, 24 * 2 ^ a.laneVars), (g, 24 * a.weights)] s2.data :=
    h.toLiftBase.keep hM (by rw [hown, hrest, app2]) hR (by decide +kernel) (by decide) ((hkr .r13 (by simp)).trans q13)
  refine .done _ ⟨hpc2, ⟨σ2, l2, { toLiftBase := hX, lifted := ⟨⟨hM.word h.out (by decide) (by decide), h.ptrs.1⟩, ?_, ?_⟩, ringsLen := hM.word h.ringsLen (by decide) (by decide), gs := words_keep hM h.gs (by decide) (by decide) }⟩, hr2⟩
  · exact hwd q88 (by decide) (by decide)
  · subst hJ
    exact blocks_values Z hsh.1 (ProverAsm.Whir.Open.own_live hk hbm).2.1 (by
      have hnew : ∀ j < 1024 * a.B.terms.nBlocks, _ := hnew
      rw [nBlocks_eq hsh.1 Z] at hnew
      exact hnew)

end

#guard_axioms blocks_job

end

end ProverAsm.Whir.Rec.Zero
