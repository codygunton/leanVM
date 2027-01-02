module

public import ProverAsm.Layout.X64.Build.ColdKept
public import ProverAsm.Layout.X64.Build.CutMoved
public import ProverAsm.Layout.X64.Build.Disp.Cold
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-!
# `g_powers`' dispatch (D1) with no pool

The build's first dispatch, for more than `4096` words, finds `POOL` not set up. `cold_pool` takes the machine through
the setup, from the test (230) to
the instruction after it (233). There the machine has the cut's registers and words, and the pool. With the moved start
(`WarmStartAt.moved`) its facts are
those of the cut at the test (`cP`) for a pool that is ready, at the state `⟨e.data, 230⟩` (`cP_moved`); and the
publication from 233 is the one from 230
(`pub_open`). So D1 ends as with a ready pool, at `split_stack`'s start (339), from the moved start (`d1_cold`).

`MovedAt`: the facts of a cut from a moved start.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Runtime.X64.DispSite (SetupNamed ColdEnd PoolUpAt keptRegs)
open ProverAsm.Layout.X64.Build.Disp (PlAt cold_pool_call coldOk1)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM
open D1

set_option Elab.async false

@[expose] public section

/-- **From a moved start**: the build's start `m1` with a pool of `n` threads in place, a `WarmStart` for the runtime
with the least invariant, whose registers and return address are `m0`'s, which keeps the start's facts (`StartKept`,
`σ0` the runtime at `m0`), and `X` holds from it. -/
def MovedAt [Host] (S : Nat) (σ0 : RtState) (gone : List (BitVec 64 × Nat)) (tb : BitVec 64) (off : Nat)
    (prog : LeanIsaProgram) {κ : Nat}
    (img : MemoryImage κ)
    (steps : Array Step)
    (a : BuildArgs) (n : Nat) (line : BitVec 64 × Nat) (m0 : MachineData)
    (X : RtState → BitVec 64 → BitVec 64 → Scratches → MachineData → Prop) : Prop :=
  ∃ rt₀ σ1 p wp sc m1, sc = setUpScratches σ1 off line ∧ m1.regs = m0.regs ∧ word m1.dmem (rspOf m0) = word m0.dmem
      (rspOf m0) ∧ StartKept S σ0 tb (tb + addrOf workerIdDtpoffLabel) gone a m0 σ1 n p wp sc m1 ∧
    WarmStart rt₀ S σ1 tb off prog img steps a n p wp sc m1 ∧ X σ1 p wp sc m1

end

/-- What the setup changes in the regions of `cP`: the slot below the frame, `POOL`. -/
def coldD : List (Nat × Nat × Nat) := [(0, 0, 8), (10, 0, 12)]

private theorem cold_move : moveOk (T.toT cP) coldD = true := by decide +kernel

private theorem cP_flat : ∀ p ∈ cP.regs, (p.1 = .rsp ∨ p.1 ∈ keptRegs) ∧ flat p.2 = true ∧ cP.S.reg p.1 = some p.2 := by
  intro p hp
  simp only [cP, savedD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [keptRegs], rfl, rfl⟩

private theorem pool_region : ∀ r < 20, (rsD[r]?.map (·.2)) = some 12 → r = 10 := by decide +kernel

public section

variable [Host] {k kt : Nat} {rt : Runtime} {S Si off n : Nat} {σ0 σ σ' : RtState} {tb : BitVec 64}
    {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp0 p wp : BitVec 64}
      {line : BitVec 64 × Nat}
  {m0 m : MachineData} {d' : DataMem} {q : BitVec 64} {g : Nat → BitVec 64} {st e : MachineState}

/-- Other facts at the moved start. -/
theorem MovedAt.imp {gone : List (BitVec 64 × Nat)} {X Y : RtState → BitVec 64 → BitVec 64 → Scratches → MachineData → Prop} (h : MovedAt S σ0 gone tb off prog img steps a n line m0 X) (hX : ∀ σ1 p wp sc m1, X σ1 p wp sc m1 → Y σ1 p wp sc m1) :
    MovedAt S σ0 gone tb off prog img steps a n line m0 Y :=
  let ⟨rt₀, σ1, p, wp, sc, m1, e1, e2, e3, K, W, h⟩ := h; ⟨rt₀, σ1, p, wp, sc, m1, e1, e2, e3, K, W, hX _ _ _ _ _ h⟩

omit [Host] in
/-- The setup's stack is in the build's. -/
theorem cold_stack (hr : rspOf m = rspOf m0 - 8#64) (hSi : Si + 8 ≤ S) (hS : S ≤ (rspOf m0).toNat)
    (hq : scratchRet m Si q) : scratchRet m0 S q := by
  have h1 := (rspOf m0).isLt
  have e8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (x := rspOf m0) (n := 8) (by omega)
  have eI : (rspOf m0 - 8#64 - BitVec.ofNat 64 Si).toNat = (rspOf m0).toNat - 8 - Si := by
    rw [Fragment.sub_toNat (x := rspOf m0 - 8#64) (n := Si) (by rw [e8]; omega), e8]
  have eS := Fragment.sub_toNat hS
  unfold scratchRet at hq ⊢
  rw [hr, NativeRustcX64.Sym.inRange_iff (by rw [eI]; omega), eI] at hq
  unfold InRange
  rw [BitVec.toNat_sub, eS]
  omega

/-- **The cut at the test, from the moved start**, for the state after the setup. -/
theorem cP_moved (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (hSi : Si + 8 ≤ S) (h16 : 16 ≤ S)
    (hA : AtB k σ0 1 (coldScratch tb off line) a (tb + addrOf inTaskDtpoffLabel) m0 cP
    (PD rt S σ0 n k tb (tb + addrOf inTaskDtpoffLabel) m0) g st)
    (hbuf : g 26 = 0 ∨ FreshK σ0 σ m0 (g 22, 8 * (g 26).toNat) st.data)
    (hrsp : rspOf st.data = rspOf m0) (E : ColdEnd rt Si σ tb off line n (rspOf m0) (PlAt tb off) st.data m e.data σ' p
    wp)
    (B : BeforeSetup rt S σ0 tb off [lineBlock line] line m0 σ m) (M : Moved σ0 tb off [lineBlock line] m0 e.data d')
    {a1 : BuildArgs} :
    AtB k (movedRt σ0 σ σ' [lineBlock line] (lineBlock line)) n (setUpScratches σ' off line) a1
        (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d' } cP
      (PD rt S (movedRt σ0 σ σ' [lineBlock line] (lineBlock line)) n k tb (tb + addrOf inTaskDtpoffLabel)
          { m0 with dmem := d' }) g
          ⟨e.data, Host.addrOf (k + 230)⟩ := by
  obtain ⟨⟨⟨hB, -⟩, h23⟩, hTT, h87⟩ := id hA.p
  have hS := F.runtime.1.1
  have hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := F.buildPre.frame.2.1
  have hsi : ∀ q, scratchRet m Si q → scratchRet m0 S q := fun q ↦ cold_stack E.callRsp hSi hS
  have hr1 := M.along B E.up hsi
  have eG := startG_moved (it := tb + addrOf inTaskDtpoffLabel) F F.gone_line hreads B M
  have eK : keptRegions (tb + addrOf inTaskDtpoffLabel) { m0 with dmem := d' } = keptRegions
      (tb + addrOf inTaskDtpoffLabel) m0 := by
    unfold keptRegions
    rw [← c0_regions, eG, c0_regions]
  have hw : word d' (rspOf m0) = word m0.dmem (rspOf m0) := congrFun eG 16
  have hg3 : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel := ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have elem : ∀ {r b n'}, (cP.regions g)[r]? = some (b, n') → (b, n') ∈ keptRegions (tb + addrOf inTaskDtpoffLabel)
      m0 := fun hb ↦
    regionsD_elem hA rfl rfl hg3 h87 hb
  have h0 : (cP.regions g)[0]? = some (Fragment.fragBase m0, 2888 + 8) := Fragment.region0 hA rfl st.data
  have hfb := Fragment.fragBase_toNat (m := m0) F.buildPre.frame.1
  have e8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (x := rspOf m0) (n := 8) (by omega)
  have low : ∀ {q}, InRange (rspOf m0 - 8#64) 8 q ↔ (rspOf m0).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat :=
      fun {q} ↦ by
    rw [NativeRustcX64.Sym.inRange_iff (by rw [e8]; omega), e8]
    omega
  have same : ∀ {q}, InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q → ¬ InRange (addrOf poolLabel) 12 q →
      ¬ InRange (rspOf m0 - 8#64) 8 q →
      e.data.dmem.get? q = st.data.dmem.get? q := fun hq h1 h2 ↦ kept_same F F.gone_line B E.up hreads E.callRsp hSi h16
          E.callSame
          hq h1 h2
  have hP : PD rt S (movedRt σ0 σ σ' [lineBlock line] (lineBlock line)) n k tb (tb + addrOf inTaskDtpoffLabel)
      { m0 with dmem := d' } g e.data :=
    ⟨⟨⟨pb_moved F F.gone_line hreads B M ⟨E.df, hB.2⟩, σ', hr1, hbuf.imp_right fun h ↦ Moved.fresh E.up h
        (F.fresh_ne E.cold.run.2.1 h)⟩, h23⟩, hTT, h87⟩
  have h := cut_moved (m1 := { m0 with dmem := d' }) (st' := ⟨e.data, Host.addrOf (k + 230)⟩) (B := T.toT cP) (C :=
      coldD) (At2.toT rfl hA) rfl hw
    rfl rfl rfl rfl rfl rfl rfl rfl cold_move rfl (fun p hp ↦ ?_) (fun r b n' hb i hi hC ↦ ?_)
    (fun r b n' hb i hi ↦ kept_some F F.gone_line B E.up ⟨_, elem hb, inR _ hi⟩) hP
  · refine ⟨rfl, h.fixed, h.wf, h.m, KeptOff.rel fun q hn hm ↦ hr1.kept q (fun ho ↦ hn (loose_own (.inl ho))) hm,
      fun q hq ↦ ?_, fun r b n' hb hr i hi ho ↦ ?_, fun r hr ↦ absurd hr List.not_mem_nil, hP⟩
    · have hk : InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) q := by
        refine Classical.byContradiction fun hn ↦ hq (.inr (.inr (.inl ?_)))
        unfold OutA
        rw [eK]
        exact hn
      show e.data.dmem.get? q = d'.get? q
      by_cases hn : WasNew σ0 tb off [lineBlock line] m0 q
      · exact (M.new q hn).symm
      · rw [M.old q hn]
        have hnp : ¬ InRange (addrOf poolLabel) 12 q := fun hx ↦
            hn (.inr (.inr (.inr ⟨_, List.mem_cons_self, Nat.lt_of_lt_of_le hx (show 12 ≤ 16 by decide)⟩)))
        have hnl : ¬ InRange (rspOf m0 - 8#64) 8 q := fun hx ↦
            hq (.inl ⟨(0, 0, 480), List.mem_append_left _ List.mem_cons_self, _, _, h0, by
          have := low.1 hx
          rw [hfb]; show _ + 0 ≤ _; omega, by
          have := low.1 hx
          rw [hfb]; show _ < _ + 480; omega⟩)
        refine (same hk hnp hnl).trans (hA.frame q ?_)
        rintro (hx | hx | hx | hx)
        · exact hq (.inl hx)
        · exact hx.elim
        · exact hx hk
        · exact hn (.inr (.inl hx))
    · unfold OutA at ho
      rw [eK] at ho
      exact ho ⟨_, elem hb, inR _ hi⟩
  · obtain ⟨h1, h2, h3⟩ := cP_flat p hp
    refine Eq.trans ?_ ((hA.m.regs p.1 p.2 h3).trans (eval_flat (E := (T.toT cP).envAt k g e.data) (E' :=
        cP.envAt k g st.data) rfl (fun _ ↦ rfl) p.2 h2))
    rcases h1 with h1 | h1
    · rw [h1]
      exact E.rsp.trans hrsp.symm
    · exact E.regs p.1 h1
  · have hb : (cP.regions g)[r]? = some (b, n') := hb
    have hk := elem hb
    have hr20 : r < 20 := by
      have := (List.getElem?_eq_some_iff.mp hb).1
      rwa [Cut.regions, List.length_map] at this
    refine same ⟨_, hk, inR _ hi⟩ ?_ fun hx ↦ ?_
    · by_cases h12 : n' = 12
      · subst h12
        have h10 : r = 10 := pool_region r hr20 (by
          have hb := hb
          rw [Cut.regions_get] at hb
          obtain ⟨y, hy, hyb⟩ := Option.map_eq_some_iff.mp hb
          rw [show rsD[r]? = some y from hy]
          exact congrArg some (Prod.mk.inj hyb).2)
        exact absurd ⟨Nat.zero_le i, hi⟩ (hC (10, 0, 12) (by decide) h10.symm)
      · exact pool_sep F F.gone_line hreads hk h12 (inR _ hi)
    · have hx := low.1 hx
      have hnwb := hA.wf.noWrap r b n' hb
      have hbi : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
      rw [hbi] at hx
      by_cases hr0 : r = 0
      · subst hr0
        rw [h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact hC (0, 0, 8) (by decide) rfl ⟨Nat.zero_le i, show i < 8 by omega⟩
      · have := hA.wf.disjointOf 0 r _ _ _ _ (show 0 ∉ roD by decide) (Ne.symm hr0) h0 hb
        rw [hfb] at this
        omega

/-- **D1 with no pool, with the setup's call and return named**: from the test of `POOL` (230), with more than `4096` words, to `split_stack`'s start (339) from a moved start that has the pool of this call (`r`). -/
theorem d1_cold_call {Gs : MachineState → Prop} (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (hl : ImageLink proveImage tb)
    (hc : ColdAt proveImage rt σ0 tb off line m0) (hup : PoolUpAt rt Si tb off (PlAt tb off) Gs) (h2 : 2 ≤ n)
    (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) {Sd : Nat} (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (h40 : 40 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame)
    (hA : AtB k σ0 1 (coldScratch tb off line) (onFoot a m0) (tb + addrOf inTaskDtpoffLabel) m0 cP
      (PD rt S σ0 n k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    SetupNamed rt Si tb off n (PlAt tb off) Gs (fun o e ↦ ∃ c b r, o = some (c, b, r) ∧ MovedAt S σ0 [lineBlock line] tb off prog img steps a n line m0 fun σ1 p wp sc m1 ↦ p = r.p ∧ wp = r.wp ∧
        ∃ g, AtB k σ1 n sc (onFoot a m1) (tb + addrOf inTaskDtpoffLabel) m1 c339F
          (PF rt S σ1 n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m1) k tb (tb + addrOf inTaskDtpoffLabel) m1) g e) st := by
  obtain ⟨⟨⟨hB, σ, hr, hbuf⟩, -⟩, -, -⟩ := id hA.p
  have h := F.buildPre
  have h16 : 16 ≤ S := by omega
  have hS8 := F.eight
  have hS := F.runtime.1.1
  have hi : ImageOffFrame S tb m0 := fun q ⟨r, hr, hq⟩ hx ↦ F.imageOffFrame q ⟨r, (List.mem_append.mp hr).elim
    (fun h ↦ List.mem_append_left _ (prove_sub_all.all h)) (fun h ↦ List.mem_append_right _ (prove_sub_all.cells tb h)),
    hq⟩ hx
  have hrsp : rspOf st.data = rspOf m0 := by
    refine (hA.m.regs .rsp (.ptr 0 8) rfl).trans ((eval_ptr (Fragment.region0 hA rfl st.data) 8).trans ?_)
    rw [Fragment.fragBase_add m0 (Nat.le_refl 8)]
    exact BitVec.add_zero _
  refine (cold_pool_call hp coldOk1 hup hl hi hc h h2 hlt h8 hSi (PastAt.toL h (hr.past h)) hA.pc hrsp hB.1).bind (fun _ ⟨_, _, _, _, _, h, _⟩ ↦ nomatch h)
    fun oc e ⟨c, b, σ', p, wp, ho, hpc, _, E⟩ ↦ ?_
  cases ho
  have B := BeforeSetup.of_along E.cold hr E.callKept E.callSame h16 hS
  have hsi : ∀ q, scratchRet c.data Si q → scratchRet m0 S q := fun q ↦ cold_stack E.callRsp hSi hS
  obtain ⟨d', M⟩ := exists_moved σ0 tb off [lineBlock line] m0 e.data
  obtain ⟨W, K⟩ := F.moved F.gone_line hl hreads B E.up E.place M h2 hsi
  have h1 := W.buildPre
  have hA1 := cP_moved (a1 := onFoot a { m0 with dmem := d' }) F hreads hSi h16 hA hbuf hrsp E B M
  have hret : word d' (rspOf m0) = word m0.dmem (rspOf m0) := congrFun (startG_moved (it := 0) F F.gone_line hreads B M)
      16
  have ee : (⟨e.data, Host.addrOf (k + 233)⟩ : MachineState) = e := by rw [← hpc]
  rw [← ee]
  refine (pub_open hp (.inr rfl) h1 hS8 h2 hA1).bind fun o ⟨σ2, hr2, ho, t, R⟩ ↦
    (d1_run hp hpT h1 hd h40 hSd hbud h2 ho).mono fun e' ⟨σ3, lines, D⟩ ↦ ?_
  exact ⟨c, b, _, rfl, _, movedRt σ0 σ σ' [lineBlock line] (lineBlock line), p, wp, setUpScratches σ' off line,
      { m0 with dmem := d' }, rfl, rfl, hret, K, W, rfl, rfl, g,
      done_front h1 hS8 h2 hr2 R D hA1⟩

/-- **D1 with no pool**: from the test of `POOL` (230), with more than `4096` words, to a stop inside the setup or to
`split_stack`'s start (339) from a moved start. -/
theorem d1_cold {Gs : MachineState → Prop} (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (hl : ImageLink proveImage tb)
    (hc : ColdAt proveImage rt σ0 tb off line m0) (hup : PoolUpAt rt Si tb off (PlAt tb off) Gs) (h2 : 2 ≤ n)
    (hlt : n < 2 ^ 64)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) {Sd : Nat} (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (h40 : 40 ≤ Sd)
    (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame)
    (hA : AtB k σ0 1 (coldScratch tb off line) (onFoot a m0) (tb + addrOf inTaskDtpoffLabel) m0 cP
      (PD rt S σ0 n k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun e ↦ Gs e ∨
      MovedAt S σ0 [lineBlock line] tb off prog img steps a n line m0 fun σ1 p wp sc m1 ↦
          ∃ g, AtB k σ1 n sc (onFoot a m1) (tb + addrOf inTaskDtpoffLabel) m1 c339F
        (PF rt S σ1 n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m1) k tb (tb + addrOf inTaskDtpoffLabel) m1) g
            e) st :=
  (d1_cold_call hp hpT F hreads hl hc hup h2 hlt h8 hSi hd h40 hSd hbud hA).eventually (fun _ ⟨_, _, _, h, _⟩ ↦ nomatch h) (fun _ ↦ .inl)
    fun _ _ _ _ _ ⟨_, _, _, _, h⟩ ↦ .inr (h.imp fun _ _ _ _ _ ⟨_, _, h⟩ ↦ h)

end

#guard_axioms cP_moved
#guard_axioms d1_cold_call
#guard_axioms d1_cold
#guard_axioms MovedAt.imp

end ProverAsm.Layout.X64.Build
