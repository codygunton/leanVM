module

public import ProverAsm.Layout.X64.Build.Front

/-!
# The build's start with `TOPOLOGY` not set: to its test (215)

The build's part before `TOPOLOGY`'s test reads neither its counts nor its `Once` word, so it runs from a start that
has them or not (`BuildPreCore`, `PoolCore`).

- `front_cT`: from the start (118) to `__tls_get_addr`'s return (209, `cT`), or a stop of `Stp`, for `BuildPreCore`;
- `cT_stepU`: with `TOPOLOGY`'s `Once` word `3` at the start (not set), `IN_TASK` set, to `TOPOLOGY`'s test (215) at `cTopoU`:
  `cD`'s facts but `TOPOLOGY`'s counts, with its `Once` word `3`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- The statics' words at `TOPOLOGY`'s test when it is not set: its `Once` word `3`; no panic; `.LCPI325_0`'s bytes. -/
def wStaticsU : List Write :=
  [⟨9, 16, 4, .lit 3⟩, ⟨11, 0, 8, .lit 0⟩, ⟨rLcpi0, 0, 8, .lit 0x415a776c2d361b00⟩,
    ⟨rLcpi0, 8, 8, .lit 0x9982afb4f5eec3d8⟩]

/-- **`TOPOLOGY`'s test (215) with `TOPOLOGY` not set**: `cD`'s facts but `TOPOLOGY`'s counts, its `Once` word `3`. -/
def cTopoU : Cut2 := { cDb with words := cDb.words ++ wStaticsU }

/-- **The facts at `cTopoU`**: `PT`'s, `.LCPI325_0`'s base (87) its label. -/
def PTopoU [Host] (rt : Runtime) (S : Nat) (σs : RtState) (k : Nat) (tb it : BitVec 64) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PT rt S σs k tb it m0 g d ∧ g 87 = addrOf ".LCPI325_0"

end

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 σs σ : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData} {Stp : MachineState → Prop}

/-- **From the build's start (118) to `__tls_get_addr`'s return (209)**, or a stop of `Stp` with `g_powers`' failed
allocation named (`StopOkC`), for a start with `TOPOLOGY` set or not (`BuildPreCore`). -/
theorem front_cT {G : Stage} [StopOkC G Stp a]
    (hG : LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit ∈ G.libs) (hp : Placed code k)
    (h : BuildPreCore cold rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun e ↦ (∃ g, AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 cT
      (PT rt S σ0 k tb (tb + addrOf inTaskDtpoffLabel) m0) g e) ∨ Stp e) ⟨m0, Host.addrOf (k + 118)⟩ := by
  have hS8 : 8 ≤ S := by omega
  have hst : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c0 (P0 m0) (startG (tb + addrOf inTaskDtpoffLabel) m0)
      ⟨m0, Host.addrOf (k + c0.i)⟩ :=
    (start_atCore h hS8 (fun q hq hx ↦ hq (let ⟨r, hr, hin⟩ := hx; ⟨r, List.mem_append_left _ hr, hin⟩)) rfl).toRel
  refine (s1_namedCore (Stp := Stp) hG hp h hSr hmal hst).bind fun s hs ↦ ?_
  rcases hs with ⟨g, hA⟩ | hs
  · exact (cZ_stepCore hp h hSr htls hplt hA).mono fun e ⟨g, hA⟩ ↦ .inl ⟨g, hA⟩
  · exact .done _ (.inr hs)

/-- **`IN_TASK` set, to `TOPOLOGY`'s test (215) with `TOPOLOGY` not set**: its `Once` word `3` (`cTopoU`). -/
theorem cT_stepU (hp : Placed code k) (h : BuildPreCore cold rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hU : WordAt m0.dmem (addrOf topologyLabel + 16#64) 4 3)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cT (PT rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cTopoU (PTopoU rt S σs k tb
          (tb + addrOf inTaskDtpoffLabel) m0) g st2) st := by
  have hnp : WordAt m0.dmem (addrOf globalPanicCountLabel) 8 0 := h.2.2.2.2.1.noPanic
  have hA' := hA
  set g' := g with hg'
  have hgl : ∀ j < 83, g' j = g j := fun _ _ => rfl
  have hrs : cT.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨⟨hB, σ, hrb, hbuf⟩, h23⟩ := hA'.p
  have hit : g' 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  refine At2.walk (cuts := cutsD) (jt := jt) hp hA' wT ⟨trivial, trivial, trivial⟩
    ⟨fun s hl => ?_, fun st1 hl => ?_, trivial⟩
  · -- `panic_fmt` (1296): `IN_TASK` set at `cT`
    obtain ⟨-, hc, -⟩ := hl
    have h1 := mem_of_allOf hc List.mem_cons_self
    have hm0 : m0.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 0 := by
      have := ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp h.2.2.2.2.2.2.2.2.1 0 (by decide)
      rwa [BitVec.add_zero] at this
    have hst : st.data.dmem.get? (tb + addrOf inTaskDtpoffLabel) = some 0 := by
      rw [hA'.frame _ ?_, hm0]
      rintro (hd | hf | ho | hu)
      · exact it_notFragCore h hS8 (Fragment.inFrag_of_inLim (Fragment.region0 hA' hrs _) h.frame.noWrap (by decide) hd)
      · exact hf
      · have e : (cT.regions g')[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
          rw [← hit]; rfl
        have := hA'.outer 4 _ _ e (by decide) 0 (by decide)
        rw [BitVec.add_zero] at this
        exact this ho
      · exact unm_none hu (by rw [hm0]; rfl)
    have hl0 : (cT.envAt k g' st.data).load 4 0 1 = 0#64 := by
      rw [ProverX64V3Clmul.Trace.load_eq_wordOf']
      show BitVec.ofNat 64 (wordOf st.data.dmem (g' 56 + BitVec.ofNat 64 0) 1) = _
      rw [hit, BitVec.add_zero, (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mpr fun i hi => by
        obtain rfl : i = 0 := by omega
        rw [BitVec.add_zero]; exact hst).2]
    exact absurd h1 (by simp [SBool.eval, Sym.eval, hl0, CmpOp.apply])
  obtain ⟨hm, -, hpc⟩ := hl
  have hok := wT_d_ok.1
  have hw : writesWithin wT.S1 limT = true := by
    have := hok
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  -- the runtime past `IN_TASK`'s write
  have hrb1 : Along rt S σs (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data :=
    hrb.write (hm.kept_ro hA'.wf) (hm.sameOutside_within hA'.wf hw) fun q hq => by
      rcases inLim_append.mp hq with hq | hq
      · have hf := Fragment.inFrag_of_inLim (Fragment.region0 hA' hrs _) h.frame.noWrap (by decide) hq
        exact ⟨(hrb.inFragCore h hS8 hf).1, (hrb.inFragCore h hS8 hf).2.1, (hrb.inFragCore h hS8 hf).2.2, .inl hf⟩
      · obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hq
        rw [List.mem_singleton] at hq'
        subst hq'
        rw [show (cT.envAt k g' st.data).regions[4]? = some (g' 56, 1) from rfl, hit] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have hnw := hA'.wf.noWrap 4 (tb + addrOf inTaskDtpoffLabel) 1 (by rw [← hit]; rfl)
        have hin : InRange (tb + addrOf inTaskDtpoffLabel) 1 q := (inRange_iff hnw).mpr ⟨by simpa using h1, by simpa using h2⟩
        obtain ⟨-, hno, hga, -⟩ := h.read hIt
        refine ⟨fun ho => ?_, fun l hl i hi hx => hga l hl i hi (BarFix.one hx ▸ hin), ?_, .inr (.inl hin)⟩ <;>
          obtain ⟨j, hj, rfl⟩ := inRange_eq hin
        swap
        · exact hrb.kept _ (hno j hj) (h.read_mapped hIt j hj)
        exact (hrb.own _ ho).elim (hno j hj) fun hu => unm_none hu (h.read_mapped hIt j hj)
  -- the ghosts at `cDb`
  set g'' := gOf σTD (cT.envAt k g' st.data) with hg''
  have hg2 : ∀ j, j ≠ 87 → g'' j = g' j := fun j hj => by
    show (sv σTD j).eval _ = _
    rw [show sv σTD j = .var j by simp [sv, σTD, List.lookup, show (j == 87) = false from by simpa using hj]]
    rfl
  have h87 : g'' 87 = addrOf ".LCPI325_0" := rfl
  have hlo : ∀ j < 83, g'' j = g j := fun j hj => (hg2 j (by omega)).trans (hgl j hj)
  have hregs : cDb.regions g'' = cT.regions g ++ [(addrOf ".LCPI325_0", 16)] := by rw [regionsD hlo, h87]
  have hlen := cT_len g
  have hlok := lcpi0_okCore (σ := σs) h hS8
  have hnwL : NoWrap (addrOf ".LCPI325_0") 16 := hlok.1
  have hS1 : ∀ r b n, r < 19 → (cDb.regions g'')[r]? = some (b, n) → (cT.regions g)[r]? = some (b, n) :=
    fun r b n hr hb => by rwa [hregs, List.getElem?_append_left (by rw [hlen]; exact hr)] at hb
  have hD19 : ∀ b n, (cDb.regions g'')[19]? = some (b, n) → b = addrOf ".LCPI325_0" ∧ n = 16 := fun b n hb => by
    rw [hregs, List.getElem?_append_right (by rw [hlen]), hlen] at hb
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨hb.1.symm, hb.2.symm⟩
  have hD20 : ∀ r b n, 20 ≤ r → (cDb.regions g'')[r]? ≠ some (b, n) := fun r b n hr hb => by
    rw [hregs, List.getElem?_eq_none (by simp [hlen]; omega)] at hb
    cases hb
  -- the frame and `IN_TASK`, S1's regions not read-only
  have hfr0 : ∀ b n, (cT.regions g)[0]? = some (b, n) → b = rspOf m0 - BitVec.ofNat 64 8 ∧ n = 2896 := fun b n hb => by
    have := Fragment.region0 hA hrs st.data
    rw [show (cT.envAt k g st.data).regions = cT.regions g from rfl, hb] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨this.1, this.2⟩
  have hfr4 : ∀ b n, (cT.regions g)[4]? = some (b, n) → b = tb + addrOf inTaskDtpoffLabel ∧ n = 1 := fun b n hb => by
    rw [show (cT.regions g)[4]? = some (g 56, 1) from rfl, Option.some.injEq, Prod.mk.injEq] at hb
    exact ⟨hb.1.symm.trans ((hgl 56 (by decide)).symm.trans hit), hb.2.symm⟩
  have hfresh : Fresh2 m0 st1.data (OutA (tb + addrOf inTaskDtpoffLabel) m0) cDb g'' rLcpi0 := by
    intro r hr b n hb
    rcases (show r = 19 ∨ 20 ≤ r by have : rLcpi0 = 19 := rfl; omega) with rfl | hr2
    · obtain ⟨rfl, rfl⟩ := hD19 b n hb
      refine ⟨fun i hi => ?_, hnwL, fun r2 b2 n2 hne hb2 hro => ?_, fun _ i hi hx => ?_, fun hn => absurd hn (by decide)⟩
      · rw [hrb1.lab hlok i hi]
        exact hlok.2.1 i hi
      · have hro' : r2 ∉ roD := hro.resolve_left (by decide)
        rcases (show r2 < 19 ∨ r2 = 19 ∨ 20 ≤ r2 by omega) with hr2 | rfl | hr2
        · have hb2' := hS1 r2 b2 n2 hr2 hb2
          have hnw2 := hA.wf.noWrap r2 b2 n2 hb2'
          rcases (show r2 = 0 ∨ r2 = 4 by
              simp only [roD, ro1, rLcpi0, rs1, labR, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hro'
              omega) with rfl | rfl
          · obtain ⟨rfl, rfl⟩ := hfr0 b2 n2 hb2'
            exact Fragment.apart_of_disjoint (by decide) (by decide) hnwL hnw2 fun p h1 h2 =>
              hlok.2.2.1 p ⟨_, List.mem_cons_self, h2⟩ ⟨_, List.mem_singleton_self _, h1⟩
          · obtain ⟨rfl, rfl⟩ := hfr4 b2 n2 hb2'
            exact Fragment.apart_of_disjoint (by decide) (by decide) hnwL hnw2 fun p h1 h2 =>
              hlok.2.2.1 p ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h2⟩ ⟨_, List.mem_singleton_self _, h1⟩
        · exact absurd rfl hne
        · exact absurd hb2 (hD20 r2 b2 n2 hr2)
      · exact hx ⟨_, List.mem_append_right _ List.mem_cons_self, inR _ hi⟩
    · exact absurd hb (hD20 r b n hr2)
  have hal : ∀ q ∈ cDb.aliases, q.1.eval (cDb.envAt k g'' st1.data) =
      (cDb.envAt k g'' st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [cDb, cD, aliasD, List.mem_cons, List.not_mem_nil, or_false] at hq
    have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
    rcases hq with rfl | rfl
    · show _ = g'' 87 + BitVec.ofInt 64 0
      rw [h0, BitVec.add_zero]
      rfl
    · have e : (Sym.bin .add .W64 (.var 23) (.label inTaskDtpoffLabel)).eval (cT.envAt k g' st.data) =
          (cT.envAt k g' st.data).base 4 + BitVec.ofInt 64 0 := hA'.m.aliases _ 4 0 rfl
      show BinOp.apply .add .W64 (g'' 23) _ = g'' 56 + _
      rw [hg2 23 (by decide), hg2 56 (by decide)]
      exact e
  have hbd : ∀ q ∈ cDb.bounds, (q.1.eval (cDb.envAt k g'' st1.data)).toNat < q.2 :=
    boundsD_atCore h hA (B := cDb) rfl rfl rfl (hlo 17 (by decide)) h87 _
  have hP : PTopoU rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0 g'' st1.data := by
    refine ⟨⟨⟨⟨hm.df.trans hB.1, ?_, ?_, ?_, fun j h1 h2 => ?_, ?_⟩, σ, hrb1, ?_⟩, ?_⟩, h87⟩
    · rw [hg2 18 (by decide)]; exact hB.2.1
    · rw [hg2 19 (by decide)]; exact hB.2.2.1
    · rw [hg2 56 (by decide)]; exact hit
    · rw [hg2 j (by omega)]; exact hB.2.2.2.2.1 j h1 h2
    · rw [hg2 26 (by decide), hg2 22 (by decide)]; exact hB.2.2.2.2.2
    · rw [hg2 22 (by decide), hg2 26 (by decide)]
      rcases hbuf with h0 | hf
      · exact .inl h0
      · exact .inr (freshK_step hf hf.1 fun i hi => hm.kept_ro hA'.wf _ (hf.2.2.1 i hi))
    · rw [hg2 23 (by decide)]; exact h23
  have hB1 := At2.next (B := cDb) (σ := σTD) (p := rLcpi0) (lim := limT) (H' := fun _ _ => False)
    (P' := PTopoU rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0) hA' hm hpc hok hfresh hal hbd
    (fun x hx => .inl (hx.elim (fun hx => covered_all (fun _ _ => rfl) wT_d_ok.2 hx) False.elim)) hP
  -- the statics' words, kept since the start
  have hbase : ∀ r < 19, (cDb.envAt k g'' st1.data).base r = (cT.envAt k g st.data).base r := fun r hr => by
    unfold Env.base
    show (((cDb.regions g'')[r]?).map (·.1)).getD 0 = (((cT.regions g)[r]?).map (·.1)).getD 0
    rw [hregs, List.getElem?_append_left (by rw [hlen]; exact hr)]
  have hb9 : (cDb.envAt k g'' st1.data).base 9 = addrOf topologyLabel :=
    (hbase 9 (by decide)).trans (hA.m.labels topologyLabel 9 rfl)
  have hb11 : (cDb.envAt k g'' st1.data).base 11 = addrOf globalPanicCountLabel :=
    (hbase 11 (by decide)).trans (hA.m.labels globalPanicCountLabel 11 rfl)
  have hb19 : (cDb.envAt k g'' st1.data).base rLcpi0 = addrOf ".LCPI325_0" := rfl
  have hl9 : LabOk σs S (tb + addrOf inTaskDtpoffLabel) m0 (addrOf topologyLabel) 20 := lab_okCore h hS8 (q := (topologyLabel, 80, 20)) (by decide)
  have hl11 : LabOk σs S (tb + addrOf inTaskDtpoffLabel) m0 (addrOf globalPanicCountLabel) 8 :=
    lab_okCore h hS8 (q := (globalPanicCountLabel, 82, 8)) (by decide)
  have hL := (lcpi0_tableCore h).1.1
  have hD := At2.withWords hB1 (ws := wStaticsU) fun w hw i hi => by
    simp only [wStaticsU, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [hb9]
      exact hrb1.word hl9 (o := 16) hU (by decide) (x := 3#64) rfl hi
    · rw [hb11]
      exact hrb1.word hl11 (o := 0) (v := 0) (by rw [BitVec.add_zero]; exact hnp) (by decide) (x := 0#64) rfl hi
    · rw [hb19, hrb1.lab hlok _ (by omega), Nat.zero_add]
      exact (hL i (by unfold nibbleReduceBytes; simp; omega)).trans (congrArg some (nib_lo i hi))
    · rw [hb19, hrb1.lab hlok _ (by omega)]
      exact (hL (8 + i) (by unfold nibbleReduceBytes; simp; omega)).trans (congrArg some (nib_hi i hi))
  exact .done _ ⟨_, hD⟩

end

#guard_axioms front_cT
#guard_axioms cT_stepU

end ProverAsm.Layout.X64.Build
