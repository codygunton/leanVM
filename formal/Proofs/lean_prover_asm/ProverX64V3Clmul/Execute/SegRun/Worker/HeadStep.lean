module

public import ProverX64V3Clmul.Execute.SegRun.Worker.RunCut
public import ProverX64V3Clmul.Execute.SegRun.Worker.Kit
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The segment worker (x86-64): the head's step

From segment `cc`'s head (`Ph`): the bounds' checks and the cursors' count's (`capacity_overflow`)
are calls of stop entries; with no cursors the walk goes on to `Prediction::args`' call (`PpA`, the
blocks the dangling `8`); else it calls `malloc` for `start(a)`'s cursors (`Pa1`).

- `pred_loads`: the prediction's words the head reads (`n`, the cursors' and the steps' pointers,
  `fp`, `next_free`, `stride`, `dnf`), as at the entry;
- `cap_lt`, `nz_eval`: the leaves' tests of `n`;
- `head_step`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

public section

variable {T : Type}

/-! ## The leaves' tests -/

section
variable [Kraken.Labels]

/-- The cursors' count's check (`n > 2 ^ 60 - 1` calls `capacity_overflow`) failed: `n < 2 ^ 60`. -/
theorem cap_lt {E : Env} {x : Sym} {n : Nat} (h : x.eval E = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hc : (SBool.and (SBool.not (SBool.cmp .ult .W64 x (.lit 1152921504606846975)))
      (SBool.not (SBool.cmp .eq .W64 x (.lit 1152921504606846975)))).eval E = false) :
    n < 2 ^ 60 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, h] at hc
  have e : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  refine Classical.byContradiction fun hge => ?_
  have h1 : ¬ n < 1152921504606846975 := by omega
  have h2 : n ≠ 1152921504606846975 := by omega
  have u : (BitVec.ofNat 64 n).ult 1152921504606846975#64 = false := by
    simp only [BitVec.ult, e, decide_eq_false_iff_not]
    exact h1
  have q : (BitVec.ofNat 64 n == 1152921504606846975#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro hq
    have := congrArg BitVec.toNat hq
    rw [e] at this
    exact h2 this
  rw [u, q] at hc
  exact absurd hc (by decide)

/-- The test `n & n = 0`. -/
theorem nz_eval {E : Env} {x : Sym} {n : Nat} (h : x.eval E = BitVec.ofNat 64 n)
    (hlt : n < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = decide (n = 0) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, h]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

end

/-! ## The prediction's words -/

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T}

/-- **The prediction's words** a segment's cut reads through region 9, as at the entry: `n`, the
cursors' and the steps' pointers, `fp`, `next_free`, `stride`, `dnf`. -/
theorem pred_loads (he : c.Entry) {cc : Nat} {σ' : RtState} {bl : Nat → List Region}
    {xb : List Region} {F : Nat → Cell} {d : MachineData} (h : Mid c cc σ' bl xb F d)
    (h2 : cc < c.hi) {E : Env} (hb : E.base 9 = c.E.pr) (hm : E.mem0 = d.dmem) :
    nMinS.eval E = BitVec.ofNat 64 c.nn ∧ E.load 9 8 8 = c.hc.ptr ∧ E.load 9 40 8 = c.hd.ptr ∧
      E.load 9 24 4 = BitVec.ofNat 64 c.p.at2.fp ∧
      E.load 9 28 4 = BitVec.ofNat 64 c.p.at2.nextFree ∧
      E.load 9 88 4 = BitVec.ofNat 64 c.p.stride ∧ E.load 9 92 4 = BitVec.ofNat 64 c.p.dnf := by
  have hP := he.pred
  have W : ∀ {o n v : Nat}, o + n ≤ 96 → WordAt c.m0.dmem (c.E.pr + BitVec.ofNat 64 o) n v →
      E.load 9 o n = BitVec.ofNat 64 v := fun ho hw ↦
    load_of hb (by rw [hm]; exact h.word he h2 Call.pr_mem (by simpa [predBytes] using ho) hw)
  have a40 : c.E.pr + 32#64 + 8#64 = c.E.pr + BitVec.ofNat 64 40 := by rw [BitVec.add_assoc]; rfl
  have a48 : c.E.pr + 32#64 + 16#64 = c.E.pr + BitVec.ofNat 64 48 := by rw [BitVec.add_assoc]; rfl
  have hcl := W (o := 16) (by decide) hP.cursors.2.2.1
  have hdl := W (o := 48) (by decide) (a48 ▸ hP.dcurs.2.2.1)
  have lcl := wordAt_lt8 hP.cursors.2.2.1
  have ldl := wordAt_lt8 hP.dcurs.2.2.1
  refine ⟨?_, ?_, ?_, W (by decide) hP.fp, W (by decide) hP.nextFree, W (by decide) hP.stride,
    W (by decide) hP.dnf⟩
  · simp only [nMinS, Sym.eval, SBool.eval, CmpOp.apply, low_W64, hcl, hdl]
    have hu : (BitVec.ofNat 64 c.p.dcur.length).ult (BitVec.ofNat 64 c.p.at2.cursors.length) =
        decide (c.p.dcur.length < c.p.at2.cursors.length) := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lcl, Nat.mod_eq_of_lt ldl]
    rw [hu]
    by_cases hlt : c.p.dcur.length < c.p.at2.cursors.length
    · simp only [hlt, decide_true, ite_true, Call.nn, Nat.min_eq_right (Nat.le_of_lt hlt)]
    · simp only [hlt, decide_false, Bool.false_eq_true, ite_false, Call.nn,
        Nat.min_eq_left (Nat.le_of_not_lt hlt)]
  · rw [W (o := 8) (by decide) hP.cursors.2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [W (o := 40) (by decide) (a40 ▸ hP.dcurs.2.1), BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

section
variable [Kraken.Labels] {c : Call T}

/-- **The page pointers' `Vec` is fresh** at an edge into a cut where it enters as read-only
region 15 (`preArgs`): clean, apart from the frame, none of it outer memory. -/
theorem fresh_pv (he : c.Entry) {B : Cut2} (hrs : B.rs = entryRs ++ envRs ++ [(32, 24)])
    (hro : B.ro = roRs ++ [15]) (hborn : B.born = []) {g : Nat → BitVec 64} (hb : BaseG c g)
    {cc : Nat} (hg : Ghosts c g cc) {d : MachineData} (hk : Kept c.m0.dmem d.dmem) :
    Fresh2 c.m0 d c.Out B g 15 := by
  have hcl := he.read_clean Call.pv_mem
  have hf := he.read_frame Call.pv_mem (show 0 < 24 by decide)
  intro r hr b n hbn
  have hr16 : r < 16 := by
    have := regions_lt (B := B.toCut) hbn
    rw [hrs] at this
    simpa [entryRs, envRs] using this
  have h15 : r = 15 := by omega
  subst h15
  rw [Cut.regions_get, hrs] at hbn
  simp only [entryRs, envRs, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hbn
  obtain ⟨rfl, rfl⟩ := hbn
  rw [hg.pv]
  refine ⟨fun i hi ↦ hk _ (hcl.2.1 i hi), hcl.1, fun r2 b2 n2 hne hb2 hro2 ↦ ?_,
    fun _ i hi ↦ he.read_out Call.pv_mem hi, fun h ↦ by rw [hborn] at h; cases h⟩
  have hro2 : r2 ∉ B.ro := hro2.resolve_left (by rw [hro]; decide)
  have hr2 : r2 < 16 := by
    have := regions_lt (B := B.toCut) hb2
    rw [hrs] at this
    simpa [entryRs, envRs] using this
  have h0 : r2 = 0 := by
    rw [hro] at hro2
    simp only [roRs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hro2
    omega
  subst h0
  rw [seg_regions (B := B) (by rw [hrs]; rfl) g (by decide), head0_regions, hb.g17] at hb2
  cases hb2
  have e1 : frameSize = workerFrame := rfl
  rw [e1]
  exact Apart.symm' hf

/-- **`preArgs`' aliases**: the bounds' windows and the page pointers' `Vec`. -/
theorem aliases_preArgs {g : Nat → BitVec 64} {cc : Nat} (hg : Ghosts c g cc) {env : Env}
    (h10 : env.regions[10]? = some (g 25, 16)) (h15 : env.regions[15]? = some (g 32, 24))
    (hv : ∀ j, env.vars j = g j) :
    ∀ q ∈ preArgs.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [preArgs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact aliases_head hg h10 hv _ (by simp [head])
  · exact aliases_head hg h10 hv _ (by simp [head])
  · show env.vars 32 = _
    rw [Env.base_eq h15, hv, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

end

/-! ## The step -/

variable [GPowTable T] [SharedGPowTable T] {c : Call T} [Host] {k : Nat}

/-- **The head's step**: a stop (a bound's check, the cursors' count's), `Prediction::args`' call
with no cursors, or `malloc`'s return with `start(a)`'s block. -/
theorem head_step (hp : Placed code k) (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c 1) head (Ph c) g st) : Goal k ρ c 1 g st := by
  obtain ⟨cc, σ', bl, hlo, hhi, hg, hb, hdf⟩ := hA.p
  have hbg : BaseG c g := base_of rfl rfl he hA
  have hmid := Mid.of_between he hlo hhi hb
  obtain ⟨hokN, hcvN, hokM, hcvM, hrsp4, hrdi4⟩ := ok_head
  obtain ⟨hW3, hW4, r0, r1, r2, hwr4⟩ := ok_head2
  set E := head.envAt k g st.data with hE
  have h0 := region0 (B := head) rfl hA
  have hEb : E.base 9 = c.E.pr := by rw [Env.base_eq (head0_get9 g), hg.pr]
  obtain ⟨b39, b48, b47, bfp, bnf, bst, bdnf⟩ := pred_loads he hmid hhi hEb rfl
  have hnn64 : c.nn < 2 ^ 64 := by
    have := wordAt_lt8 he.pred.cursors.2.2.1
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) this
  have hk : ∀ {d : MachineData} {S : SState}, Match E S d → Kept st.data.dmem d.dmem :=
    fun hm ↦ hm.kept_ro hA.wf
  refine At2.walkE hρ.ok hp hA (hρ.cut15 he hA rfl rfl (by decide) hg hhi) wHead ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : (SBool.cmp .ult .W64 (.var 26) (.var 29)).not.eval E = true := hc.1
    have hlt := wordAt_lt8 he.env.len
    have hhl : c.hi < c.bs.length := he.hi
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, show Width.W64.bits = 64 from rfl, show E.vars 26 = BitVec.ofNat 64 cc from hg.c26, show E.vars 29 = BitVec.ofNat 64 c.bs.length from hg.len,
      BitVec.ult, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    omega
  · have h1 : (SBool.cmp .ult .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 29)).not.eval E = true := hc.1
    have hlt := wordAt_lt8 he.env.len
    have hhl : c.hi < c.bs.length := he.hi
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, show Width.W64.bits = 64 from rfl, ext_W64, show E.vars 26 = BitVec.ofNat 64 cc from hg.c26,
      show E.vars 29 = BitVec.ofNat 64 c.bs.length from hg.len, BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    omega
  · have h1 : ((SBool.cmp .ult .W64 nMinS (.lit 1152921504606846975)).not.and (SBool.cmp .eq .W64 nMinS (.lit 1152921504606846975)).not).eval E = true := hc.1
    have hf : c.nn < 2 ^ 60 := hρ.fits.few
    simp only [SBool.eval, CmpOp.apply, low_W64, show Width.W64.bits = 64 from rfl, b39, show (Sym.lit 1152921504606846975).eval E = BitVec.ofNat 64 1152921504606846975 from rfl, BitVec.ult, BitVec.toNat_ofNat,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj] at h1
    omega
  · -- no cursors: on to `Prediction::args`
    have hm : Match E wHead.S3 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + preArgs.i) := hpc
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 nMinS nMinS) (.lit 0)).eval E = true := hc.1
    have hn0 : c.nn = 0 := by rw [nz_eval b39 hnn64] at hz; simpa using hz
    set σ := σHeadNone ++ σWords preArgs wHead.S3 with hσ
    have hK : KeepsG σ = true := by rw [hσ, hW3]; rfl
    have hkeep := gOf_keep hK E
    have hg' : Ghosts c (gOf σ E) cc := hg.keep hkeep
    have v : ∀ j, gOf σ E j = (sv σ j).eval E := fun _ ↦ rfl
    have g39 : gOf σ E 39 = BitVec.ofNat 64 c.nn := by rw [v, hσ, hW3]; exact b39
    have hmid' := hmid.leaf he hlo hhi (hk hm) h0 (hm.sameOutside_within hA.wf (edgeOk2_within hokN))
    have hB : At2 k c.m0 frameSize c.Out (heap c 8) preArgs (PpA c) (gOf σ E) st' :=
      hA.next hm hpc hokN (fresh_pv he rfl rfl rfl (hbg.keep hkeep) hg'
          hmid'.kept)
        (aliases_preArgs hg' rfl (by
          show (preArgs.regions (gOf σ E))[15]? = _
          rw [Cut.regions_get]; rfl) (fun _ ↦ rfl))
        (fun q hq ↦ by
          simp only [preArgs, List.mem_singleton] at hq
          subst hq
          show (gOf σ E 39).toNat < _
          rw [g39, hn0]
          decide)
        (covered_cov (fun _ _ ↦ rfl) hcvN fun _ h ↦ h)
        ⟨cc, [], ⟨hlo, hhi, hg', hm.df.trans hdf, σ', bl, hmid'⟩,
          ⟨g39, by rw [hn0]; decide, by rw [v, hσ, hW3]; exact bnf,
            by rw [v, hσ, hW3]; exact bdnf, by rw [v, hσ, hW3]; exact bfp,
            by rw [v, hσ, hW3]; exact bst⟩,
          ⟨by rw [v, hσ, hW3]; exact bfp, by rw [v, hσ, hW3]; exact bst⟩,
          .inl ⟨hn0, rfl, rfl, rfl⟩⟩
    exact .done _ (.inr ⟨8, _, hB, μ_lt (by decide) (by decide) (by decide) (by decide)
      (by decide) (hkeep 26 (by decide))⟩)
  · -- `malloc(8 n)` for `start(a)`'s cursors
    have hm : Match E wHead.S4 st1.data := hm
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 nMinS nMinS) (.lit 0)).eval E = false := hc.1
    have hn0 : c.nn ≠ 0 := by rw [nz_eval b39 hnn64] at hz; simpa using hz
    have hcap : c.nn < 2 ^ 60 := cap_lt b39 hnn64 hc.2.1
    have hbase : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp4,
        show (Sym.ptr 0 0 : Sym) = Sym.ptr 0 ((0 : Nat) : Int) from rfl, eval_ptr h0]
      exact BitVec.add_zero _
    have hmid1 := hmid.leaf he hlo hhi (hk hm) h0
      (hm.sameOutside_within hA.wf hwr4)
    have hrdi : (reg st1.data .rdi).toNat = c.blk := by
      show (st1.data.regs.get64 .rdi).toNat = _
      rw [hm.regs .rdi _ hrdi4]
      show (BinOp.apply .mul .W64 (nMinS.eval E) (Sym.eval E (.lit 8))).toNat = _
      rw [b39]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat,
        Call.blk]
      rw [Nat.mod_eq_of_lt hnn64, Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hPc : RtPre c.rt c.S σ' st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧ CallRule st1.data :=
      ⟨he.ok.rtPre_call hmid1.rt hbase hmid1.kept.toRel, by rw [hrdi]; simp only [Call.blk]; omega,
        .of (by rw [hbase]; exact he.base_al) (hm.df.trans hdf)⟩
    set σ := σHead ++ σWords alloc1 wHead.S4 with hσ
    have hK : KeepsG σ = true := by rw [hσ, hW4]; rfl
    refine (At2.callR hA hm hpc (hρ.malloc σ') ⟨hPc, hρ.onStk he hbase⟩ rfl (σ := σ) (res := [(.rax, 40)]) (resM := [])
      (p := 15) (lim := lim0) (clim := []) (cp := [])
      (Rc := c.fr.rtFoot σ' st1.data (fun _ ↦ False)) hokM
      fun st2 ⟨⟨σ'', hal⟩, hdf2⟩ ↦ ?_).monoR fun st2 h ↦ .inr ⟨2, _, h, μ_lt (by decide)
        (by decide) (by decide) (by decide) (by decide) (gC_keep hK rfl E st2.data 26 (by decide))⟩
    rw [hrdi] at hal
    have hk12 : Kept st1.data.dmem st2.data.dmem := hρ.kept hmid1.rt.at'.1 hal.1
    set g2 := gC σ [(.rax, 40)] [] E st2.data with hg2
    have hkeep := gC_keep hK (res := [(.rax, 40)]) rfl E st2.data
    have hg' : Ghosts c g2 cc := hg.keep hkeep
    have v : ∀ j, j ≠ 40 → g2 j = (sv σ j).eval E := fun j hj ↦ by
      simp only [hg2, gC, List.find?, show ((40 : Nat) == j) = false from by simpa using
        (Ne.symm hj)]
    have g39 : g2 39 = BitVec.ofNat 64 c.nn := by rw [v 39 (by decide), hσ, hW4]; exact b39
    have g40 : g2 40 = reg st2.data .rax := rfl
    have hrt : ∀ xb, c.fr.RtNow σ'' (xb ++ doneBlocks bl c.lo cc) st2.data →
        (∀ b ∈ xb, ∀ i < b.2, ¬DoneFoot c cc bl (b.1 + BitVec.ofNat 64 i)) →
        (ProverAsm.Statement.TranscriptTier.Disjoint xb ∧ ∀ b ∈ xb, 0 < b.2) →
        InSeg c g2 cc xb (F0 c) st2.data := fun xb hrt hxb hxd ↦
      ⟨hlo, hhi, hg', hdf2, σ'', bl, hmid1.call he hlo hhi hbase (fun _ h ↦ h.elim)
        (fun _ h ↦ h.elim) hal.1 hk12 hrt hxb hxd⟩
    have hpg : PredG c g2 :=
      ⟨g39, hcap, by rw [v 108 (by decide), hσ, hW4]; exact bnf,
        by rw [v 109 (by decide), hσ, hW4]; exact bdnf, by rw [v 110 (by decide), hσ, hW4]; exact bfp,
        by rw [v 111 (by decide), hσ, hW4]; exact bst⟩
    have hlg : LoopG c g2 :=
      ⟨by rw [v 47 (by decide), hσ]; exact b47, by rw [v 48 (by decide), hσ]; exact b48⟩
    refine ⟨callEff_seg he hmid1.rt hbase hmid1.kept (fun _ h ↦ h.elim) hal.1 hk12
        (fun r b n hr ↦ .inl ?_) (fun _ _ _ _ h ↦ h)
        (fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi)),
      ?_, fresh2_none (by decide), ?_, ?_, ?_, ?_⟩
    · have hr15 : r < 15 := by
        have := regions_lt (B := head.toCut) hr
        simpa [head, entryRs, envRs] using this
      exact (seg_clean he hbg hg hhi (b := b) (n := n) (by
        rw [← seg_regions (B := head) rfl g hr15]; exact hr)).1
    · intro q hq; cases hq
    · exact fun q hq ↦ aliases_head hg' rfl (fun _ ↦ rfl) q hq
    · intro q hq
      simp only [alloc1, List.mem_singleton] at hq
      subst hq
      show (g2 39).toNat < _
      rw [g39, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnn64]
      exact hcap
    · exact fun a h ↦ h.elim (fun h ↦ .inl (covered_all (gC_gok _ _ _ _ _) hcvM h))
        (fun h ↦ Or.inr (Or.inl h))
    · rcases hal.2 with ⟨h0', hlive⟩ | ⟨h0', hH, -, hlive⟩
      · exact ⟨cc, [], hrt [] (Fr.RtNow.same hmid1.rt hmid1.kept.toRel hal.1 hlive hal.2.2) (fun _ h ↦ nomatch h)
          hmid1.xbDisj,
          hpg, hlg,
          Nat.pos_of_ne_zero hn0, .inl ⟨h0', rfl⟩⟩
      · refine ⟨cc, [(g2 40, c.blk)], hrt _ (Fr.RtNow.alloc he.ok hmid1.rt hmid1.kept.toRel hal.1 hH hlive hal.2.2)
          ?_ ?_, hpg, hlg, Nat.pos_of_ne_zero hn0, .inr ⟨h0', rfl⟩⟩
        · intro b hb
          rw [List.mem_singleton.mp hb]
          exact handed_foot he hhi.le hmid1.rt hmid1.kept hH
        · exact xbDisj_alloc (xb := []) (Fr.RtNow.alloc he.ok hmid1.rt hmid1.kept.toRel hal.1 hH hlive hal.2.2)
            (.of_eq hlive) (fun _ h ↦ nomatch h) hmid1.xbDisj (by simp only [Call.blk]; omega)

end

end ProverX64V3Clmul.Execute.SegRun.Worker
