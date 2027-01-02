module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Collect
public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.TailWalks
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the prior words' block

At `6085` (`CollectAt`) with all `n` cells collected into `cb` and the residual `Ok`, the handler
goes on to `6091` (`collectOk`), tests the capacity `16 n` (`capOk`, its overflow dead), calls
`malloc(16 n)` (`malCallOk`) and at `6106` (`malOk`) a null block is `handle_error` (a stop); else
the block `pw` is the prior words' (`448(%rsp)`), `n` at `424(%rsp)`, `4` at `744(%rsp)`, and the
prior words' loop starts at `6362` (`PriorAt 0`): `alloc_run`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop ev_at)
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load slot_above not_leafW_ret LeafW)
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (leaf_word walkOk_spec)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **At the prior words' loop** (6362), cell `i` of `n` next, the cells `base + i'` in `cb` (from
5750's state `sP`, `keepOffs` kept from `md`), the prior words' block `pw` (`16 n` bytes): the run
holding `cb` and `pw`; the first `i` prior words (`sP`'s `Mem`'s words' low limbs) in `pw`; `n` at
`424(%rsp)`, `pw` at `448(%rsp)`, `4` at `744(%rsp)`; RCX `i`, RBP `cb`, RBX the `Mem`, R13 `n`,
RAX `pw + 16 i`, R8 the placed byte `pb`. -/
structure PriorAt (c : Ctx) (s0 : LS) (L : Nat) (m0 md : MachineData) (sP : LS)
    (base n pb i : Nat) (cb pw : BitVec 64) (s : LS) (m : MachineData) : Prop where
  run : PRun c s0 L m0 [(cb, 16), (pw, 16 * n)] s m
  same : s.mem = sP.mem ∧ s.r = sP.r ∧ s.ks = sP.ks ∧ s.es = sP.es ∧ s.rh = sP.rh ∧ s.hk = sP.hk
  keep : KeepsP c md m
  le : i ≤ n ∧ 2 ≤ n ∧ n ≤ 3
  hb : base + n ≤ maxCells
  cells : ∀ i' < n, WordAt m.dmem (cb + BitVec.ofNat 64 (4 * i')) 4 (base + i')
  prior : ∀ i' < i,
    WordAt m.dmem (pw + BitVec.ofNat 64 (16 * i')) 8 (sP.mem.word (base + i')).c0.lane.toNat ∧
    WordAt m.dmem (pw + BitVec.ofNat 64 (16 * i' + 8)) 8 (sP.mem.word (base + i')).c1.lane.toNat
  w424 : WordAt m.dmem (c.slot 424) 8 n
  w448 : WordAt m.dmem (c.slot 448) 8 pw.toNat
  w744 : WordAt m.dmem (c.slot 744) 8 4
  rcx : reg m .rcx = BitVec.ofNat 64 i
  rbp : reg m .rbp = cb
  rbx : reg m .rbx = c.ma
  r13 : reg m .r13 = BitVec.ofNat 64 n
  rax : reg m .rax = pw + BitVec.ofNat 64 (16 * i)
  r8 : reg m .r8 = BitVec.ofNat 64 pb

/-- **The run at the cells' end**: `CollectAt`'s, the step handing out `cb`, the fixed words kept
from `md`. -/
theorem CollectAt.prun {s0 : LS} {m0 md : MachineData} {sP : LS} {base n pc j : Nat}
    {cb : BitVec 64} {s : LS} {m : MachineData}
    (hC : CollectAt c s0 L m0 md sP base n pc j cb s m) (hst : Step c s0 s [(cb, 16)] m0 m)
    (h20 : WordAt md.dmem (c.slot 20) 4 s0.r.pc)
    (h72 : WordAt md.dmem (c.slot 72) 8 c.ph.program.toNat)
    (h1232 : WordAt md.dmem (c.slot 1232) 8 s0.r.steps)
    (h1264 : WordAt md.dmem (c.slot 1264) 8 (s0.r.bytecodeCount s0.r.pc - 1)) :
    PRun c s0 L m0 [(cb, 16)] s m :=
  ⟨hC.on, hst, hC.keeps, hC.keep (20, 4) (by simp [keepOffs, keepOffsQ]) _ h20,
    hC.keep (72, 8) (by simp [keepOffs, keepOffsQ]) _ h72, hC.keep (1232, 8) (by simp [keepOffs, keepOffsQ]) _ h1232,
    hC.keep (1264, 8) (by simp [keepOffs, keepOffsQ]) _ h1264,
    fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact hC.temp,
    fun b hb ↦ by rw [List.mem_singleton.1 hb]; exact hC.nowrap, List.pairwise_singleton _ _⟩

omit [Host] in
/-- The walk from 6106's frame writes miss `keepOffs`. -/
theorem malLim_keep : keepOffs.all (fun w ↦ [(0, 432, 440), (0, 456, 464), (0, 752, 760)].all
    fun q ↦ decide (q.2.2 ≤ w.1 + 8) || decide (w.1 + 8 + w.2 ≤ q.2.1)) = true := by
  decide +kernel

/-- **From all the cells to the prior words' loop** (6085 to 6362): `n` cells collected into `cb`,
the residual `Ok`: `PriorAt 0` with the new block, or a stop. -/
theorem alloc_run (hpl : Placed ExecuteMem.code k) (hmal : MallocSpec c.rt c.S) {s0 : LS}
    {m0 : MachineData} (h0 : On c s0 L m0) {md : MachineData} {sP : LS} {base n pc pb : Nat}
    {cb : BitVec 64} {s : LS} {st : MachineState} (hpc : st.pc = Host.addrOf (k + 6085))
    (hC : CollectAt c s0 L m0 md sP base n pc n cb s st.data) (hn : 2 ≤ n)
    (hbn : base + n ≤ maxCells) (hR : PRun c s0 L m0 [(cb, 16)] s st.data)
    (w464 : WordAt st.data.dmem (c.slot 464) 8 (2 ^ 64 - 1))
    (hpb : WordAt md.dmem (c.slot 1296) 8 pb) {R : MachineState → Prop} {F : Prop}
    (hgo : ∀ (st' : MachineState) (s' : LS) (pw : BitVec 64), st'.pc = Host.addrOf (k + 6362) →
      PriorAt c s0 L m0 md sP base n pb 0 cb pw s' st'.data → Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', FailStop F st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hon := hC.on
  have hnw := hon.frame_noWrap
  have hn4 : n < 4 := by have := hC.le; omega
  have hfS : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hmS : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  -- 6085: the residual `Ok`, on to 6091.
  set ret := (Host.addrOf (k + 8048)).toBitVec with hret
  set env := c.env st.data [(gotAddr "free", 8)] [5] ret with henv
  have hwf : env.WFRo := got_wf hon hfS ret
  have hm : Match env (sColl n) st.data := by
    refine hon.handler_match (fun l hl ↦ ?_) (by simp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (by simp)
    · simp only [List.mem_singleton] at hl; subst hl; exact E1.env_base5
    · simp only [List.mem_singleton] at hp; subst hp; exact hC.r13
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact got_bytes hon hfS i hi
      · show st.data.dmem.get? (env.base 0 + BitVec.ofNat 64 (1328 + i)) = _
        rw [E1.env_base0]
        exact slot_byte hC.w1320 (x := BitVec.ofNat 64 4) rfl hi
  obtain ⟨lv, hw, hok⟩ := walkOk_spec (collect_ok n hn4 hC.le.1)
  have hokL : ∀ lf ∈ lv, collectOk n lf = true := fun lf hlf ↦ List.all_eq_true.mp hok lf hlf
  have hokT : (okAt 464).eval env = true := E2.okAt_of_ok w464
  refine walk_cases hpl hw hwf (fun lf hlf ↦ ?_) hpc hm fun lf hlf st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_
  · have h := hokL lf hlf
    simp only [collectOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ |
      ⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
    · rw [h1]; rfl
    · rw [h1]; trivial
  have h := hokL lf hlf
  simp only [collectOk, resOk, Bool.or_eq_true, Bool.and_eq_true, isStop, hasC, decide_eq_true_eq,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hres⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ |
    ⟨⟨⟨⟨⟨⟨hs1, -⟩, hmem1⟩, hrsp1⟩, hrbp1⟩, hr121⟩, hr131⟩
  · -- The error's leaf: refuted by the residual `Ok`.
    exfalso
    rcases hres with hc | hc
    · have := (E2.cond_of hcs hc).symm.trans hokT; exact absurd this (by decide)
    · have := E2.cond_of hcs hc
      simp only [nicheAt, SBool.eval] at this
      rw [hokT] at this; exact absurd this (by decide)
  rw [hs1] at hpc1
  obtain ⟨hd1, hrs1, hdf1, hon1⟩ := hon.leaf_quiet hwf hm1 hmem1 hrsp1
  have hrbp1' : reg st1.data .rbp = cb := by
    refine (hm1.regs .rbp _ hrbp1).trans ?_
    rw [show (Sym.load 0 1336 8).eval env = _ from slot_load (o := 1328) hC.w1328,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr12' : reg st1.data .r12 = BitVec.ofNat 64 4 := hm1.regs .r12 _ hr121
  have hr13' : reg st1.data .r13 = BitVec.ofNat 64 n := hm1.regs .r13 _ hr131
  have hR1 : PRun c s0 L m0 [(cb, 16)] s st1.data := hR.congr hd1 (hrs1.trans hon.rsp) hdf1
  -- 6091: the capacity's test, its overflow dead.
  set env2 := c.env st1.data [] [] (Host.addrOf (k + 7110)).toBitVec with henv2
  have hwf2 : env2.WFRo := hon1.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm2 : Match env2 (sCap n) st1.data := by
    refine hon1.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (by simp) (by simp)
    simp only [List.mem_singleton] at hp; subst hp; exact hr13'
  obtain ⟨lv2, hw2, hok2⟩ := walkOk_spec (cap_ok n hn4 (by omega))
  have hokL2 : ∀ lf ∈ lv2, capOk n lf = true := fun lf hlf ↦ List.all_eq_true.mp hok2 lf hlf
  refine walk_cases hpl hw2 hwf2 (fun lf hlf ↦ ?_) hpc1 hm2
    fun lf hlf st2 ⟨hm2', hcs2, hpc2⟩ ↦ ?_
  · have h := hokL2 lf hlf
    simp only [capOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rcases h with ⟨h1, -⟩ | ⟨⟨⟨⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
    · rw [h1]; rfl
    · rw [h1]; trivial
  have h2 := hokL2 lf hlf
  simp only [capOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq,
    beq_iff_eq] at h2
  rcases h2 with ⟨-, hdead⟩ | ⟨⟨⟨⟨⟨⟨⟨hs2, hmem2⟩, hrsp2⟩, hr152⟩, hrbx2⟩, hr132⟩, hrbp2⟩, hr122⟩
  · -- The overflow: under a condition that cannot hold.
    exfalso
    obtain ⟨cb', hcb, hd⟩ := List.any_eq_true.mp hdead
    exact deadZ_false hd (E2.cond_of hcs2 hcb)
  rw [hs2] at hpc2
  obtain ⟨hd2, hrs2, hdf2, hon2⟩ := hon1.leaf_quiet hwf2 hm2' hmem2 hrsp2
  have hR2 : PRun c s0 L m0 [(cb, 16)] s st2.data :=
    hR1.congr hd2 (hrs2.trans hon1.rsp) hdf2
  have hr15' : reg st2.data .r15 = BitVec.ofNat 64 (16 * n) := hm2'.regs .r15 _ hr152
  have hrbx' : reg st2.data .rbx = c.ma := E4.Deref.Tail.reg_ma hm2' hrbx2
  have hr13'' : reg st2.data .r13 = BitVec.ofNat 64 n := hm2'.regs .r13 _ hr132
  have hrbp'' : reg st2.data .rbp = cb := (hm2'.regs .rbp _ hrbp2).trans hrbp1'
  have hr12'' : reg st2.data .r12 = BitVec.ofNat 64 4 := (hm2'.regs .r12 _ hr122).trans hr12'
  -- 6102: `malloc(16 n)`.
  set ret3 := (Host.addrOf (k + 6106)).toBitVec with hret3
  set env3 := c.env st2.data [(gotAddr "malloc", 8)] [5] ret3 with henv3
  have hwf3 : env3.WFRo := got_wf hon2 hmS ret3
  have hm3 : Match env3 (sMalC n) st2.data := by
    refine hon2.handler_match (fun l hl ↦ ?_) (by simp) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_)
      (by simp)
    · simp only [List.mem_singleton] at hl; subst hl; exact E1.env_base5
    · simp only [List.mem_singleton] at hp; subst hp; exact hr15'
    · simp only [List.mem_singleton] at hw; subst hw
      exact got_bytes hon2 hmS i hi
  obtain ⟨lv3, hw3, hok3⟩ := walkOk_spec (malC_ok n hn4 (by omega))
  have hokL3 : ∀ lf ∈ lv3, malCallOk n lf = true := fun lf hlf ↦ List.all_eq_true.mp hok3 lf hlf
  refine walk_cases hpl hw3 hwf3 (fun lf hlf ↦ ?_) hpc2 hm3
    fun lf hlf st3 ⟨hm3', _, hpc3⟩ ↦ ?_
  · have h := hokL3 lf hlf
    simp only [malCallOk, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rw [h.1.1.1.1.1.1.1]; rfl
  have h3 := hokL3 lf hlf
  simp only [malCallOk, Bool.and_eq_true, isStop, decide_eq_true_eq, beq_iff_eq] at h3
  obtain ⟨⟨⟨⟨⟨⟨⟨hs3, hww3⟩, hrsp3⟩, hrdi3⟩, hrbx3⟩, hrbp3⟩, hr123⟩, hr133⟩ := h3
  rw [hs3] at hpc3
  obtain ⟨hsl3, hce3⟩ := hon2.spillLeaf_of_match hwf3 hm3' hrsp3 hww3 (by decide)
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide)
    (hm3'.df.trans hon2.df)
  have hsl3' := hsl3
  obtain ⟨hk3, W3, hs3', hW3⟩ := hsl3'
  have P3 := hon2.memCallPre hce3.1 hce3.2 hk3 hs3' fun p hp ↦ ⟨.inl (hW3 p hp).1, (hW3 p hp).2.1⟩
  have hrdi3' : (reg st3.data .rdi).toNat = 16 * n := by
    show (st3.data.regs.get64 .rdi).toNat = _
    rw [hm3'.regs .rdi _ hrdi3]
    show (BitVec.ofNat 64 (16 * n)).toNat = _
    rw [BitVec.toNat_ofNat]; omega
  have hrbx3' : reg st3.data .rbx = c.ma := (hm3'.regs .rbx _ hrbx3).trans hrbx'
  have hrbp3' : reg st3.data .rbp = cb := (hm3'.regs .rbp _ hrbp3).trans hrbp''
  have hr123' : reg st3.data .r12 = BitVec.ofNat 64 4 := (hm3'.regs .r12 _ hr123).trans hr12''
  have hr133' : reg st3.data .r13 = BitVec.ofNat 64 n := (hm3'.regs .r13 _ hr133).trans hr13''
  refine call_leaf hpc3 (hmal s.σ) ⟨P3.rt, by rw [hrdi3']; omega, (by call_rule hce3.2)⟩ fun st4 hpc4 hrsp4 ⟨⟨σ1, hal⟩, hdf4⟩ ↦ ?_
  rw [hrdi3'] at hal
  have hrsp4' : rspOf st4.data = c.R := by rw [hrsp4, hce3.1]; exact BitVec.sub_add_cancel _ _
  obtain ⟨hon4, kl4, hhand4⟩ := hon2.of_alloc hsl3 hce3.1 hal hdf4 hrsp4'
  have hst4 := Step.of_alloc hon2 hsl3 hce3.1 hal
  obtain ⟨hk4, hfr4⟩ := hon2.malloc_frame hsl3 hce3 hal.1
  have hsv4 : ∀ r, calleeSaved r = true → reg st4.data r = reg st3.data r := fun r hr ↦
    hal.1.1.1 r hr
  -- The frame above `R` from 6085 to `malloc`'s return.
  have hfrA : ∀ p, InRange c.R walkFrame p → st4.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ (hfr4 p hp).trans (((show SameOutside st2.data.dmem st3.data.dmem
      (LeafW c st2.data [(gotAddr "malloc", 8)] [5] ret3 [(0, 0, 8)]) from
        hm3'.sameOutside_within hwf3 hww3) p (not_leafW_ret hnw hp)).trans (by rw [hd2, hd1]))
  set s4 : LS := { s with σ := σ1 } with hs4
  -- 6106: `malloc`'s result.
  set env4 := c.env st4.data [] [] (Host.addrOf (k + 8404)).toBitVec with henv4
  have hwf4 : env4.WFRo := hon4.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm4 : Match env4 (sMal n) st4.data := by
    refine hon4.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (by simp) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hsv4 .r13 rfl).trans hr133'
    · exact (hsv4 .r12 rfl).trans hr123'
    · exact ((hsv4 .rbx rfl).trans hrbx3').trans
        ((eval_ptr (c.env_base_fixed st4.data [] [] _ (j := 2) rfl) 0).trans
          (BitVec.add_zero _)).symm
  obtain ⟨lv4, hw4, hok4⟩ := walkOk_spec (mal_ok n hn4 hn)
  have hokL4 : ∀ lf ∈ lv4, malOk n lf = true := fun lf hlf ↦ List.all_eq_true.mp hok4 lf hlf
  refine walk_cases hpl hw4 hwf4 (fun lf hlf ↦ ?_) hpc4 hm4
    fun lf hlf st5 ⟨hm5, hcs5, hpc5⟩ ↦ ?_
  · have h := hokL4 lf hlf
    simp only [malOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq] at h
    rcases h with h1 | h1
    · rw [h1.1.1]; rfl
    · rw [h1.1.1.1.1.1.1.1.1.1.1.1.1]; trivial
  have h5 := hokL4 lf hlf
  simp only [malOk, Bool.or_eq_true, Bool.and_eq_true, isStop, decide_eq_true_eq,
    beq_iff_eq] at h5
  rcases h5 with ⟨⟨hs5, hal5⟩, hnc⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs5, hnull⟩, hww5⟩, w432⟩, w456⟩, w752⟩, hrsp5⟩, hrax5⟩,
    hrcx5⟩, hr85⟩, hrbx5⟩, hr135⟩, hrbp5⟩
  · -- Null: `handle_error`, a stop.
    rw [hs5] at hpc5
    simp only [condIs, hasC, Bool.or_eq_true, decide_eq_true_eq] at hnc
    have hr0 : reg st4.data .rax = 0 := by
      rcases hnc with hc | hc
      · exact rax_eq_of_null (E2.cond_of hcs5 hc)
      · have := E2.cond_of hcs5 hc
        simp only [SBool.eval] at this
        exact rax_eq_of_null (by simpa using this)
    exact hstop st5 (.inl (alignLit_abort hm5 hpc5.1 hal5 (ProverAsm.Runtime.cause_of_null hal.2.1 hr0)))
  rw [hs5] at hpc5
  have hraxne : reg st4.data .rax ≠ 0 := by
    simp only [condIs, hasC, Bool.or_eq_true, decide_eq_true_eq] at hnull
    rcases hnull with hc | hc
    · exact rax_ne_of_null (E2.cond_of hcs5 hc)
    · have := E2.cond_of hcs5 hc
      simp only [SBool.eval] at this
      exact rax_ne_of_null (by simpa using this)
  set pw := reg st4.data .rax with hpw
  have halloc : allocBlocks pw (16 * n) = [(pw, 16 * n)] := by
    simp only [allocBlocks, hraxne, ↓reduceIte]
  have hhand : Handed c.S s.σ σ1 (fun _ ↦ False) st3.data st4.data pw (16 * n) :=
    hhand4 (pw, 16 * n) (by rw [halloc]; exact List.mem_singleton_self _)
  have hpos : 0 < 16 * n := by omega
  -- The run holding `cb` and `pw` at `malloc`'s return.
  have hTc : TempSafe c s st2.data (cb, 16) := hR2.temp _ List.mem_cons_self
  have hTp : TempSafe c s4 st4.data (pw, 16 * n) := TempSafe.of_alloc hon2 hsl3 hpos hhand
  have hof := TempSafe.of_step hon4 hst4 hTc
  have hst4' : Step c s0 s4 [(cb, 16), (pw, 16 * n)] m0 st4.data := by
    have := Step.trans_eb h0 hon2 hR2.step hst4 fun b hb ↦ by
      rw [List.mem_singleton.1 hb]; exact ⟨TempSafe.not_block hTc, by show 0 < 16; decide⟩
    rwa [halloc] at this
  have hab : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt st.data.dmem (c.slot o) n v →
      WordAt st4.data.dmem (c.slot o) n v := fun hle hn hw ↦
    wordAt_keep hw fun p hp ↦ hfrA p (slot_above hnw hle hn hp)
  have hap : Apart cb 16 pw (16 * n) := by
    refine Hints.apart_of_notIn (by decide) hpos (hR2.nowrap _ List.mem_cons_self) fun i hi hin ↦ ?_
    obtain ⟨hmp, hno, -⟩ := hTc.2 _ hin
    rcases (hhand.2.2 i hi).1 with h1 | h1 | h1
    · exact hno h1
    · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome (hk3 _ hmp) h1
    · exact h1
  have hR4 : PRun c s0 L m0 [(cb, 16), (pw, 16 * n)] s4 st4.data :=
    ⟨hon4, hst4', fun p hp ↦ by rw [kl4 p (.inl hp)]; exact hR2.keeps p hp,
      hab (by decide) (by decide) hR.pc,
      hab (by decide) (by decide) hR.program, hab (by decide) (by decide) hR.steps,
      hab (by decide) (by decide) hR.count,
      fun b hb ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hof.1
        · exact hTp,
      fun b hb ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact hR2.nowrap _ List.mem_cons_self
        · exact hhand.2.1,
      List.pairwise_pair.2 hap⟩
  -- 6362's leaf: `n`, `pw` and `4` to the frame.
  obtain ⟨hR5, keep5, hblk5⟩ := hR4.slotLeaf h0 hwf4 hm5 (x := st5.data) rfl
    (E4.Deref.Tail.rsp_R hm5 hrsp5) rfl hww5 (by decide) (by decide) (by decide)
  have hkp : KeepsP c md st5.data :=
    (hC.keep.trans (KeepsP.of_above hon hfrA)).trans (KeepsP.of_lim keep5 malLim_keep)
  have hpb5 : WordAt st4.data.dmem (c.slot 1296) 8 pb :=
    (hC.keep.trans (KeepsP.of_above hon hfrA)) (1296, 8) (by simp [keepOffs, keepOffsQ]) _ hpb
  have hcells : ∀ i' < n, WordAt st5.data.dmem (cb + BitVec.ofNat 64 (4 * i')) 4 (base + i') :=
    fun i' hi' ↦ by
      refine wordAt_keep (hC.cells i' (by omega)) fun p hp ↦ ?_
      have hin := (inRange_sub (hR2.nowrap _ List.mem_cons_self) (N := 16) (o := 4 * i') (n := 4)
        (by omega) (by decide) hp).1
      rw [hblk5 _ List.mem_cons_self p hin, hof.2 p hin, hd2, hd1]
  refine hgo st5 { s with σ := σ1 } pw hpc5 ⟨hR5, ⟨hC.same.1, hC.same.2.1, hC.same.2.2.1,
    hC.same.2.2.2.1, hC.same.2.2.2.2.1, hC.same.2.2.2.2.2⟩, hkp, ⟨by omega, hn, by omega⟩, hbn,
    hcells, fun i' hi' ↦ absurd hi' (Nat.not_lt_zero _),
    leaf_word hm5 (o := 424) (by decide) w432 rfl (by omega),
    leaf_word hm5 (o := 448) (by decide) w456 (by
      show reg st4.data .rax = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]) pw.isLt,
    leaf_word hm5 (o := 744) (by decide) w752 rfl (by decide),
    hm5.regs .rcx _ hrcx5, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hm5.regs .rbp _ hrbp5).trans ((hsv4 .rbp rfl).trans hrbp3')
  · exact E4.Deref.Tail.reg_ma hm5 hrbx5
  · exact hm5.regs .r13 _ hr135
  · exact (hm5.regs .rax _ hrax5).trans
      (by rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl)
  · exact (hm5.regs .r8 _ hr85).trans (slot_load (o := 1296) hpb5)

end

#guard_axioms alloc_run

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
