module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.HeapWalks
public import ProverX64V3Clmul.Execute.WalkMem.E2.Witness.PopFail
public import ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase.HeapSpec
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks

/-!
# `walk::<Mem>`'s `WitnessHeap` handler (x86-64): `HintOk`

`hintOk_witnessHeap`: from `HintPre` at the handler's entry (`.LBB484_100`,
`jtTarget 0 7 = 628`), `HintPost`. The pointer's cell `fp + ptr` past `MAX_CELLS` (`633`,
`OutOfMemory`), or `heap_base::<Mem>` into `2560(%rsp)` (back at `652`): its error (`7182`,
`ExecError::new` on its fault, `fault_exitT`), or its exponent `k` and the run `k + lo` past
`MAX_CELLS` (`661`, `OutOfMemory`), or the pop and the values from `671` (`pop_run`), lifted to
`HintPost` by the model (`runHint_witnessHeap`). `heap_to` is the part before the pop.

The callees are hypotheses: `Mem`'s grow, conflict and spread (`WalkMem/Callees.lean`),
`ExecError::new`, `heap_base::<Mem>` (`MemHeapBaseSpec`) and `Stream::pop`'s success
(`Pop.pop_spec`'s contract) and failure (`SegWalk.PopFailHoleOk`, `pop_fail` from `671`); the one-cell put is `put_cell`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Witness

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime (FailStop)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec u32Arg)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells putRun runHint popStream heapBase)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec heapMem)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose (EndAt slot_add')
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval ult_lit_eval)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

omit [Host] in
/-- **A local's byte misses slot `o`'s `n` bytes**, the locals all below or above them. -/
theorem local_offSlot (hnw : NoWrap (c.R - 8#64) frameBytes) {o n : Nat}
    (hle : o + 8 + n ≤ frameBytes) (hn : 0 < n)
    (hoff : ∀ r ∈ localRanges true, r.1 + r.2 ≤ o + 8 ∨ o + 8 + n ≤ r.1) {p : BitVec 64}
    (hp : slotBytes c p ∨ iterBytes c p ∨ (true ∧ hintLoopBytes c p)) :
    ¬ InRange (c.slot o) n p := fun h' ↦ by
  obtain ⟨r, hr, h1, h2⟩ := local_range hnw hp
  have b := slot_range hnw hle hn h'
  have := hoff r hr
  omega

/-- **`HintPost` from a fault's error exit**, the model failing: after a step from the entry `m`
at `s` to `s1` (at `m1`), the error exit from `s1` at a machine `m2` of `m1`'s memory and RSP. -/
theorem post_of_fault {s1 : LS} {m1 m2 : MachineData} (hon : On c s L m) (hon1 : On c s1 L m1)
    (h1 : Step c s s1 [] m m1) (kl1 : KeepsLocals c true m m1)
    (hsame : s1.ks = s.ks ∧ s1.es = s.es) {st : MachineState} {ft : Nat}
    (h : FaultPost c k s1 L ft m2 st)
    (hd : m1.dmem = m2.dmem) (hr : rspOf m1 = rspOf m2) {hint : RHint} {f : Fault}
    (hrun : runHint s.mem s.r hint sid = .error f)
    (htf : ft = SegWalk.faultTag f := by rfl) : HintPost c k s L hint sid m st :=
  (EndAt.of_fault hon hon1 h1 kl1 hsame h hd hr (f := f) htf).post (by rw [hrun]; rfl)

/-- **The destination's run is within `MAX_CELLS`**: the pointer's cell, `heap_base`'s exponent, and the run from it. -/
def RunFits (s : LS) (ptr lo len : Nat) : Prop :=
  s.r.fp + ptr < maxCells ∧ ∃ kk y, heapBase s.mem (s.r.fp + ptr) = .ok (kk, y) ∧ kk + lo + len ≤ maxCells

/-- **To the pop**: from the entry, any `Q` that each stop, each error exit before the pop (the run does not fit) and `PopReady` at `671`
give. -/
theorem heap_to (hpl : Placed ExecuteMem.code k) (hE : ExecErrorNewAllocSpec c.rt c.S) (hH : MemHeapBaseSpec c.rt c.S)
    {name : String} {ptr lo len : Nat} (H : HintPre c s L i n hp sp (.witnessHeap name ptr lo len) sid m) {Q : MachineState → Prop}
    (hStop : ∀ st, FailStop ((∃ f, runHint s.mem s.r (.witnessHeap name ptr lo len) sid = .error f) ∧ c.Wide) st → Q st)
    (hErr' : ¬ RunFits s ptr lo len → ∀ st, HintPost c k s L (.witnessHeap name ptr lo len) sid m st → Q st)
    (hPop : ∀ kk y (s1 : LS) st, s.r.fp + ptr < maxCells → heapBase s.mem (s.r.fp + ptr) = .ok (kk, y) → kk + lo + len ≤ maxCells →
      s1.mem = y → s1.r = s.r ∧ s1.hs = s.hs → PopReady c k L 671 s s1 m (kk + lo) st → Eventually (step1 Host.exe) Q st) :
    Eventually (step1 Host.exe) Q ⟨m, Host.addrOf (k + 628)⟩ := by
  have hbaby := babyBlocksPos
  have hon := H.on
  have hnw := hon.frame_noWrap
  have hF : witnessHeapFields m.dmem (hintAt hp i) ptr lo len := H.hint.1
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt hon.held.fp; simpa using this
  have hpLt : ptr < 2 ^ 32 := by have := lt_of_wordAt hF.1; simpa using this
  have hloLt : lo < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have hlLt : len < 2 ^ 32 := by have := lt_of_wordAt hF.2.2; simpa using this
  have hprog : ∀ {s' : LS} {d : MachineData}, On c s' L d →
      WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat :=
    fun h ↦ h.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have quiet : ∀ {s1 : LS} {d d' : MachineData}, On c s1 L d → d'.dmem = d.dmem →
      Step c s1 s1 [] d d' := fun hon1 hd ↦
    Step.of_fixed hon1 (fun p hp ↦ by rw [hd]; exact hp) (W := fun _ ↦ False)
      (fun p _ ↦ by rw [hd]) (fun _ hp ↦ hp.elim)
  -- The entry's walk: the pointer's cell, then `heap_base` or `633`.
  set env := c.env m (hintEx hp i) [5] (Host.addrOf (k + 652)).toBitVec with henv
  have hwf : env.WFRo := H.entry_wf _
  have hm : Match env hintS m := H.entry_match _
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hr5 : env.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb5 : env.base 5 = hintAt hp i := Env.base_eq hr5
  have hFp : env.load 0 56 8 = BitVec.ofNat 64 s.r.fp := E3.slot_load H.iter.2.2.2.2.1
  have hPtr : env.load 5 4 4 = BitVec.ofNat 64 ptr := load_of_wordAt (o := 4) hb5 hF.1
  have hCell : (Sym.bin .add .W64 (.load 0 56 8) (.load 5 4 4)).eval env =
      BitVec.ofNat 64 (s.r.fp + ptr) := add_eval hFp hPtr
  have hc0 : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 56 8) (.load 5 4 4))
      (.lit 268435456)).eval env = decide (s.r.fp + ptr < 268435456) :=
    ult_lit_eval hCell (by omega) (by decide)
  have hslot : ∀ o, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = c.slot o := fun o ↦
    (eval_ptr hb0 (o + 8)).trans (slot_eq c o)
  have hma : (Sym.ptr 2 0).eval env = c.ma :=
    (eval_ptr (c.env_base_fixed m _ [5] _ (j := 2) rfl) 0).trans (BitVec.add_zero _)
  obtain ⟨hrspA, hrdiA, hrsiA, hrdxA, hrbxA, hrbpA, hr14A, hwwA, hffA, hmemB, hrspB⟩ := hEnt_leaf
  have hpc0 : (⟨m, Host.addrOf (k + 628)⟩ : MachineState).pc = Host.addrOf (k + 628) := rfl
  refine walk_then hpl hEnt hwf ⟨rfl, trivial, trivial⟩ hpc0 hm
    ⟨fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, ⟨hc1, _⟩, hpc1⟩ ↦ ?_, trivial⟩
  rotate_left
  · -- `633`: the pointer's cell past `MAX_CELLS`.
    have hge : maxCells ≤ s.r.fp + ptr := by
      have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 56 8) (.load 5 4 4))
        (.lit 268435456)).eval env = false := hc1
      rw [hc0] at h'
      have := of_decide_eq_false h'
      unfold maxCells; omega
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hon.leaf_quiet hwf hm1 hmemB hrspB
    have hrun : runHint s.mem s.r (.witnessHeap name ptr lo len) sid = .error .outOfMemory := by
      rw [runHint_witnessHeap]
      simp [show ¬ (s.r.fp + ptr < maxCells) by omega]
    obtain ⟨hmemE, hrdiE, hrcxE, hrsiE, hrspE, hwwE, hffE, hdxE⟩ := hErr_leaf
    obtain ⟨hcopy, hwwR, hrspR⟩ := hErrRet_leaf
    have hno : ¬ RunFits s ptr lo len := fun h ↦ absurd h.1 (by omega)
    refine (oom_exit hpl hE hbaby hErr ⟨hmemE, hrdiE, hrcxE, hrsiE, hrspE, hwwE, hffE, hdxE⟩ hErrRet
      ⟨hcopy, hwwR, hrspR⟩ hon1 hpc1 (by
        have h72 : WordAt st1.data.dmem (c.slot 72) 8 c.ph.program.toNat := by
          rw [hd1]; exact H.iter.2.2.2.2.2.1
        show (c.env st1.data [] [] _).load 0 80 8 = _
        rw [E3.slot_load h72]
        simp)).mono fun st hf ↦ hErr' hno st <|
      post_of_fault hon hon1 (quiet hon hd1) (fun p _ ↦ by rw [hd1]) ⟨rfl, rfl⟩ hf rfl rfl hrun
  -- `heap_base::<Mem>(2560(%rsp), m, fp + ptr, ..)`.
  have hlt : s.r.fp + ptr < maxCells := by
    have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 56 8) (.load 5 4 4))
      (.lit 268435456)).eval env = true := hc1
    rw [hc0] at h'
    have := of_decide_eq_true h'
    unfold maxCells; omega
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm1.regs .rsp _ hrspA]
    have := eval_ptr hb0 0
    simpa using this
  have hrdi1 : reg st1.data .rdi = c.slot 2560 := (hm1.regs .rdi _ hrdiA).trans (hslot 2560)
  have hrsi1 : reg st1.data .rsi = c.ma := (hm1.regs .rsi _ hrsiA).trans hma
  have hu32 : u32Arg st1.data .rdx = s.r.fp + ptr := by
    unfold u32Arg
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hrdxA, hCell, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    unfold maxCells at hlt
    omega
  obtain ⟨hk1, hs1, hW1, -⟩ := hon.leafW hwf hm1 hwwA hffA
  have hout := hon.outArgs (o := 2560) (n := 48) hrsp1 hk1 hs1 (fun p hp ↦ (hW1 p hp).2.1)
    (by decide) (by decide)
  have hWc : ∀ p, InRange (c.slot 2560) 48 p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := fun p hp ↦ by
    have b := slot_range hnw (o := 2560) (n := 48) (by decide) (by decide) hp
    exact hon.range_free (lo := 2568) (hi := 2616) (by decide) ⟨by omega, by omega⟩
  have hr141 : reg st1.data .r14 = hintAt hp i :=
    (hm1.regs .r14 _ hr14A).trans ((eval_ptr hr5 0).trans (BitVec.add_zero _))
  have hrbx1 : reg st1.data .rbx = reg m .rbx := hm1.regs .rbx _ hrbxA
  have hrbp1 : reg st1.data .rbp = c.ma := (hm1.regs .rbp _ hrbpA).trans hma
  -- Back from `heap_base` with the `Mem` `x'`, the result `R`: the loop at `s2`.
  have after : ∀ {x' : Mem GPow} (R : MemHdrs → MachineData → Prop),
      (∀ (st2 : MachineState), st2.pc = Host.addrOf (k + 652) →
        ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
        On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
        Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } [] m st2.data →
        R hm' st2.data → KeepsLocals c true m st2.data → SavedRegs st1.data st2.data →
        Eventually (step1 Host.exe) Q st2) →
      (∀ m', (match heapBase s.mem (s.r.fp + ptr) with
          | .ok (kk, x') => MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x'
              (InRange (c.slot 2560) 48) []
              (fun _ m' ↦ WordAt m'.dmem (c.slot 2560) 4 (2 ^ 32 - 1) ∧
                WordAt m'.dmem (c.slot 2560 + 4#64) 4 kk) st1.data m'
          | .error e => MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb
              (heapMem s.mem (s.r.fp + ptr)) (InRange (c.slot 2560) 48) []
              (fun _ m' ↦ ∃ ft, WordAt m'.dmem (c.slot 2560) 4 ft ∧ ft ≠ 5 ∧
                ft ≠ 2 ^ 32 - 1 ∧ ft = SegWalk.faultTag e) st1.data m') →
        MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' (InRange (c.slot 2560) 48) [] R
          st1.data m') →
      Eventually (step1 Host.exe) Q st1 := by
    intro x' R cont hQ
    refine hon.memCall_leaf hwf hm1 hrspA hwwA hffA hpc1 ((hH s.σ s.hm s.mem s.tb).at _)
      (fun hP ↦ ⟨by rw [hrsi1]; exact hP, by rw [hrsi1, hrdi1]; exact hout,
        hon.unwrittenOk hrsp1 hk1 hs1 (fun p hp ↦ (hW1 p hp).2.1) (o := 2560) (by decide) hrdi1⟩)
      (ret' := fun x'' eb hm' m' ↦ x'' = x' ∧ eb = [] ∧ R hm' m')
      (fun m' hq ↦ ⟨x', [], (hQ m' (by
        dsimp only at hq
        rw [hu32, hrsi1, hrdi1] at hq
        exact hq)).ret_mono fun _ _ hr ↦ ⟨rfl, rfl, hr⟩⟩)
      hWc hbaby (fun st h ↦ .done _ (hStop st h))
      fun st2 hpc2 _ _ σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr _ ↦ by
        obtain ⟨rfl, rfl, hret⟩ := hret
        exact cont st2 hpc2 σ' hm' tb' hon2 hstep2 hret (hkeep.trans fun p hp ↦
          hfr p (E3.local_above hnw hp) (local_offSlot hnw (by decide) (by decide) (by decide) hp))
          hsv
  -- What every return gives: the walk `h652` from `hintS`.
  have common : ∀ {x' : Mem GPow} (st2 : MachineState) (σ' : RtState) (hm' : MemHdrs)
      (tb' : Option Hints.GPowHdr),
      On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
      Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } [] m st2.data →
      SavedRegs st1.data st2.data →
      Match (c.env st2.data (hintEx hp i) [5] 0) hintS st2.data ∧
        (c.env st2.data (hintEx hp i) [5] 0).WFRo ∧
        (c.env st2.data (hintEx hp i) [5] 0).load 5 8 4 = BitVec.ofNat 64 lo ∧
        (c.env st2.data (hintEx hp i) [5] 0).load 5 12 4 = BitVec.ofNat 64 len ∧
        reg st2.data .rbx = reg m .rbx := by
    intro x' st2 σ' hm' tb' hon2 hstep2 hsv
    have hb25 : (c.env st2.data (hintEx hp i) [5] 0).regions[5]? = some (hintAt hp i, 40) := rfl
    refine ⟨?_, hon2.env_wf_ro (H.ex_ok hstep2 hon2)
        (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp),
      load_of_wordAt (o := 8) (Env.base_eq hb25) (H.word_kept hstep2 hon2 hF.2.1 (by decide)),
      load_of_wordAt (o := 12) (Env.base_eq hb25) (H.word_kept hstep2 hon2 hF.2.2 (by decide)),
      (hsv.1 .rbx rfl).trans hrbx1⟩
    refine hon2.handler_match (regs := [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)]) (ws := []) (al := [])
      (labs := []) (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact ((hsv.1 .r14 rfl).trans hr141).trans
        ((eval_ptr hb25 0).trans (BitVec.add_zero _)).symm
    · exact ((hsv.1 .rbp rfl).trans hrbp1).trans ((eval_ptr
        (c.env_base_fixed st2.data _ [5] _ (j := 2) rfl) 0).trans (BitVec.add_zero _)).symm
  obtain ⟨hm0L, hrsp0L, hm1L, hrsp1L, hr15L, hrbxL, hrbpL, hr14L⟩ := h652_leaf
  rcases hhb : heapBase s.mem (s.r.fp + ptr) with e | ⟨kk, y⟩
  · -- `heap_base` failed: `ExecError::new` on its fault, then the error exit.
    refine after (x' := heapMem s.mem (s.r.fp + ptr))
      (fun _ m' ↦ ∃ ft, WordAt m'.dmem (c.slot 2560) 4 ft ∧ ft ≠ 5 ∧ ft ≠ 2 ^ 32 - 1 ∧
        ft = SegWalk.faultTag e)
      (fun st2 hpc2 σ' hm' tb' hon2 hstep2 hret kl2 hsv ↦ ?_)
      (fun m' hq ↦ by rw [hhb] at hq; exact hq)
    obtain ⟨hm2, hwf2, -, -, -⟩ := common st2 σ' hm' tb' hon2 hstep2 hsv
    obtain ⟨ft, hft, hft5, hftn, htf⟩ := hret
    have hftl : ft < 2 ^ 32 := by have := lt_of_wordAt hft; simpa using this
    have hc := tagC_eval (oo := 2560) (E3.slot_load (ex := hintEx hp i) (ro := [5]) (ret := 0) hft)
      hftl
    have hrun : runHint s.mem s.r (.witnessHeap name ptr lo len) sid = .error e := by
      rw [runHint_witnessHeap, if_pos_eq' hlt, hhb]
    obtain ⟨hrdiF, hrcxF, hrsiF, hrspF, hwwF, hffF, hdxF⟩ := hFault_leaf
    obtain ⟨lvF, hwF, hlvF⟩ := hFaultRet_leaf
    refine walk_then hpl h652 hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, ⟨_, hn3, _⟩, _⟩ ↦ ?_,
        fun st3 ⟨_, ⟨_, hn3, _⟩, _⟩ ↦ ?_, trivial⟩
    · obtain ⟨hd3, hr3, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hm0L hrsp0L
      have hwfF : (c.env st3.data [] [] (Host.addrOf (k + 7188)).toBitVec).WFRo :=
        hon3.env_wf (by simp) (by simp) (by simp)
      exact (fault_exitT hpl hE hbaby (oo := 144) (of := 2560) (bd := []) (by decide)
        (by decide) (by decide) (by decide) hFault ⟨hrdiF, hrcxF, hrsiF, hrspF, hwwF, hffF⟩ hon3
        hpc3 (prog_load (op := 40) (hprog hon3))
        (fun m1 hm1' ↦ hon3.slot_kept hwfF hm1' hwwF (by simp) (by decide) (by decide)
          (by decide) (by rw [hd3]; exact hft)) hft5 (fun _ _ h ↦ absurd h List.not_mem_nil) hwF
        hlvF fun _ hm ↦ hon3.pcIs_dx hm hdxF).mono
        fun st hf ↦ hErr' (fun ⟨_, _, _, h, _⟩ ↦ by rw [hhb] at h; cases h) st
          (post_of_fault hon hon2 hstep2 kl2 ⟨rfl, rfl⟩ hf hd3.symm hr3.symm hrun htf)
    all_goals
      have h' : (popErrC 2560).eval (c.env st2.data (hintEx hp i) [5] 0) = false := hn3
      rw [hc] at h'
      simp at h'
      exact absurd h' hftn
  · -- `Ok k`: `run_at(k, lo, len)`, then the pop.
    refine after (x' := y)
      (fun _ m' ↦ WordAt m'.dmem (c.slot 2560) 4 (2 ^ 32 - 1) ∧
        WordAt m'.dmem (c.slot 2560 + 4#64) 4 kk)
      (fun st2 hpc2 σ' hm' tb' hon2 hstep2 hret kl2 hsv ↦ ?_)
      (fun m' hq ↦ by rw [hhb] at hq; exact hq)
    obtain ⟨hm2, hwf2, hLo2, hLen2, hrbx2⟩ := common st2 σ' hm' tb' hon2 hstep2 hsv
    obtain ⟨hniche, hk⟩ := hret
    have e4 : c.slot 2560 + 4#64 = c.slot 2564 := slot_add' c 2560 4
    rw [e4] at hk
    have hkl : kk < 2 ^ 32 := by have := lt_of_wordAt hk; simpa using this
    set env2 := c.env st2.data (hintEx hp i) [5] 0 with henv2
    have hc := popErrC_eval (env := env2) (oo := 2560) (E3.slot_load hniche)
    have hkk : env2.load 0 2572 4 = BitVec.ofNat 64 kk := E3.slot_load (o := 2564) hk
    have hB : (Sym.bin .add .W64 (.load 0 2572 4) (.load 5 8 4)).eval env2 =
        BitVec.ofNat 64 (kk + lo) := add_eval hkk hLo2
    have hrc : (SBool.cmp .ult .W64 (.bin .add .W64 (.bin .add .W64 (.load 0 2572 4)
        (.load 5 8 4)) (.load 5 12 4)) (.lit 268435457)).eval env2 =
        decide (kk + lo + len < 268435457) := ult_lit_eval (add_eval hB hLen2) (by omega) (by decide)
    have hrunE : ∀ {r : Except Fault (Mem GPow × ProverAsm.Model.Execute.Run)},
        (if kk + lo + len ≤ maxCells then
          match popStream s.r.streams sid len with
          | .error e => .error e
          | .ok (vs, streams) => (putRun y (kk + lo) vs).map (·, { s.r with streams })
          else .error .outOfMemory) = r →
        runHint s.mem s.r (.witnessHeap name ptr lo len) sid = r := fun hr ↦ by
      rw [runHint_witnessHeap, if_pos_eq' hlt, hhb, ← hr]
      rfl
    refine walk_then hpl h652 hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
      ⟨fun st3 ⟨_, ⟨hn3, _⟩, _⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hg3, _, _⟩, hpc3⟩ ↦ ?_,
        fun st3 ⟨hm3, ⟨hg3, _, _⟩, hpc3⟩ ↦ ?_, trivial⟩
    · have h' : (popErrC 2560).eval env2 = true := hn3
      rw [hc] at h'
      exact absurd h' Bool.false_ne_true
    · -- `671`: the run within `MAX_CELLS`; the pop.
      have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.bin .add .W64 (.load 0 2572 4)
          (.load 5 8 4)) (.load 5 12 4)) (.lit 268435457)).eval env2 = true := hg3
      rw [hrc] at h'
      have hle : kk + lo + len ≤ maxCells := by
        have := of_decide_eq_true h'; unfold maxCells; omega
      obtain ⟨hd3, -, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hm1L hrsp1L
      have hstep3 := Step.trans hon hon2 hstep2 (quiet hon2 hd3)
      have kl3 : KeepsLocals c true m st3.data := fun p hp ↦ by rw [hd3]; exact kl2 p hp
      have hrbx3 : reg st3.data .rbx = reg m .rbx := (hm3.regs .rbx _ hrbxL).trans hrbx2
      have hr143 : reg st3.data .r14 = reg m .r14 :=
        ((hm3.regs .r14 _ hr14L).trans ((eval_ptr (rfl : env2.regions[5]? = some (hintAt hp i, 40)) 0).trans
          (BitVec.add_zero _))).trans H.r14.symm
      have hrbp3 : reg st3.data .rbp = c.ma := (hm3.regs .rbp _ hrbpL).trans ((eval_ptr
        (c.env_base_fixed st2.data _ [5] _ (j := 2) rfl) 0).trans (BitVec.add_zero _))
      have hr153 : reg st3.data .r15 = BitVec.ofNat 64 (kk + lo) := (hm3.regs .r15 _ hr15L).trans hB
      exact hPop kk y { s with σ := σ', mem := y, hm := hm', tb := tb' } st3 hlt hhb hle rfl ⟨rfl, rfl⟩ ⟨hpc3, hon3, hstep3, kl3, ⟨rfl, rfl, rfl, rfl⟩, hrbx3, hr143, hrbp3, hr153⟩
    · -- `661`: the run past `MAX_CELLS`.
      have h' : (SBool.cmp .ult .W64 (.bin .add .W64 (.bin .add .W64 (.load 0 2572 4)
          (.load 5 8 4)) (.load 5 12 4)) (.lit 268435457)).eval env2 = false := hg3
      rw [hrc] at h'
      have hgt : maxCells < kk + lo + len := by
        have := of_decide_eq_false h'; unfold maxCells; omega
      obtain ⟨hd3, hr3, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hm1L hrsp1L
      obtain ⟨hmemE, hrdiE, hrcxE, hrsiE, hrspE, hwwE, hffE, hdxE⟩ := hErr2_leaf
      obtain ⟨hcopy, hwwR, hrspR⟩ := hErr2Ret_leaf
      refine (oom_exit hpl hE hbaby hErr2 ⟨hmemE, hrdiE, hrcxE, hrsiE, hrspE, hwwE, hffE, hdxE⟩ hErr2Ret
        ⟨hcopy, hwwR, hrspR⟩ hon3 hpc3 (by
          show (c.env st3.data [] [] _).load 0 48 8 = _
          rw [E3.slot_load (o := 40) (hprog hon3)]
          simp)).mono fun st hf ↦ hErr' (fun ⟨_, _, _, h, h'⟩ ↦ by rw [hhb] at h; cases h; omega) st <|
        post_of_fault hon hon2 hstep2 kl2 ⟨rfl, rfl⟩ hf hd3.symm hr3.symm (f := .outOfMemory)
          (hrunE (by simp only [show ¬ (kk + lo + len ≤ maxCells) by omega, ↓reduceIte]))

/-- **`WitnessHeap`'s handler** (`RHint`'s tag `7`), given the callees' contracts. -/
theorem hintOk_witnessHeap {K : MemWalkKit} {rt : Runtime} {S : Nat}
    (hG : MemGrowSpec rt S) (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S)
    (hE : ExecErrorNewAllocSpec rt S) (hH : MemHeapBaseSpec rt S)
    (hpop : Spec (Kraken.Labels.label! SegWalk.popLabel) Pop.PopPre Pop.PopPost)
    (hPS : Pop.popFrame ≤ S) (hfail : SegWalk.PopFailHoleOk rt S) : HintOk K rt S 7 := by
  intro k hpl c s L i n hp sp h sid m hK hrt hS ht H
  subst hK hrt hS
  obtain ⟨name, ptr, lo, len, rfl⟩ : ∃ name ptr lo len, h = .witnessHeap name ptr lo len := by
    cases h <;> simp [hintTag] at ht
    exact ⟨_, _, _, _, rfl⟩
  have hF : witnessHeapFields m.dmem (hintAt hp i) ptr lo len := H.hint.1
  refine heap_to hpl hE hH H (fun st h ↦ .inr h) (fun _ st h ↦ h) fun kk y s1 st0 hlt hhb hle hy ⟨hr, _⟩ h0 ↦ ?_
  have hrun : runHint s.mem s.r (.witnessHeap name ptr lo len) sid = match popStream s.r.streams sid len with
      | .error e => .error e
      | .ok (vs, streams) => (putRun y (kk + lo) vs).map (·, { s.r with streams }) := by
    rw [runHint_witnessHeap, if_pos_eq' hlt, hhb]
    simp only [hle, ↓reduceIte]
    rfl
  cases hps : popStream s.r.streams sid len with
  | error f =>
    exact pop_fail hpl hE hfail popH poppedH faultH (by decide) (by decide) (by decide) (by decide) H h0 hF.2.2 (by rw [hr]; exact H.sidIn rfl)
      (by rw [hr]; exact hps) (by rw [hrun, hps])
  | ok p =>
    obtain ⟨vs, streams'⟩ := p
    exact pop_run hpl hG hC hSp hpop hPS popH poppedH loopH (by decide) (by decide) (by decide) H h0 hF.2.2 hle (by rw [hr]; exact hps)
      (by rw [hrun, hps, hy, hr])

#guard_axioms hintOk_witnessHeap

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Witness
