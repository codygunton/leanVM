module

public import ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose.Bits

/-!
# `walk::<Mem>`'s `BitDecompose` handler (x86-64): a heap run's `bits_base`

From `GotBits` at 1734 (`bits = Heap ptr`, RDX `ptr`): `w1734` tests `cell_at(fp, ptr)` (past
`MAX_CELLS`: 7096, `oom_exit`) and calls `heap_base::<Mem>(144(%rsp), m, fp + ptr, what)`
(`MemHeapBaseSpec`, back at 1743); `wHeap` reads its result: an error's tag (7551,
`heapErr_exit`), or `Ok k` and `run_at(k, 0, nbits)`'s check (7096, or the loop's start 2100 with
the `Mem` `heap_base` left). `heap_step`: `BitsOut`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose

open ProverX64V3Clmul.Runtime (AllocAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec u32Arg)
open ProverAsm.Model.Execute (RHint Mem Fault maxCells heapBase)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)
open LeanVM.Prover (Exec.BitsDest)
open ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs (add_eval ult_lit_eval)
open ProverX64V3Clmul.Execute.WalkMem.E2.BitsBase (MemHeapBaseSpec heapBaseLabel heapMem
  heapErr_exit)

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- `heap_base`'s result is not the niche: its tag (`u32` at slot `144`) is not `u32::MAX`. -/
theorem errTagC_eval {t : Nat} (h : env.load 0 152 4 = BitVec.ofNat 64 t) (ht : t < 2 ^ 32) :
    ((SBool.cmp .eq .W32 (.load 0 152 4) (.lit 18446744073709551615)).not).eval env =
      !decide (t = 2 ^ 32 - 1) := by
  show (!CmpOp.apply .eq .W32 (env.load 0 152 4) (BitVec.ofNat 64 18446744073709551615)) = _
  rw [h]
  congr 1
  simp only [CmpOp.apply, low, Width.bits]
  by_cases he : t = 2 ^ 32 - 1
  · subst he; decide
  · rw [decide_eq_false he, beq_eq_false_iff_ne]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    omega

end

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

omit [Host] in
/-- A local's byte misses slot `144`'s `48` bytes (`heap_base`'s result). -/
theorem local_off144 (hnw : NoWrap (c.R - 8#64) frameBytes) {p : BitVec 64}
    (hp : slotBytes c p ∨ iterBytes c p ∨ (true ∧ hintLoopBytes c p)) :
    ¬ InRange (c.slot 144) 48 p := fun h' ↦ by
  obtain ⟨r, hr, h1, h2⟩ := local_range hnw hp
  have b := slot_range hnw (o := 144) (n := 48) (by decide) (by decide) h'
  have hoff : ∀ r ∈ localRanges true, r.1 + r.2 ≤ 152 ∨ 200 ≤ r.1 := by decide
  have := hoff r hr
  omega

/-- **A heap run**: from `GotBits` of `.heap ptr` at 1734, `BitsOut`. -/
theorem heap_step (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hH : MemHeapBaseSpec c.rt c.S) (hbaby : BabyBlocksPos) {value : Nat} {bits : Exec.BitsDest}
    {nbits : Nat} (H : HintPre c s L i n hp sp (.bitDecompose value bits nbits) sid m) {v : E}
    {ptr : Nat} (hbits : bits = .heap ptr) {st0 : MachineState}
    (hG : GotBits c k s L m (hintAt hp i) bits nbits v st0) :
    Eventually (step1 Host.exe) (BitsOut c k s L m v bits nbits) st0 := by
  obtain ⟨hon, kl, hstep, h112, h120, h96, hrbx, hpcs⟩ := hG
  subst hbits
  obtain ⟨ptr', hb', hpc, hrdx, hrbp, hr14⟩ : ∃ ptr', Exec.BitsDest.heap ptr = .heap ptr' ∧
      st0.pc = Host.addrOf (k + 1734) ∧ reg st0.data .rdx = BitVec.ofNat 64 ptr' ∧
      reg st0.data .rbp = c.ma ∧ reg st0.data .r14 = hintAt hp i := by
    rcases hpcs with ⟨off, hb', -⟩ | h
    · cases hb'
    · exact h
  cases hb'
  have hF : bitDecomposeFields m.dmem (hintAt hp i) value (.heap ptr) nbits := H.hint.1
  have hnw := hon.frame_noWrap
  have Hh := H.on.held
  have hfpLt : s.r.fp < 2 ^ 32 := by have := lt_of_wordAt Hh.fp; simpa using this
  have hnLt : nbits < 2 ^ 32 := by have := lt_of_wordAt hF.2.1; simpa using this
  have hpLt : ptr < 2 ^ 32 := by have := lt_of_wordAt hF.2.2.2; simpa [bitsOff] using this
  have hprog : ∀ {s' : LS} {d : MachineData}, On c s' L d →
      WordAt d.dmem (c.slot 40) 8 c.ph.program.toNat :=
    fun h ↦ h.slots.1 (40, 8, c.ph.program.toNat)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  -- The hint's bytes, the plan's reads, kept by every step.
  have hintKept : ∀ {s' : LS} {L' : Nat} {d : MachineData}, Step c s s' [] m d → On c s' L' d →
      ∀ j < 40, d.dmem.get? (hintAt hp i + BitVec.ofNat 64 j) =
        m.dmem.get? (hintAt hp i + BitVec.ofNat 64 j) :=
    fun hst hon' j hj ↦ hst.reads_kept H.on hon' (H.hintReads.2 j hj)
  have hintOk : ∀ {s' : LS} {L' : Nat} {d : MachineData}, Step c s s' [] m d → On c s' L' d →
      ∀ e ∈ hintEx hp i, (Mapped d.dmem e.1 e.2 ∧ NoWrap e.1 e.2) ∧
        ∀ r ∈ c.fixedRegs, Apart e.1 e.2 r.1 r.2 := by
    intro s' L' d hst hon' e he
    rw [hintEx, List.mem_singleton] at he
    subst he
    refine ⟨⟨fun j hj ↦ ?_, H.hintReads.1⟩, H.hint_apart⟩
    rw [hintKept hst hon' j hj]
    exact H.hintMapped j hj
  -- `fp` (slot `48`), kept since the entry.
  have hfp0 : WordAt st0.data.dmem (c.slot 48) 8 s.r.fp := (IterLocals.keep H.iter kl).2.2.2.2.1
  -- `w1734`: `cell_at`'s check, then the call.
  set env1 := c.env st0.data (hintEx hp i) [5] (Host.addrOf (k + 1743)).toBitVec with henv1
  have hb15 : env1.regions[5]? = some (hintAt hp i, 40) := rfl
  have hb10 : env1.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hwf1 : env1.WFRo := hon.env_wf_ro (hintOk hstep hon)
    (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp)
  have hm1 : Match env1 sEnt st0.data := by
    refine hon.handler_match (regs := [(.r14, .ptr 5 0), (.rbp, .ptr 2 0)]) (ws := []) (al := [])
      (labs := []) (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
    intro p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact hr14.trans ((eval_ptr hb15 0).trans (BitVec.add_zero _)).symm
    · exact hrbp.trans ((eval_ptr (c.env_base_fixed st0.data _ [5] _ (j := 2) rfl) 0).trans
        (BitVec.add_zero _)).symm
  have hcellE : (Sym.bin .add .W64 (.load 0 56 8) (.reg .rdx)).eval env1 =
      BitVec.ofNat 64 (s.r.fp + ptr) := add_eval (E3.slot_load hfp0) hrdx
  have hcellC := ult_lit_eval (l := 268435456) hcellE (by omega) (by decide)
  obtain ⟨hmemA, hrspA, hwwB, hffB, hrspB, hrdiB, hrsiB, hrdxB, hrbxB, hr14B⟩ := w1734_leaf
  refine walk_then hpl w1734 hwf1 ⟨trivial, rfl, trivial⟩ hpc hm1
    ⟨fun st1 ⟨hmA, ⟨hcA, _⟩, hpcA⟩ ↦ ?_, fun st1 ⟨hmB, ⟨hcB, _⟩, hpcB⟩ ↦ ?_, trivial⟩
  · -- The cell past `MAX_CELLS`.
    obtain ⟨hd1, hr1, -, hon1⟩ := hon.leaf_quiet hwf1 hmA hmemA hrspA
    have hge : maxCells ≤ s.r.fp + ptr := by
      have h' : (!(SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 56 8) (.reg .rdx))
        (.lit 268435456)).eval env1) = true := hcA
      rw [hcellC] at h'
      have := of_decide_eq_false ((Bool.not_eq_true' _).mp h')
      unfold maxCells; omega
    exact (BitsBase.oom_exit hpl hS hbaby hon1 hpcA (hprog hon1)).mono fun st hf ↦
      .inr (.inl ⟨_, bitsBase_heap_ge _ _ hge,
        EndAt.of_fault H.on hon hstep kl ⟨rfl, rfl⟩ hf hd1.symm hr1.symm⟩)
  · -- The call of `heap_base::<Mem>`.
    have hlt : s.r.fp + ptr < maxCells := by
      have h' : (!(SBool.cmp .ult .W64 (.bin .add .W64 (.load 0 56 8) (.reg .rdx))
        (.lit 268435456)).eval env1) = false := hcB
      rw [hcellC] at h'
      have := of_decide_eq_true ((Bool.not_eq_false' _).mp h')
      unfold maxCells; omega
    have hrsp1 : rspOf st1.data = c.R - 8#64 := by
      show st1.data.regs.get64 .rsp = _
      rw [hmB.regs .rsp _ hrspB]
      have := eval_ptr hb10 0
      simpa using this
    have hrdi1 : reg st1.data .rdi = c.slot 144 := by
      rw [show reg st1.data .rdi = _ from hmB.regs .rdi _ hrdiB, ← slot_eq c 144]
      exact eval_ptr hb10 152
    have hrsi1 : reg st1.data .rsi = c.ma := by
      rw [show reg st1.data .rsi = _ from hmB.regs .rsi _ hrsiB]
      exact (eval_ptr (c.env_base_fixed st0.data _ [5] _ (j := 2) rfl) 0).trans (BitVec.add_zero _)
    have hu32 : u32Arg st1.data .rdx = s.r.fp + ptr := by
      unfold u32Arg
      rw [show reg st1.data .rdx = _ from hmB.regs .rdx _ hrdxB, hcellE, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat]
      unfold maxCells at hlt
      omega
    obtain ⟨hk1, hs1, hW1, -⟩ := hon.leafW hwf1 hmB hwwB hffB
    have hout := hon.outArgs (o := 144) (n := 48) hrsp1 hk1 hs1 (fun p hp ↦ (hW1 p hp).2.1)
      (by decide) (by decide)
    have hWc : ∀ p, InRange (c.slot 144) 48 p →
        InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p := fun p hp ↦ by
      have b := slot_range hnw (o := 144) (n := 48) (by decide) (by decide) hp
      exact hon.range_free (lo := 152) (hi := 200) (by decide) ⟨by omega, by omega⟩
    have hstop : ∀ st, AllocAbort st → Eventually (step1 Host.exe) (BitsOut c k s L m v (.heap ptr) nbits) st :=
      fun st h ↦ .done _ (.inr (.inr h))
    have hr14' : reg st1.data .r14 = hintAt hp i := by
      rw [show reg st1.data .r14 = _ from hmB.regs .r14 _ hr14B]
      exact (eval_ptr hb15 0).trans (BitVec.add_zero _)
    have hrbx' : reg st1.data .rbx = BitVec.ofNat 64 nbits :=
      (hmB.regs .rbx _ hrbxB).trans hrbx
    -- After the call: the walk `wHeap` from 1743.
    have after : ∀ {x' : Mem GPow} (R : MemHdrs → MachineData → Prop),
        (∀ (st2 : MachineState), st2.pc = Host.addrOf (k + 1743) →
          ∀ (σ' : RtState) (hm' : MemHdrs) (tb' : Option Hints.GPowHdr),
          On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
          Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } [] st0.data st2.data →
          R hm' st2.data → KeepsLocals c true st0.data st1.data → SavedRegs st1.data st2.data →
          (∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 144) 48 p →
            st2.data.dmem.get? p = st1.data.dmem.get? p) →
          Eventually (step1 Host.exe) (BitsOut c k s L m v (.heap ptr) nbits) st2) →
        (∀ m', (match heapBase s.mem (s.r.fp + ptr) with
            | .ok (kk, x') => MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' (InRange (c.slot 144) 48) []
                (fun _ m' ↦ WordAt m'.dmem (c.slot 144) 4 (2 ^ 32 - 1) ∧
                  WordAt m'.dmem (c.slot 144 + 4#64) 4 kk) st1.data m'
            | .error e => MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb (heapMem s.mem (s.r.fp + ptr))
                (InRange (c.slot 144) 48) [] (fun _ m' ↦ ∃ ft, WordAt m'.dmem (c.slot 144) 4 ft ∧
                  ft ≠ 5 ∧ ft ≠ 2 ^ 32 - 1 ∧ ft = SegWalk.faultTag e) st1.data m') →
          MemCallPost c.rt c.S s.σ c.ma s.hm s.mem s.tb x' (InRange (c.slot 144) 48) [] R
            st1.data m') →
        Eventually (step1 Host.exe) (BitsOut c k s L m v (.heap ptr) nbits) st1 := by
      intro x' R cont hQ
      refine hon.memCall_leaf hwf1 hmB hrspB hwwB hffB hpcB ((hH s.σ s.hm s.mem s.tb).at _)
        (fun hP ↦ ⟨by rw [hrsi1]; exact hP, by rw [hrsi1, hrdi1]; exact hout,
          hon.unwrittenOk hrsp1 hk1 hs1 (fun p hp ↦ (hW1 p hp).2.1) (o := 144) (by decide) hrdi1⟩)
        (ret' := fun x'' eb hm' m' ↦ x'' = x' ∧ eb = [] ∧ R hm' m')
        (fun m' hq ↦ ⟨x', [], (hQ m' (by
          dsimp only at hq
          rw [hu32, hrsi1, hrdi1] at hq
          exact hq)).ret_mono fun _ _ hr ↦ ⟨rfl, rfl, hr⟩⟩)
        hWc hbaby hstop fun st2 hpc2 _ _ σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr _ ↦ by
          obtain ⟨rfl, rfl, hret⟩ := hret
          exact cont st2 hpc2 σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr
    -- What every return gives: the loop at `s2`, the word's slots, the hint, `wHeap`'s start.
    have hF' : ∀ {o : Nat}, o + 8 ≤ 144 → ∀ p, InRange (c.slot o) 8 p →
        InRange c.R walkFrame p ∧ ¬ InRange (c.slot 144) 48 p := fun ho p hp ↦ by
      have hF : frameBytes = 2696 := rfl
      refine ⟨E3.slot_above hnw (by omega) (by decide) hp, fun h' ↦ ?_⟩
      have a := slot_range hnw (o := _) (n := 8) (by omega) (by decide) hp
      have b := slot_range hnw (o := 144) (n := 48) (by decide) (by decide) h'
      omega
    have k1 : ∀ {o w : Nat}, o + 8 ≤ 144 → WordAt st0.data.dmem (c.slot o) 8 w →
        WordAt st1.data.dmem (c.slot o) 8 w := fun ho hw ↦
      hon.slot_kept hwf1 hmB hwwB (by simp) (by have hF : frameBytes = 2696 := rfl; omega)
        (by decide) (by simp) hw
    have common : ∀ {x' : Mem GPow} (st2 : MachineState) (σ' : RtState) (hm' : MemHdrs)
        (tb' : Option Hints.GPowHdr),
        On c { s with σ := σ', mem := x', hm := hm', tb := tb' } L st2.data →
        Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } [] st0.data st2.data →
        KeepsLocals c true st0.data st1.data → SavedRegs st1.data st2.data →
        (∀ p, InRange c.R walkFrame p → ¬ InRange (c.slot 144) 48 p →
          st2.data.dmem.get? p = st1.data.dmem.get? p) →
        Step c s { s with σ := σ', mem := x', hm := hm', tb := tb' } [] m st2.data ∧
          KeepsLocals c true m st2.data ∧
          WordAt st2.data.dmem (c.slot 112) 8 v.c0.lane.toNat ∧
          WordAt st2.data.dmem (c.slot 120) 8 v.c1.lane.toNat ∧
          WordAt st2.data.dmem (c.slot 96) 8 v.c2.lane.toNat ∧
          Match (c.env st2.data (hintEx hp i) [5] 0) sHint st2.data ∧
          (c.env st2.data (hintEx hp i) [5] 0).WFRo ∧
          (c.env st2.data (hintEx hp i) [5] 0).load 5 8 4 = BitVec.ofNat 64 nbits ∧
          reg st2.data .rbx = BitVec.ofNat 64 nbits := by
      intro x' st2 σ' hm' tb' hon2 hstep2 hkeep hsv hfr
      have hst2 := Step.trans H.on hon hstep hstep2
      have k2 : ∀ {o w : Nat}, o + 8 ≤ 144 → WordAt st0.data.dmem (c.slot o) 8 w →
          WordAt st2.data.dmem (c.slot o) 8 w := fun ho hw ↦
        wordAt_keep (k1 ho hw) fun p hp ↦ hfr p (hF' ho p hp).1 (hF' ho p hp).2
      have hb25 : (c.env st2.data (hintEx hp i) [5] 0).regions[5]? = some (hintAt hp i, 40) := rfl
      refine ⟨hst2, kl.trans (hkeep.trans fun p hp ↦ hfr p (E3.local_above hnw hp)
          (local_off144 hnw hp)), k2 (by decide) h112, k2 (by decide) h120, k2 (by decide) h96,
        ?_, hon2.env_wf_ro (hintOk hst2 hon2) (fun j hj ↦ by simp [hintEx] at hj; subst hj; simp),
        load_of_wordAt (Env.base_eq hb25)
          (wordAt_keep_hint hF.2.1 (by decide) (hintKept hst2 hon2)),
        (hsv.1 .rbx rfl).trans hrbx'⟩
      refine hon2.handler_match (regs := [(.r14, .ptr 5 0)]) (ws := []) (al := []) (labs := [])
        (bd := []) (by simp) (by simp) ?_ (by simp) (by simp)
      intro p hp'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      exact ((hsv.1 .r14 rfl).trans hr14').trans ((eval_ptr hb25 0).trans (BitVec.add_zero _)).symm
    obtain ⟨hm7551, hrsp7551, hrax7551, hm7096, hrsp7096, hm2100, hrsp2100, hrbx2100, hrdx2100⟩ :=
      wHeap_leaf
    have hslot148 : c.slot 144 + 4#64 = c.slot 148 := by
      unfold Ctx.slot; rw [BitVec.add_assoc]; rfl
    rcases hhb : heapBase s.mem (s.r.fp + ptr) with e | ⟨kk, y⟩
    · -- `heap_base` failed: its tag, then the error exit.
      have hbb : ProverAsm.Model.Execute.bitsBase s.mem s.r.fp (.heap ptr) nbits = .error e := by
        rw [bitsBase_heap_lt _ _ hlt, hhb]
      refine after (x' := heapMem s.mem (s.r.fp + ptr))
        (fun _ m' ↦ ∃ ft, WordAt m'.dmem (c.slot 144) 4 ft ∧ ft ≠ 5 ∧ ft ≠ 2 ^ 32 - 1 ∧
          ft = SegWalk.faultTag e)
        (fun st2 hpc2 σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr ↦ ?_)
        (fun m' hq ↦ by rw [hhb] at hq; exact hq)
      obtain ⟨hst2, kl2, -, -, -, hm2, hwf2, -, -⟩ := common st2 σ' hm' tb' hon2 hstep2 hkeep hsv hfr
      obtain ⟨ft, hft, hft5, hftn, htf⟩ := hret
      have hftl : ft < 2 ^ 32 := by have := lt_of_wordAt hft; simpa using this
      have htag : (c.env st2.data (hintEx hp i) [5] 0).load 0 152 4 = BitVec.ofNat 64 ft :=
        E3.slot_load (o := 144) hft
      have hc := errTagC_eval htag hftl
      refine walk_then hpl wHeap hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
        ⟨fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, fun st3 ⟨_, ⟨_, hn3, _⟩, _⟩ ↦ ?_,
          fun st3 ⟨_, ⟨_, hn3, _⟩, _⟩ ↦ ?_, trivial⟩
      · obtain ⟨hd3, hr3, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hm7551 hrsp7551
        have hrax : (reg st3.data .rax).toNat % 2 ^ 32 = ft := by
          rw [show reg st3.data .rax = _ from hm3.regs .rax _ hrax7551]
          show ((c.env st2.data (hintEx hp i) [5] 0).load 0 152 4).toNat % 2 ^ 32 = ft
          rw [htag, E1.toNat_ofNat_lt (by omega)]
          omega
        exact (heapErr_exit hpl hS hbaby hon3 hpc3 hrax hft5 (hprog hon3)).mono fun st hf ↦
          .inr (.inl ⟨e, hbb, EndAt.of_fault H.on hon2 hst2 kl2 ⟨rfl, rfl⟩ hf hd3.symm hr3.symm htf⟩)
      all_goals
        have h' : ((SBool.cmp .eq .W32 (.load 0 152 4) (.lit 18446744073709551615)).not).eval
          (c.env st2.data (hintEx hp i) [5] 0) = false := hn3
        rw [hc] at h'
        simp at h'
        exact absurd h' hftn
    · -- `Ok k`: `run_at(k, 0, nbits)`.
      refine after (x' := y)
        (fun _ m' ↦ WordAt m'.dmem (c.slot 144) 4 (2 ^ 32 - 1) ∧
          WordAt m'.dmem (c.slot 144 + 4#64) 4 kk)
        (fun st2 hpc2 σ' hm' tb' hon2 hstep2 hret hkeep hsv hfr ↦ ?_)
        (fun m' hq ↦ by rw [hhb] at hq; exact hq)
      obtain ⟨hst2, kl2, l112, l120, l96, hm2, hwf2, hnb, hrbx2⟩ :=
        common st2 σ' hm' tb' hon2 hstep2 hkeep hsv hfr
      obtain ⟨hniche, hk⟩ := hret
      rw [hslot148] at hk
      have hkl : kk < 2 ^ 32 := by have := lt_of_wordAt hk; simpa using this
      set env2 := c.env st2.data (hintEx hp i) [5] 0 with henv2
      have htag : env2.load 0 152 4 = BitVec.ofNat 64 (2 ^ 32 - 1) := E3.slot_load (o := 144) hniche
      have hc := errTagC_eval htag (by decide)
      have hkk : env2.load 0 156 4 = BitVec.ofNat 64 kk := E3.slot_load (o := 148) hk
      have hg := gtC_eval (add_eval (e1 := .load 0 156 4) (e2 := .reg .rbx) hkk hrbx2)
        (by omega)
      -- From `st2` to a leaf that wrote nothing: still a step.
      have quiet : ∀ st3 : MachineState, st3.data.dmem = st2.data.dmem →
          Step c s { s with σ := σ', mem := y, hm := hm', tb := tb' } [] m st3.data ∧
            KeepsLocals c true m st3.data := fun st3 hd3 ↦
        ⟨Step.trans H.on hon2 hst2 (Step.of_fixed hon2 (fun p hp ↦ by rw [hd3]; exact hp)
          (W := fun _ ↦ False) (fun p _ ↦ by rw [hd3]) (fun _ hp ↦ hp.elim)),
          fun p hp ↦ by rw [hd3]; exact kl2 p hp⟩
      refine walk_then hpl wHeap hwf2 ⟨trivial, trivial, trivial, trivial⟩ hpc2 hm2
        ⟨fun st3 ⟨_, ⟨hn3, _⟩, _⟩ ↦ ?_, fun st3 ⟨hm3, ⟨hg3, _, _⟩, hpc3⟩ ↦ ?_,
          fun st3 ⟨hm3, ⟨hg3, _, _⟩, hpc3⟩ ↦ ?_, trivial⟩
      · have h' : ((SBool.cmp .eq .W32 (.load 0 152 4) (.lit 18446744073709551615)).not).eval
          env2 = true := hn3
        rw [hc] at h'
        simp at h'
      · obtain ⟨hd3, hr3, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hm7096 hrsp7096
        have h' : (gtC (.bin .add .W64 (.load 0 156 4) (.reg .rbx))).eval env2 = true := hg3
        rw [hg] at h'
        have hgt : maxCells < kk + nbits := of_decide_eq_true h'
        have hbb : ProverAsm.Model.Execute.bitsBase s.mem s.r.fp (.heap ptr) nbits =
            .error .outOfMemory := by
          rw [bitsBase_heap_lt _ _ hlt, hhb]
          simp only [show ¬ kk + nbits ≤ maxCells by omega, ↓reduceIte]
        exact (BitsBase.oom_exit hpl hS hbaby hon3 hpc3 (hprog hon3)).mono fun st hf ↦
          .inr (.inl ⟨_, hbb, EndAt.of_fault H.on hon2 hst2 kl2 ⟨rfl, rfl⟩ hf hd3.symm hr3.symm⟩)
      · obtain ⟨hd3, -, -, hon3⟩ := hon2.leaf_quiet hwf2 hm3 hm2100 hrsp2100
        have h' : (gtC (.bin .add .W64 (.load 0 156 4) (.reg .rbx))).eval env2 = false := hg3
        rw [hg] at h'
        have hle : kk + nbits ≤ maxCells := Nat.le_of_not_lt (of_decide_eq_false h')
        have hbb : ProverAsm.Model.Execute.bitsBase s.mem s.r.fp (.heap ptr) nbits =
            .ok (kk, y) := by
          rw [bitsBase_heap_lt _ _ hlt, hhb]
          simp only [hle, ↓reduceIte]
        obtain ⟨hst3, kl3⟩ := quiet st3 hd3
        exact .done _ (.inl ⟨kk, y, hbb, hpc3, _, hon3, hst3, kl3, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩,
          hd3 ▸ l112, hd3 ▸ l120, hd3 ▸ l96, (hm3.regs .rbx _ hrbx2100).trans hnb,
          (hm3.regs .rdx _ hrdx2100).trans hkk⟩)


#guard_axioms heap_step

end

end ProverX64V3Clmul.Execute.WalkMem.E2.BitDecompose
