module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Body

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the three reads

Each read is `On.read_cell` (the ensure, the store, `grow_one`, the push; `ReadWalks`) then the
word's `K` test (`k_branch`, its `NotInK` error the model's `runOp_jump_errC`, `_errD`, `_errF`):

- `read_c`: from the reads' entry (3806, `ReadSt`) to `d`'s ensure (3854, `AtD`);
- `read_d`: from `AtD` to `f`'s ensure (3901, `AtF`);
- `read_f`: from `AtF` to the chunk test (3949, `AtRow`).

The frame words the cuts carry (the pc's `u32`, the step and bytecode counts, `af`, the earlier
reads' spills) are off each read's spills (`word_through`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (reg_kept reg_ma)
open ProverAsm.Model.Execute (Op maxCells Mem)
open ProverX64V3Clmul.Runtime (FailStop)

/-- A register or a pair in one of the reads' literal lists. -/
local macro "mem_tac" : tactic =>
  `(tactic| first | simp | simp [keepC] | simp [keepD] | simp [rsC] | simp [rsD] | simp [rsF])

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData}

/-- **`c`'s read**, to `R`: the next cut, a stop of the read, or the block of its `NotInK` fault (7359), where the word is not in `K`. -/
theorem read_c_to {R : MachineState → Prop} (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {oc od of : Nat} (hpre : OpPre c s0 L (.jump oc od of) m0) {m : MachineData}
    (hR : ReadSt c s0 L m0 oc od of m)
    (hstop : ∀ st, FailStop ((∃ f, ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (.jump oc od of) = .error f) ∧ c.Wide) st → R st)
    (bad : ∀ (st : MachineState) (s : LS), st.pc = Host.addrOf (k + 7359) → On c s L st.data → Step c s0 s [] m0 st.data → KeepsSlots c m0 st.data →
      (∀ n, WordAt m0.dmem (c.slot 1640) 8 n → WordAt st.data.dmem (c.slot 1640) 8 n) →
      ¬ InK (s0.mem.read (s0.r.fp + oc)).1 → Eventually (step1 Host.exe) R st)
    (cont : ∀ (st : MachineState) (s : LS), st.pc = Host.addrOf (k + 3854) →
      AtD c s0 L m0 oc od of s st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R
      ⟨m, Host.addrOf (k + 3806)⟩ := by
  have hon := hR.on
  have hnw := hon.frame_noWrap
  have h0 := hpre.on
  have hop : JOp c s0 oc od of := ⟨hR.lt, hpre.ins, hpre.cnt, hpre.readsFit⟩
  obtain ⟨hcA, -, -⟩ := hR.lt
  set a := s0.r.fp + oc with ha
  have ha32 : a < 2 ^ 32 := by unfold maxCells at hcA; omega
  have hcnt : (s0.mem.cells a).count + 1 < 2 ^ 32 :=
    count_lt hpre.cnt.1 (j := 0) (by have := hpre.cnt.2.1; omega) (by decide) hpre.cnt.2.2.2 a
  obtain ⟨h14, hbx, -⟩ := hR.regs
  have hsz := hpre.readsFit.lt (by decide)
  have haS : aC.eval (c.env m [] [] 0) = BitVec.ofNat 64 a := trunc_eval h14 ha32
  have hm0 : Match (c.env m [] [] 0) E2.putS0 m :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  -- The words the cuts carry, at the reads' entry.
  have w20 : WordAt m.dmem (c.slot 20) 4 s0.r.pc :=
    wordAt_keep hpre.iter.1 fun p hp ↦ hR.keeps p (.inr (.inl (.inl hp)))
  have w1232 : WordAt m.dmem (c.slot 1232) 8 s0.r.steps :=
    wordAt_keep hpre.iter.2.2.2.1 fun p hp ↦ hR.keeps p (.inr (.inl (.inr (.inr (.inr (.inl hp))))))
  have hk0 : KeepsSlots c m0 m := fun p hp ↦ hR.keeps p (.inl hp)
  -- The store leaves' facts.
  have store : ∀ lv : List Leaf, run code jt [3841, 3844, 3850, 8083] 3811 (E4.Deref.sCell .r15) = some lv →
      ∀ S, (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) →
      (∀ q ∈ [((.r12 : Reg64), (.load 6 16 8 : Sym)), (.r15, .load 6 8 8), (.rbx, .reg .rbx),
        (.r14, .reg .r14)], S.reg q.1 = some q.2) ∧
      (∀ w ∈ [((56 : Nat), (.load 6 24 4 : Sym)), (104, .load 6 0 8)], ∀ i < 8,
        findWrite 0 (w.1 + i) S.mem = some (w.2, i)) := by
    rintro lv hw S ⟨lf, hlf, rfl, hst⟩
    have hb := (rdC _ hw).2 lf hlf hst
    simp only [storeC, Bool.and_eq_true] at hb
    exact ⟨leafRegs_spec hb.1, leafSpills_spec hb.2⟩
  refine hon.read_cell hpl hg hgo hbaby ha32 hcnt hsz haS (r := .r15) (by decide) (rs := rsC)
    (by decide) wU1 hm0 wG1 wJ1 ensC wR1 (rdC _ wR1).1 (fun h hu ↦ E4.Deref.cntS_eval h hu)
    (fun h hu hv hv32 ↦ E4.Deref.maxS_eval h hu hv hv32) wO1 pushC.1 wP1 pushC.2 ?_
    (fun st h ↦ .done _ (hstop st h)) ?_
  · -- The push's slot: `ac`, R14 through the store and the ensure.
    intro hm' m1' S m1 m' ex ret hlS hmS hrs _ _ hk _
    have hsR := (store _ wR1 S hlS).1
    exact trunc_eval ((hk .r14 (by mem_tac)).trans ((reg_kept hmS (hsR (.r14, .reg .r14) (by mem_tac))).trans
      ((hrs .r14 (by mem_tac)).trans h14))) ha32
  intro st' s' hm' m1' m1 S hpc' hmem hr hks hes hrh hhk hon' hstep hkeep hlS hmS hloads hrs hfr
    hfr1 hkr hrm hfa
  obtain ⟨hsR, hsW⟩ := store _ wR1 S hlS
  obtain ⟨l0, l8, l16, l24⟩ := hloads
  set env1 := c.env m1' (E3.cellEx hm' a) [5] 0 with henv1
  have hb0 : env1.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  -- The word's upper lanes in R12 and R15; `ad` in RBX.
  have r12' : reg st'.data .r12 = BitVec.ofNat 64 (s0.mem.cells a).word.c2.lane.toNat :=
    (hkr .r12 (by mem_tac)).trans ((hmS.regs .r12 _ (hsR (.r12, .load 6 16 8) (by mem_tac))).trans l16)
  have r15' : reg st'.data .r15 = BitVec.ofNat 64 (s0.mem.cells a).word.c1.lane.toNat :=
    (hkr .r15 (by mem_tac)).trans ((hmS.regs .r15 _ (hsR (.r15, .load 6 8 8) (by mem_tac))).trans l8)
  have rbx' : reg st'.data .rbx = BitVec.ofNat 64 (s0.r.fp + od) :=
    (hkr .rbx (by mem_tac)).trans ((reg_kept hmS (hsR (.rbx, .reg .rbx) (by mem_tac))).trans
      ((hrs .rbx (by mem_tac)).trans hbx))
  -- The frame words.
  have v20 := word_through (o := 20) hb0 hnw (lim := limC) (by decide) (by decide) (by decide) w20
    hfr hfr1 hfa
  have v1232 := word_through (o := 1232) hb0 hnw (lim := limC) (by decide) (by decide) (by decide)
    w1232 hfr hfr1 hfa
  have v1264 := word_through (o := 1264) hb0 hnw (lim := limC) (by decide) (by decide) (by decide)
    hR.count hfr hfr1 hfa
  have v112 := word_through (o := 112) hb0 hnw (lim := limC) (by decide) (by decide) (by decide)
    hR.w112 hfr hfr1 hfa
  have vR : ∀ n, WordAt m0.dmem (c.slot 1640) 8 n → WordAt st'.data.dmem (c.slot 1640) 8 n := fun n hn ↦
    word_through (o := 1640) hb0 hnw (lim := limC) (by decide) (by decide) (by decide) (hR.rowsW n hn) hfr hfr1 hfa
  have v96 := spill_through hmS (o := 96) (by decide) (hsW (104, .load 6 0 8) (by mem_tac)) hnw hfa l0
    (s0.mem.cells a).word.c0.lane.toNat_lt
  have v48 := spill_through hmS (o := 48) (by decide) (hsW (56, .load 6 24 4) (by mem_tac)) hnw hfa
    l24 (by omega)
  -- The `K` test (3850).
  have hmK : Match (c.env st'.data [] [] 0) sMa st'.data := hon'.sMa_match (hrm .rdi (by mem_tac))
  have hzE : (SBool.cmp .eq .W64 (.bin .or .W64 (.reg .r12) (.reg .r15)) (.lit 0)).eval
      (c.env st'.data [] [] 0) = decide ((s0.mem.cells a).word.c2 = 0 ∧ (s0.mem.cells a).word.c1 = 0) :=
    orZero_eval (a := .reg .r12) (b := .reg .r15) r12' r15'
  obtain ⟨⟨k1m, k1r⟩, -, -⟩ := kLeaves
  have k1r' := leafRegs_spec k1r
  have hst' : Step c s0 s' [] m0 st'.data := Step.trans h0 hon hR.step hstep
  have hk' : KeepsSlots c m0 st'.data := fun p hp ↦ (hkeep p hp).trans (hk0 p hp)
  rw [show st' = ⟨st'.data, Host.addrOf (k + 3850)⟩ from by rw [← hpc']]
  refine k_branch hpl h0 hon' hst' hk' hmK wK1 ⟨k1m, k1r' (.rsp, .ptr 0 8) (by simp)⟩ (fun st1 hpc1 hc hd1 hon1 hst1 hk1 ↦ ?_) fun st1 hpc1 hc1 hm1 hon1 hd1 hst1 hk1 ↦ ?_
  · -- Not in `K`.
    have h1 := hc.1
    change (!(SBool.eval _ _)) = true at h1
    rw [hzE] at h1
    refine bad st1 s' hpc1 hon1 hst1 hk1 (fun n hn ↦ hd1 ▸ vR n hn) ?_
    rw [read_word]
    rintro ⟨e1, e2⟩
    simp [e1, e2] at h1
  · -- In `K`: `AtD`.
    have h1 := hc1.1
    change (!(SBool.eval _ _)) = false at h1
    rw [hzE] at h1
    have hkc : InK (s0.mem.read a).1 := by
      rw [read_word]
      have := of_decide_eq_true (by simpa using h1)
      exact ⟨this.2, this.1⟩
    refine cont st1 s' hpc1 ⟨⟨hon1, hst1, hk1, hd1 ▸ v20, hd1 ▸ v1232, hd1 ▸ v1264,
      ⟨hr, hks, hes, hrh, hhk⟩, fun n hn ↦ hd1 ▸ vR n hn⟩, hop, hmem, hkc, ?_, ?_,
      (reg_kept hm1 (k1r' (.rbx, .reg .rbx) (by mem_tac))).trans rbx',
      reg_ma hm1 (k1r' (.rdi, .ptr 2 0) (by mem_tac)), hd1 ▸ v112⟩
    · rw [read_word, hd1]; exact v96
    · rw [read_count, hd1]; exact v48

/-- **`c`'s read** (3806 to 3854): from `ReadSt`, `d`'s ensure (`AtD`), the error exit (`NotInK`)
or a stop. -/
theorem read_c (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hS : ExecErrorNewAllocSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {oc od of : Nat} (hpre : OpPre c s0 L (.jump oc od of) m0) {m : MachineData}
    (hR : ReadSt c s0 L m0 oc od of m)
    (cont : ∀ (st : MachineState) (s : LS), st.pc = Host.addrOf (k + 3854) →
      AtD c s0 L m0 oc od of s st.data →
      Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st) :
    Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0)
      ⟨m, Host.addrOf (k + 3806)⟩ :=
  read_c_to hpl hg hgo hbaby hpre hR (fun _ h ↦ .inr h) (fun _ _ hpc hon1 hst1 hk1 _ hn ↦ k_err hpl hS hbaby hpre.on wE1 (errCalls _ (by simp)) wE1r errRet1
    (runOp_jump_errC c.plan s0.ks s0.mem s0.r oc od of hR.lt.1 hR.lt.2.1 hR.lt.2.2 hn) hpc hon1 hst1 hk1) cont

/-- **`d`'s read**, to `R`: the next cut, a stop of the read, or the block of its `NotInK` fault (7375), where the word is not in `K`. -/
theorem read_d_to {R : MachineState → Prop} (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {oc od of : Nat} (h0 : On c s0 L m0) {s : LS} {m : MachineData}
    (hA : AtD c s0 L m0 oc od of s m)
    (hstop : ∀ st, FailStop ((∃ f, ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (.jump oc od of) = .error f) ∧ c.Wide) st → R st)
    (bad : ∀ (st : MachineState) (s : LS), st.pc = Host.addrOf (k + 7375) → On c s L st.data → Step c s0 s [] m0 st.data → KeepsSlots c m0 st.data →
      (∀ n, WordAt m0.dmem (c.slot 1640) 8 n → WordAt st.data.dmem (c.slot 1640) 8 n) →
      ¬ InK (readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).1 → Eventually (step1 Host.exe) R st)
    (cont : ∀ (st : MachineState) (s' : LS), st.pc = Host.addrOf (k + 3901) →
      AtF c s0 L m0 oc od of s' st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R
      ⟨m, Host.addrOf (k + 3854)⟩ := by
  have hon := hA.run.on
  have hnw := hon.frame_noWrap
  have hop := hA.op
  set a := s0.r.fp + od with ha
  have ha32 : a < 2 ^ 32 := by have := hop.lt.2.1; unfold maxCells at this; omega
  have hcnt : (s.mem.cells a).count + 1 < 2 ^ 32 := by
    rw [hA.mem]
    exact count_lt (hop.cnt.1.read _) (j := 1)
      (by have := Xor.counts_le_read hop.cnt.1 (s0.r.fp + oc); have := hop.cnt.2.1; omega) (by decide)
      hop.cnt.2.2.2 a
  have hsz : s.mem.unwrittenReads.size < 2 ^ 59 := by
    rw [hA.mem]
    exact (hop.reads.read _).lt (by decide)
  have haS : aD.eval (c.env m [] [] 0) = BitVec.ofNat 64 a := trunc_eval hA.rbx ha32
  have store : ∀ lv : List Leaf, run code jt [3888, 3891, 3897, 8083] 3857 (E4.Deref.sCell .r15) = some lv →
      ∀ S, (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) →
      (∀ q ∈ [((.rbp : Reg64), (.load 6 0 8 : Sym)), (.r12, .load 6 16 8), (.r15, .load 6 8 8),
        (.rbx, .reg .rbx)], S.reg q.1 = some q.2) ∧
      (∀ w ∈ [((456 : Nat), (.load 6 24 4 : Sym))], ∀ i < 8,
        findWrite 0 (w.1 + i) S.mem = some (w.2, i)) := by
    rintro lv hw S ⟨lf, hlf, rfl, hst⟩
    have hb := (rdD _ hw).2 lf hlf hst
    simp only [storeD, Bool.and_eq_true] at hb
    exact ⟨leafRegs_spec hb.1, leafSpills_spec hb.2⟩
  refine hon.read_cell hpl hg hgo hbaby ha32 hcnt hsz haS (r := .r15) (by decide) (rs := rsD)
    (by decide) wU2 (hon.sMa_match hA.rdi) wG2 wJ2 ensD wR2 (rdD _ wR2).1
    (fun h hu ↦ E4.Deref.cntS_eval h hu) (fun h hu hv hv32 ↦ E4.Deref.maxS_eval h hu hv hv32) wO2
    pushD.1 wP2 pushD.2 ?_ (fun st h ↦ .done _ (hstop st h)) ?_
  · -- The push's slot: `ad`, RBX through the store and the ensure.
    intro hm' m1' S m1 m' ex ret hlS hmS hrs _ _ hk _
    have hsR := (store _ wR2 S hlS).1
    exact trunc_eval ((hk .rbx (by mem_tac)).trans ((reg_kept hmS (hsR (.rbx, .reg .rbx)
      (by mem_tac))).trans ((hrs .rbx (by mem_tac)).trans hA.rbx))) ha32
  intro st' s' hm' m1' m1 S hpc' hmem hr hks hes hrh hhk hon' hstep hkeep hlS hmS hloads hrs hfr
    hfr1 hkr hrm hfa
  obtain ⟨hsR, hsW⟩ := store _ wR2 S hlS
  obtain ⟨l0, l8, l16, l24⟩ := hloads
  set env1 := c.env m1' (E3.cellEx hm' a) [5] 0 with henv1
  have hb0 : env1.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have rbp' : reg st'.data .rbp = BitVec.ofNat 64 (s.mem.cells a).word.c0.lane.toNat :=
    (hkr .rbp (by mem_tac)).trans ((hmS.regs .rbp _ (hsR (.rbp, .load 6 0 8) (by mem_tac))).trans l0)
  have r12' : reg st'.data .r12 = BitVec.ofNat 64 (s.mem.cells a).word.c2.lane.toNat :=
    (hkr .r12 (by mem_tac)).trans ((hmS.regs .r12 _ (hsR (.r12, .load 6 16 8) (by mem_tac))).trans l16)
  have r15' : reg st'.data .r15 = BitVec.ofNat 64 (s.mem.cells a).word.c1.lane.toNat :=
    (hkr .r15 (by mem_tac)).trans ((hmS.regs .r15 _ (hsR (.r15, .load 6 8 8) (by mem_tac))).trans l8)
  have thr : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      limD.all (fun q ↦ q.1 == 0 && (decide (o + 8 + n ≤ q.2.1) || decide (q.2.2 ≤ o + 8))) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v :=
    fun hle hn hd hW ↦ word_through hb0 hnw hle hn hd hW hfr hfr1 hfa
  have vR : ∀ n, WordAt m0.dmem (c.slot 1640) 8 n → WordAt st'.data.dmem (c.slot 1640) 8 n := fun n hn ↦
    thr (o := 1640) (by decide) (by decide) (by decide) (hA.run.rowsW n hn)
  have v20 := thr (o := 20) (by decide) (by decide) (by decide) hA.run.pc
  have v1232 := thr (o := 1232) (by decide) (by decide) (by decide) hA.run.steps
  have v1264 := thr (o := 1264) (by decide) (by decide) (by decide) hA.run.count
  have v112 := thr (o := 112) (by decide) (by decide) (by decide) hA.w112
  have v96 := thr (o := 96) (by decide) (by decide) (by decide) hA.c96
  have v48 := thr (o := 48) (by decide) (by decide) (by decide) hA.n48
  have v448 := spill_through hmS (o := 448) (by decide) (hsW (456, .load 6 24 4) (by mem_tac)) hnw hfa
    l24 (by omega)
  -- The `K` test (3897).
  have hmK : Match (c.env st'.data [] [] 0) sNone st'.data :=
    hon'.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hzE : (SBool.cmp .eq .W64 (.bin .or .W64 (.reg .r12) (.reg .r15)) (.lit 0)).eval
      (c.env st'.data [] [] 0) = decide ((s.mem.cells a).word.c2 = 0 ∧ (s.mem.cells a).word.c1 = 0) :=
    orZero_eval (a := .reg .r12) (b := .reg .r15) r12' r15'
  obtain ⟨-, ⟨k2m, k2r⟩, -⟩ := kLeaves
  have k2r' := leafRegs_spec k2r
  have hst' : Step c s0 s' [] m0 st'.data := Step.trans h0 hon hA.run.step hstep
  have hk' : KeepsSlots c m0 st'.data := fun p hp ↦ (hkeep p hp).trans (hA.run.keeps p hp)
  have hrd : (readD s0.mem (s0.r.fp + oc) a).1 = (s.mem.cells a).word := by
    show ((s0.mem.read (s0.r.fp + oc)).2.2.read a).1 = _
    rw [← hA.mem, read_word]
  rw [show st' = ⟨st'.data, Host.addrOf (k + 3897)⟩ from by rw [← hpc']]
  refine k_branch hpl h0 hon' hst' hk' hmK wK2 ⟨k2m, k2r' (.rsp, .ptr 0 8) (by simp)⟩ (fun st1 hpc1 hc hd1 hon1 hst1 hk1 ↦ ?_) fun st1 hpc1 hc1 hm1 hon1 hd1 hst1 hk1 ↦ ?_
  · -- Not in `K`.
    have h1 := hc.1
    change (!(SBool.eval _ _)) = true at h1
    rw [hzE] at h1
    refine bad st1 s' hpc1 hon1 hst1 hk1 (fun n hn ↦ hd1 ▸ vR n hn) ?_
    rw [hrd]
    rintro ⟨e1, e2⟩
    simp [e1, e2] at h1
  · -- In `K`: `AtF`.
    have h1 := hc1.1
    change (!(SBool.eval _ _)) = false at h1
    rw [hzE] at h1
    have hkd : InK (readD s0.mem (s0.r.fp + oc) a).1 := by
      rw [hrd]
      have := of_decide_eq_true (by simpa using h1)
      exact ⟨this.2, this.1⟩
    obtain ⟨sr, sks, ses, srh, shk⟩ := hA.run.same
    refine cont st1 s' hpc1 ⟨⟨hon1, hst1, hk1, hd1 ▸ v20, hd1 ▸ v1232, hd1 ▸ v1264,
      ⟨hr.trans sr, hks.trans sks, hes.trans ses, hrh.trans srh, hhk.trans shk⟩, fun n hn ↦ hd1 ▸ vR n hn⟩, hop,
      hmem.trans (by rw [hA.mem]), hA.kc, hkd, hd1 ▸ v96, hd1 ▸ v48, ?_, ?_, hd1 ▸ v112⟩
    · show WordAt _ _ _ ((s0.mem.read (s0.r.fp + oc)).2.2.read a).2.1
      rw [← hA.mem, read_count, hd1]; exact v448
    · rw [hrd]; exact (reg_kept hm1 (k2r' (.rbp, .reg .rbp) (by mem_tac))).trans rbp'

/-- **`d`'s read** (3854 to 3901): from `AtD`, `f`'s ensure (`AtF`), the error exit (`NotInK`) or
a stop. -/
theorem read_d (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hS : ExecErrorNewAllocSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {oc od of : Nat} (h0 : On c s0 L m0) {s : LS} {m : MachineData}
    (hA : AtD c s0 L m0 oc od of s m)
    (cont : ∀ (st : MachineState) (s' : LS), st.pc = Host.addrOf (k + 3901) →
      AtF c s0 L m0 oc od of s' st.data →
      Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st) :
    Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0)
      ⟨m, Host.addrOf (k + 3854)⟩ :=
  read_d_to hpl hg hgo hbaby h0 hA (fun _ h ↦ .inr h) (fun _ _ hpc hon1 hst1 hk1 _ hn ↦ k_err hpl hS hbaby h0 wE2 (errCalls _ (by simp)) wE2r errRet2
    (runOp_jump_errD c.plan s0.ks s0.mem s0.r oc od of hA.op.lt.1 hA.op.lt.2.1 hA.op.lt.2.2 hA.kc hn) hpc hon1 hst1 hk1) cont

/-- **`f`'s read**, to `R`: the next cut, a stop of the read, or the block of its `NotInK` fault (7470), where the word is not in `K`. -/
theorem read_f_to {R : MachineState → Prop} (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {oc od of : Nat} (h0 : On c s0 L m0) {s : LS} {m : MachineData}
    (hA : AtF c s0 L m0 oc od of s m)
    (hstop : ∀ st, FailStop ((∃ f, ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (.jump oc od of) = .error f) ∧ c.Wide) st → R st)
    (bad : ∀ (st : MachineState) (s : LS), st.pc = Host.addrOf (k + 7470) → On c s L st.data → Step c s0 s [] m0 st.data → KeepsSlots c m0 st.data →
      (∀ n, WordAt m0.dmem (c.slot 1640) 8 n → WordAt st.data.dmem (c.slot 1640) 8 n) →
      ¬ InK (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) (s0.r.fp + of)).1 → Eventually (step1 Host.exe) R st)
    (cont : ∀ (st : MachineState) (s' : LS), st.pc = Host.addrOf (k + 3949) →
      AtRow c s0 L m0 oc od of s' st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R
      ⟨m, Host.addrOf (k + 3901)⟩ := by
  have hon := hA.run.on
  have hnw := hon.frame_noWrap
  have hop := hA.op
  set a := s0.r.fp + of with ha
  have ha32 : a < 2 ^ 32 := by have := hop.lt.2.2; unfold maxCells at this; omega
  have hcnt : (s.mem.cells a).count + 1 < 2 ^ 32 := by
    rw [hA.mem]
    have h1 := hop.cnt.1.read (s0.r.fp + oc)
    exact count_lt (h1.read _) (j := 2)
      (by have := Xor.counts_le_read hop.cnt.1 (s0.r.fp + oc)
          have := Xor.counts_le_read h1 (s0.r.fp + od); have := hop.cnt.2.1; omega) (by decide)
      hop.cnt.2.2.2 a
  have w112' : WordAt m.dmem (c.slot 112) 4 a := by
    have := E3.wordAt_low (n := 4) (m := 4) hA.w112
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  have hsz : s.mem.unwrittenReads.size < 2 ^ 59 := by
    rw [hA.mem]
    exact ((hop.reads.read _).read _).lt (by decide)
  have haS : aF.eval (c.env m [] [] 0) = BitVec.ofNat 64 a := E3.slot_load (o := 112) w112'
  have store : ∀ lv : List Leaf, run code jt [3935, 3938, 3945, 8083] 3905 (E4.Deref.sCell .r15) = some lv →
      ∀ S, (∃ lf ∈ lv, lf.S = S ∧ lf.stop ≠ .at 8083) →
      (∀ q ∈ [((.rbx : Reg64), (.load 6 8 8 : Sym)), (.r15, .load 6 16 8), (.r12, .load 6 24 4),
        (.rbp, .reg .rbp)], S.reg q.1 = some q.2) ∧
      (∀ w ∈ [((136 : Nat), (.load 6 0 8 : Sym))], ∀ i < 8,
        findWrite 0 (w.1 + i) S.mem = some (w.2, i)) := by
    rintro lv hw S ⟨lf, hlf, rfl, hst⟩
    have hb := (rdF _ hw).2 lf hlf hst
    simp only [storeF, Bool.and_eq_true] at hb
    exact ⟨leafRegs_spec hb.1, leafSpills_spec hb.2⟩
  have hm0 : Match (c.env m [] [] 0) sNone m :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  refine hon.read_cell hpl hg hgo hbaby ha32 hcnt hsz haS (r := .r15) (by decide) (rs := rsF)
    (by decide) wU3 hm0 wG3 wJ3 ensF wR3 (rdF _ wR3).1
    (fun h hu ↦ E3.Set.cntS_eval h hu) (fun h hu hv hv32 ↦ E3.Set.maxS_eval h hu hv hv32) wO3
    pushF.1 wP3 pushF.2 ?_ (fun st h ↦ .done _ (hstop st h)) ?_
  · -- The push's slot: `af`, at `112(%rsp)` through the store and the ensure.
    intro hm' m1' S m1 m' ex ret hlS hmS hrs hfr hl hk hf
    have hW := word_through (o := 112) (lim := limF) rfl hnw (by decide) (by decide) (by decide)
      hA.w112 hfr hl hf
    exact truncS_eval (E3.slot_load (o := 112) hW) ha32
  intro st' s' hm' m1' m1 S hpc' hmem hr hks hes hrh hhk hon' hstep hkeep hlS hmS hloads hrs hfr
    hfr1 hkr hrm hfa
  obtain ⟨hsR, hsW⟩ := store _ wR3 S hlS
  obtain ⟨l0, l8, l16, l24⟩ := hloads
  set env1 := c.env m1' (E3.cellEx hm' a) [5] 0 with henv1
  have hb0 : env1.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have rbx' : reg st'.data .rbx = BitVec.ofNat 64 (s.mem.cells a).word.c1.lane.toNat :=
    (hkr .rbx (by mem_tac)).trans ((hmS.regs .rbx _ (hsR (.rbx, .load 6 8 8) (by mem_tac))).trans l8)
  have r15' : reg st'.data .r15 = BitVec.ofNat 64 (s.mem.cells a).word.c2.lane.toNat :=
    (hkr .r15 (by mem_tac)).trans ((hmS.regs .r15 _ (hsR (.r15, .load 6 16 8) (by mem_tac))).trans l16)
  have r12' : reg st'.data .r12 = BitVec.ofNat 64 (s.mem.cells a).count :=
    (hkr .r12 (by mem_tac)).trans ((hmS.regs .r12 _ (hsR (.r12, .load 6 24 4) (by mem_tac))).trans l24)
  have rbp' : reg st'.data .rbp = reg m .rbp :=
    (hkr .rbp (by mem_tac)).trans ((reg_kept hmS (hsR (.rbp, .reg .rbp) (by mem_tac))).trans
      (hrs .rbp (by mem_tac)))
  have thr : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      limF.all (fun q ↦ q.1 == 0 && (decide (o + 8 + n ≤ q.2.1) || decide (q.2.2 ≤ o + 8))) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v :=
    fun hle hn hd hW ↦ word_through hb0 hnw hle hn hd hW hfr hfr1 hfa
  have vR : ∀ n, WordAt m0.dmem (c.slot 1640) 8 n → WordAt st'.data.dmem (c.slot 1640) 8 n := fun n hn ↦
    thr (o := 1640) (by decide) (by decide) (by decide) (hA.run.rowsW n hn)
  have v20 := thr (o := 20) (by decide) (by decide) (by decide) hA.run.pc
  have v1232 := thr (o := 1232) (by decide) (by decide) (by decide) hA.run.steps
  have v1264 := thr (o := 1264) (by decide) (by decide) (by decide) hA.run.count
  have v96 := thr (o := 96) (by decide) (by decide) (by decide) hA.c96
  have v48 := thr (o := 48) (by decide) (by decide) (by decide) hA.n48
  have v448 := thr (o := 448) (by decide) (by decide) (by decide) hA.n448
  have v128 := spill_through hmS (o := 128) (by decide) (hsW (136, .load 6 0 8) (by mem_tac)) hnw hfa
    l0 (s.mem.cells a).word.c0.lane.toNat_lt
  -- The `K` test (3945).
  have hmK : Match (c.env st'.data [] [] 0) sNone st'.data :=
    hon'.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hzE : (SBool.cmp .eq .W64 (.bin .or .W64 (.reg .r15) (.reg .rbx)) (.lit 0)).eval
      (c.env st'.data [] [] 0) = decide ((s.mem.cells a).word.c2 = 0 ∧ (s.mem.cells a).word.c1 = 0) :=
    orZero_eval (a := .reg .r15) (b := .reg .rbx) r15' rbx'
  obtain ⟨-, -, ⟨k3m, k3r⟩⟩ := kLeaves
  have k3r' := leafRegs_spec k3r
  have hst' : Step c s0 s' [] m0 st'.data := Step.trans h0 hon hA.run.step hstep
  have hk' : KeepsSlots c m0 st'.data := fun p hp ↦ (hkeep p hp).trans (hA.run.keeps p hp)
  have hrd : (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) a).1 = (s.mem.cells a).word := by
    show ((readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).2.2.read a).1 = _
    rw [← hA.mem, read_word]
  rw [show st' = ⟨st'.data, Host.addrOf (k + 3945)⟩ from by rw [← hpc']]
  refine k_branch hpl h0 hon' hst' hk' hmK wK3 ⟨k3m, k3r' (.rsp, .ptr 0 8) (by simp)⟩ (fun st1 hpc1 hc hd1 hon1 hst1 hk1 ↦ ?_) fun st1 hpc1 hc1 hm1 hon1 hd1 hst1 hk1 ↦ ?_
  · -- Not in `K`.
    have h1 := hc.1
    change (!(SBool.eval _ _)) = true at h1
    rw [hzE] at h1
    refine bad st1 s' hpc1 hon1 hst1 hk1 (fun n hn ↦ hd1 ▸ vR n hn) ?_
    rw [hrd]
    rintro ⟨e1, e2⟩
    simp [e1, e2] at h1
  · -- In `K`: `AtRow`.
    have h1 := hc1.1
    change (!(SBool.eval _ _)) = false at h1
    rw [hzE] at h1
    have hkf : InK (readF s0.mem (s0.r.fp + oc) (s0.r.fp + od) a).1 := by
      rw [hrd]
      have := of_decide_eq_true (by simpa using h1)
      exact ⟨this.2, this.1⟩
    obtain ⟨sr, sks, ses, srh, shk⟩ := hA.run.same
    refine cont st1 s' hpc1 ⟨⟨hon1, hst1, hk1, hd1 ▸ v20, hd1 ▸ v1232, hd1 ▸ v1264,
      ⟨hr.trans sr, hks.trans sks, hes.trans ses, hrh.trans srh, hhk.trans shk⟩, fun n hn ↦ hd1 ▸ vR n hn⟩, hop,
      hmem.trans (by rw [hA.mem]), hA.kc, hA.kd, hkf, hd1 ▸ v96, hd1 ▸ v48, hd1 ▸ v448, ?_, ?_, ?_⟩
    · exact (reg_kept hm1 (k3r' (.rbp, .reg .rbp) (by mem_tac))).trans (rbp'.trans hA.rbp)
    · rw [hrd, hd1]; exact v128
    · show reg _ _ = BitVec.ofNat 64 ((readD s0.mem (s0.r.fp + oc) (s0.r.fp + od)).2.2.read a).2.1
      rw [← hA.mem, read_count]
      exact (reg_kept hm1 (k3r' (.r12, .reg .r12) (by mem_tac))).trans r12'

/-- **`f`'s read** (3901 to 3949): from `AtF`, the chunk test (`AtRow`), the error exit
(`NotInK`) or a stop. -/
theorem read_f (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hS : ExecErrorNewAllocSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {oc od of : Nat} (h0 : On c s0 L m0) {s : LS} {m : MachineData}
    (hA : AtF c s0 L m0 oc od of s m)
    (cont : ∀ (st : MachineState) (s' : LS), st.pc = Host.addrOf (k + 3949) →
      AtRow c s0 L m0 oc od of s' st.data →
      Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st) :
    Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0)
      ⟨m, Host.addrOf (k + 3901)⟩ :=
  read_f_to hpl hg hgo hbaby h0 hA (fun _ h ↦ .inr h) (fun _ _ hpc hon1 hst1 hk1 _ hn ↦ k_err hpl hS hbaby h0 wE3 (errCalls _ (by simp)) wE3r errRet3
    (runOp_jump_errF c.plan s0.ks s0.mem s0.r oc od of hA.op.lt.1 hA.op.lt.2.1 hA.op.lt.2.2 hA.kc hA.kd hn) hpc hon1 hst1 hk1) cont

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
