module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Jump.Body

/-!
# `walk::<Mem>`'s `Jump` handler (x86-64): the three reads

Each read is `On.read_cell` (the ensure, the store, `grow_one`, the push; `ReadWalks`) then the
word's `K` test (`k_test`, its `NotInK` error the model's `runOp_jump_errC`, `_errD`, `_errF`):

- `read_c`: from the reads' entry (3806, `ReadSt`) to `d`'s ensure (3854, `AtD`);
- `read_d`: from `AtD` to `f`'s ensure (3901, `AtF`);
- `read_f`: from `AtF` to the chunk test (3949, `AtRow`).

The frame words the cuts carry (the pc's `u32`, the step and bytecode counts, `af`, the earlier
reads' spills) are off each read's spills (`word_through`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Jump

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (reg_kept reg_ma)
open ProverAsm.Model.Execute (Op maxCells Mem)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData}

/-- **`c`'s read** (3806 to 3854): from `ReadSt`, `d`'s ensure (`AtD`), the error exit (`NotInK`)
or a stop. -/
theorem read_c (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hS : ExecErrorNewSpec c.rt c.S) (hbaby : BabyBlocksPos)
    {oc od of : Nat} (hpre : OpPre c s0 L (.jump oc od of) m0) {m : MachineData}
    (hR : ReadSt c s0 L m0 oc od of m)
    (cont : ∀ (st : MachineState) (s : LS), st.pc = Host.addrOf (k + 3854) →
      AtD c s0 L m0 oc od of s st.data →
      Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0) st) :
    Eventually (step1 Host.exe) (OpPost c k s0 L (.jump oc od of) m0)
      ⟨m, Host.addrOf (k + 3806)⟩ := by
  have hon := hR.on
  have hnw := hon.frame_noWrap
  have h0 := hpre.on
  have hop : JOp c s0 oc od of := ⟨hR.lt, hpre.ins, hpre.cnt⟩
  obtain ⟨hcA, -, -⟩ := hR.lt
  set a := s0.r.fp + oc with ha
  have ha32 : a < 2 ^ 32 := by unfold maxCells at hcA; omega
  have hcnt : (s0.mem.cells a).count + 1 < 2 ^ 32 :=
    count_lt hpre.cnt.1 (j := 0) (by have := hpre.cnt.2.1; omega) (by decide) hpre.cnt.2.2.2 a
  obtain ⟨h14, hbx, -⟩ := hR.regs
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
  have store : ∀ S, (∃ lf ∈ _, lf.S = S ∧ lf.stop ≠ .at 8083) →
      (∀ q ∈ [((.r12 : Reg64), (.load 6 16 8 : Sym)), (.r15, .load 6 8 8), (.rbx, .reg .rbx),
        (.r14, .reg .r14)], S.reg q.1 = some q.2) ∧
      (∀ w ∈ [((56 : Nat), (.load 6 24 4 : Sym)), (104, .load 6 0 8)], ∀ i < 8,
        findWrite 0 (w.1 + i) S.mem = some (w.2, i)) := by
    rintro S ⟨lf, hlf, rfl, hst⟩
    have hb := (rdC _ wR1).2 lf hlf hst
    simp only [storeC, Bool.and_eq_true] at hb
    exact ⟨leafRegs_spec hb.1, leafSpills_spec hb.2⟩
  refine hon.read_cell hpl hg hgo hbaby ha32 hcnt haS (r := .r15) (by decide) (rs := rsC)
    (by decide) wU1 hm0 wG1 wJ1 ensC wR1 (rdC _ wR1).1 (fun h hu ↦ E4.Deref.cntS_eval h hu)
    (fun h hu hv hv32 ↦ E4.Deref.maxS_eval h hu hv hv32) wO1 pushC.1 wP1 pushC.2 ?_
    (fun st h ↦ .done _ (.inr h)) ?_
  · -- The push's slot: `ac`, R14 through the store and the ensure.
    intro hm' m1' S m1 m' ex ret hlS hmS hrs _ _ hk _
    have hsR := (store S hlS).1
    exact trunc_eval ((hk .r14 (by decide)).trans ((reg_kept hmS (hsR (.r14, .reg .r14) (by decide))).trans
      ((hrs .r14 (by decide)).trans h14))) ha32
  intro st' s' hm' m1' m1 S hpc' hmem hr hks hes hrh hhk hon' hstep hkeep hlS hmS hloads hrs hfr
    hfr1 hkr hrm hfa
  obtain ⟨hsR, hsW⟩ := store S hlS
  obtain ⟨l0, l8, l16, l24⟩ := hloads
  set env1 := c.env m1' (E3.cellEx hm' a) [5] 0 with henv1
  have hb0 : env1.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  -- The word's upper lanes in R12 and R15; `ad` in RBX.
  have r12' : reg st'.data .r12 = BitVec.ofNat 64 (s0.mem.cells a).word.c2.lane.toNat :=
    (hkr .r12 (by decide)).trans ((hmS.regs .r12 _ (hsR (.r12, .load 6 16 8) (by decide))).trans l16)
  have r15' : reg st'.data .r15 = BitVec.ofNat 64 (s0.mem.cells a).word.c1.lane.toNat :=
    (hkr .r15 (by decide)).trans ((hmS.regs .r15 _ (hsR (.r15, .load 6 8 8) (by decide))).trans l8)
  have rbx' : reg st'.data .rbx = BitVec.ofNat 64 (s0.r.fp + od) :=
    (hkr .rbx (by decide)).trans ((reg_kept hmS (hsR (.rbx, .reg .rbx) (by decide))).trans
      ((hrs .rbx (by decide)).trans hbx))
  -- The frame words.
  have v20 := word_through (o := 20) hb0 hnw (lim := limC) (by decide) (by decide) (by decide) w20
    hfr hfr1 hfa
  have v1232 := word_through (o := 1232) hb0 hnw (lim := limC) (by decide) (by decide) (by decide)
    w1232 hfr hfr1 hfa
  have v1264 := word_through (o := 1264) hb0 hnw (lim := limC) (by decide) (by decide) (by decide)
    hR.count hfr hfr1 hfa
  have v112 := word_through (o := 112) hb0 hnw (lim := limC) (by decide) (by decide) (by decide)
    hR.w112 hfr hfr1 hfa
  have v96 := spill_through hmS (o := 96) (by decide) (hsW (104, .load 6 0 8) (by decide)) hnw hfa l0
    (s0.mem.cells a).word.c0.lane.toNat_lt
  have v48 := spill_through hmS (o := 48) (by decide) (hsW (56, .load 6 24 4) (by decide)) hnw hfa
    l24 (by omega)
  -- The `K` test (3850).
  have hmK : Match (c.env st'.data [] [] 0) sMa st'.data := by
    refine hon'.handler_match (regs := [(.rdi, .ptr 2 0)]) (ws := []) (al := []) (labs := [])
      (bd := []) (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) ?_
      (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact (hrm .rdi (by decide)).trans ((eval_ptr (c.env_base_fixed st'.data [] [] 0 (j := 2) rfl)
      0).trans (BitVec.add_zero _)).symm
  have hzE : (SBool.cmp .eq .W64 (.bin .or .W64 (.reg .r12) (.reg .r15)) (.lit 0)).eval
      (c.env st'.data [] [] 0) = decide ((s0.mem.cells a).word.c2 = 0 ∧ (s0.mem.cells a).word.c1 = 0) :=
    orZero_eval (a := .reg .r12) (b := .reg .r15) r12' r15'
  obtain ⟨⟨k1m, k1r⟩, -, -⟩ := kLeaves
  have k1r' := leafRegs_spec k1r
  have hst' : Step c s0 s' [] m0 st'.data := Step.trans h0 hon hR.step hstep
  have hk' : KeepsSlots c m0 st'.data := fun p hp ↦ (hkeep p hp).trans (hk0 p hp)
  refine (k_test hpl hS hbaby h0 hon' hst' hk' hmK wK1 ⟨k1m, k1r' (.rsp, .ptr 0 8) (by decide)⟩ wE1
    (errCalls _ (by decide)) wE1r errRet1 (fun hc ↦ ?_) fun st1 hpc1 hc1 hm1 hon1 hd1 hst1 hk1 ↦ ?_)
  · -- Not in `K`.
    have h1 := hc.1
    rw [hzE] at h1
    refine runOp_jump_errC c.plan s0.ks s0.mem s0.r oc od of hop.lt.1 hop.lt.2.1 hop.lt.2.2 ?_
    rw [read_word]
    rintro ⟨e1, e2⟩
    simp [e1, e2] at h1
  · -- In `K`: `AtD`.
    have h1 := hc1.1
    rw [hzE] at h1
    have hkc : InK (s0.mem.read a).1 := by
      rw [read_word]
      have := of_decide_eq_true h1
      exact ⟨this.2, this.1⟩
    refine cont st1 s' hpc1 ⟨⟨hon1, hst1, hk1, hd1 ▸ v20, hd1 ▸ v1232, hd1 ▸ v1264,
      ⟨hr, hks, hes, hrh, hhk⟩⟩, hop, hmem, hkc, ?_, ?_,
      (reg_kept hm1 (k1r' (.rbx, .reg .rbx) (by decide))).trans rbx',
      reg_ma hm1 (k1r' (.rdi, .ptr 2 0) (by decide)), hd1 ▸ v112⟩
    · rw [read_word, hd1]; exact v96
    · rw [read_count, hd1]; exact v48

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Jump
