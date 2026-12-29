module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.ReadA
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the reads

- `readB_seg`: from `AtReadB` (`5443`) to `AtValue` (`5484`): `ab`'s cover test and `Mem::grow`,
  the store, `grow_one`, the push.
- `readsOk`: `ReadsOk`, entered at `aa`'s cover test (`5400`, `On.ensure_step` then `readA_seg`)
  or past it (`5403`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverX64V3Clmul.Execute.SegRun (pageCells cellAddr)
open ProverX64V3Clmul.Execute.WalkMem.E3 (cellEx cellEx_base6 mem_load slot_above)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (ensure_cells reg_kept page_lt)
open ProverAsm.Model.Execute (Mem maxCells)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {isXor : Bool}
  {a b cc : Nat}

/-! ## `ab`'s read -/

/-- **`ab`'s read** from `AtReadB` (`5443`): its cover test and `Mem::grow`, the store, `grow_one`
and the push; at `5484`, `AtValue`. -/
theorem readB_seg (hpl : Placed ExecuteMem.code k) (hg : MemGrowSpec c.rt c.S)
    (hgo : ReadsGrowOneSpec c.rt c.S) (hbaby : BabyBlocksPos) (h0 : On c s0 L m0)
    {x1 : Mem GPow} {s : LS} {m : MachineData} (h : AtReadB c s0 L m0 isXor a b cc x1 s m)
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + 5484) → ∀ s',
      AtValue c s0 L m0 isXor a b cc x1 s' st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 5443)⟩ := by
  have hon := h.run.on
  have H := hon.held
  have hnwF := hon.frame_noWrap
  have hmc : maxCells = 2 ^ 28 := rfl
  have hb32 : s0.r.fp + b < 2 ^ 32 := by have := h.op.ltB; omega
  have hb2 : (c.env m [] [] 0).regions[2]? = some (c.ma, memBytes) := rfl
  have hm0 : Match (c.env m [] [] 0) sRdi m := hon.handler_match (by simp) (by simp)
    (fun p hp ↦ by
      simp only [List.mem_singleton] at hp
      subst hp
      show reg m .rdi = _
      rw [h.rdi]
      have := eval_ptr hb2 0
      simpa using this.symm) (by simp) (by simp)
  obtain ⟨hq0, hqG, hqR⟩ := ensB_leaves
  refine On.ensure_step hpl hg hon (aS := .reg .r12) hb32 h.r12 (r := .r12) (by decide)
    (rs := [.rbp, .r13, .r15]) (by decide) rB0 hm0 rGB rGBRet hq0 hqG hqR hstop ?_
  intro st1 hpc1 σ' hm' tb' hon1 hstep1 hlt h12 hrs hfr1
  set s1 : LS := { s with σ := σ', mem := s.mem.ensure (s0.r.fp + b), hm := hm', tb := tb' }
    with hs1
  have hrun1 := h.run.next h0 hon1 hstep1 hfr1
  have hnw1 := hon1.frame_noWrap
  have H1 := hon1.held
  -- What the ensure kept.
  have k1 : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt m.dmem (c.slot o) n v →
      WordAt st1.data.dmem (c.slot o) n v := fun hle hn hw ↦
    wordAt_keep hw fun p hp ↦ hfr1 p (slot_above hnwF hle hn hp)
  have hbp1 : reg st1.data .rbp = reg m .rbp := hrs .rbp (by simp)
  have h131 : reg st1.data .r13 = reg m .r13 := hrs .r13 (by simp)
  have h151 : reg st1.data .r15 = reg m .r15 := hrs .r15 (by simp)
  have hcnt : (s1.mem.cells (s0.r.fp + b)).count + 1 < 2 ^ 32 := by
    show ((s.mem.ensure (s0.r.fp + b)).cells (s0.r.fp + b)).count + 1 < 2 ^ 32
    rw [ensure_cells]
    exact h.cntOk
  have hsz : s1.mem.unwrittenReads.size < 2 ^ 59 :=
    ((h.solved.2.2.2.read (s0.r.fp + a)).of_eq ((ProverAsm.Model.Execute.Mem.reads_ensure _).trans (congrArg _ h.mem))).lt (by decide)
  set env := c.env st1.data (cellEx s1.hm (s0.r.fp + b)) [5] 0 with henv
  obtain ⟨-, hm⟩ := On.read_match hon1 hlt h12 (e := .reg .r12)
    (fun {env} hr ↦ by
      apply BitVec.eq_of_toNat_eq
      simp [Sym.eval, BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, hr,
        Nat.shiftRight_eq_div_pow, pageCells]
      omega) (.inr rfl) 0
  have hpages : env.load 2 16 8 = BitVec.ofNat 64 s1.mem.pages :=
    mem_load (o := 16) H1.mem.mem.pages.len
  have hp64 : s1.mem.pages < 2 ^ 64 := by
    have := E1.wordAt_lt H1.mem.mem.pages.len; simpa using this
  have hpage : pageB.eval env = false :=
    pageB_false (env := env) h12 hb32 hpages hp64 (page_lt H1.mem hlt)
  obtain ⟨hlv, hO, hP⟩ := readB_step
  have hpg : s0.r.fp + b < pageCells * s1.mem.pages := Nat.lt_of_lt_of_le hlt H1.mem.mem.usedLe
  have hcell := H1.mem.mem.pages.cell _ hpg
  refine On.read_step hpl hgo hbaby hon1 hlt hb32 hcnt hsz hm rdB (hlv _ rdB) hpage
    (fun h hu ↦ Set.cntS_eval h hu) (fun h hu hv hv32 ↦ Set.maxS_eval h hu hv hv32)
    rGOB hO rPushB hP ?_ hpc1 rfl hstop ?_
  · -- The push's slot: R13's low half, `ab`.
    intro S m1 m' ex ret hlS hm1 _ hkr _
    obtain ⟨lf, hlf, rfl, hne⟩ := hlS
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hk⟩ := readB_leaves lf.S (read_states.2 _ rdB lf hlf hne)
    exact trunc_eval (r := .r13) ((hkr .r13 (by simp [keepB])).trans
      ((reg_kept hm1 (hk .r13 (by simp))).trans (h131.trans h.r13))) hb32
  intro st' s' m1 S hpc' hmem hr hks hes hrh hhk hon' hstep hkeep hlS hm1 hkr _ hfa hfr
  obtain ⟨lf, hlf, rfl, hne⟩ := hlS
  obtain ⟨-, -, -, -, -, w56, w64, -, hrbx, hr14, hk⟩ :=
    readB_leaves lf.S (read_states.2 _ rdB lf hlf hne)
  have above : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt m1.dmem (c.slot o) n v →
      WordAt st'.data.dmem (c.slot o) n v := fun hle hn hw ↦
    wordAt_keep hw fun p hp ↦ hfa p (slot_above hnw1 hle hn hp)
  have keepW : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      limB.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v := fun hle hn hmiss hw ↦
    above hle hn (wordAt_keep (k1 hle hn hw) fun p hp ↦
      hfr p (E2.frame_of_walk hnw1 (slot_above hnw1 hle hn hp))
        (slot_notLim rfl hnw1 (by decide) hle hn hmiss hp))
  have hkm : ∀ r ∈ [Reg64.rbp, .r13, .r15], reg st'.data r = reg st1.data r := fun r hr ↦
    (hkr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [keepB])).trans (reg_kept hm1 (hk r hr))
  have hrdB : s1.mem.read (s0.r.fp + b) = (readA x1 (s0.r.fp + a)).2.2.read (s0.r.fp + b) := by
    show (s.mem.ensure (s0.r.fp + b)).read (s0.r.fp + b) = _
    rw [read_ensure, h.mem]
  have hwd : (readB x1 (s0.r.fp + a) (s0.r.fp + b)).1 = (s1.mem.cells (s0.r.fp + b)).word := by
    rw [show readB x1 (s0.r.fp + a) (s0.r.fp + b) = s1.mem.read (s0.r.fp + b) from hrdB.symm,
      read_word]
  have hwc : (readB x1 (s0.r.fp + a) (s0.r.fp + b)).2.1 = (s1.mem.cells (s0.r.fp + b)).count := by
    rw [show readB x1 (s0.r.fp + a) (s0.r.fp + b) = s1.mem.read (s0.r.fp + b) from hrdB.symm,
      read_count]
  refine cont st' hpc' s' ⟨hrun1.of_slots h0 hon' hstep hkeep
      (keepW (by decide) (by decide) (by decide) h.run.pc)
      (keepW (by decide) (by decide) (by decide) h.run.program)
      (keepW (by decide) (by decide) (by decide) h.run.steps)
      (keepW (by decide) (by decide) (by decide) h.run.count), h.op,
    ⟨hr.trans h.same.1, hks.trans h.same.2.1, hes.trans h.same.2.2.1, hrh.trans h.same.2.2.2.1,
      hhk.trans h.same.2.2.2.2⟩, h.solved, hmem.trans (by rw [hrdB]),
    keepW (by decide) (by decide) (by decide) h.a0, keepW (by decide) (by decide) (by decide) h.a1,
    ?_, ?_, ?_, ?_, keepW (by decide) (by decide) (by decide) h.cntA, ?_, ?_,
    keepW (by decide) (by decide) (by decide) h.c128, keepW (by decide) (by decide) (by decide) h.c112⟩
  · exact (hkm .rbp (by simp)).trans (hbp1.trans h.a2)
  · rw [hwd]
    exact above (by decide) (by decide)
      (spill_cell hm1 (o := 48) (w := 0) (by decide) w56 (CellAt.c0' hcell)
        (BitVec.isLt _))
  · rw [hwd]
    exact above (by decide) (by decide)
      (spill_cell hm1 (o := 56) (w := 8) (by decide) w64 hcell.c1 (BitVec.isLt _))
  · rw [hwd, hkr .rbx (by simp [keepB])]
    refine (hm1.regs .rbx _ hrbx).trans ?_
    exact E1.load_of_wordAt (by rw [cellEx_base6 (c := c) (s := s1) st1.data _ [5] 0]; exact hcell.c2)
  · rw [hwc, hkr .r14 (by simp [keepB])]
    refine (hm1.regs .r14 _ hr14).trans ?_
    exact E1.load_of_wordAt (by rw [cellEx_base6 (c := c) (s := s1) st1.data _ [5] 0]; exact hcell.count)
  · unfold TagR15
    rw [hkm .r15 (by simp), h151]
    exact h.tag

/-! ## The reads -/

/-- **The reads**: `ReadsOk`, from `Mem::grow`'s, `grow_one`'s and the error's specifications. -/
theorem readsOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hg : MemGrowSpec rt S)
    (hgo : ReadsGrowOneSpec rt S) (hbaby : BabyBlocksPos) : ReadsOk K rt S := by
  intro k hpl c s0 L isXor a b cc m0 s st hK hrt hS h0 hat hA
  subst hrt hS
  have hstop : ∀ st', FailStop False st' → Eventually (step1 Host.exe) (fun st' ↦
      (st'.pc = Host.addrOf (k + 5484) ∧ ∃ s', AtValue c s0 L m0 isXor a b cc s.mem s' st'.data) ∨
      AllocAbort st') st' := fun st' h ↦ .done _ (.inr (h.abort id))
  have toB : ∀ st1 : MachineState, st1.pc = Host.addrOf (k + 5443) → ∀ s1,
      AtReadB c s0 L m0 isXor a b cc s.mem s1 st1.data → Eventually (step1 Host.exe) (fun st' ↦
        (st'.pc = Host.addrOf (k + 5484) ∧
          ∃ s', AtValue c s0 L m0 isXor a b cc s.mem s' st'.data) ∨ AllocAbort st') st1 := by
    intro st1 hpc1 s1 hB
    obtain ⟨d1, pc1⟩ := st1
    dsimp only at hpc1
    subst hpc1
    exact readB_seg hpl hg hgo hbaby h0 hB hstop fun st2 hpc2 s2 hV ↦ .done _ (.inl ⟨hpc2, s2, hV⟩)
  have hon := hA.run.on
  have hnwF := hon.frame_noWrap
  have hmc : maxCells = 2 ^ 28 := rfl
  have ha32 : s0.r.fp + a < 2 ^ 32 := by have := hA.op.ltA; omega
  obtain ⟨d, pc⟩ := st
  rcases hat with ⟨hpc, hrax⟩ | ⟨hpc, hlt⟩
  · -- At the cover test: `Mem::grow` when `used ≤ aa`, then the store.
    dsimp only at hpc hrax
    subst hpc
    have hm0 : Match (c.env d [] [] 0) sUsed d := hon.handler_match (by simp) (by simp)
      (fun p hp ↦ by
        simp only [List.mem_singleton] at hp
        subst hp
        exact hrax.trans (mem_load (o := 736) hon.held.mem.mem.used).symm) (by simp) (by simp)
    obtain ⟨hq0, hqG, hqR⟩ := ensA_leaves
    refine On.ensure_step hpl hg hon (aS := .reg .rbp) ha32 hA.rbp (r := .rbp) (by decide)
      (rs := [.r12, .r13, .r14, .r15]) (by decide) rA0 hm0 rGA rGARet hq0 hqG hqR hstop ?_
    intro st1 hpc1 σ' hm' tb' hon1 hstep1 hlt hbp hrs hfr1
    obtain ⟨d1, pc1⟩ := st1
    dsimp only at hpc1
    subst hpc1
    exact readA_seg hpl hgo hbaby h0 (hA.run.next h0 hon1 hstep1 hfr1) hA.op hA.same hA.solved
      (read_ensure _ _) (ensure_cells _ _) (ProverAsm.Model.Execute.Mem.reads_ensure _) hlt hbp ((hrs .r14 (by simp)).trans hA.r14)
      ((hrs .r12 (by simp)).trans hA.r12) ((hrs .r13 (by simp)).trans hA.r13)
      (by unfold TagR15; rw [hrs .r15 (by simp)]; exact hA.tag)
      (wordAt_keep hA.c128 fun p hp ↦ hfr1 p (slot_above hnwF (by decide) (by decide) hp))
      (wordAt_keep hA.c112 fun p hp ↦ hfr1 p (slot_above hnwF (by decide) (by decide) hp))
      hstop toB
  · -- Past the cover test.
    dsimp only at hpc hlt
    subst hpc
    exact readA_seg hpl hgo hbaby h0 hA.run hA.op hA.same hA.solved rfl rfl rfl hlt hA.rbp hA.r14
      hA.r12 hA.r13 hA.tag hA.c128 hA.c112 hstop toB

end

#guard_axioms readsOk

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
