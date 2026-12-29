module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Kit
public import ProverX64V3Clmul.Execute.WalkMem.ReadStep
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Push

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the first read

`finish`'s two reads (`execute.rs:674`), each `Machine::read` inlined: the cover test and
`Mem::grow` (`On.ensure_step`), the store walk, `grow_one` and the push (`On.read_step`).

| read | cover test | grow | store | `grow_one` | push (length) | end |
|---|---|---|---|---|---|---|
| `aa` (RBP) | 5400 | 6335 → 6340 | 5403 | 5434 | 5437 (RBX) | 5443 |
| `ab` (R12) | 5443 | 6677 → 6682 | 5446 | 5475 | 5478 (R12) | 5484 |

- `AtReadB`: the cut between the reads (`5443`).
- `readA_seg`: from `aa`'s store (`5403`), `aa` covered, to `AtReadB`.

`Xor.Body.Reads` has the second read and `ReadsOk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverX64V3Clmul.Execute.SegRun (pageCells cellAddr)
open ProverX64V3Clmul.Execute.WalkMem.E3 (cellEx cellEx_base6 mem_load slot_above)
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (spill_word)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (ensure_cells reg_kept page_lt)
open ProverAsm.Model.Execute (Mem maxCells)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The model -/

/-- A read's word is the cell's. -/
theorem read_word (y : Mem GPow) (a : Nat) : (y.read a).1 = (y.cells a).word := by
  show ((y.ensure a).cells a).word = _
  rw [ensure_cells]

/-- A read's count is the cell's. -/
theorem read_count (y : Mem GPow) (a : Nat) : (y.read a).2.1 = (y.cells a).count := by
  show ((y.ensure a).cells a).count = _
  rw [ensure_cells]

/-- A read of a covered cell adds at most one to a cell's count. -/
theorem read_cell_count {y : Mem GPow} {a : Nat} (h : a < y.used) (b : Nat) :
    ((y.read a).2.2.cells b).count ≤ (y.cells b).count + 1 := by
  rw [read_of_lt h]
  by_cases hb : b = a <;> simp [hb]

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {isXor : Bool}
  {a b cc : Nat}

/-! ## Between the reads -/

/-- **Between the reads** (`5443`), past `aa`'s read of `x1`: the loop at `(readA x1 aa).2.2`;
`aa`'s word in `96(%rsp)`, `104(%rsp)` and RBP, its count before at `448(%rsp)`; RDI the `Mem`,
R12 and R13 `ab` (its count below `u32::MAX` less one), R15 the tag, `ac` at `128(%rsp)`. -/
structure AtReadB (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool) (a b cc : Nat)
    (x1 : Mem GPow) (s : LS) (m : MachineData) : Prop where
  run : XRun c s0 L m0 s m
  op : XOp c s0 isXor a b cc
  same : SameRun s0 s
  solved : Solved s0 isXor a b cc x1
  mem : s.mem = (readA x1 (s0.r.fp + a)).2.2
  cntOk : (s.mem.cells (s0.r.fp + b)).count + 1 < 2 ^ 32
  a0 : WordAt m.dmem (c.slot 96) 8 (readA x1 (s0.r.fp + a)).1.c0.lane.toNat
  a1 : WordAt m.dmem (c.slot 104) 8 (readA x1 (s0.r.fp + a)).1.c1.lane.toNat
  a2 : reg m .rbp = BitVec.ofNat 64 (readA x1 (s0.r.fp + a)).1.c2.lane.toNat
  cntA : WordAt m.dmem (c.slot 448) 8 (readA x1 (s0.r.fp + a)).2.1
  rdi : reg m .rdi = c.ma
  r12 : reg m .r12 = BitVec.ofNat 64 (s0.r.fp + b)
  r13 : reg m .r13 = BitVec.ofNat 64 (s0.r.fp + b)
  tag : TagR15 isXor m
  c128 : WordAt m.dmem (c.slot 128) 8 (s0.r.fp + cc)
  c112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + cc)

/-! ## A read's store leaf -/

section
variable {s : LS} {m m1 : MachineData} {x : Nat}

/-- **The cell's words** as a store leaf at `m1` spilled them (`findWrite 0 (o + 8 + i)` the
load of the cell's `w`): in the frame slot `o`, the cell's lane or count. -/
theorem spill_cell {S : SState}
    (hm1 : Match (c.env m (cellEx s.hm x) [5] 0) S m1) {o w n v : Nat} (hle : o + 8 + 8 ≤ frameBytes)
    (hw : ∀ i < 8, findWrite 0 (o + 8 + i) S.mem = some (.load 6 w n, i))
    (hc : WordAt m.dmem (cellAddr s.hm.pg x + BitVec.ofNat 64 w) n v) (hv : v < 2 ^ 64) :
    WordAt m1.dmem (c.slot o) 8 v := by
  have hld : (Sym.load 6 w n).eval (c.env m (cellEx s.hm x) [5] 0) = BitVec.ofNat 64 v := by
    apply E1.load_of_wordAt
    rw [cellEx_base6 (c := c) (s := s) m x [5] 0]
    exact hc
  have := spill_word hm1 hle hw
  rwa [hld, E1.toNat_ofNat_lt hv] at this

end

omit [Host] in
/-- The cell's lane `0` at its address plus `0`. -/
theorem CellAt.c0' {d : DataMem} {p : BitVec 64} {y : ProverAsm.Model.Execute.Cell}
    (h : SegRun.CellAt d p y) : WordAt d (p + BitVec.ofNat 64 0) 8 y.word.c0.lane.toNat := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact h.c0

/-! ## `aa`'s read -/

/-- **`aa`'s read** from its store (`5403`), `aa` covered: the loop at `s` whose read of `aa` is
`x1`'s and whose cells are `x1`'s; RBP and R14 `aa`, R12 and R13 `ab`. At `5443`, `AtReadB`. -/
theorem readA_seg (hpl : Placed ExecuteMem.code k) (hgo : ReadsGrowOneSpec c.rt c.S)
    (hbaby : BabyBlocksPos) (h0 : On c s0 L m0) {x1 : Mem GPow} {s : LS} {m : MachineData}
    (hrun : XRun c s0 L m0 s m) (hop : XOp c s0 isXor a b cc) (hsame : SameRun s0 s)
    (hsol : Solved s0 isXor a b cc x1)
    (hrd : s.mem.read (s0.r.fp + a) = x1.read (s0.r.fp + a)) (hcells : s.mem.cells = x1.cells)
    (hur : s.mem.unwrittenReads = x1.unwrittenReads)
    (hlt : s0.r.fp + a < s.mem.used)
    (hbp : reg m .rbp = BitVec.ofNat 64 (s0.r.fp + a))
    (h14 : reg m .r14 = BitVec.ofNat 64 (s0.r.fp + a))
    (h12 : reg m .r12 = BitVec.ofNat 64 (s0.r.fp + b))
    (h13 : reg m .r13 = BitVec.ofNat 64 (s0.r.fp + b))
    (htag : TagR15 isXor m) (h128 : WordAt m.dmem (c.slot 128) 8 (s0.r.fp + cc))
    (h112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + cc))
    {R : MachineState → Prop} {F : Prop} (hstop : ∀ st, FailStop F st → Eventually (step1 Host.exe) R st)
    (cont : ∀ st : MachineState, st.pc = Host.addrOf (k + 5443) → ∀ s',
      AtReadB c s0 L m0 isXor a b cc x1 s' st.data → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 5403)⟩ := by
  have hon := hrun.on
  have H := hon.held
  have hnwF := hon.frame_noWrap
  have hmc : maxCells = 2 ^ 28 := rfl
  have ha32 : s0.r.fp + a < 2 ^ 32 := by have := hop.ltA; omega
  have hms : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
  have hx1 : x1.counts ≤ 30 * s0.r.steps := hsol.2.2.1.trans_le hop.cnt.2.1
  have hcnt : (s.mem.cells (s0.r.fp + a)).count + 1 < 2 ^ 32 := by
    rw [hcells]
    exact E4.Deref.count_lt hsol.2.1 hx1 hop.cnt.2.2.2 _
  -- `ab`'s count after the read, for `ab`'s read.
  have hcntB : (((s.mem.read (s0.r.fp + a)).2.2).cells (s0.r.fp + b)).count + 1 + 1 < 2 ^ 32 := by
    have h1 := read_cell_count hlt (s0.r.fp + b)
    have h2 := hsol.2.1 (s0.r.fp + b)
    have h3 : s0.r.steps < 134217728 := hms ▸ hop.cnt.2.2.2
    rw [hcells] at h1
    omega
  set env := c.env m (cellEx s.hm (s0.r.fp + a)) [5] 0 with henv
  obtain ⟨-, hm⟩ := On.read_match hon hlt hbp (e := .un .trunc .W32 (.reg .rbp))
    (fun hr ↦ E3.pageS_eval hr ha32) (.inl rfl) 0
  have hpages : env.load 2 16 8 = BitVec.ofNat 64 s.mem.pages :=
    mem_load (o := 16) H.mem.mem.pages.len
  have hp64 : s.mem.pages < 2 ^ 64 := by
    have := E1.wordAt_lt H.mem.mem.pages.len; simpa using this
  have hpage : pageA.eval env = false :=
    pageA_false (env := env) hbp ha32 hpages hp64 (page_lt H.mem hlt)
  obtain ⟨hlv, hO, hP⟩ := readA_step
  have hpg : s0.r.fp + a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  have hcell := H.mem.mem.pages.cell _ hpg
  refine On.read_step hpl hgo hbaby hon hlt ha32 hcnt ((hsol.2.2.2.of_eq hur).lt (by decide)) hm rdA (hlv _ rdA) hpage
    (fun h hu ↦ E4.Deref.cntS_eval h hu) (fun h hu hv hv32 ↦ E4.Deref.maxS_eval h hu hv hv32)
    rGOA hO rPushA hP ?_ rfl rfl hstop ?_
  · -- The push's slot: R14's low half, `aa`.
    intro S m1 m' ex ret hlS hm1 _ hkr _
    obtain ⟨lf, hlf, rfl, hne⟩ := hlS
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk⟩ := readA_leaves lf.S (read_states.1 _ rdA lf hlf hne)
    exact trunc_eval (r := .r14)
      ((hkr .r14 (by simp [keepA])).trans ((reg_kept hm1 (hk .r14 (by simp))).trans h14)) ha32
  intro st' s' m1 S hpc' hmem hr hks hes hrh hhk hon' hstep hkeep hlS hm1 hkr hrm hfa hfr
  obtain ⟨lf, hlf, rfl, hne⟩ := hlS
  obtain ⟨-, -, -, -, -, w104, w112, w456, -, hrbp, -, hk⟩ :=
    readA_leaves lf.S (read_states.1 _ rdA lf hlf hne)
  -- A frame slot past the leaf: the leaf's spill, or the word at the entry off `limA`.
  have above : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → WordAt m1.dmem (c.slot o) n v →
      WordAt st'.data.dmem (c.slot o) n v := fun hle hn hw ↦
    wordAt_keep hw fun p hp ↦ hfa p (slot_above hnwF hle hn hp)
  have keepW : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      limA.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v := fun hle hn hmiss hw ↦
    above hle hn (wordAt_keep hw fun p hp ↦ hfr p (E2.frame_of_walk hnwF (slot_above hnwF hle hn hp))
      (slot_notLim rfl hnwF (by decide) hle hn hmiss hp))
  have hkm : ∀ r ∈ [Reg64.r12, .r13, .r14, .r15], reg st'.data r = reg m r := fun r hr ↦
    (hkr r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [keepA])).trans (reg_kept hm1 (hk r hr))
  have hwd : (readA x1 (s0.r.fp + a)).1 = (s.mem.cells (s0.r.fp + a)).word := by
    rw [show readA x1 (s0.r.fp + a) = s.mem.read (s0.r.fp + a) from hrd.symm, read_word]
  have hwc : (readA x1 (s0.r.fp + a)).2.1 = (s.mem.cells (s0.r.fp + a)).count := by
    rw [show readA x1 (s0.r.fp + a) = s.mem.read (s0.r.fp + a) from hrd.symm, read_count]
  have hmem' : s'.mem = (readA x1 (s0.r.fp + a)).2.2 := hmem.trans (by rw [hrd])
  refine cont st' hpc' s' ⟨hrun.of_slots h0 hon' hstep hkeep (keepW (by decide) (by decide)
      (by decide) hrun.pc) (keepW (by decide) (by decide) (by decide) hrun.program)
      (keepW (by decide) (by decide) (by decide) hrun.steps)
      (keepW (by decide) (by decide) (by decide) hrun.count), hop,
    ⟨hr.trans hsame.1, hks.trans hsame.2.1, hes.trans hsame.2.2.1, hrh.trans hsame.2.2.2.1,
      hhk.trans hsame.2.2.2.2⟩, hsol, hmem', ?_, ?_, ?_, ?_, ?_, hrm .rdi (by simp), ?_, ?_, ?_,
    keepW (by decide) (by decide) (by decide) h128, keepW (by decide) (by decide) (by decide) h112⟩
  · rw [hmem', show readA x1 (s0.r.fp + a) = s.mem.read (s0.r.fp + a) from hrd.symm]
    omega
  · rw [hwd]
    exact above (by decide) (by decide)
      (spill_cell hm1 (o := 96) (w := 0) (by decide) w104 (CellAt.c0' hcell)
        (BitVec.isLt _))
  · rw [hwd]
    exact above (by decide) (by decide)
      (spill_cell hm1 (o := 104) (w := 8) (by decide) w112 hcell.c1 (BitVec.isLt _))
  · rw [hwd, hkr .rbp (by simp [keepA])]
    refine (hm1.regs .rbp _ hrbp).trans ?_
    exact E1.load_of_wordAt (by rw [cellEx_base6 (c := c) (s := s) m _ [5] 0]; exact hcell.c2)
  · rw [hwc]
    exact above (by decide) (by decide)
      (spill_cell hm1 (o := 448) (w := 24) (by decide) w456 hcell.count (by omega))
  · exact (hkm .r12 (by simp)).trans h12
  · exact (hkm .r13 (by simp)).trans h13
  · unfold TagR15
    rw [hkm .r15 (by simp)]
    exact htag

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
