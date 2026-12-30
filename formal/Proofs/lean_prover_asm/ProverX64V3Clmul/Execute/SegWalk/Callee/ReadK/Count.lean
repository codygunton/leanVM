module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Slot

/-!
# `walk::<Segment>::{closure#17}` (x86-64): the count

From the cell `v` at RAX to the returns, at the machine of `Segment::read`:

- `cell_stage`: the limbs loaded, `abandoned` set unless the cell is written (`mk`);
- `own_stage`: an own cell's count, `counts` and `nbump` raised;
- `over2_stage`: `over` again, the overlay cell's count raised; `grow_stage`: the pending counts'
  `grow_one`; `push_stage`: the pending count pushed, `nbump` raised.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ReadK

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn RAcc call_in)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.Links (OkAt ofInt0)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Callee.Over (word_of_write)
open ProverX64V3Clmul.Pool.Fixups (load_eval)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (low8_replaceLow add1_64 segLoads cntOver afterOver_over)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (trunc32 add8_1)
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- The machine that read the cell `v`: abandoned unless it is written. -/
def mk (s : SegMem GPow) (v : Cell) : SegMem GPow :=
  if v.state ≠ .written then s.abandon else s

/-- **The cell read**: its limbs in R8, R11, R14, the machine `T`, at the cut `i`. -/
def AtC [Host] (c : RCtx) (k i : Nat) (x : UInt32) (T : SegMem GPow) (v : Cell) (st : MachineState) :
    Prop :=
  ∃ σ1 h1 tb1, RB c σ1 h1 T tb1 st.data.dmem ∧ Rg c x st.data ∧
    reg st.data .r13 = BitVec.ofNat 64 x.toNat ∧ reg st.data .r8 = v.word.c0.lane.toBitVec ∧
    reg st.data .r11 = v.word.c1.lane.toBitVec ∧ reg st.data .r14 = v.word.c2.lane.toBitVec ∧
    st.pc = Host.addrOf (k + i)

/-- **At the returns**: the machine and the result of `read`; `126` for a word in `K`. -/
def AtRet [Host] (c : RCtx) (k : Nat) (x : UInt32) (st : MachineState) : Prop :=
  ∃ σ2 h2 tb2, RB c σ2 h2 (c.s.read x.toNat).2.2 tb2 st.data.dmem ∧ Rg c x st.data ∧
    reg st.data .r8 = (c.s.read x.toNat).1.c0.lane.toBitVec ∧
    (reg st.data .r13).toNat % 2 ^ 32 = (c.s.read x.toNat).2.1 ∧
    st.pc = Host.addrOf (k + if (c.s.read x.toNat).1.c1 = 0 ∧ (c.s.read x.toNat).1.c2 = 0
      then 126 else 90)

/-- The locals: the word's lower limbs. -/
def Loc (c : RCtx) (v : Cell) (d : DataMem) : Prop :=
  WordAt d (c.F + BitVec.ofNat 64 32) 8 v.word.c0.lane.toNat ∧
    WordAt d (c.F + BitVec.ofNat 64 24) 8 v.word.c1.lane.toNat

/-- **At the pending count's push**, at the cut `i`: room for it at `112`, the list full at `140`. -/
def AtP [Host] (c : RCtx) (k i : Nat) (x : UInt32) (T : SegMem GPow) (v : Cell) (st : MachineState) :
    Prop :=
  ∃ σ1 h1 tb1, RB c σ1 h1 T tb1 st.data.dmem ∧ Rg c x st.data ∧ Loc c v st.data.dmem ∧
    (i = 112 → T.seg.pending.size < h1.x.pending.cap.toNat) ∧ (i = 140 → T.seg.pending.size = h1.x.pending.cap.toNat) ∧
    reg st.data .r13 = BitVec.ofNat 64 v.count ∧ reg st.data .r14 = v.word.c2.lane.toBitVec ∧
    reg st.data .r15 = BitVec.ofNat 64 T.seg.pending.size ∧
    reg st.data .rcx = BitVec.ofNat 64 T.seg.nbump ∧ st.pc = Host.addrOf (k + i)

end

public section

/-! ## The model -/

theorem mk_own (s : SegMem GPow) (v : Cell) : (mk s v).seg.own = s.seg.own := by
  unfold mk; split <;> rfl

theorem mk_ranges (s : SegMem GPow) (v : Cell) : SegMem.SameRanges s (mk s v) := by
  unfold mk; split
  · exact SegMem.abandon_ranges s
  · exact .refl s

theorem mk_mem (s : SegMem GPow) (v : Cell) : (mk s v).mem = s.mem := by
  unfold mk; split <;> rfl

theorem mk_body (s : SegMem GPow) (v : Cell) : SameBody s.seg (mk s v).seg := by
  unfold mk
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mk_words (s : SegMem GPow) (v : Cell) : (mk s v).seg.used = s.seg.used ∧
    (mk s v).seg.counts = s.seg.counts ∧ (mk s v).seg.nbump = s.seg.nbump ∧
      (mk s v).seg.parLo = s.seg.parLo := by
  unfold mk; split <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem mk_abandoned (s : SegMem GPow) (v : Cell) :
    (mk s v).seg.abandoned = (s.seg.abandoned || !decide (v.state = .written)) := by
  unfold mk
  by_cases h : v.state = .written <;> simp [h, SegMem.abandon]

/-- `readOwn`, from the machine that read the cell. -/
theorem own_eq (s : SegMem GPow) (x : Nat) :
    ({ mk (s.ensure x) (s.mem.cells x) with
        mem := (mk (s.ensure x) (s.mem.cells x)).mem.setCell x
          { (mk (s.ensure x) (s.mem.cells x)).mem.cells x with
            count := ((mk (s.ensure x) (s.mem.cells x)).mem.cells x).count + 1 }
        seg.counts := max (mk (s.ensure x) (s.mem.cells x)).seg.counts
          (((mk (s.ensure x) (s.mem.cells x)).mem.cells x).count + 1)
        seg.nbump := (mk (s.ensure x) (s.mem.cells x)).seg.nbump + 1 } : SegMem GPow) =
      readOwn s x := by
  unfold readOwn mk
  by_cases h : (s.mem.cells x).state = .written <;> simp [h, SegMem.ensure, SegMem.abandon]

theorem setSlot_words (s : SegMem GPow) (x : Nat) (v : Cell) :
    (s.setSlot x v).seg.pending = s.seg.pending ∧ (s.setSlot x v).seg.nbump = s.seg.nbump := by
  unfold SegMem.setSlot; split <;> exact ⟨rfl, rfl⟩

/-! ## Evaluation -/

/-- `abandoned`, `or`ed with a flag. -/
theorem ab_eval (X : BitVec 64) (a b : Bool) :
    (BinOp.apply .or .W8 (BitVec.ofNat 64 (if a = true then 1 else 0))
      (BinOp.apply .merge .W8 X (if b = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))).toNat =
      if (a || b) = true then 1 else 0 := by
  cases a <;> cases b <;>
    simp only [BinOp.apply, low8_replaceLow, Bool.false_eq_true, ↓reduceIte] <;> decide

/-- A byte zero-extended. -/
theorem zext8 {n : Nat} (h : n < 2 ^ 8) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth,
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_ofNat]
  omega

/-- A register's low byte. -/
theorem trunc8 {n : Nat} (h : n < 2 ^ 8) :
    (UnOp.apply .trunc .W8 (BitVec.ofNat 64 n)).toNat = n := by
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

section
variable [Kraken.Labels] {env : Env} {n u : Nat}

/-- The count raised. -/
theorem eval_cnt1 (h : env.load 2 24 4 = BitVec.ofNat 64 n) (hn : n + 1 < 2 ^ 32) :
    cnt1.eval env = BitVec.ofNat 64 (n + 1) := by
  show UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (env.load 2 24 4) (BitVec.ofNat 64 1)) = _
  rw [h, add1_64, trunc32 hn]

/-- `counts`, the largest count. -/
theorem eval_ctsW (h : env.load 2 24 4 = BitVec.ofNat 64 n) (hn : n + 1 < 2 ^ 32)
    (hu : env.load 1 260 4 = BitVec.ofNat 64 u) (hul : u < 2 ^ 32) :
    ctsW.eval env = BitVec.ofNat 64 (max u (n + 1)) := by
  show UnOp.apply .trunc .W32 (if (!CmpOp.apply .ult .W32 (cnt1.eval env) (env.load 1 260 4) &&
    !CmpOp.apply .eq .W32 (cnt1.eval env) (env.load 1 260 4)) = true then cnt1.eval env
      else env.load 1 260 4) = _
  rw [eval_cnt1 h hn, hu, below32 hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : u < 2 ^ 64),
    Nat.mod_eq_of_lt hul]
  by_cases hlt : u < n + 1
  · rw [ite_eq_left (by simpa using hlt), trunc32 hn, Nat.max_eq_right (by omega)]
  · rw [ite_eq_right (by simpa using hlt), trunc32 hul, Nat.max_eq_left (by omega)]

/-- `nbump` raised. -/
theorem eval_nb1 (h : env.load 1 265 1 = BitVec.ofNat 64 n) (hn : n + 1 < 2 ^ 8) :
    nb1.eval env = BitVec.ofNat 64 (n + 1) := by
  show BinOp.apply .add .W8 (env.load 1 265 1) (BitVec.ofNat 64 1) = _
  rw [h, add8_1 hn]

end

theorem toNat_ofNat_of_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

variable [Host] {k : Nat} {c : RCtx} {x : UInt32} {s1 T : SegMem GPow} {v : Cell}

/-! ## The cell read -/

/-- **The cell read**: its limbs loaded, `used` written again, `abandoned` set unless it is written;
an own cell goes on at `70`, another at `97`. -/
theorem cell_stage (hE : c.E.Ok) (hp : Placed SegmentClosure17.code k) (P : c.Pre) (st : MachineState)
    (A : At53 c k x s1 v st) :
    Eventually c.E.tr (AtC c k (if c.s.own x.toNat = true then 70 else 97) x (mk s1 v) v)
      st := by
  obtain ⟨σ1, h1, tb1, B, R, hcell, hoff, h13, h10, h9, hsi, hpc⟩ := A
  have H := B.on.held
  have hs := H.full.seg.own
  have hsc := Scalars.of_full H.full
  have hnw : NoWrap c.sa segBytes := H.disj.1 _ List.mem_cons_self
  let env := renv c.F c.sa st.data [(reg st.data .rax, 32)] [2]
  have hwf : env.WFRo := B.wf1 P hoff
  have hin : OIn c.E env := B.in1 P hoff
  obtain ⟨l0, l1, l2, l3⟩ := cell_loads (env := env) (r := 2) renv_base2 hcell
  have hbp : (env.regs .rbp).toNat % 2 ^ 32 = x.toNat := by
    show (reg st.data .rbp).toNat % _ = _
    rw [R.rbp]; exact ofNat_low32 x
  rw [B.own] at hs
  have w232 : env.load 1 232 4 = BitVec.ofNat 64 c.s.seg.own.2.1 :=
    LoopEnv.load_of_wordAt renv_base1 hs.2.2.1
  have w236 : env.load 1 236 4 = BitVec.ofNat 64 c.s.seg.own.2.2 :=
    LoopEnv.load_of_wordAt renv_base1 hs.2.2.2
  have eA1 : zA1.eval env = decide (x.toNat < c.s.seg.own.1.1) := by
    show ((!CmpOp.apply .ult .W32 (reg st.data .r9) (env.regs .rbp)) &&
      !CmpOp.apply .eq .W32 (reg st.data .r9) (env.regs .rbp)) = _
    rw [h9, below32 (lt_of_wordAt4 hs.1), hbp]
  have eB1 : zB1.eval env = decide (x.toNat < c.s.seg.own.1.2) := by
    show CmpOp.apply .ult .W32 (env.regs .rbp) (reg st.data .rsi) = _
    rw [hsi, ult32_r (lt_of_wordAt4 hs.2.1), hbp]
  have eLo2 : zLo2.eval env = decide (x.toNat < c.s.seg.own.2.1) := by
    show ((!CmpOp.apply .ult .W32 (env.load 1 232 4) (env.regs .rbp)) &&
      !CmpOp.apply .eq .W32 (env.load 1 232 4) (env.regs .rbp)) = _
    rw [w232, below32 (lt_of_wordAt4 hs.2.2.1), hbp]
  have eHi2 : zHi2.eval env = decide (c.s.seg.own.2.2 ≤ x.toNat) := by
    show (!CmpOp.apply .ult .W32 (env.regs .rbp) (env.load 1 236 4)) = _
    rw [w236, past32 (lt_of_wordAt4 hs.2.2.2), hbp]
  have hiff := own_iff c.s x.toNat
  have hult : s1.seg.used < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hsc.used) (by norm_num)
  obtain ⟨eu, ec, en, ep⟩ := mk_words s1 v
  have fin : ∀ {i : Nat} {cs : List (SBool × Bool)} (S : SState), (cellX i cs).ok S = true →
      ∀ st1 : MachineState, Match env S st1.data → i = (if c.s.own x.toNat = true then 70 else 97) →
      st1.pc = Host.addrOf (k + i) → Eventually c.E.tr
        (AtC c k (if c.s.own x.toNat = true then 70 else 97) x (mk s1 v) v) st1 := by
    intro i cs S hS st1 hm1 hi hpc1
    obtain ⟨R1, O⟩ := R.leaf hm1 hS
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept_ro hwf
    have hr1 : env.regions[1]? = some (c.sa, 272) := rfl
    let X : BitVec 64 → Prop := fun p ↦ InRange (c.sa + BitVec.ofNat 64 248) 8 p ∨
      InRange (c.sa + BitVec.ofNat 64 264) 1 p
    have hw : SameOutside st.data.dmem st1.data.dmem X := leaf_outside hwf hm1 O.mem
      ⟨⟨c.sa, 272, rfl, fun _ h ↦ .inl h⟩, ⟨c.sa, 272, rfl, fun _ h ↦ .inr h⟩, trivial⟩
    have num : ∀ o n p, o < 272 → o + n ≤ 272 → (InRange (c.sa + BitVec.ofNat 64 o) n p ↔
        c.sa.toNat + o ≤ p.toNat ∧ p.toNat < c.sa.toNat + o + n) := fun o n p h1 h2 ↦
      inR_iff hnw h1 h2
    have hX : ∀ p, X p → c.sa.toNat + 248 ≤ p.toNat ∧ p.toNat < c.sa.toNat + 266 ∧
        (p.toNat < c.sa.toNat + 256 ∨ p.toNat = c.sa.toNat + 264) := by
      rintro p (h | h) <;> rw [num _ _ p (by decide) (by decide)] at h <;> omega
    have keep : ∀ o n, o < 272 → o + n ≤ 272 → 256 ≤ o → (o + n ≤ 264 ∨ 265 ≤ o) →
        AgreeAt st.data.dmem st1.data.dmem (c.sa + BitVec.ofNat 64 o) n := fun o n h1 h2 h3 h4 ↦
      AgreeAt.of_inRange fun p hp ↦ hw p fun h ↦ by
        rw [num _ _ p h1 h2] at hp
        have := hX p h
        omega
    have wu : WordAt st1.data.dmem (c.sa + BitVec.ofNat 64 248) 8 s1.seg.used :=
      word_of_write hm1 hr1 (o := 248) (n := 8) (by decide) (v := .reg .r10)
        (fun j hj ↦ by rw [O.mem]; exact findWrite_head hj)
        (by
          show (reg st.data .r10).toNat = _
          rw [h10, toNat_ofNat_of_lt hult])
        (lt_of_lt_of_eq hult (by norm_num))
    have wa : WordAt st1.data.dmem (c.sa + BitVec.ofNat 64 264) 1
        (if (mk s1 v).seg.abandoned = true then 1 else 0) := by
      refine word_of_write hm1 hr1 (o := 264) (n := 1) (by decide) (v := abW)
        (fun j hj ↦ by rw [O.mem]; interval_cases j; rfl) ?_ (by split <;> decide)
      have e1 : env.load 1 264 1 = BitVec.ofNat 64 (if s1.seg.abandoned = true then 1 else 0) :=
        LoopEnv.load_of_wordAt renv_base1 hsc.abandoned
      have e2 : zNW.eval env = !decide (v.state = .written) := by
        show (!CmpOp.apply .eq .W8 (env.load 2 28 1) (BitVec.ofNat 64 2)) = _
        rw [l3]
        cases v.state <;> decide
      show (BinOp.apply .or .W8 (env.load 1 264 1) (BinOp.apply .merge .W8 _
        (if zNW.eval env = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))).toNat = _
      rw [e1, e2, ab_eval, mk_abandoned]
    have hh : SegHeld σ1 st1.data.dmem c.sa h1 (mk s1 v) c.pg c.pgt c.ga c.n c.gh tb1 := by
      refine H.scalars hk1 (fun p _ hn ↦ hw p fun h ↦ hn ?_) (mk_mem s1 v) (mk_body s1 v)
        ⟨by rw [eu]; exact wu, by rw [ep]; exact WordAt.of_agree hsc.parLo (keep 256 4 (by decide)
            (by decide) (by decide) (by decide)),
          by rw [ec]; exact WordAt.of_agree hsc.counts (keep 260 4 (by decide) (by decide) (by decide)
            (by decide)), wa,
          by rw [en]; exact WordAt.of_agree hsc.nbump (keep 265 1 (by decide) (by decide) (by decide)
            (by decide))⟩
      have := hX p h
      show InRange (c.sa + BitVec.ofNat 64 248) 18 p
      rw [num _ _ p (by decide) (by decide)]
      omega
    refine .done _ ⟨σ1, h1, tb1, B.write P hk1 hw (fun p h ↦ .inl (.inl ?_)) rfl (fun _ h ↦ h) hh
      (by rw [mk_mem]) (mk_ranges s1 v), R1, (O.ks .r13 (by simp)).trans h13,
      (O.rv (.r8, .load 2 0 8) (by simp)).trans l0, (O.rv (.r11, .load 2 8 8) (by simp)).trans l1,
      (O.rv (.r14, .load 2 16 8) (by simp)).trans l2, hi ▸ hpc1⟩
    have := hX p h
    show InRange c.sa segBytes p
    rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat hnw]
    dsimp only [segBytes]
    omega
  have b1 : ∀ {p : Prop} [Decidable p], decide p = true → p := fun h ↦ of_decide_eq_true h
  have b0 : ∀ {p : Prop} [Decidable p], decide p = false → ¬ p := fun h ↦ of_decide_eq_false h
  have own0 : ¬ ((c.s.seg.own.1.1 ≤ x.toNat ∧ x.toNat < c.s.seg.own.1.2) ∨
      (c.s.seg.own.2.1 ≤ x.toNat ∧ x.toNat < c.s.seg.own.2.2)) →
      97 = if c.s.own x.toNat = true then 70 else 97 := fun hn ↦
    (ite_eq_right fun h' ↦ hn (hiff.1 h')).symm
  have own1 : (c.s.seg.own.1.1 ≤ x.toNat ∧ x.toNat < c.s.seg.own.1.2) ∨
      (c.s.seg.own.2.1 ≤ x.toNat ∧ x.toNat < c.s.seg.own.2.2) →
      70 = if c.s.own x.toNat = true then 70 else 97 := fun hn ↦ (ite_eq_left (hiff.2 hn)).symm
  refine walk_exp hE hp cell_walk hwf hin (by simp [cellE, cellX, AllOf, Stop.RetOk]) hpc (R.matchAt rfl)
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_,
      fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · obtain ⟨hc1, hc2, -⟩ := hc
    have c1 := b1 (eLo2.symm.trans hc1); have c2 := b1 (eA1.symm.trans hc2)
    exact fin S hS st1 hm1 (own0 (by omega)) hpc1
  · obtain ⟨hc1, hc2, hc3, -⟩ := hc
    have c1 := b1 (eHi2.symm.trans hc1); have c3 := b1 (eA1.symm.trans hc3)
    exact fin S hS st1 hm1 (own0 (by omega)) hpc1
  · obtain ⟨hc1, hc2, hc3, -⟩ := hc
    have c1 := b0 (eHi2.symm.trans hc1); have c2 := b0 (eLo2.symm.trans hc2)
    exact fin S hS st1 hm1 (own1 (.inr (by omega))) hpc1
  · obtain ⟨hc1, hc2, -⟩ := hc
    have c1 := b1 (eB1.symm.trans hc1); have c2 := b0 (eA1.symm.trans hc2)
    exact fin S hS st1 hm1 (own1 (.inl (by omega))) hpc1
  · obtain ⟨hc1, hc2, hc3, -⟩ := hc
    have c1 := b1 (eLo2.symm.trans hc1); have c2 := b0 (eB1.symm.trans hc2)
    exact fin S hS st1 hm1 (own0 (by omega)) hpc1
  · obtain ⟨hc1, hc2, hc3, hc4, -⟩ := hc
    have c1 := b1 (eHi2.symm.trans hc1); have c3 := b0 (eB1.symm.trans hc3)
    exact fin S hS st1 hm1 (own0 (by omega)) hpc1
  · obtain ⟨hc1, hc2, hc3, hc4, -⟩ := hc
    have c1 := b0 (eHi2.symm.trans hc1); have c2 := b0 (eLo2.symm.trans hc2)
    exact fin S hS st1 hm1 (own1 (.inr (by omega))) hpc1

/-! ## An own cell -/

/-- **An own cell counted**: its count, `counts` and `nbump` raised. -/
theorem own_stage (hE : c.E.Ok) (hp : Placed SegmentClosure17.code k) (P : c.Pre) (hx : x.toNat = u32Arg c.m0 .r8)
    (ho : c.s.own x.toNat = true) (st : MachineState)
    (A : AtC c k 70 x (mk (c.s.ensure x.toNat) (c.s.mem.cells x.toNat)) (c.s.mem.cells x.toNat) st) :
    Eventually c.E.tr (fun st' ↦ AtRet c k x st' ∨ c.E.Stp st') st := by
  obtain ⟨σ1, h1, tb1, B, R, h13, h8, h11, h14, hpc⟩ := A
  set T := mk (c.s.ensure x.toNat) (c.s.mem.cells x.toNat) with hT
  set v := c.s.mem.cells x.toNat with hv
  have hTo : T.own x.toNat = true := by
    unfold SegMem.own at ho ⊢
    rw [hT, mk_own]; exact ho
  have hTv : T.mem.cells x.toNat = v := by rw [hT, mk_mem]; rfl
  obtain ⟨-, eTc, eTn, -⟩ := mk_words (c.s.ensure x.toNat) v
  have hcnt : v.count + 1 < 2 ^ 32 := by
    have h := P.2.2.2.1
    rw [← hx, show c.s.slot x.toNat = (v, c.s) by simp [SegMem.slot, ho, hv]] at h
    exact h
  have hnb : T.seg.nbump + 1 < 2 ^ 8 := by rw [hT, eTn]; exact P.2.2.1
  have H := B.on.held
  have hnlt : c.n < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt H.full.pages.2) (by norm_num)
  let env := renv c.F c.sa st.data [] []
  have hwf : env.WFRo := B.wf0 P
  have hin : OIn c.E env := B.in0 P
  have w80 : env.load 1 80 8 = BitVec.ofNat 64 c.n :=
    LoopEnv.load_of_wordAt renv_base1 H.full.pages.2
  have ePg : zPg.eval env = !decide (x.toNat / 65536 < c.n) := eval_zPg h13 w80 hnlt
  refine walk_exp hE hp own_walk hwf hin (by simp [ownE, failX, AllOf, Stop.RetOk]) hpc R.match0
    ⟨fun S hS st1 hm1 hc hpc1 ↦ ?_, fun S hS st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · have h1 := P.acc.seg.paged x.toNat ho
    have h2 := ePg.symm.trans hc.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h2
    unfold pageCells at h1
    omega
  have hpage : x.toNat / 65536 < c.n := by
    have := ePg.symm.trans hc.1
    simpa using this
  obtain ⟨R1, O⟩ := R.leaf hm1 hS
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
  have B1 : RB c σ1 h1 T tb1 st1.data.dmem := hd ▸ B
  -- The page's pointer.
  set i := x.toNat / 65536 with hi
  have hxn : x.toNat < pageCells * c.n := by show x.toNat < 65536 * c.n; omega
  have hpt : (c.pgt, 8 * c.n) ∈ (segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh T.mem.g).tail := by
    simp [segRegions]
  have hpm : (c.pg i, cellBytes * pageCells) ∈
      (segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh T.mem.g).tail := by
    simp only [segRegions, List.cons_append, List.tail_cons, List.mem_cons, List.mem_append]
    exact .inr (.inr (.inl (.inl (List.mem_map.2 ⟨i, List.mem_range.2 hpage, rfl⟩))))
  set q := c.pgt + BitVec.ofNat 64 (8 * i) with hq
  let env1 := renv c.F c.sa st1.data [(q, 8)] [2]
  have hoffq := B1.off P hpt (o := 8 * i) (k := 8) (by show 8 * i + 8 ≤ 8 * c.n; omega) (Nat.succ_pos 7)
    fun j hj ↦ P.acc.seg.pgt _ _ (inRange_of_off (B1.on.held.disj.1 _ (List.mem_of_mem_tail hpt)) (o := 8 * i) (k := 8)
      (by show 8 * i + 8 ≤ 8 * c.n; omega) (inRange_off0 hj))
  have hwf1 : env1.WFRo := B1.wf1 P hoffq
  have hin1 : OIn c.E env1 := B1.in1 P hoffq
  have hb2 : env1.base 2 = q := renv_base2
  have hmp : Match env1 pageS st1.data := by
    refine match_body ⟨rfl, trivial⟩ R1.rsp R1.r12 trivial ⟨?_, trivial⟩
    dsimp only
    rw [eval_mkAdd64, eval_mkBin, ofInt0, hb2]
    show reg st1.data .rsi + BinOp.apply .mul .W64 (reg st1.data .rax) (BitVec.ofNat 64 8) = _
    have e1 : reg st1.data .rsi = c.pgt := by
      refine (O.rv (.rsi, .load 1 72 8) (by simp)).trans ?_
      refine (load_eval (v := c.pgt.toNat) ?_).trans (toNat_ofNat_toNat _)
      rw [renv_base1]; exact H.full.pages.1
    rw [e1, (O.rv (.rax, pgNo) (by simp)).trans (eval_pgNo h13), mul8_eq]
  refine walk_exp hE hp page_walk hwf1 hin1 (by simp [pageE, AllOf, Stop.RetOk]) hpc1 hmp
    ⟨fun S2 hS2 st2 hm2 _ hpc2 ↦ ?_, trivial⟩
  obtain ⟨R2, O2⟩ := R1.leaf hm2 hS2
  have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq_ro hwf1 O2.mem
  have B2 : RB c σ1 h1 T tb1 st2.data.dmem := hd2 ▸ B1
  have H2 := B2.on.held
  -- The cell.
  let A := cellAddr c.pg x.toNat
  have hca : A = c.pg i + BitVec.ofNat 64 (32 * (x.toNat % 65536)) := rfl
  have hr : segReads T.seg x.toNat = true := by
    show (segOwn T.seg x.toNat || _) = true
    rw [show segOwn T.seg x.toNat = T.own x.toNat from rfl, hTo]; rfl
  have hcell : CellAt st2.data.dmem A v := hTv ▸ H2.cells _ hxn hr
  have hoff : Off c.E c.F c.sa st2.data.dmem A 32 := by
    rw [hca]
    exact B2.off P hpm (by show 32 * (x.toNat % 65536) + 32 ≤ 32 * 65536; omega) (by decide)
      fun j hj ↦ (B2.cellE P hxn hTo _ (hca ▸ inRange_off0 hj)).1
  let env2 := renv c.F c.sa st2.data [(A, 32)] []
  have hwf2 : env2.WFRo := B2.wf1 P hoff
  have hin2 : OIn c.E env2 := B2.in1w P fun j hj ↦ B2.cellE P hxn hTo _ (inRange_off0 hj)
  have hmc : Match env2 cntS st2.data := by
    refine match_body ⟨rfl, trivial⟩ R2.rsp R2.r12 trivial ⟨?_, trivial⟩
    dsimp only
    rw [eval_mkAdd64, ofInt0, show env2.base 2 = A from renv_base2]
    show reg st2.data .rax + reg st2.data .rdi = _
    have e1 : reg st2.data .rax = c.pg i := by
      refine (O2.rv (.rax, .load 2 0 8) (by simp)).trans ?_
      refine (load_eval (v := (c.pg i).toNat) ?_).trans (toNat_ofNat_toNat _)
      rw [hb2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact B1.on.held.page i hpage
    rw [e1, (O2.rv (.rdi, pgOff) (by simp)).trans
      (eval_pgOff ((O.ks .r13 (by simp)).trans h13)), hca]
  have h8' : reg st2.data .r8 = v.word.c0.lane.toBitVec :=
    (O2.ks .r8 (by simp)).trans ((O.ks .r8 (by simp)).trans h8)
  have h11' : reg st2.data .r11 = v.word.c1.lane.toBitVec :=
    (O2.ks .r11 (by simp)).trans ((O.ks .r11 (by simp)).trans h11)
  have h14' : reg st2.data .r14 = v.word.c2.lane.toBitVec :=
    (O2.ks .r14 (by simp)).trans ((O.ks .r14 (by simp)).trans h14)
  have eK : zK.eval env2 = decide (v.word.c1 = 0 ∧ v.word.c2 = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (reg st2.data .r14) (reg st2.data .r11))
      (BitVec.ofNat 64 0) = _
    rw [h14', h11', k_test]
  -- The three counts.
  have hsc := Scalars.of_full H2.full
  have hnw : NoWrap c.sa segBytes := H2.disj.1 _ List.mem_cons_self
  have lc : env2.load 2 24 4 = BitVec.ofNat 64 v.count :=
    LoopEnv.load_of_wordAt (b := A) renv_base2 hcell.count
  have lu : env2.load 1 260 4 = BitVec.ofNat 64 T.seg.counts :=
    LoopEnv.load_of_wordAt renv_base1 hsc.counts
  have ln : env2.load 1 265 1 = BitVec.ofNat 64 T.seg.nbump :=
    LoopEnv.load_of_wordAt renv_base1 hsc.nbump
  have hcl := lt_of_wordAt4 hsc.counts
  have fin : ∀ {j : Nat} {b : Bool} (S : SState), (cntX j b).ok S = true →
      ∀ st3 : MachineState, Match env2 S st3.data →
      j = (if v.word.c1 = 0 ∧ v.word.c2 = 0 then 126 else 90) → st3.pc = Host.addrOf (k + j) →
      Eventually c.E.tr (fun st' ↦ AtRet c k x st' ∨ c.E.Stp st') st3 := by
    intro j b S3 hS3 st3 hm3 hj hpc3
    obtain ⟨R3, O3⟩ := R2.leaf hm3 hS3
    have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
    have hr1 : env2.regions[1]? = some (c.sa, 272) := rfl
    have hr2 : env2.regions[2]? = some (A, 32) := rfl
    let X : BitVec 64 → Prop := fun p ↦ InRange (c.sa + BitVec.ofNat 64 265) 1 p ∨
      InRange (c.sa + BitVec.ofNat 64 260) 4 p ∨ InRange (A + BitVec.ofNat 64 24) 4 p
    have hw : SameOutside st2.data.dmem st3.data.dmem X := leaf_outside hwf2 hm3 O3.mem
      ⟨⟨c.sa, 272, rfl, fun _ h ↦ .inl h⟩, ⟨c.sa, 272, rfl, fun _ h ↦ .inr (.inl h)⟩,
        ⟨A, 32, rfl, fun _ h ↦ .inr (.inr h)⟩, trivial⟩
    have wn : WordAt st3.data.dmem (c.sa + BitVec.ofNat 64 265) 1 (T.seg.nbump + 1) :=
      word_of_write hm3 hr1 (o := 265) (n := 1) (by decide) (v := nb1)
        (fun j hj ↦ by rw [O3.mem]; exact findWrite_head hj)
        (by rw [eval_nb1 ln hnb, toNat_ofNat_of_lt (by omega)]) (lt_of_lt_of_eq hnb (by norm_num))
    have wu : WordAt st3.data.dmem (c.sa + BitVec.ofNat 64 260) 4 (max T.seg.counts (v.count + 1)) :=
      word_of_write hm3 hr1 (o := 260) (n := 4) (by decide) (v := ctsW)
        (fun j hj ↦ by rw [O3.mem]; interval_cases j <;> rfl)
        (by rw [eval_ctsW lc hcnt lu hcl, toNat_ofNat_of_lt (by omega)])
        (lt_of_lt_of_eq (by omega : _ < 2 ^ 32) (by norm_num))
    have wc : WordAt st3.data.dmem (A + BitVec.ofNat 64 24) 4 (v.count + 1) :=
      word_of_write hm3 hr2 (o := 24) (n := 4) (by decide) (v := cnt1)
        (fun j hj ↦ by rw [O3.mem]; interval_cases j <;> rfl)
        (by rw [eval_cnt1 lc hcnt, toNat_ofNat_of_lt (by omega)]) (lt_of_lt_of_eq hcnt (by norm_num))
    have hh := H2.bumpOwn hk3 hTo hxn (fun p _ n1 n2 n3 ↦ hw p (by
      rintro (h | h | h)
      · exact n3 h
      · exact n2 h
      · exact n1 h)) (by rw [hTv]; exact wc) (by rw [hTv]; exact wu) wn
    have B3 := B2.write P hk3 hw (fun p h ↦ .inl (by
      rcases h with h | h | h
      · exact .inl (ProverX64V3Clmul.Execute.SegWalk.inRange_of_off hnw (by decide) h)
      · exact .inl (ProverX64V3Clmul.Execute.SegWalk.inRange_of_off hnw (by decide) h)
      · exact .inr (.inr ⟨x.toNat, hxn, hTo,
          ProverX64V3Clmul.Execute.SegWalk.inRange_of_off hoff.2.1 (by decide) h⟩)))
      rfl (fun _ h ↦ h) hh rfl ⟨rfl, rfl, rfl⟩
    have eR : c.s.read x.toNat = (v.word, v.count, readOwn c.s x.toNat) := read_own ho
    refine .done _ (.inl ⟨σ1, h1, tb1, ?_, R3, ?_, ?_, ?_⟩)
    · rw [eR, ← own_eq]; exact B3
    · rw [eR]; exact (O3.ks .r8 (by simp)).trans h8'
    · rw [eR, (O3.rv (.r13, .load 2 24 4) (by simp)).trans lc, toNat_ofNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [eR, hpc3, hj]
  refine walk_exp hE hp cnt_walk hwf2 hin2 (by simp [cntE, cntX, AllOf, Stop.RetOk]) hpc2 hmc
    ⟨fun S hS st3 hm3 hc hpc3 ↦ fin S hS st3 hm3 ?_ hpc3,
      fun S hS st3 hm3 hc hpc3 ↦ fin S hS st3 hm3 ?_ hpc3, trivial⟩
  · exact (ite_eq_left (of_decide_eq_true (eK.symm.trans hc.1))).symm
  · exact (ite_eq_right (of_decide_eq_false (eK.symm.trans hc.1))).symm

/-! ## A cell of the overlay -/

omit [Host] in
/-- The locals, in memory that agrees on them. -/
theorem Loc.of_agree {d d' : DataMem} (h : Loc c v d) (hF : NoWrap c.F fr)
    (hag : ∀ p, InRange (c.F + 8#64) 40 p → d'.get? p = d.get? p) : Loc c v d' := by
  have sub : ∀ o, 8 ≤ o → o + 8 ≤ 48 → AgreeAt d d' (c.F + BitVec.ofNat 64 o) 8 := fun o h1 h2 ↦
    AgreeAt.of_inRange fun p hp ↦ hag p (by
      show InRange (c.F + BitVec.ofNat 64 8) 40 p
      rw [inR_iff hF (by unfold fr; omega) (by unfold fr; omega)] at hp ⊢
      omega)
  exact ⟨WordAt.of_agree h.1 (sub 32 (by decide) (by decide)),
    WordAt.of_agree h.2 (sub 24 (by decide) (by decide))⟩

/-- **The overlay cell counted**: the limbs spilled, `over` again, its count raised. -/
theorem over2_stage (hE : c.E.Ok) (hp : Placed SegmentClosure17.code k) (P : c.Pre) (hO : OverE c.E c.rt c.S)
    (ho : c.s.own x.toNat = false) (hov : T.over x.toNat = (v, T)) (hcnt : v.count + 1 < 2 ^ 32)
    (st : MachineState) (A : AtC c k 97 x T v st) :
    Eventually c.E.tr (fun st' ↦ AtP c k 140 x (cntOver T x.toNat) v st' ∨
      AtP c k 112 x (cntOver T x.toNat) v st' ∨ c.E.Stp st') st := by
  obtain ⟨σ1, h1, tb1, B, R, -, h8, h11, h14, hpc⟩ := A
  have hwf := B.wf0 P (ret := (Host.addrOf (k + 104)).toBitVec)
  have hin := B.in0 P (ret := (Host.addrOf (k + 104)).toBitVec)
  have hF := (B.base P).frameNw
  refine walk_exp hE hp ov2_walk hwf hin ⟨rfl, trivial⟩ hpc R.match0 ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, O⟩ := R.call hm1 hS
  have hr0 : (renv c.F c.sa st.data [] [] (Host.addrOf (k + 104)).toBitVec).regions[0]? =
    some (c.F, fr) := rfl
  have B1 := B.locals P (hm1.kept_ro hwf) (leaf_outside hwf hm1 O.mem
    ⟨⟨c.F, fr, rfl, fun _ h' ↦ P.loc_low (o := 0) (by decide) (by decide) h'⟩,
      ⟨c.F, fr, rfl, fun _ h' ↦ P.loc_low (o := 40) (by decide) (by decide) h'⟩,
      ⟨c.F, fr, rfl, fun _ h' ↦ P.loc_low (o := 16) (by decide) (by decide) h'⟩,
      ⟨c.F, fr, rfl, fun _ h' ↦ P.loc_low (o := 32) (by decide) (by decide) h'⟩,
      ⟨c.F, fr, rfl, fun _ h' ↦ P.loc_low (o := 24) (by decide) (by decide) h'⟩, trivial⟩)
  have L1 : Loc c v st1.data.dmem :=
    ⟨word_of_write hm1 hr0 (o := 32) (n := 8) (by decide) (v := .reg .r8)
        (fun j hj ↦ by rw [O.mem]; interval_cases j <;> rfl)
        (congrArg BitVec.toNat h8) (v.word.c0.lane.toBitVec.isLt),
      word_of_write hm1 hr0 (o := 24) (n := 8) (by decide) (v := .reg .r11)
        (fun j hj ↦ by rw [O.mem]; interval_cases j <;> rfl)
        (congrArg BitVec.toNat h11) (v.word.c1.lane.toBitVec.isLt)⟩
  have hrdi : reg st1.data .rdi = c.sa := by
    refine (O.rv (.rdi, .ptr 1 0) (by simp)).trans ?_
    show (renv c.F c.sa st.data [] [] _).base 1 + BitVec.ofInt 64 0 = _
    rw [renv_base1, ofInt0]
  have hrsi : reg st1.data .rsi = BitVec.ofNat 64 x.toNat :=
    (O.rv (.rsi, t32 .rbp) (by simp)).trans (eval_t32 (by
      show (reg st.data .rbp).toNat % _ = _
      rw [R.rbp]; exact ofNat_low32 x))
  refine over_call P hO B1 r1 hrdi hrsi r5 hpc1 (fun st2 h2 hpc2 ↦ ?_) fun _ h ↦ .inr (.inr h)
  rw [hov] at h2
  dsimp only at h2
  obtain ⟨σ2, h2, tb2, j, B2, hj, hfj, hkj, hrax2, hcell2, hsv, hloc, hdf2, hrsp2⟩ := h2
  have R2 : Rg c x st2.data := ⟨hrsp2, (hsv _ rfl).trans r2, (hsv _ rfl).trans r3,
    (hsv _ rfl).trans r4, hdf2⟩
  have L2 : Loc c v st2.data.dmem := L1.of_agree hF hloc
  have h14' : reg st2.data .r14 = v.word.c2.lane.toBitVec :=
    (hsv _ rfl).trans ((O.ks .r14 (by simp)).trans h14)
  have H2 := B2.on.held
  have hoff : Off c.E c.F c.sa st2.data.dmem (reg st2.data .rax) 32 := by
    rw [hrax2]; exact B2.bucketOff P hj hfj
  let env := renv c.F c.sa st2.data [(reg st2.data .rax, 32)] []
  have hwf2 : env.WFRo := B2.wf1 P hoff
  obtain ⟨b, hb, o, hle, hbo⟩ := H2.overCell_at hj hfj
  have hin2 : OIn c.E env := B2.in1w P fun i hi ↦ B2.blockE P hb (by
    rw [hrax2, hbo]
    exact inRange_of_off (H2.disj.1 b (mem_segRegions hb)) hle (inRange_off0 hi))
  have L := segLoads (env := env) H2 renv_base1
  have hTo : T.own x.toNat = false := by
    unfold SegMem.own at ho ⊢
    rw [B2.own]; exact ho
  have lc : env.load 2 24 4 = BitVec.ofNat 64 v.count :=
    LoopEnv.load_of_wordAt (b := reg st2.data .rax) renv_base2 hcell2.count
  -- The machine after.
  have eT : cntOver T x.toNat = T.setSlot x.toNat { v with count := v.count + 1 } := by
    unfold cntOver; rw [hov]
  obtain ⟨eP, eN⟩ := setSlot_words T x.toNat { v with count := v.count + 1 }
  obtain ⟨-, -, -, -, -, -, -, l8, lpc⟩ := L.lt
  have hcap := h2.x.pending.cap.isLt
  have eF : zFull.eval env = decide (T.seg.pending.size = h2.x.pending.cap.toNat) := by
    show CmpOp.apply .eq .W64 ((Sym.load 1 64 8).eval env) ((Sym.load 1 48 8).eval env) = _
    rw [L.plen, L.pcap, LoopEnv.eq_eval (by omega) hcap]
  have fin : ∀ {i : Nat} {q : Bool} (S : SState), (bmpX i q).ok S = true →
      ∀ st3 : MachineState, Match env S st3.data →
      (i = 112 → T.seg.pending.size < h2.x.pending.cap.toNat) →
      (i = 140 → T.seg.pending.size = h2.x.pending.cap.toNat) → st3.pc = Host.addrOf (k + i) →
      AtP c k i x (cntOver T x.toNat) v st3 := by
    intro i q S3 hS3 st3 hm3 hroom hfull hpc3
    obtain ⟨R3, O3⟩ := R2.leaf hm3 hS3
    have hk3 : Kept st2.data.dmem st3.data.dmem := hm3.kept_ro hwf2
    have hr2 : env.regions[2]? = some (reg st2.data .rax, 32) := rfl
    have hw : SameOutside st2.data.dmem st3.data.dmem
        (InRange (reg st2.data .rax + BitVec.ofNat 64 24) 4) := leaf_outside hwf2 hm3 O3.mem
      ⟨⟨reg st2.data .rax, 32, rfl, fun _ h ↦ h⟩, trivial⟩
    have e32 : reg st2.data .rax + BitVec.ofNat 64 24 = bucketAt h2.x.overCtrl j + 32#64 := by
      rw [hrax2, BitVec.add_assoc]; rfl
    have wc : WordAt st3.data.dmem (reg st2.data .rax + BitVec.ofNat 64 24) 4 (v.count + 1) :=
      word_of_write hm3 hr2 (o := 24) (n := 4) (by decide) (v := cnt1)
        (fun j hj ↦ by rw [O3.mem]; exact findWrite_head hj)
        (by rw [eval_cnt1 lc hcnt, toNat_ofNat_of_lt (by omega)]) (lt_of_lt_of_eq hcnt (by norm_num))
    have hin : ∀ p, InRange (reg st2.data .rax + BitVec.ofNat 64 24) 4 p →
        InRange (reg st2.data .rax) 32 p := fun p h ↦
      ProverX64V3Clmul.Execute.SegWalk.inRange_of_off hoff.2.1 (by decide) h
    have hh := H2.countOver hk3 hTo hj hfj hkj (hrax2 ▸ hcell2)
      (fun p _ hn ↦ hw p fun h ↦ hn (e32 ▸ h)) (e32 ▸ wc)
    have B3 := B2.write (h2 := h2.setOver j { v with count := v.count + 1 }) P hk3 hw
      (fun p h ↦ .inl (.inr (.inl ⟨b, hb, by
      have h' := hin p h
      rw [hrax2, hbo] at h'
      exact ProverX64V3Clmul.Execute.SegWalk.inRange_of_off (H2.disj.1 b (mem_segRegions hb)) hle
        h'⟩))) rfl (fun _ h ↦ h) hh (setSlot_g _ _ _) (SegMem.setSlot_ranges _ _ _)
    have hloc3 : ∀ p, InRange (c.F + 8#64) 40 p → st3.data.dmem.get? p = st2.data.dmem.get? p :=
      fun p hp' ↦ hw p fun h ↦ by
        have h40 : InRange c.F fr p := ProverX64V3Clmul.Execute.SegWalk.inRange_of_off (o := 8) hF
          (by decide) hp'
        exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hF hoff.2.1 hoff.2.2.1 h40 (hin p h)
    refine ⟨σ2, _, tb2, eT ▸ B3, R3, L2.of_agree hF hloc3, fun hi ↦ ?_, fun hi ↦ ?_,
      (O3.rv (.r13, .load 2 24 4) (by simp)).trans lc, (O3.ks .r14 (by simp)).trans h14', ?_, ?_, hpc3⟩
    · rw [eT, eP]; exact hroom hi
    · rw [eT, eP]; exact hfull hi
    · rw [eT, eP]; exact (O3.rv (.r15, .load 1 64 8) (by simp)).trans L.plen
    · rw [eT, eN]
      refine (O3.rv (.rcx, .un (.zext .W8) .W32 (.load 1 265 1)) (by simp)).trans ?_
      show UnOp.apply (.zext .W8) .W32 ((Sym.load 1 265 1).eval env) = _
      rw [L.nbump, zext8 l8]
  refine walk_exp hE hp bmp_walk hwf2 hin2 (by simp [bmpE, bmpX, AllOf, Stop.RetOk]) hpc2 (R2.matchAt rfl)
    ⟨fun S hS st3 hm3 hc hpc3 ↦ .done _ (.inl (fin S hS st3 hm3 (fun h ↦ absurd h (by decide))
        (fun _ ↦ of_decide_eq_true (eF.symm.trans hc.1)) hpc3)),
      fun S hS st3 hm3 hc hpc3 ↦ .done _ (.inr (.inl (fin S hS st3 hm3 (fun _ ↦ ?_) (fun h ↦ absurd h (by decide)) hpc3))), trivial⟩
  have := of_decide_eq_false (eF.symm.trans hc.1)
  omega

/-- **The pending counts' `grow_one`**: room for one more. -/
theorem grow_stage (hE : c.E.Ok) (hp : Placed SegmentClosure17.code k) (P : c.Pre)
    (hgo : GrowOneE c.E Arith.Reads.RC.pendGrowLabel 8 4 c.rt c.S) (hnb : T.seg.nbump < 2 ^ 8)
    (hfit : ∀ {hd : VecHdr}, T.seg.pending.size = hd.cap.toNat → AnyStop c.E ∨ ProverX64V3Clmul.Runtime.GrowFits 8 hd)
    (st : MachineState) (A : AtP c k 140 x T v st) :
    Eventually c.E.tr (fun st' ↦ AtP c k 112 x T v st' ∨ c.E.Stp st') st := by
  obtain ⟨σ1, h1, tb1, B, R, L0, -, hfull, h13, h14, h15, hcx, hpc⟩ := A
  have hwf := B.wf0 P (ret := (Host.addrOf (k + 143)).toBitVec)
  have hin := B.in0 P (ret := (Host.addrOf (k + 143)).toBitVec)
  have hF := (B.base P).frameNw
  refine walk_exp hE hp grw_walk hwf hin ⟨rfl, trivial⟩ hpc R.match0 ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, O⟩ := R.call hm1 hS
  have hr0 : (renv c.F c.sa st.data [] [] (Host.addrOf (k + 143)).toBitVec).regions[0]? =
    some (c.F, fr) := rfl
  let X : BitVec 64 → Prop := fun p ↦ InRange (c.F + BitVec.ofNat 64 0) 8 p ∨
    InRange (c.F + BitVec.ofNat 64 15) 1 p
  have hw : SameOutside st.data.dmem st1.data.dmem X := leaf_outside hwf hm1 O.mem
    ⟨⟨c.F, fr, rfl, fun _ h ↦ .inl h⟩, ⟨c.F, fr, rfl, fun _ h ↦ .inr h⟩, trivial⟩
  have B1 := B.locals P (hm1.kept_ro hwf) (fun p hp' ↦ hw p fun h ↦ hp' (h.elim
    (P.loc_low (by decide) (by decide)) (P.loc_low (by decide) (by decide))))
  have fnum : ∀ o n p, o < fr → o + n ≤ fr → (InRange (c.F + BitVec.ofNat 64 o) n p ↔
      c.F.toNat + o ≤ p.toNat ∧ p.toNat < c.F.toNat + o + n) := fun o n p h1 h2 ↦ inR_iff hF h1 h2
  have keep : ∀ o, 16 ≤ o → o + 8 ≤ fr →
      AgreeAt st.data.dmem st1.data.dmem (c.F + BitVec.ofNat 64 o) 8 := fun o h1 h2 ↦
    AgreeAt.of_inRange fun p hp' ↦ hw p (by
      rw [fnum _ _ p (by omega) h2] at hp'
      rintro (h | h) <;> rw [fnum _ _ p (by decide) (by decide)] at h <;> omega)
  have L1 : Loc c v st1.data.dmem := ⟨WordAt.of_agree L0.1 (keep 32 (by decide) (by decide)),
    WordAt.of_agree L0.2 (keep 24 (by decide) (by decide))⟩
  have w15 : WordAt st1.data.dmem (c.F + BitVec.ofNat 64 15) 1 T.seg.nbump :=
    word_of_write hm1 hr0 (o := 15) (n := 1) (by decide) (v := .un .trunc .W8 (.reg .rcx))
      (fun j hj ↦ by rw [O.mem]; interval_cases j; rfl)
      (by
        show (UnOp.apply .trunc .W8 (reg st.data .rcx)).toNat = _
        rw [hcx, trunc8 hnb]) (lt_of_lt_of_eq hnb (by norm_num))
  have hrdi : reg st1.data .rdi = c.sa + BitVec.ofNat 64 (SegVec.off .pending) := by
    refine (O.rv (.rdi, .ptr 1 48) (by simp)).trans ?_
    show (renv c.F c.sa st.data [] [] _).base 1 + BitVec.ofInt 64 48 = _
    rw [renv_base1]; rfl
  have hw0 : SameOutside st1.data.dmem st1.data.dmem (InRange c.F 8) := fun _ _ ↦ rfl
  have hpre := B1.callPre P r1 r5 (Kept.refl _) hw0
  have hself : NoWrap c.sa segBytes := B1.on.held.disj.1 _ List.mem_cons_self
  have hgin : GrowIn c.E σ1 c.S (SegVec.size .pending) (SegVec.pending.hdr h1.x) st1.data := by
    have hq0 : ∀ q, InRange (reg st1.data .rdi) 16 q → InRange c.sa segBytes q := fun q hq ↦
      inRange_of_off hself (o := SegVec.off .pending) (k := 16) (by decide) (by rwa [hrdi] at hq)
    have hS := B1.segIn P r1
    exact ⟨hS.stk, fun d q hq ↦ hS.seg d q (hq0 q hq), SegOn.thaw hS.frozen hpre.toSegOn fun q hq ↦ hq.elim (fun hq ↦ .inl (hq0 q hq))
      fun ⟨b, hb, hin⟩ ↦ .inr ⟨b, by rw [SegVec.blocks_split .pending h1]; exact List.mem_append_left _ (List.mem_append_right _ hb), hin⟩, hfit (hfull rfl)⟩
  refine call_in (P := fun m ↦ (SegCallPre c.rt c.S σ1 c.sa h1 T c.pg c.pgt c.ga c.n c.gh tb1 m ∧
      reg m .rdi = c.sa + BitVec.ofNat 64 (SegVec.off .pending)) ∧
        GrowIn c.E σ1 c.S (SegVec.size .pending) (SegVec.pending.hdr h1.x) m) hpc1
    (growVec_seg .pending (align := 4) hgo σ1 c.sa h1 T c.pg c.pgt c.ga c.n c.gh tb1) ⟨⟨hpre, hrdi⟩, hgin⟩
    (fun st2 hpc2 hrsp2 hpost ↦ ?_) fun st' h' ↦ .done _ (.inr h')
  obtain ⟨σ2, h2, tb2, B2, ⟨y, rfl, -, hlen⟩, hsv, hloc⟩ :=
    B1.ofCall P r1 (Kept.refl _) hw0 hpost (.refl _)
  have R2 : Rg c x st2.data := ⟨by rw [hrsp2, r1], (hsv _ rfl).trans r2, (hsv _ rfl).trans r3,
    (hsv _ rfl).trans r4, hpost.1⟩
  have hwf2 := B2.wf0 P (ret := 0)
  have hin2 := B2.in0 P (ret := 0)
  refine walk_exp hE hp gret_walk hwf2 hin2 (by simp [gretE, AllOf, Stop.RetOk]) hpc2 R2.match0
    ⟨fun S3 hS3 st3 hm3 _ hpc3 ↦ ?_, trivial⟩
  obtain ⟨R3, O3⟩ := R2.leaf hm3 hS3
  have hd : st3.data.dmem = st2.data.dmem := hm3.dmem_eq_ro hwf2 O3.mem
  have w15' : WordAt st2.data.dmem (c.F + BitVec.ofNat 64 15) 1 T.seg.nbump :=
    WordAt.of_agree w15 (AgreeAt.of_inRange fun p hp' ↦ hloc p (by
      show InRange (c.F + BitVec.ofNat 64 8) 40 p
      rw [fnum _ _ p (by decide) (by decide)] at hp' ⊢
      omega))
  refine .done _ (.inl ⟨σ2, SegVec.pending.setHdr h1 y, tb2, hd ▸ B2, R3,
    hd ▸ L1.of_agree hF hloc, fun _ ↦ hlen, fun h ↦ absurd h (by decide),
    (O3.ks .r13 (by simp)).trans ((hsv _ rfl).trans ((O.ks .r13 (by simp)).trans h13)),
    (O3.ks .r14 (by simp)).trans ((hsv _ rfl).trans ((O.ks .r14 (by simp)).trans h14)),
    (O3.ks .r15 (by simp)).trans ((hsv _ rfl).trans ((O.ks .r15 (by simp)).trans h15)), ?_, hpc3⟩)
  refine (O3.rv (.rcx, .un (.zext .W8) .W32 (.load 0 15 1)) (by simp)).trans ?_
  show UnOp.apply (.zext .W8) .W32 ((renv c.F c.sa st2.data [] [] 0).load 0 15 1) = _
  rw [LoopEnv.load_of_wordAt renv_base0 w15', zext8 hnb]

/-- **The pending count pushed**, `nbump` raised. -/
theorem push_stage (hE : c.E.Ok) (hp : Placed SegmentClosure17.code k) (P : c.Pre)
    (hnb : T.seg.nbump + 1 < 2 ^ 8) (hcnt : v.count + 1 < 2 ^ 32)
    (hr : c.s.read x.toNat = (v.word, v.count, pushed T x.toNat true)) (st : MachineState)
    (A : AtP c k 112 x T v st) : Eventually c.E.tr (AtRet c k x) st := by
  obtain ⟨σ1, h1, tb1, B, R, L0, hroom, -, h13, h14, h15, hcx, hpc⟩ := A
  have hroom := hroom rfl
  have H := B.on.held
  have hnw : NoWrap c.sa segBytes := H.disj.1 _ List.mem_cons_self
  have hcapL := h1.x.pending.cap.isLt
  -- The new pending count's slot.
  have hcap0 : h1.x.pending.cap ≠ 0 := fun e0 ↦ by rw [e0] at hroom; simp at hroom
  have hblk : (h1.x.pending.ptr, 8 * h1.x.pending.cap.toNat) ∈ h1.blocks := by
    have hb := SegVec.blocks_split .pending h1
    rw [show (SegVec.pending.hdr h1.x).block SegVec.pending.size =
        [(h1.x.pending.ptr, 8 * h1.x.pending.cap.toNat)] by
      simp only [SegVec.hdr, SegVec.size, VecHdr.block, hcap0, ↓reduceIte]] at hb
    rw [hb]; simp
  have hbnw : NoWrap h1.x.pending.ptr (8 * h1.x.pending.cap.toNat) :=
    H.disj.1 _ (mem_segRegions hblk)
  set q := h1.x.pending.ptr + BitVec.ofNat 64 (8 * T.seg.pending.size) with hq
  have hbE : ∀ i < 8, c.E.Rd st.data.dmem (q + BitVec.ofNat 64 i) ∧ c.E.Wr st.data.dmem (q + BitVec.ofNat 64 i) := fun i hi ↦
    B.blockE P hblk (inRange_of_off hbnw (o := 8 * T.seg.pending.size) (k := 8) (by dsimp only; omega) (inRange_off0 hi))
  have hoff : Off c.E c.F c.sa st.data.dmem q 8 :=
    B.off P (r := (h1.x.pending.ptr, 8 * h1.x.pending.cap.toNat)) (by simp [segRegions, hblk])
      (by dsimp only; omega) (by decide) fun i hi ↦ (hbE i hi).1
  let env := renv c.F c.sa st.data [(q, 8)] []
  have hwf : env.WFRo := B.wf1 P hoff
  have hin : OIn c.E env := B.in1w P hbE
  have L := segLoads (env := env) H renv_base1
  have hm : Match env pshS st.data := by
    refine match_body ⟨rfl, trivial⟩ R.rsp R.r12 trivial ⟨?_, trivial⟩
    dsimp only
    rw [eval_mkAdd64, eval_mkBin, ofInt0, show env.base 2 = q from renv_base2, L.pptr,
      toNat_ofNat_toNat]
    show _ + BinOp.apply .mul .W64 (reg st.data .r15) (BitVec.ofNat 64 8) = _
    rw [h15, mul8_eq]
  have l32 : env.load 0 32 8 = v.word.c0.lane.toBitVec :=
    (LoopEnv.load_of_wordAt renv_base0 L0.1).trans (ofNat_lane _)
  have l24 : env.load 0 24 8 = v.word.c1.lane.toBitVec :=
    (LoopEnv.load_of_wordAt renv_base0 L0.2).trans (ofNat_lane _)
  have eK : zNK.eval env = !decide (v.word.c1 = 0 ∧ v.word.c2 = 0) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (reg st.data .r14) (env.load 0 24 8))
      (BitVec.ofNat 64 0)) = _
    rw [h14, l24, k_test]
  have hxl := x.toNat_lt
  have fin : ∀ {j : Nat} {b : Bool} (S : SState), (pshX j b).ok S = true →
      ∀ st3 : MachineState, Match env S st3.data →
      j = (if v.word.c1 = 0 ∧ v.word.c2 = 0 then 126 else 90) → st3.pc = Host.addrOf (k + j) →
      Eventually c.E.tr (AtRet c k x) st3 := by
    intro j b S3 hS3 st3 hm3 hj hpc3
    obtain ⟨R3, O3⟩ := R.leaf hm3 hS3
    have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept_ro hwf
    have hr1 : env.regions[1]? = some (c.sa, 272) := rfl
    have hr2 : env.regions[2]? = some (q, 8) := rfl
    let X : BitVec 64 → Prop := fun p ↦ InRange (c.sa + BitVec.ofNat 64 265) 1 p ∨
      InRange (c.sa + BitVec.ofNat 64 64) 8 p ∨ InRange q 8 p
    have hq0 : ∀ o n p, o + n ≤ 8 → InRange (q + BitVec.ofNat 64 o) n p → InRange q 8 p :=
      fun o n p h h' ↦ ProverX64V3Clmul.Execute.SegWalk.inRange_of_off hoff.2.1 h h'
    have hw : SameOutside st.data.dmem st3.data.dmem X := leaf_outside hwf hm3 O3.mem
      ⟨⟨c.sa, 272, rfl, fun _ h ↦ .inl h⟩, ⟨c.sa, 272, rfl, fun _ h ↦ .inr (.inl h)⟩,
        ⟨q, 8, rfl, fun p h ↦ .inr (.inr (hq0 4 4 p (by decide) h))⟩,
        ⟨q, 8, rfl, fun p h ↦ .inr (.inr (hq0 0 1 p (by decide) h))⟩, trivial⟩
    have wn : WordAt st3.data.dmem (c.sa + BitVec.ofNat 64 265) 1 (T.seg.nbump + 1) :=
      word_of_write hm3 hr1 (o := 265) (n := 1) (by decide) (v := nb1)
        (fun j hj ↦ by rw [O3.mem]; exact findWrite_head hj)
        (by rw [eval_nb1 L.nbump hnb, toNat_ofNat_of_lt (by omega)])
        (lt_of_lt_of_eq hnb (by norm_num))
    have wl : WordAt st3.data.dmem (c.sa + BitVec.ofNat 64 64) 8 (T.seg.pending.size + 1) :=
      word_of_write hm3 hr1 (o := 64) (n := 8) (by decide)
        (v := .bin .add .W64 (.reg .r15) (.lit 1))
        (fun j hj ↦ by rw [O3.mem]; interval_cases j <;> rfl)
        (by
          show (BinOp.apply .add .W64 (reg st.data .r15) (BitVec.ofNat 64 1)).toNat = _
          rw [h15, add1_64, toNat_ofNat_of_lt (by omega)])
        (lt_of_lt_of_eq (by omega : _ < 2 ^ 64) (by norm_num))
    have wx : WordAt st3.data.dmem (q + BitVec.ofNat 64 4) 4 x.toNat :=
      word_of_write hm3 hr2 (o := 4) (n := 4) (by decide) (v := t32 .rbp)
        (fun j hj ↦ by rw [O3.mem]; interval_cases j <;> rfl)
        (by
          rw [eval_t32 (x := x) (by
            show (reg st.data .rbp).toNat % _ = _
            rw [R.rbp]; exact ofNat_low32 x), toNat_ofNat_of_lt (by omega)])
        (lt_of_lt_of_eq hxl (by norm_num))
    have wb : WordAt st3.data.dmem (q + BitVec.ofNat 64 0) 1 T.seg.nbump :=
      word_of_write hm3 hr2 (o := 0) (n := 1) (by decide) (v := .un .trunc .W8 (.reg .rcx))
        (fun j hj ↦ by rw [O3.mem]; interval_cases j; rfl)
        (by
          show (UnOp.apply .trunc .W8 (reg st.data .rcx)).toNat = _
          rw [hcx, trunc8 (by omega)]) (lt_of_lt_of_eq (by omega : _ < 2 ^ 8) (by norm_num))
    have hh := H.pushBump hk3 hroom (fun p _ n1 n2 n3 ↦ hw p (by
      rintro (h | h | h)
      · exact n3 h
      · exact n1 h
      · exact n2 h)) wl (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at wb)
      (by rwa [hq, BitVec.add_assoc, ← BitVec.ofNat_add] at wx) wn
    have B3 := B.write P hk3 hw (fun p h ↦ .inl (by
      rcases h with h | h | h
      · exact .inl (ProverX64V3Clmul.Execute.SegWalk.inRange_of_off hnw (by decide) h)
      · exact .inl (ProverX64V3Clmul.Execute.SegWalk.inRange_of_off hnw (by decide) h)
      · exact .inr (.inl ⟨_, hblk, ProverX64V3Clmul.Execute.SegWalk.inRange_of_off hbnw
          (by dsimp only; omega) h⟩)))
      rfl (fun _ h ↦ h) hh rfl ⟨rfl, rfl, rfl⟩
    refine .done _ ⟨σ1, h1, tb1, ?_, R3, ?_, ?_, ?_⟩
    · rw [hr]; exact B3
    · rw [hr]; exact (O3.rv (.r8, .load 0 32 8) (by simp)).trans l32
    · rw [hr, (O3.ks .r13 (by simp)).trans h13, toNat_ofNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [hr, hpc3, hj]
  refine walk_exp hE hp psh_walk hwf hin (by simp [pshE, pshX, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st3 hm3 hc hpc3 ↦ fin S hS st3 hm3 ?_ hpc3,
      fun S hS st3 hm3 hc hpc3 ↦ fin S hS st3 hm3 ?_ hpc3, trivial⟩
  · have := eK.symm.trans hc.1
    exact (ite_eq_right fun h ↦ by simp [h.1, h.2] at this).symm
  · have := eK.symm.trans hc.1
    exact (ite_eq_left (by simpa using this)).symm

end

end ProverX64V3Clmul.Execute.SegWalk.ReadK
