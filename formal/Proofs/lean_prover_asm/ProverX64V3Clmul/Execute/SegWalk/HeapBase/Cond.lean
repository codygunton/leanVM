module

public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Obs
public import Elf.X64.Sym.ReplaceLow

/-!
# `heap_base::<Segment>` (x86-64): the cell's tests, as numbers

The code of `observe` for a cell outside `own.0` tests the cell (EDX, `u32`) against the segment's
ranges (`u32` words), keeps `own.1`'s test in R15B (`flagS`), and tests the events' room. Their
values:

- `ult32_l`, `ult32_r`, `eq32_l`: 32-bit comparisons of a `u32` with a register;
- `Body0.segWords`: the segment's ranges, the events' `Vec` header, the pages' count and pointer
  in a body state's environment;
- `flag_low`: R15B is `seta | setae`;
- `obs_fst`, `obs_keep`, `obs_abandon`, `obs_event`: `observe`'s machine by its cell's state, its
  owner and `next`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem inRange)

public section

/-! ## 32-bit comparisons -/

theorem ult32_l {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) x = decide (a < x.toNat % 2 ^ 32) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha]

theorem ult32_r {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    CmpOp.apply .ult .W32 x (BitVec.ofNat 64 a) = decide (x.toNat % 2 ^ 32 < a) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt ha]

theorem eq32_l {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) x = decide (a = x.toNat % 2 ^ 32) := by
  simp only [CmpOp.apply, low, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt ha]

/-- **Below a range's start** (`seta`): `¬ (a < x) ∧ ¬ (a = x)`. -/
theorem below32 {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    ((!CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) x) && !CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) x)
      = decide (x.toNat % 2 ^ 32 < a) := by
  rw [ult32_l ha, eq32_l ha, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- **At or past a range's end** (`setae`). -/
theorem past32 {a : Nat} (ha : a < 2 ^ 32) (x : BitVec 64) :
    (!CmpOp.apply .ult .W32 x (BitVec.ofNat 64 a)) = decide (a ≤ x.toNat % 2 ^ 32) := by
  rw [ult32_r ha, Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- A range's test, `inRange`. -/
theorem inRange_iff (r : Nat × Nat) (c : Nat) :
    inRange r c = (decide (r.1 ≤ c) && decide (c < r.2)) := by
  rw [Bool.eq_iff_iff]
  simp [inRange, Nat.ble_eq, Nat.blt_eq]

/-! ## R15B -/

/-- **R15B is `seta | setae`**: the low byte of `flagS`. -/
theorem flag_low [Kraken.Labels] (env : Env) :
    low .W8 (flagS.eval env) =
      (if pastOwn1.eval env then 1#8 else 0#8) ||| (if belowOwn1.eval env then 1#8 else 0#8) := by
  have hm : ∀ x y : BitVec 64, low .W8 (BinOp.apply .merge .W8 x y) = low .W8 y :=
    fun x _ ↦ setWidth_replaceLow x _
  have he : ∀ v : BitVec 8, low .W8 (ext .W8 v) = v := fun v ↦ by
    show (v.setWidth 64).setWidth 8 = v
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
  have ho : ∀ a b : BitVec 64, BinOp.apply .or .W8 a b = ext .W8 (low .W8 a ||| low .W8 b) :=
    fun _ _ ↦ rfl
  show low .W8 (BinOp.apply .merge .W8 _ (BinOp.apply .or .W8
    (BinOp.apply .merge .W8 _ ((Sym.ite pastOwn1 (.lit 1) (.lit 0)).eval env))
    (BinOp.apply .merge .W8 _ ((Sym.ite belowOwn1 (.lit 1) (.lit 0)).eval env)))) = _
  rw [hm, ho, he, hm, hm]
  simp only [Sym.eval]
  split <;> split <;> rfl

/-- **R15B's value** at `34`'s leaves: `0` in `own.1`, else `1`. -/
theorem flag_val [Kraken.Labels] {env : Env} {r : Nat × Nat} (hlo : r.1 < 2 ^ 32) (hhi : r.2 < 2 ^ 32)
    (h232 : env.load 1 232 4 = BitVec.ofNat 64 r.1) (h236 : env.load 1 236 4 = BitVec.ofNat 64 r.2)
    {c : Nat} (hc : (env.regs .rdx).toNat % 2 ^ 32 = c) :
    low .W8 (flagS.eval env) = if inRange r c then 0#8 else 1#8 := by
  rw [flag_low]
  have hp : pastOwn1.eval env = decide (r.2 ≤ c) := by
    show (!CmpOp.apply .ult .W32 (env.regs .rdx) (env.load 1 236 4)) = _
    rw [h236, past32 hhi, hc]
  have hb : belowOwn1.eval env = decide (c < r.1) := by
    show ((!CmpOp.apply .ult .W32 (env.load 1 232 4) (env.regs .rdx)) &&
      !CmpOp.apply .eq .W32 (env.load 1 232 4) (env.regs .rdx)) = _
    rw [h232, below32 hlo, hc]
  rw [hp, hb, inRange_iff]
  by_cases h1 : r.2 ≤ c <;> by_cases h2 : c < r.1 <;> simp [h1, h2]

/-- **The flag's test against `1`** (`cmpb $1, %r15b`). -/
theorem flag_eq1 (b : Bool) (x : BitVec 64) (hx : low .W8 x = if b then 0#8 else 1#8) :
    CmpOp.apply .eq .W8 x (BitVec.ofNat 64 1) = !b := by
  simp only [CmpOp.apply]
  rw [hx]
  cases b <;> rfl

/-- **The flag's test against zero** (`testb %r15b, %r15b`). -/
theorem flag_eq0 (b : Bool) (x : BitVec 64) (hx : low .W8 x = if b then 0#8 else 1#8) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 x x) (BitVec.ofNat 64 0) = b := by
  simp only [CmpOp.apply, BinOp.apply, ext]
  rw [show low .W8 ((low .W8 x &&& low .W8 x).setWidth 64) = low .W8 x &&& low .W8 x from by
    simp only [low, Width.bits]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq], hx]
  cases b <;> rfl

/-! ## The segment's words -/

variable [Kraken.Labels] {c : Ctx} {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow}
  {tb1 : Option GPowHdr} {st : MachineData}

omit [Kraken.Labels] in
/-- A `u32` word is below `2 ^ 32`. -/
theorem lt_of_wordAt4 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 4 v) : v < 2 ^ 32 :=
  lt_of_lt_of_eq (LoopEnv.lt_of_wordAt h) (by norm_num)

/-- **The segment's words** in a body state's environment: `own` (`224`, `228`, `232`, `236`),
`next` (`240`, `244`), the events' capacity (`0`), pointer (`8`) and length (`16`). -/
theorem Body0.segWords (B : Body0 c σ1 h1 s1 tb1 st) {rs : List (BitVec 64 × Nat)}
    {ro : List Nat} {rt0 : BitVec 64} :
    let env := henv c.F c.sa c.out st rs ro (fun _ ↦ 0) rt0
    env.load 1 224 4 = BitVec.ofNat 64 s1.seg.own.1.1 ∧
      env.load 1 228 4 = BitVec.ofNat 64 s1.seg.own.1.2 ∧
      env.load 1 232 4 = BitVec.ofNat 64 s1.seg.own.2.1 ∧
      env.load 1 236 4 = BitVec.ofNat 64 s1.seg.own.2.2 ∧
      env.load 1 240 4 = BitVec.ofNat 64 s1.seg.next.1 ∧
      env.load 1 244 4 = BitVec.ofNat 64 s1.seg.next.2 ∧
      env.load 1 0 8 = BitVec.ofNat 64 h1.x.events.cap.toNat ∧
      env.load 1 8 8 = h1.x.events.ptr ∧
      env.load 1 16 8 = BitVec.ofNat 64 s1.seg.events.size := by
  intro env
  have hs := B.on.held.full.seg
  obtain ⟨o1, o2, o3, o4⟩ := hs.own
  obtain ⟨n1, n2⟩ := hs.next
  obtain ⟨e0, e8, e16, -⟩ := hs.events
  have e0' : WordAt st.dmem (c.sa + BitVec.ofNat 64 0) 8 h1.x.events.cap.toNat := by
    rw [BitVec.add_zero]; exact e0
  refine ⟨LoopEnv.load_of_wordAt henv_base1 o1, LoopEnv.load_of_wordAt henv_base1 o2,
    LoopEnv.load_of_wordAt henv_base1 o3, LoopEnv.load_of_wordAt henv_base1 o4,
    LoopEnv.load_of_wordAt henv_base1 n1, LoopEnv.load_of_wordAt henv_base1 n2,
    LoopEnv.load_of_wordAt henv_base1 e0', ?_, LoopEnv.load_of_wordAt henv_base1 e16⟩
  rw [LoopEnv.load_of_wordAt (o := 8) henv_base1 e8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- The segment's `u32` words are below `2 ^ 32`. -/
theorem Body0.segWords_lt (B : Body0 c σ1 h1 s1 tb1 st) :
    s1.seg.own.1.1 < 2 ^ 32 ∧ s1.seg.own.1.2 < 2 ^ 32 ∧ s1.seg.own.2.1 < 2 ^ 32 ∧
      s1.seg.own.2.2 < 2 ^ 32 ∧ s1.seg.next.1 < 2 ^ 32 ∧ s1.seg.next.2 < 2 ^ 32 := by
  have hs := B.on.held.full.seg
  exact ⟨lt_of_wordAt4 hs.own.1, lt_of_wordAt4 hs.own.2.1, lt_of_wordAt4 hs.own.2.2.1,
    lt_of_wordAt4 hs.own.2.2.2, lt_of_wordAt4 hs.next.1, lt_of_wordAt4 hs.next.2⟩

end

/-! ## `observe`'s machine -/

public section

variable {s : SegMem GPow} {x : Nat}

theorem obs_fst : (s.observe x).1 = (s.slot x).1 := by
  unfold SegMem.observe
  generalize s.own x = o
  generalize s.slot x = p
  obtain ⟨y, t⟩ := p
  dsimp only
  cases y.state <;> cases o <;> try rfl
  dsimp only
  split <;> rfl

/-- **`observe` keeps the machine** of a written cell, or of an own unwritten one. -/
theorem obs_keep (h : (s.slot x).1.state = .written ∨
    (s.own x = true ∧ (s.slot x).1.state = .unwritten)) : (s.observe x).2 = (s.slot x).2 := by
  unfold SegMem.observe
  generalize s.slot x = p at h ⊢
  obtain ⟨y, t⟩ := p
  dsimp only at h ⊢
  rcases h with h | ⟨ho, h⟩
  · rw [h]
  · rw [h, ho]

/-- **`observe` gives up** on a linked cell, its own or in `next`. -/
theorem obs_abandon (hl : (s.slot x).1.state = .linked)
    (h : s.own x = true ∨ inRange (s.slot x).2.seg.next x = true) :
    (s.observe x).2 = (s.slot x).2.abandon := by
  unfold SegMem.observe
  generalize s.own x = o at h ⊢
  generalize s.slot x = p at hl h ⊢
  obtain ⟨y, t⟩ := p
  dsimp only at hl h ⊢
  rw [hl]
  rcases h with ho | hn
  · rw [ho]
  · cases o
    · dsimp only; simp only [hn, ↓reduceIte]
    · rfl

/-- **`observe` records an event** of a cell not its own, unwritten or linked outside `next`. -/
theorem obs_event (ho : s.own x = false) (h : (s.slot x).1.state = .unwritten ∨
    ((s.slot x).1.state = .linked ∧ inRange (s.slot x).2.seg.next x = false)) :
    (s.observe x).2 = (s.slot x).2.event (.unwritten x) := by
  unfold SegMem.observe
  rw [ho]
  generalize s.slot x = p at h ⊢
  obtain ⟨y, t⟩ := p
  dsimp only at h ⊢
  rcases h with h | ⟨h, hn⟩
  · rw [h]
  · rw [h]; dsimp only; simp only [hn, Bool.false_eq_true, ↓reduceIte]

end

end ProverX64V3Clmul.Execute.SegWalk.HeapBase
