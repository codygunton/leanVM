module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackCuts
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackWalks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Kit
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Look

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the back-solve's tests, the kit

- The model: `isWritten_lt`, `isWritten_ge` (a cell is written iff covered and its state is
  `written`), `stateCode_two`; `runArith`'s back-solve test (`noSolve_of`).
- The tests' conditions evaluated: `tag_eval`, `leC_eval`, `gtC_eval`, `wr_eval`, `same_eval`,
  `aWr_eval`; the `sete` byte (`seteS_low`).
- The cell walks' environment: `On.tcell` (well formed, matched).
- A leaf's step: `On.leafS` (spills off the fixed locals), `XRun.slotLeaf`; a 4-byte spill
  (`spill4`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun (pageCells cellAddr stateCode)
open ProverX64V3Clmul.Execute.WalkMem.E3 (cellEx cellEx_base5 cellEx_base6 low16_eval entry_eval
  cell_eval pageS_eval)
open ProverAsm.Model.Execute (Op maxCells Mem CellState)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The model -/

section
variable {T : Type}

/-- A covered cell is written iff its state is. -/
theorem isWritten_lt {x : Mem T} {a : Nat} (h : a < x.used) :
    x.isWritten a = decide ((x.cells a).state = .written) := by
  unfold Mem.isWritten Mem.covered
  simp only [h, ↓reduceIte]
  cases (x.cells a).state <;> rfl

/-- A cell past `used` is not written. -/
theorem isWritten_ge {x : Mem T} {a : Nat} (h : x.used ≤ a) : x.isWritten a = false := by
  unfold Mem.isWritten Mem.covered
  simp [Nat.not_lt.mpr h]

theorem stateCode_two (st : CellState) : stateCode st = 2 ↔ st = .written := by
  cases st <;> decide

theorem stateCode_lt (st : CellState) : stateCode st < 256 := by
  cases st <;> decide

end

/-! ## The conditions -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem cmp64_lt {u v : Nat} (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 v) = decide (u < v) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

omit [Kraken.Labels] in
theorem cmp64_eq {u v : Nat} (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 v) = decide (u = v) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    rwa [E1.toNat_ofNat_lt hu, E1.toNat_ofNat_lt hv] at this
  · rintro rfl; rfl

/-- **`x ≤ y`** of two values below `2^64`. -/
theorem leC_eval {x y : Sym} {u v : Nat} (hx : x.eval env = BitVec.ofNat 64 u)
    (hy : y.eval env = BitVec.ofNat 64 v) (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    (leC x y).eval env = decide (u ≤ v) := by
  show (CmpOp.apply .ult .W64 (x.eval env) (y.eval env) ||
    CmpOp.apply .eq .W64 (x.eval env) (y.eval env)) = _
  rw [hx, hy, cmp64_lt hu hv, cmp64_eq hu hv, Bool.eq_iff_iff, Bool.or_eq_true,
    decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
  omega

/-- **`x > y`** of two values below `2^64`. -/
theorem gtC_eval {x y : Sym} {u v : Nat} (hx : x.eval env = BitVec.ofNat 64 u)
    (hy : y.eval env = BitVec.ofNat 64 v) (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    (gtC x y).eval env = decide (v < u) := by
  show ((!CmpOp.apply .ult .W64 (x.eval env) (y.eval env)) &&
    !CmpOp.apply .eq .W64 (x.eval env) (y.eval env)) = _
  rw [hx, hy, cmp64_lt hu hv, cmp64_eq hu hv]
  by_cases h1 : u < v
  · simp [h1, show ¬ v < u by omega]
  · by_cases h2 : u = v
    · subst h2; simp
    · simp [h1, h2, show v < u by omega]

/-- **The tag's test**: R15's low byte zero iff `Xor`. -/
theorem tag_eval {isXor : Bool} {m : MachineData} (h : TagR15 isXor m)
    (hr : env.regs .r15 = reg m .r15) : tagC.eval env = isXor := by
  show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .r15) (env.regs .r15))
    (BitVec.ofNat 64 0) = _
  unfold TagR15 at h
  rw [hr]
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self, h]
  cases isXor <;> decide

/-- **A state byte against `2`**. -/
theorem wr_eval {n : Nat} (h : env.load 6 28 1 = BitVec.ofNat 64 n) (hn : n < 256) :
    wrC.eval env = decide (n = 2) := by
  show CmpOp.apply .eq .W8 (env.load 6 28 1) (BitVec.ofNat 64 2) = _
  rw [h]
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp [low, Width.bits] at this
    omega
  · rintro rfl; rfl

/-- **The `sete` byte**: `seteS`'s low byte is its condition's bit. -/
theorem seteS_low (r : Reg64) (cnd : SBool) :
    ((seteS r cnd).eval env).setWidth 8 = if cnd.eval env then 1#8 else 0#8 := by
  show BitVec.setWidth 8 (BitVec.replaceLow _ (low .W8 (if cnd.eval env then _ else _))) = _
  rw [E3.Set.low8_replaceLow]
  split <;> rfl

/-- **R8B against `ab`'s bit**: equal iff `aa`'s bit `wa` is `ab`'s. -/
theorem same_eval {wa : Bool} (h8 : (env.regs .r8).setWidth 8 = if wa then 1#8 else 0#8)
    {wb : Bool} (hb : wrC.eval env = wb) : sameC.eval env = (wa == wb) := by
  show CmpOp.apply .eq .W8 (env.regs .r8) ((seteS .r12 wrC).eval env) = _
  have hl := seteS_low (env := env) .r12 wrC
  simp only [CmpOp.apply, low, Width.bits] at hl ⊢
  rw [h8, hl, hb]
  cases wa <;> cases wb <;> decide

/-- **R8B not zero**: `aa`'s bit. -/
theorem aWr_eval {wa : Bool} (h8 : (env.regs .r8).setWidth 8 = if wa then 1#8 else 0#8) :
    aWrC.eval env = wa := by
  show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (env.regs .r8) (env.regs .r8))
    (BitVec.ofNat 64 0)) = _
  simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.and_self, h8]
  cases wa <;> decide

/-- `ab`'s page, `ab` in R12. -/
theorem pageR_eval {r : Reg64} {a : Nat} (hr : env.regs r = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) :
    (Sym.bin .shr .W32 (.reg r) (.lit 16)).eval env = BitVec.ofNat 64 (a / pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, hr,
    Nat.shiftRight_eq_div_pow, pageCells]
  omega

/-- `ac`'s offset in its page (`movzwl`, `shll $5`). -/
theorem shl5_eval {r : Reg64} {x : Nat} (hr : env.regs r = BitVec.ofNat 64 x) :
    (Sym.bin .shl .W32 (.un (.zext .W16) .W32 (.reg r)) (.lit 5)).eval env =
      BitVec.ofNat 64 (SegRun.cellBytes * (x % pageCells)) := by
  show BinOp.apply .shl .W32 ((Sym.un (.zext .W16) .W32 (.reg r)).eval env) (BitVec.ofNat 64 5) = _
  rw [low16_eval hr]
  have hj := Nat.mod_lt x (show 0 < pageCells by decide)
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, Nat.shiftLeft_eq,
    SegRun.cellBytes]
  simp only [pageCells] at hj ⊢
  omega

end

/-! ## The cell walks' environment -/

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 m : MachineData}

/-- The environment of a cell walk: cell `x`'s page entry (`5`) and cell (`6`), both read-only. -/
abbrev tenv (c : Ctx) (m : MachineData) (s : LS) (x : Nat) (ret : BitVec 64) : Env :=
  c.env m (cellEx s.hm x ++ []) [5, 6] ret

theorem tenv_base5 (c : Ctx) (m : MachineData) (s : LS) (x : Nat) (ret : BitVec 64) :
    (tenv c m s x ret).base 5 = s.hm.pt.ptr + BitVec.ofNat 64 (8 * (x / pageCells)) :=
  Env.base_eq (show (c.fixedRegs ++ (cellEx s.hm x ++ []))[5]? = some _ from rfl)

theorem tenv_base6 (c : Ctx) (m : MachineData) (s : LS) (x : Nat) (ret : BitVec 64) :
    (tenv c m s x ret).base 6 = cellAddr s.hm.pg x :=
  Env.base_eq (show (c.fixedRegs ++ (cellEx s.hm x ++ []))[6]? = some _ from rfl)

/-- **A cell walk's environment**, cell `x` covered and in `r`, its entry `E` evaluated: well
formed, and the machine matches the state with the registers `regs`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.tcell (h : On c s L m) {x : Nat} (hlt : x < s.mem.used) {r : Reg64}
    (hr : reg m r = BitVec.ofNat 64 x) {E : Sym} (ret : BitVec 64)
    (hE : E.eval (tenv c m s x ret) = s.hm.pt.ptr + BitVec.ofNat 64 (8 * (x / pageCells)))
    {regs : List (Reg64 × Sym)} (hregs : ∀ p ∈ regs, m.regs.get64 p.1 = p.2.eval (tenv c m s x ret)) :
    (tenv c m s x ret).WFRo ∧
      Match (tenv c m s x ret)
        (handlerS [8, 32] [5, 6] regs [] [(E, 5, 0), (E4.Deref.cellOf 5 (.reg r), 6, 0)]) m := by
  have H := h.held
  have hpg : x < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  have hpgi : x / pageCells < s.mem.pages := E4.Deref.Tail.page_lt H.mem hlt
  have hpgp : (tenv c m s x ret).load 5 0 8 = s.hm.pg (x / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [tenv_base5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  refine ⟨E3.On.cell_wf_ro h hpg (ex := []) (by simp) (fun j hj ↦ by
      simp at hj; interval_cases j <;> simp) ret,
    h.handler_match (by simp) (by simp) hregs (by simp) (fun p hp ↦ ?_)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · show E.eval _ = _ + _
    rw [tenv_base5, hz]
    exact hE
  · show (E4.Deref.cellOf 5 (.reg r)).eval _ = _ + _
    rw [tenv_base6, hz]
    exact cell_eval hpgp (low16_eval (env := tenv c m s x ret) hr) (Nat.mod_lt _ (by decide))

/-- **The page's pointer** of the covered cell `x` in a cell walk's environment. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.tcell_page (h : On c s L m) {x : Nat}
    (hlt : x < s.mem.used) (ret : BitVec 64) :
    (tenv c m s x ret).load 5 0 8 = s.hm.pg (x / pageCells) := by
  have H := h.held
  refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  rw [tenv_base5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact H.mem.mem.pages.ptr _ (E4.Deref.Tail.page_lt H.mem hlt)

/-- **The state byte** of the covered cell `x` in a cell walk's environment. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.tcell_state (h : On c s L m) {x : Nat} (hlt : x < s.mem.used) (ret : BitVec 64) :
    (tenv c m s x ret).load 6 28 1 = BitVec.ofNat 64 (stateCode (s.mem.cells x).state) := by
  have H := h.held
  have hpg : x < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  apply E1.load_of_wordAt
  rw [tenv_base6]
  exact (H.mem.mem.pages.cell x hpg).state

/-- `ac`'s test against its state byte: `ac` written. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.tcell_wr (h : On c s L m) {x : Nat} (hlt : x < s.mem.used) (ret : BitVec 64) :
    wrC.eval (tenv c m s x ret) = s.mem.isWritten x := by
  rw [wr_eval (h.tcell_state hlt ret) (stateCode_lt _), isWritten_lt hlt]
  exact decide_eq_decide.mpr (stateCode_two _)

/-- The zero-extended test. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.tcell_wrZ (h : On c s L m) {x : Nat} (hlt : x < s.mem.used) (ret : BitVec 64) :
    wrZC.eval (tenv c m s x ret) = s.mem.isWritten x := by
  unfold wrZC
  rw [E3.Set.state_eval (h.tcell_state hlt ret) (stateCode_lt _) (by decide), isWritten_lt hlt]
  exact decide_eq_decide.mpr (stateCode_two _)

/-! ## A leaf's step -/

/-- **A walk's leaf that wrote only an op handler's spills** (`slotFree`): the loop still at `s`,
the fixed locals kept, a step. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.leafS (h : On c s L m) {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    (hwf : (c.env m ex ro ret).WFRo) {S : SState} {m' : MachineData}
    (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hok : slotFree ro lim = true) :
    On c s L m' ∧ KeepsSlots c m m' ∧ Step c s s [] m m' := by
  have hk : Kept m.dmem m'.dmem := hm.kept_ro hwf
  have hs : SameOutside m.dmem m'.dmem (limW (c.env m ex ro ret) lim) :=
    hm.sameOutside_within hwf hw
  have hok' := h.spills_okS (ex := ex) (ret := ret) hok
  have hdf : m'.df = false := hm.df.trans h.df
  have hrs : rspOf m' = c.R := E4.Deref.Tail.rsp_R hm hrsp
  exact ⟨h.of_frame hrs hdf hk hs hok',
    fun p hp ↦ hs p fun hw ↦ (hok' p hw).2.2 hp,
    Step.of_fixed h hk hs fun p hp ↦ c.frame_or_name (hok' p hp).1⟩

/-- **`XRun` past a leaf that wrote only frame spills `lim`** (region `0`, missing the fixed
slots `20`, `72`, `1232`, `1264`); a frame slot `lim` misses kept. -/
theorem XRun.slotLeaf (h0 : On c s0 L m0) (hx : XRun c s0 L m0 s m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    {m' : MachineData} (hm : Match (c.env m ex ro ret) S m') (hrsp : S.reg .rsp = some (.ptr 0 8))
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hok : slotFree ro lim = true)
    (hl0 : lim.all (fun q ↦ q.1 == 0) = true)
    (hmiss : [(20, 4), (72, 8), (1232, 8), (1264, 8)].all (fun on ↦ lim.all fun q ↦
      decide (q.2.2 ≤ on.1 + 8) || decide (on.1 + 8 + on.2 ≤ q.2.1)) = true) :
    XRun c s0 L m0 s m' ∧ ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt m'.dmem (c.slot o) n v := by
  obtain ⟨hon, hks, hst⟩ := hx.on.leafS hwf hm hrsp hw hok
  have hs : SameOutside m.dmem m'.dmem (limW (c.env m ex ro ret) lim) :=
    hm.sameOutside_within hwf hw
  have hnw := hx.on.frame_noWrap
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have keep : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      lim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt m'.dmem (c.slot o) n v := fun hle hn hmi hwd ↦
    wordAt_keep hwd fun p hp ↦ hs p (slot_notLim hb0 hnw hl0 hle hn hmi hp)
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hmiss
  obtain ⟨m20, m72, m1232, m1264⟩ := hmiss
  exact ⟨hx.of_slots h0 hon hst hks (keep (by decide) (by decide) m20 hx.pc)
    (keep (by decide) (by decide) m72 hx.program) (keep (by decide) (by decide) m1232 hx.steps)
    (keep (by decide) (by decide) m1264 hx.count), keep⟩

/-- **A 4-byte spill**: where a leaf's newest writes to region `0`'s `[o + 8, o + 12)` are `v`'s
bytes, `v` below `2^32`, slot `o`'s 4 bytes hold it. -/
theorem spill4 {m' : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}
    {S : SState} (hm : Match (c.env m ex ro ret) S m') {o : Nat} (hle : o + 8 + 4 ≤ frameBytes)
    {v : Sym} (hw : ∀ i < 4, findWrite 0 (o + 8 + i) S.mem = some (v, i)) {w : Nat}
    (hv : v.eval (c.env m ex ro ret) = BitVec.ofNat 64 w) (hw32 : w < 2 ^ 32) :
    WordAt m'.dmem (c.slot o) 4 w := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hB := hm.bytesAt_write hb0 (o := o + 8) (n := 4) hle hw
  have ha : c.slot o = c.R - 8#64 + BitVec.ofNat 64 (o + 8) := by simpa using c.slot_add o 0
  refine wordAt_of_digits (by simpa using hw32) fun i hi ↦ ?_
  have := hB i (by simpa using hi)
  rw [ha, this, List.getElem_map, List.getElem_range, hv]
  show some (UInt8.ofNat ((BitVec.ofNat 64 w).toNat / 2 ^ (8 * i))) = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.pow_mul]

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
