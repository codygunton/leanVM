module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkKit
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.StoreOkLeaves

/-!
# `Mem::spread` (x86-64): what the store's walks compute

- the conditions' and addresses' values (`eval_usedLe`, `eval_pageIdx`, `eval_low16`,
  `eval_pageEnt`, `eval_shl5`, `eval_cellA`, `eval_notW`, `eval_laneNe`, `eval_linkedA`);
- `Elem.carry`: a cell of a pass's facts at a later state that keeps the frame from `8`, the
  blocks of `spread`'s own and the registers;
- `Elem.callLeaf`: a call leaf from a cell of a pass, at the frame's base;
- `Match.storeCellFrom`: `Match.storeCell` with `v`'s lanes read from any region.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk (inRange_of_lt errBytes)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes stateCode)
open ProverAsm.Model.Execute (Mem Cell CellState)
open LeanVM.Parameters (E K)

public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env}

/-- A load of a word in memory. -/
theorem load_of_wordAt' {r off n v : Nat}
    (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) n v) :
    env.load r off n = BitVec.ofNat 64 v := by
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h.2]

omit [Kraken.Labels] in
theorem toNat_ofNat_of_lt {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- **`used ≤ p`**, as the walk tests it. -/
theorem eval_usedLe {u p : Nat} (hu : env.load 1 736 8 = BitVec.ofNat 64 u)
    (hp : env.load 3 0 4 = BitVec.ofNat 64 p) (hu64 : u < 2 ^ 64) (hp64 : p < 2 ^ 64) :
    usedLe.eval env = decide (u ≤ p) := by
  show (CmpOp.apply .ult .W64 (env.load 1 736 8) (env.load 3 0 4) ||
    CmpOp.apply .eq .W64 (env.load 1 736 8) (env.load 3 0 4)) = _
  rw [hu, hp]
  have hiff : BitVec.ofNat 64 u = BitVec.ofNat 64 p ↔ u = p := ⟨fun he ↦ by
    have := congrArg BitVec.toNat he
    rwa [toNat_ofNat_of_lt hu64, toNat_ofNat_of_lt hp64] at this, fun he ↦ he ▸ rfl⟩
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, toNat_ofNat_of_lt hu64,
    toNat_ofNat_of_lt hp64]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, hiff]
  omega

/-- `p >> 16` on 32 bits, of R14 `p`. -/
theorem eval_pageIdx {p : Nat} (h : env.regs .r14 = BitVec.ofNat 64 p) (hp : p < 2 ^ 32) :
    pageIdx.eval env = BitVec.ofNat 64 (p / pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp [pageIdx, Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, shiftCount, shiftMask, h,
    Nat.shiftRight_eq_div_pow, pageCells]
  omega

/-- `p & 0xffff` on 32 bits, of R14 `p`. -/
theorem eval_low16 {p : Nat} (h : env.regs .r14 = BitVec.ofNat 64 p) :
    (Sym.un (.zext .W16) .W32 (.reg .r14)).eval env = BitVec.ofNat 64 (p % pageCells) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, UnOp.apply, low, ext, Width.bits, h, pageCells]

/-- **The page table's entry**, RAX the table's pointer and RDI the page. -/
theorem eval_pageEnt {ptr : BitVec 64} {j : Nat} (hrax : env.regs .rax = ptr)
    (hrdi : env.regs .rdi = BitVec.ofNat 64 j) :
    (Sym.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rdi) (.lit 8))).eval env =
      ptr + BitVec.ofNat 64 (8 * j) := by
  show BinOp.apply .add .W64 (env.regs .rax)
    (BinOp.apply .mul .W64 (env.regs .rdi) (BitVec.ofNat 64 8)) = _
  rw [hrax, hrdi]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- `32 · j` (`shll $5`), of RCX `j < 2^16`. -/
theorem eval_shl5 {j : Nat} (h : env.regs .rcx = BitVec.ofNat 64 j) (hj : j < pageCells) :
    (Sym.bin .shl .W32 (.reg .rcx) (.lit 5)).eval env = BitVec.ofNat 64 (cellBytes * j) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, BinOp.apply, low, ext, Width.bits, shiftCount, shiftMask, Nat.shiftLeft_eq,
    cellBytes, h]
  simp only [pageCells] at hj
  omega

/-- **The cell**, RDX the page's pointer and RCX its offset. -/
theorem eval_cellA {pgp off : BitVec 64} (hrdx : env.regs .rdx = pgp) (hrcx : env.regs .rcx = off) :
    (Sym.bin .add .W64 (.reg .rdx) (.reg .rcx)).eval env = pgp + off := by
  show BinOp.apply .add .W64 (env.regs .rdx) (env.regs .rcx) = _
  rw [hrdx, hrcx]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]

omit [Kraken.Labels] in
theorem stateCode_lt (x : CellState) : stateCode x < 256 := by cases x <;> decide

omit [Kraken.Labels] in
theorem stateCode_eq_two (x : CellState) : stateCode x = 2 ↔ x = .written := by
  cases x <;> decide

omit [Kraken.Labels] in
theorem stateCode_eq_one (x : CellState) : stateCode x = 1 ↔ x = .linked := by
  cases x <;> decide

/-- The state byte against `v`. -/
theorem eval_stB {n v : Nat} (h : env.load 3 28 1 = BitVec.ofNat 64 n) (hn : n < 256)
    (hv : v < 256) : (SBool.cmp .eq .W8 stB (.lit v)).eval env = decide (n = v) := by
  show CmpOp.apply .eq .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 28 1)) (BitVec.ofNat 64 v) = _
  rw [h]
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp [UnOp.apply, low, ext, Width.bits] at this
    omega
  · rintro rfl
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.apply, low, ext, Width.bits]

/-- **The cell not written.** -/
theorem eval_notW {x : CellState} (h : env.load 3 28 1 = BitVec.ofNat 64 (stateCode x)) :
    notW.eval env = decide (x ≠ .written) := by
  show (!(SBool.cmp .eq .W8 stB (.lit 2)).eval env) = _
  rw [eval_stB h (stateCode_lt x) (by decide)]
  simp [stateCode_eq_two]

/-- **A lane of the cell against `v`'s in the frame.** -/
theorem eval_laneNe {o f a b : Nat} (ha : env.load 3 o 8 = BitVec.ofNat 64 a)
    (hb : env.load 0 f 8 = BitVec.ofNat 64 b) (ha64 : a < 2 ^ 64) (hb64 : b < 2 ^ 64) :
    (laneNe o f).eval env = decide (a ≠ b) := by
  show (!CmpOp.apply .eq .W64 (env.load 3 o 8) (env.load 0 f 8)) = _
  rw [ha, hb]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he ↦ h (by
      have := congrArg BitVec.toNat he
      rwa [toNat_ofNat_of_lt ha64, toNat_ofNat_of_lt hb64] at this)
    simp [hne, h]

omit [Kraken.Labels] in
theorem low8_replaceLow (v : BitVec 64) (y : BitVec 8) : BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

/-- **AL after the store** against `1`: whether the old state was `1`. -/
theorem eval_linkedA {x : CellState} (h : env.load 3 28 1 = BitVec.ofNat 64 (stateCode x)) :
    CmpOp.apply .eq .W8 (linkedA.eval env) (BitVec.ofNat 64 1) = decide (x = .linked) := by
  have hc := eval_stB h (stateCode_lt x) (v := 1) (by decide)
  show (low .W8 (BinOp.apply .merge .W8 _ _) == low .W8 (BitVec.ofNat 64 1)) = _
  simp only [BinOp.apply, low, Width.bits, low8_replaceLow]
  rw [show decide (x = .linked) = decide (stateCode x = 1) from
    decide_eq_decide.mpr (stateCode_eq_one x).symm, ← hc]
  show (BitVec.setWidth 8 (if SBool.eval env _ then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) ==
    BitVec.setWidth 8 (BitVec.ofNat 64 1)) = _
  cases SBool.eval env _ <;> rfl

end

/-! ## A cell of a pass, carried -/

section
variable [Kraken.Labels] {c : SCtx} {s s' : St} {th mh : VecHdr} {todo ps : List Nat} {i : Nat}
  {m m' : MachineData}

/-- **A cell of a pass's facts at a later state** that keeps the frame from `8`, `spread`'s own
blocks, RBX, RBP and R13, its invariant and the body's registers given. -/
theorem Elem.carry (E : Elem c s th todo mh ps i m) (I : SInv c s' (th.block 4 ++ mh.block 4) m')
    (hregs : BodyRegs c m') (hA : FrameAgree c 8 m.dmem m'.dmem)
    (hT : ∀ q, InRegions (th.block 4 ++ mh.block 4) q → m'.dmem.get? q = m.dmem.get? q)
    (hrbx : reg m' .rbx = reg m .rbx) (hrbp : reg m' .rbp = reg m .rbp)
    (hr13 : reg m' .r13 = reg m .r13) : Elem c s' th todo mh ps i m' where
  inv := I
  regs := hregs
  rbp := hrbp.trans E.rbp
  out := hA.word (o := 56) (by decide) (by decide) E.out
  v := E.v.agree hA (by decide)
  stack := E.stack.agree hA (by decide) fun q ⟨b, hb, hq⟩ ↦ hT q ⟨b, List.mem_append_left _ hb, hq⟩
  saved := E.saved.agree hA (by decide)
  cells := E.cells
  cap := hA.word (o := 8) le_rfl (by decide) E.cap
  ptr := hA.word (o := 24) (by decide) (by decide) E.ptr
  len := E.len
  words := fun j hj ↦ vec_word hj E.len.1
    (fun q ⟨b, hb, hq⟩ ↦ hT q ⟨b, List.mem_append_right _ hb, hq⟩) (E.words j hj)
  rbx := fun h ↦ hrbx.trans (E.rbx h)
  r13 := fun h ↦ hr13.trans (E.r13 h)
  le := E.le

/-- **A call leaf from a cell of a pass**: the walk wrote only the return address, RSP at the
frame's base. -/
theorem Elem.callLeaf (E : Elem c s th todo mh ps i m) (hP : c.Pre)
    {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hwf : (senv c.F c.ma c.vp m rs ro vars ret).WFRo) {S : SState} {st1 : MachineData}
    (hm : Match (senv c.F c.ma c.vp m rs ro vars ret) S st1) (hS : callOk S = true) :
    SInv c s (th.block 4 ++ mh.block 4) st1 ∧ rspOf st1 = c.F ∧ reg st1 .r12 = c.ma ∧
      reg st1 .r15 = c.vp ∧ FrameAgree c 8 m.dmem st1.dmem ∧
      ∀ q, InRegions (th.block 4 ++ mh.block 4) q → st1.dmem.get? q = m.dmem.get? q := by
  simp only [callOk, Bool.and_eq_true, beq_iff_eq] at hS
  obtain ⟨⟨⟨hrsp, hr12⟩, hr15⟩, hmem⟩ := hS
  have hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 8 := fun w hw ↦ by
    rw [hmem, List.mem_singleton] at hw; subst hw; exact ⟨rfl, le_rfl⟩
  refine ⟨E.inv.leaf hP hwf rfl rfl hm (fun w hw' ↦ .inl ⟨(hw w hw').1, by
      have := (hw w hw').2; omega⟩) (hm.df.trans E.inv.df), ?_, ?_, ?_,
    leaf_frameAgree hm rfl fun w hw' _ ↦ (hw w hw').2, fun q ⟨b, hb, hq⟩ ↦ ?_⟩
  · show st1.regs.get64 .rsp = _
    rw [leaf_ptr hm hrsp, senv_base0]; exact BitVec.add_zero _
  · show st1.regs.get64 .r12 = _
    rw [leaf_ptr hm hr12, senv_base1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · show st1.regs.get64 .r15 = _
    rw [leaf_ptr hm hr15, senv_base2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · exact leaf_off_frame hm hwf rfl (fun w hw' ↦ ⟨(hw w hw').1, by
      have := (hw w hw').2; unfold frameBytes; omega⟩)
      fun hf ↦ src_not_stack (hP.frame_in hf) (E.inv.src hP (List.mem_append_right _ hb) hq)

end

/-! ## The cell's store -/

section store
variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- **The store's bytes**: `Match.storeCell` with `v`'s lanes loaded from region `rv` (offsets
`o0`, `o8`, `o16`). -/
theorem Match.storeCellFrom (hm : Match env S m) {rc : Nat} {a : BitVec 64}
    (hb : env.regions[rc]? = some (a, 32)) {rv o0 o8 o16 : Nat}
    (h0 : ∀ i < 8, findWrite rc (0 + i) S.mem = some (.load rv o0 8, i))
    (h8 : ∀ i < 8, findWrite rc (8 + i) S.mem = some (.load rv o8 8, i))
    (h16 : ∀ i < 8, findWrite rc (16 + i) S.mem = some (.load rv o16 8, i))
    (hcnt : ∀ i < 4, findWrite rc (24 + i) S.mem = none)
    (hst : findWrite rc 28 S.mem = some (.lit 2, 0))
    {v : E} {x : Cell} (hx : CellAt env.mem0 a x)
    (hv0 : WordAt env.mem0 (env.base rv + BitVec.ofNat 64 o0) 8 v.c0.lane.toNat)
    (hv8 : WordAt env.mem0 (env.base rv + BitVec.ofNat 64 o8) 8 v.c1.lane.toNat)
    (hv16 : WordAt env.mem0 (env.base rv + BitVec.ofNat 64 o16) 8 v.c2.lane.toNat) :
    CellAt m.dmem a { x with word := v, state := .written } := by
  have lane : ∀ {o : Nat} {k : K}
      (hw : WordAt env.mem0 (env.base rv + BitVec.ofNat 64 o) 8 k.lane.toNat)
      {off : Nat} (hoff : off + 8 ≤ 32)
      (hf : ∀ i < 8, findWrite rc (off + i) S.mem = some (.load rv o 8, i)),
      WordAt m.dmem (a + BitVec.ofNat 64 off) 8 k.lane.toNat := by
    intro o k hw off hoff hf
    have hB := hm.bytesAt_write hb hoff hf
    have hl : (Sym.load rv o 8).eval env = BitVec.ofNat 64 k.lane.toNat :=
      ProverAsm.Runtime.X64.Reserve.load_wordAt hw
    rw [hl] at hB
    have := ProverAsm.Runtime.X64.Reserve.wordAt_of_bytes (a := a + BitVec.ofNat 64 off)
      (x := BitVec.ofNat 64 k.lane.toNat) fun i hi ↦ by
        have := hB i (by simpa using hi)
        simpa using this
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt k.lane.toNat_lt] at this
  have h00 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  refine ⟨?_, lane hv8 (by decide) h8, lane hv16 (by decide) h16, ?_, ?_⟩
  · have := lane hv0 (off := 0) (by decide) h0
    rwa [h00] at this
  · refine ProverAsm.Runtime.WordAt.of_agree hx.count fun i hi ↦ ?_
    rw [addr_add, hm.mem rc a 32 hb (24 + i) (by omega)]
    unfold memByte
    rw [hcnt i hi]
  · have h28 : m.dmem.get? (a + 28#64) = some 2 := by
      have := hm.mem rc a 32 hb 28 (by decide)
      unfold memByte at this
      rw [hst] at this
      rw [this]
      simp [Sym.eval, Sym.byteOf]
    exact SegWalk.wordAt1_of h28

end store

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
