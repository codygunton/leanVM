module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Kit
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the cells: the ghosts' values

- `GE`: the loop's ghosts from the entry: `fp`, the program, the pc, the ten offsets, R13, RBP and
  the kept words; `entry_ge`, the entry's leaf's ghosts (`σE`) are these;
- `CellsG j`: cells `0` to `j - 1` as ghosts, in range (`cellV`);
- `offS_eval`, `cellA_eval`, `cellB_eval`: the loop's values under `GE`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.CellsKit (hiOf wordOf_add)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt wordOfN_lt)
open ProverAsm.Model.Execute (keccakOffsets maxCells)
open LeanVM.Semantics (KeccakState KeccakFlags)

@[expose] public section

/-- Cell `j` of frame `fp` with the offsets `offs`: `fp + offset + step`. -/
def cellV (offs : List Nat) (fp j : Nat) : Nat := fp + offs.getD (cellOp j) 0 + cellStep j

/-- **The loop's ghosts from the entry.** -/
structure GE (c : OpCtx) (offs : List Nat) (out : Nat) (g : Nat → BitVec 64) : Prop where
  base : g 17 = c.R - 8#64
  fp : g 30 = BitVec.ofNat 64 c.fp
  prog : g 31 = BitVec.ofNat 64 c.prog
  pc : g 32 = BitVec.ofNat 64 c.pc
  off : ∀ i < 8, g (34 + i) = BitVec.ofNat 64 (offs.getD i 0)
  offX : g 42 = BitVec.ofNat 64 (offs.getD 8 0 + 2 ^ 32 * offs.getD 9 0)
  offLt : ∀ i < 10, offs.getD i 0 < 2 ^ 32
  r13 : g 61 = BitVec.ofNat 64 (opWord c 1 4)
  rbp : g 62 = BitVec.ofNat 64 (opWord c 4 4 / 2 ^ 8)
  w63 : g 63 = BitVec.ofNat 64 (opWord c 4 4 / 2 ^ 16)
  w64 : g 64 = BitVec.ofNat 64 (opWord c 4 4 / 2 ^ 24)
  w65 : g 65 = BitVec.ofNat 64 out
  outLt : out < 2 ^ 32
  fpLt : c.fp < 2 ^ 32
  pcLt : c.pc < 2 ^ 32

/-- **Cells `0` to `j - 1`** as ghosts `44 + i`, each and its `fp + offset` in range. -/
def CellsG (offs : List Nat) (fp j : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ i < j, g (44 + i) = BitVec.ofNat 64 (cellV offs fp i) ∧ cellV offs fp i < maxCells ∧
    fp + offs.getD (cellOp i) 0 < maxCells

end

public section

theorem GE.mono {c : OpCtx} {offs : List Nat} {out : Nat} {g g' : Nat → BitVec 64}
    (h : GE c offs out g) (he : ∀ i, i < 44 ∨ 61 ≤ i → g' i = g i) : GE c offs out g' where
  base := (he 17 (by omega)).trans h.base
  fp := (he 30 (by omega)).trans h.fp
  prog := (he 31 (by omega)).trans h.prog
  pc := (he 32 (by omega)).trans h.pc
  off i hi := (he (34 + i) (by omega)).trans (h.off i hi)
  offX := (he 42 (by omega)).trans h.offX
  offLt := h.offLt
  r13 := (he 61 (by omega)).trans h.r13
  rbp := (he 62 (by omega)).trans h.rbp
  w63 := (he 63 (by omega)).trans h.w63
  w64 := (he 64 (by omega)).trans h.w64
  w65 := (he 65 (by omega)).trans h.w65
  outLt := h.outLt
  fpLt := h.fpLt
  pcLt := h.pcLt

/-! ## Evaluation -/

section
variable [Kraken.Labels] {env : Env} {s : Sym} {v : Nat}

theorem trunc32_of (h : s.eval env = BitVec.ofNat 64 v) :
    (Sym.un .trunc .W32 s).eval env = BitVec.ofNat 64 (v % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    h]
  omega

theorem bytes_of (t n : Nat) (h : s.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (Sym.un (.bytes t n) .W64 s).eval env = BitVec.ofNat 64 (v / 2 ^ (8 * t) % 2 ^ (8 * n)) := by
  show Sym.bytesOf (s.eval env) t n = _
  rw [h, Sym.bytesOf, toNat_ofNat_lt hv]

theorem shr64_32_of (h : s.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 64) :
    (Sym.bin .shr .W64 s (.lit 32)).eval env = BitVec.ofNat 64 (v / 2 ^ 32) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W64 (s.eval env) (BitVec.ofNat 64 32)).toNat = _
  rw [h]
  simp only [BinOp.apply, hs, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt hv]
  rw [toNat_ofNat_lt (by omega)]

theorem shr32_of {n : Nat} (hs : shiftCount .W32 (BitVec.ofNat 64 n) = n)
    (h : s.eval env = BitVec.ofNat 64 v) (hv : v < 2 ^ 32) :
    (Sym.bin .shr .W32 s (.lit n)).eval env = BitVec.ofNat 64 (v / 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shr .W32 (s.eval env) (BitVec.ofNat 64 n)).toNat = _
  rw [h]
  simp only [BinOp.apply, hs, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.ushiftRight_eq,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, toNat_ofNat_lt (show v < 2 ^ 64 by omega)]
  have : v / 2 ^ n < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
  rw [toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hv]
  exact Nat.mod_eq_of_lt (by omega)

theorem add_of {t : Sym} {w : Nat} (h : s.eval env = BitVec.ofNat 64 v)
    (ht : t.eval env = BitVec.ofNat 64 w) :
    (Sym.bin .add .W64 s t).eval env = BitVec.ofNat 64 (v + w) := by
  show BinOp.apply .add .W64 (s.eval env) (t.eval env) = _
  rw [h, ht]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

theorem trunc8_of (h : s.eval env = BitVec.ofNat 64 v) :
    (Sym.un .trunc .W8 s).eval env = BitVec.ofNat 64 (v % 2 ^ 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    h]
  omega

theorem trunc16zext_of (h : s.eval env = BitVec.ofNat 64 v) :
    (Sym.un .trunc .W16 (.un (.zext .W16) .W32 s)).eval env = BitVec.ofNat 64 (v % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp [Sym.eval, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, h]

theorem shl8_of (h : s.eval env = BitVec.ofNat 64 v) (hv : v * 2 ^ 8 < 2 ^ 64) :
    (Sym.bin .shl .W64 s (.lit 8)).eval env = BitVec.ofNat 64 (v * 2 ^ 8) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 8) = 8 := rfl
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .shl .W64 (s.eval env) (BitVec.ofNat 64 8)).toNat = _
  rw [h]
  simp only [BinOp.apply, hs, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq, toNat_ofNat_lt (show v < 2 ^ 64 by omega), toNat_ofNat_lt hv]
  exact Nat.mod_eq_of_lt hv

/-- **R13 at the entry's end**: the op's bytes `1` to `4` from R11's byte, the `u16` at `2` and
R8's byte. -/
theorem r13S_eval {a w d : Nat} (h11 : env.vars 11 = BitVec.ofNat 64 a) (ha : a < 2 ^ 8)
    (hl : env.load 2 2 2 = BitVec.ofNat 64 w) (hw : w < 2 ^ 16)
    (h8 : env.vars 8 = BitVec.ofNat 64 d) :
    r13S.eval env = BitVec.ofNat 64 (a + 2 ^ 8 * w + 2 ^ 24 * (d % 2 ^ 8)) := by
  have e11 : (Sym.var 11).eval env = BitVec.ofNat 64 a := h11
  have e8 : (Sym.var 8).eval env = BitVec.ofNat 64 d := h8
  have el : (Sym.load 2 2 2).eval env = BitVec.ofNat 64 w := hl
  have b0 := bytes_of 0 1 (trunc8_of e11) (by omega)
  have z := trunc16zext_of el
  have b1 := bytes_of 0 1 z (by omega)
  have b2 := bytes_of 1 1 z (by omega)
  have b3 := bytes_of 0 1 (trunc32_of e8) (by omega)
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mul_one, Nat.reducePow] at b0 b1 b2 b3
  have s3 := shl8_of b3 (by omega)
  have a2 := add_of b2 s3
  have s2 := shl8_of a2 (by omega)
  have a1 := add_of b1 s2
  have s1 := shl8_of a1 (by omega)
  have a0 := add_of b0 s1
  have t := trunc32_of a0
  unfold r13S
  rw [t]
  congr 1
  omega

end

/-! ## The op's words -/

/-- A word of `8` bytes: its low `u32` and its high. -/
theorem opWord_8 (c : OpCtx) (o : Nat) :
    opWord c o 8 = opWord c o 4 + 2 ^ 32 * opWord c (o + 4) 4 := by
  unfold opWord
  rw [wordOf_add _ _ 4 4, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

/-- The op's bytes `1` to `4`: byte `1`, the `u16` at `2`, byte `4`. -/
theorem opWord_r13 (c : OpCtx) :
    opWord c 1 4 = opWord c 1 1 + 2 ^ 8 * opWord c 2 2 + 2 ^ 24 * (opWord c 4 4 % 2 ^ 8) := by
  unfold opWord
  have a1 := wordOf_add c.m0.dmem (c.q + BitVec.ofNat 64 1) 1 3
  have a2 := wordOf_add c.m0.dmem (c.q + BitVec.ofNat 64 2) 2 1
  have a3 := wordOf_add c.m0.dmem (c.q + BitVec.ofNat 64 4) 1 3
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at a1 a2 a3
  have l3 := wordOfN_lt c.m0.dmem (c.q + BitVec.ofNat 64 4) 1
  rw [a1, a2, a3]
  simp only [Nat.reduceAdd, Nat.reducePow] at l3 ⊢
  omega

end

/-! ## The entry's ghosts -/

public section
variable [Host] {k : Nat} {c : OpCtx} {mo : Vector Nat 4} {tail b8 cap out : Nat}
  {x : Vector Nat 2} {flags : KeccakFlags} {la : BitVec 64} {hk : VecHdr}
  {ks : Array KeccakState}

open ProverX64V3Clmul.Execute.LoopEnv (lt_of_wordAt) in
/-- **The entry's leaf's ghosts** (`σE`) are the loop's (`GE`). -/
theorem entry_ge (H : Pre c mo tail b8 cap out x flags la hk ks) :
    GE c (keccakOffsets mo tail b8 cap out x) out (gOf σE (entryCut.envAt k (gK c) c.m0)) := by
  have HF := H.toHFrame
  have hb2 : (entryCut.envAt k (gK c) c.m0).base 2 = c.q := by
    rw [Env.base, entry_regions HF]; rfl
  have hld : ∀ o n, (entryCut.envAt k (gK c) c.m0).load 2 o n =
      BitVec.ofNat 64 (opWord c o n) := fun o n ↦ by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb2]; rfl
  have hreg : ∀ (r : Reg64) {v : Nat}, (reg c.m0 r).toNat = v →
      (Sym.var r.idx).eval (entryCut.envAt k (gK c) c.m0) = BitVec.ofNat 64 v := fun r v h ↦ by
    show gK c r.idx = _
    rw [gK_low (by cases r <;> decide), fixedG_reg]
    apply BitVec.eq_of_toNat_eq
    rw [← h, toNat_ofNat_lt (reg c.m0 r).isLt]
  have hop : WalkMem.keccakFields c.m0.dmem c.q mo tail b8 cap out x flags := H.op
  obtain ⟨-, w8, w12, w16, w20, w24, w28, w32, w36, w40, w44⟩ := hop
  have o8 : opWord c 8 4 = mo[0] := w8.2
  have o12 : opWord c 12 4 = mo[1] := w12.2
  have o16 : opWord c 16 4 = mo[2] := w16.2
  have o20 : opWord c 20 4 = mo[3] := w20.2
  have o24 : opWord c 24 4 = tail := w24.2
  have o28 : opWord c 28 4 = b8 := w28.2
  have o32 : opWord c 32 4 = cap := w32.2
  have o36 : opWord c 36 4 = out := w36.2
  have o40 : opWord c 40 4 = x[0] := w40.2
  have o44 : opWord c 44 4 = x[1] := w44.2
  have l8 := lt_of_wordAt w8
  have l12 := lt_of_wordAt w12
  have l16 := lt_of_wordAt w16
  have l20 := lt_of_wordAt w20
  have l24 := lt_of_wordAt w24
  have l28 := lt_of_wordAt w28
  have l32 := lt_of_wordAt w32
  have l36 := lt_of_wordAt w36
  have l40 := lt_of_wordAt w40
  have l44 := lt_of_wordAt w44
  have e8 : opWord c 8 8 = mo[0] + 2 ^ 32 * mo[1] := by rw [opWord_8, o8, o12]
  have e16 : opWord c 16 8 = mo[2] + 2 ^ 32 * mo[3] := by rw [opWord_8, o16, o20]
  have e24 : opWord c 24 8 = tail + 2 ^ 32 * b8 := by rw [opWord_8, o24, o28]
  have e40 : opWord c 40 8 = x[0] + 2 ^ 32 * x[1] := by rw [opWord_8, o40, o44]
  have l4 : opWord c 4 4 < 2 ^ 32 := wordOfN_lt _ _ 4
  have v8 : (Sym.var 8).eval (entryCut.envAt k (gK c) c.m0) = BitVec.ofNat 64 (opWord c 4 4) :=
    hreg .r8 H.regs.r8
  have v12 : (Sym.var 12).eval (entryCut.envAt k (gK c) c.m0) = BitVec.ofNat 64 (opWord c 16 8) :=
    hreg .r12 H.regs.r12
  have v13 : (Sym.var 13).eval (entryCut.envAt k (gK c) c.m0) = BitVec.ofNat 64 (opWord c 8 8) :=
    hreg .r13 H.regs.r13
  have v14 : (Sym.var 14).eval (entryCut.envAt k (gK c) c.m0) = BitVec.ofNat 64 (opWord c 24 8) :=
    hreg .r14 H.regs.r14
  have v33 : (Sym.var 33).eval (entryCut.envAt k (gK c) c.m0) = BitVec.ofNat 64 (hiOf c) := by
    show gK c 33 = _; simp [gK, CellsKit.gE]
  have hhi : hiOf c = mo[1] := by
    unfold hiOf; rw [e8]; omega
  simp only [Nat.reducePow] at l8 l12 l16 l20 l24 l28 l32 l36 l40 l44
  refine ⟨?_, ?_, ?_, ?_, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_, ?_, ?_, ?_, ?_, ?_, l36,
    H.locals.fpLt, by have := lt_of_wordAt H.locals.pcW; simpa using this⟩
  · show gK c 17 = _
    rw [gK_low (by decide)]; simp [fixedG, H.rsp]
  · show gK c 30 = _; simp [gK, CellsKit.gE]
  · show gK c 31 = _; simp [gK, CellsKit.gE]
  · show gK c 32 = _; simp [gK, CellsKit.gE]
  · interval_cases i
    · show (Sym.un .trunc .W32 (.var 13)).eval _ = _
      rw [trunc32_of v13]
      refine congrArg (BitVec.ofNat 64) ?_; simp only [keccakOffsets]; rw [e8]; simp; omega
    · show (Sym.un .trunc .W32 (.var 33)).eval _ = _
      rw [trunc32_of v33]
      refine congrArg (BitVec.ofNat 64) ?_; simp only [keccakOffsets]; rw [hhi]; simp; omega
    · show (Sym.un .trunc .W32 (.var 12)).eval _ = _
      rw [trunc32_of v12]
      refine congrArg (BitVec.ofNat 64) ?_; simp only [keccakOffsets]; rw [e16]; simp; omega
    · show (Sym.un .trunc .W32 (.bin .shr .W64 (.var 12) (.lit 32))).eval _ = _
      rw [trunc32_of (shr64_32_of v12 (wordOfN_lt _ _ 8))]
      refine congrArg (BitVec.ofNat 64) ?_; simp only [keccakOffsets]
      rw [e16]; simp; omega
    · show (Sym.un .trunc .W32 (.var 14)).eval _ = _
      rw [trunc32_of v14]
      refine congrArg (BitVec.ofNat 64) ?_; simp only [keccakOffsets]; rw [e24]; simp; omega
    · show (Sym.un .trunc .W32 (.bin .shr .W64 (.var 14) (.lit 32))).eval _ = _
      rw [trunc32_of (shr64_32_of v14 (wordOfN_lt _ _ 8))]
      refine congrArg (BitVec.ofNat 64) ?_; simp only [keccakOffsets]
      rw [e24]; simp; omega
    · show (Sym.load 2 32 4).eval _ = _
      show (entryCut.envAt k (gK c) c.m0).load 2 32 4 = _
      rw [hld, o32]; simp [keccakOffsets]
    · show (entryCut.envAt k (gK c) c.m0).load 2 36 4 = _
      rw [hld, o36]; simp [keccakOffsets]
  · show (entryCut.envAt k (gK c) c.m0).load 2 40 8 = _
    rw [hld, e40]; simp [keccakOffsets]
  · interval_cases i <;> simp [keccakOffsets] <;> omega
  · show r13S.eval _ = _
    rw [r13S_eval (hreg .r11 H.regs.r11) (wordOfN_lt _ _ 1) (hld 2 2) (wordOfN_lt _ _ 2) v8,
      opWord_r13]
  · show (Sym.bin .shr .W32 (.un .trunc .W32 (.var 8)) (.lit 8)).eval _ = _
    rw [shr32_of (n := 8) rfl (trunc32_of v8) (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt l4]
  · show (Sym.bin .shr .W32 (.un .trunc .W32 (.var 8)) (.lit 16)).eval _ = _
    rw [shr32_of (n := 16) rfl (trunc32_of v8) (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt l4]
  · show (Sym.bin .shr .W32 (.var 8) (.lit 24)).eval _ = _
    rw [shr32_of (n := 24) rfl v8 l4]
  · show (entryCut.envAt k (gK c) c.m0).load 2 36 4 = _
    rw [hld, o36]

end

/-! ## The loop's values -/

public section
variable [Kraken.Labels] {env : Env} {c : OpCtx} {offs : List Nat} {out : Nat}

theorem var_of {g : Nat → BitVec 64} (hv : env.vars = g) {j : Nat} {v : BitVec 64} (h : g j = v) :
    (Sym.var j).eval env = v := by
  show env.vars j = v
  rw [hv, h]

/-- **Offset `i`** as the loop loads it. -/
theorem offS_eval {g : Nat → BitVec 64} (hg : GE c offs out g) (hv : env.vars = g) {i : Nat}
    (hi : i < 10) : (offS i).eval env = BitVec.ofNat 64 (offs.getD i 0) := by
  have hX := var_of hv hg.offX
  have l8 := hg.offLt 8 (by decide)
  have l9 := hg.offLt 9 (by decide)
  unfold offS
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte]
    rw [bytes_of 0 4 (var_of hv (hg.off i h8)) (by have := hg.offLt i hi; omega)]
    have := hg.offLt i hi
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt this]
  · simp only [h8, ↓reduceIte]
    by_cases h9 : i = 8
    · subst h9
      simp only [↓reduceIte]
      rw [bytes_of 0 4 hX (by omega)]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      congr 1
      omega
    · simp only [h9, ↓reduceIte]
      rw [bytes_of 4 4 hX (by omega), show i = 9 by omega]
      congr 1
      simp only [Nat.reduceMul]
      omega

/-- **`fp + offset`** of cell `j`. -/
theorem cellA_eval {g : Nat → BitVec 64} (hg : GE c offs out g) (hv : env.vars = g) {j : Nat}
    (hj : j < 17) : (cellA j).eval env = BitVec.ofNat 64 (c.fp + offs.getD (cellOp j) 0) :=
  add_of (var_of hv hg.fp) (offS_eval hg hv (cellOp_lt j hj).1)

/-- **`fp + offset + step`** of cell `j`. -/
theorem cellB_eval {g : Nat → BitVec 64} (hg : GE c offs out g) (hv : env.vars = g) {j : Nat}
    (hj : j < 17) : (cellB j).eval env = BitVec.ofNat 64 (cellV offs c.fp j) := by
  unfold cellB cellV
  split
  · rename_i h; rw [h, Nat.add_zero]; exact cellA_eval hg hv hj
  · exact add_of (cellA_eval hg hv hj) rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells
