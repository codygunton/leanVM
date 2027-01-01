module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Cells
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Entry
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the entry and the cells' loop

`ent_step`: from `OpPre` of `Op::Keccak { m, tail, b8, cap, out, x, flags }` at the entry (3497),
the entry's walk `wEnt` to cell `0`'s iteration (`CellLoop` at 3555): the ten offsets in
`cell_parts`' order at `1888(%rsp)` (from the dispatch's registers and the op's words), the flags'
words (`flagsW`, from R10, the op's bytes `2` and `3`, R9), the counts zero, R12 `out`, R15 the
placed byte (R9's high byte, `PlaceByte`).

`cells_ok`: on through the 17 cells (`cell_step`) and `w623` to the reads (3736, `CellsDone`), or
`OpPost`'s error branch for a cell past `MAX_CELLS`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Pre

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (OpRun slot_load wordAt_of_write reg_of_word)
open ProverAsm.Model.Execute (Op maxCells keccakOffsets)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open LeanVM.Semantics (KeccakFlags)

@[expose] public section

/-! ## Bytes and words -/

/-- **A word's high bytes**: bytes `n` to `n + m` of a word of `n + m` bytes hold it divided by
`256 ^ n`. -/
theorem wordAt_high {d : DataMem} {a : BitVec 64} {n m v : Nat} (h : WordAt d a (n + m) v) :
    WordAt d (a + BitVec.ofNat 64 n) m (v / 256 ^ n) := by
  have hv : v < 256 ^ (n + m) := E1.wordAt_lt h
  refine wordAt_of_digits ?_ fun i hi ↦ ?_
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm]; exact hv
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, Hints.get?_of_wordAt h (by omega),
      Nat.div_div_eq_div_mul, ← pow_add]

/-- **A word's low bytes**: its first `n` bytes hold it modulo `256 ^ n`. -/
theorem wordAt_low {d : DataMem} {a : BitVec 64} {n m v : Nat} (h : WordAt d a (n + m) v) :
    WordAt d a n (v % 256 ^ n) := by
  refine wordAt_of_digits (Nat.mod_lt _ (by positivity)) fun i hi ↦ ?_
  rw [Hints.get?_of_wordAt h (by omega)]
  congr 1
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  obtain ⟨k, rfl⟩ : ∃ k, n = i + 1 + k := ⟨n - (i + 1), by omega⟩
  rw [show 256 ^ (i + 1 + k) = 256 ^ i * (256 * 256 ^ k) by ring, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)]

/-- **A byte of a word**: byte `i` of the `n` bytes at `a` holding `v`, a byte `b`, is `v`'s digit
`i`. -/
theorem digit_of_byte {d : DataMem} {a : BitVec 64} {n v i b : Nat} (h : WordAt d a n v)
    (hb : WordAt d (a + BitVec.ofNat 64 i) 1 b) (hi : i < n) : v / 256 ^ i % 256 = b := by
  have h1 := Hints.get?_of_wordAt h hi
  have h2 := Hints.get?_of_wordAt hb (i := 0) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h1] at h2
  have hb256 : b < 256 := by have := E1.wordAt_lt hb; simpa using this
  have := congrArg UInt8.toNat (Option.some.inj h2)
  simp only [UInt8.toNat_ofNat', pow_zero, Nat.div_one] at this
  rw [Nat.mod_eq_of_lt hb256] at this
  exact this

/-- Two offsets from `a` make one. -/
theorem off_add (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- Two bytes side by side make a 2-byte word. -/
theorem wordAt_two {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : WordAt d a 1 x)
    (hy : WordAt d (a + 1#64) 1 y) : WordAt d a 2 (x + 256 * y) := by
  have hx' : x < 256 := by have := E1.wordAt_lt hx; simpa using this
  have hy' : y < 256 := by have := E1.wordAt_lt hy; simpa using this
  refine wordAt_of_digits (by omega) fun i hi ↦ ?_
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [Hints.get?_of_wordAt hx (i := 0) (by decide)]
    congr 1; apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega
  · have := Hints.get?_of_wordAt hy (i := 0) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl, this]
    congr 1; apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat']; omega

/-! ## The ops' values -/

theorem trunc_toNat (w : Width) (x : BitVec 64) :
    (UnOp.apply .trunc w x).toNat = x.toNat % 2 ^ w.bits := by
  cases w <;> simp [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth] <;> omega

theorem zext_toNat (w' w : Width) (x : BitVec 64) :
    (UnOp.apply (.zext w') w x).toNat = x.toNat % 2 ^ w'.bits % 2 ^ w.bits := by
  cases w <;> cases w' <;> simp [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth] <;> omega

theorem bytes1_toNat (t : Nat) (w : Width) (x : BitVec 64) :
    (UnOp.apply (.bytes t 1) w x).toNat = x.toNat / 2 ^ (8 * t) % 256 := by
  simp only [UnOp.apply, Sym.bytesOf, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))

theorem shl8_toNat (x : BitVec 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 8)).toNat = x.toNat * 256 % 2 ^ 64 := by
  have h8 : shiftCount .W64 (BitVec.ofNat 64 8) = 8 := rfl
  simp only [BinOp.apply, h8, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq]

theorem shr32_toNat (x : BitVec 64) (k : Nat) (hk : k < 32) :
    (BinOp.apply .shr .W32 x (BitVec.ofNat 64 k)).toNat = x.toNat % 2 ^ 32 / 2 ^ k := by
  have hc : shiftCount .W32 (BitVec.ofNat 64 k) = k := by
    interval_cases k <;> rfl
  simp only [BinOp.apply, hc, low, ext, Width.bits, BitVec.toNat_setWidth]
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_setWidth]
  have : x.toNat % 2 ^ 32 / 2 ^ k < 2 ^ 32 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  rw [Nat.mod_eq_of_lt (by omega)]

theorem shr64_32_toNat (x : BitVec 64) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 32)).toNat = x.toNat / 2 ^ 32 := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
  simp only [BinOp.apply, hc, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem add64_toNat (x y : BitVec 64) :
    (BinOp.apply .add .W64 x y).toNat = (x.toNat + y.toNat) % 2 ^ 64 := by
  simp [BinOp.apply, low, ext, Width.bits, BitVec.toNat_add]

section
variable [Kraken.Labels] {env : Env}

/-- **The flags' word** the entry writes to `1416(%rsp)`: R10 the flags' byte `0`, the op's `u16`
at `2` its bytes `1` and `2`, R9's low byte its byte `3`. -/
theorem flagsS_eval {b0 w2 r9 : Nat} (h10 : (env.regs .r10).toNat = b0) (hb0 : b0 < 256)
    (h2 : env.load 5 2 2 = BitVec.ofNat 64 w2) (hw2 : w2 < 65536)
    (h9 : (env.regs .r9).toNat = r9) :
    (flagsS.eval env).toNat = b0 + 256 * (w2 % 256) + 65536 * (w2 / 256) + 2 ^ 24 * (r9 % 256) := by
  have hw2' : (BitVec.ofNat 64 w2).toNat = w2 := by rw [BitVec.toNat_ofNat]; omega
  simp only [flagsS, Sym.eval, trunc_toNat, add64_toNat, bytes1_toNat, zext_toNat, shl8_toNat, h10,
    h2, hw2', h9, Width.bits]
  omega

end

/-! ## The entry's words -/

section
variable [Kraken.Labels] {env : Env}

theorem sym_reg (r : Reg64) : (Sym.reg r).eval env = env.regs r := rfl

theorem sym_trunc32 (t : Sym) : ((Sym.un .trunc .W32 t).eval env).toNat = (t.eval env).toNat % 2 ^ 32 :=
  trunc_toNat .W32 _

theorem sym_shr64_32 (t : Sym) :
    ((Sym.bin .shr .W64 t (.lit 32)).eval env).toNat = (t.eval env).toNat / 2 ^ 32 :=
  shr64_32_toNat _

theorem sym_shr32 (t : Sym) (k : Nat) (hk : k < 32) :
    ((Sym.bin .shr .W32 t (.lit k)).eval env).toNat = (t.eval env).toNat % 2 ^ 32 / 2 ^ k :=
  shr32_toNat _ k hk

theorem sym_load (i o n : Nat) : (Sym.load i o n).eval env = env.load i o n := rfl

omit [Kraken.Labels] in
theorem toNat_le_one (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

omit [Kraken.Labels] in
theorem slot_off (c : Ctx) (o n : Nat) : c.slot o + BitVec.ofNat 64 n = c.slot (o + n) := by
  unfold Ctx.slot
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The entry's words** (`entWords`) as `EntSlots`, from the walk's environment `env` at the
entry: the ten offsets (RBX, RBP, R14 and the op's words), the flags' words (R10, the op's `u16` at
`2`, R9). -/
theorem ent_words {c : Ctx} {d : DataMem} {mo : Vector Nat 4} {tail b8 cap out : Nat}
    {xs : Vector Nat 2} {fl : KeccakFlags} {r9 : Nat}
    (wr : ∀ {o n x : Nat} (v : Sym), (o + 8, n, v) ∈ entWords → (v.eval env).toNat = x →
      x < 256 ^ n → WordAt d (c.slot o) n x)
    (hrbx : (env.regs .rbx).toNat = mo[0] + 2 ^ 32 * mo[1]) (hr8 : (env.regs .r8).toNat = mo[1])
    (hrbp : (env.regs .rbp).toNat = mo[2] + 2 ^ 32 * mo[3])
    (hr14 : (env.regs .r14).toNat = tail + 2 ^ 32 * b8)
    (hcap : env.load 5 32 4 = BitVec.ofNat 64 cap) (hout : env.load 5 36 4 = BitVec.ofNat 64 out)
    (hx : env.load 5 40 8 = BitVec.ofNat 64 (xs[0] + 2 ^ 32 * xs[1]))
    (hm0 : mo[0] < 2 ^ 32) (hm1 : mo[1] < 2 ^ 32) (hm2 : mo[2] < 2 ^ 32) (hm3 : mo[3] < 2 ^ 32)
    (ht : tail < 2 ^ 32) (hb8 : b8 < 2 ^ 32) (hc : cap < 2 ^ 32) (ho : out < 2 ^ 32)
    (hx0 : xs[0] < 2 ^ 32) (hx1 : xs[1] < 2 ^ 32)
    (hodd : (env.regs .r10).toNat = fl.odd.toNat)
    (hw2 : env.load 5 2 2 = BitVec.ofNat 64 (fl.outOdd.toNat + 256 * fl.val.toNat))
    (hr9 : (env.regs .r9).toNat = r9) (hr9' : r9 < 2 ^ 32)
    (d0 : r9 % 256 = fl.state.toNat) (d1 : r9 / 256 % 256 = fl.two.toNat)
    (d2 : r9 / 65536 % 256 = fl.place.isSome.toNat) :
    EntSlots c (keccakOffsets mo tail b8 cap out xs) fl (r9 / 2 ^ 24) d := by
  have lo32 : ∀ {u v : Nat}, u < 2 ^ 32 → (u + 2 ^ 32 * v) % 2 ^ 32 = u := fun hu ↦ by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hi32 : ∀ {u v : Nat}, u < 2 ^ 32 → (u + 2 ^ 32 * v) / 2 ^ 32 = v := fun hu ↦ by
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hu, Nat.zero_add]
  have ld : ∀ {o n v : Nat}, env.load 5 o n = BitVec.ofNat 64 v → v < 2 ^ 64 →
      ((Sym.load 5 o n).eval env).toNat = v := fun h hv ↦ by
    rw [sym_load, h]; exact E1.toNat_ofNat_lt hv
  have x8 : WordAt d (c.slot 1920) 8 (xs[0] + 2 ^ 32 * xs[1]) :=
    wr (.load 5 40 8) (by simp [entWords]) (ld hx (by omega)) (by omega)
  have hr9lo : r9 % 2 ^ 32 = r9 := Nat.mod_eq_of_lt hr9'
  have := toNat_le_one fl.odd; have := toNat_le_one fl.outOdd; have := toNat_le_one fl.val
  have := toNat_le_one fl.state; have := toNat_le_one fl.two; have := toNat_le_one fl.place.isSome
  refine ⟨fun i hi ↦ ?_, ?_, ?_, ?_⟩
  · interval_cases i
    · show WordAt d (c.slot 1888) 4 mo[0]
      refine wr (.un .trunc .W32 (.reg .rbx)) (by simp [entWords]) ?_ (by simpa using hm0)
      rw [sym_trunc32, sym_reg, hrbx]; exact lo32 hm0
    · show WordAt d (c.slot 1892) 4 mo[1]
      refine wr (.un .trunc .W32 (.reg .r8)) (by simp [entWords]) ?_ (by simpa using hm1)
      rw [sym_trunc32, sym_reg, hr8]; exact Nat.mod_eq_of_lt hm1
    · show WordAt d (c.slot 1896) 4 mo[2]
      refine wr (.un .trunc .W32 (.reg .rbp)) (by simp [entWords]) ?_ (by simpa using hm2)
      rw [sym_trunc32, sym_reg, hrbp]; exact lo32 hm2
    · show WordAt d (c.slot 1900) 4 mo[3]
      refine wr (.un .trunc .W32 (.bin .shr .W64 (.reg .rbp) (.lit 32))) (by simp [entWords]) ?_
        (by simpa using hm3)
      rw [sym_trunc32, sym_shr64_32, sym_reg, hrbp, hi32 hm2]; exact Nat.mod_eq_of_lt hm3
    · show WordAt d (c.slot 1904) 4 tail
      refine wr (.un .trunc .W32 (.reg .r14)) (by simp [entWords]) ?_ (by simpa using ht)
      rw [sym_trunc32, sym_reg, hr14]; exact lo32 ht
    · show WordAt d (c.slot 1908) 4 b8
      refine wr (.un .trunc .W32 (.bin .shr .W64 (.reg .r14) (.lit 32))) (by simp [entWords]) ?_
        (by simpa using hb8)
      rw [sym_trunc32, sym_shr64_32, sym_reg, hr14, hi32 ht]; exact Nat.mod_eq_of_lt hb8
    · show WordAt d (c.slot 1912) 4 cap
      exact wr (.load 5 32 4) (by simp [entWords]) (ld hcap (by omega)) (by simpa using hc)
    · show WordAt d (c.slot 1916) 4 out
      exact wr (.load 5 36 4) (by simp [entWords]) (ld hout (by omega)) (by simpa using ho)
    · show WordAt d (c.slot 1920) 4 xs[0]
      have h4 := wordAt_low (n := 4) (m := 4) x8
      rwa [show (xs[0] + 2 ^ 32 * xs[1]) % 256 ^ 4 = xs[0] from lo32 hx0] at h4
    · show WordAt d (c.slot 1924) 4 xs[1]
      have h4 := wordAt_high (n := 4) (m := 4) x8
      rwa [show (xs[0] + 2 ^ 32 * xs[1]) / 256 ^ 4 = xs[1] from hi32 hx0, slot_off] at h4
  · -- The flags' word.
    refine wr flagsS (by simp [entWords]) ((flagsS_eval hodd (by omega) hw2 (by omega) hr9).trans ?_)
      (by unfold flagsW; omega)
    unfold flagsW; omega
  · -- `two`, the placed write's tag and byte.
    refine wr (.bin .shr .W32 (.un .trunc .W32 (.reg .r9)) (.lit 8)) (by simp [entWords]) ?_
      (by omega)
    rw [sym_shr32 _ 8 (by decide)]
    show (UnOp.apply .trunc .W32 (env.regs .r9)).toNat % 2 ^ 32 / 2 ^ 8 = _
    rw [trunc_toNat, hr9]
    show r9 % 2 ^ 32 % 2 ^ 32 / 2 ^ 8 = _
    rw [hr9lo, hr9lo]
    omega
  · -- The placed write's tag and byte.
    refine wr (.bin .shr .W32 (.un .trunc .W32 (.reg .r9)) (.lit 16)) (by simp [entWords]) ?_
      (by omega)
    rw [sym_shr32 _ 16 (by decide)]
    show (UnOp.apply .trunc .W32 (env.regs .r9)).toNat % 2 ^ 32 / 2 ^ 16 = _
    rw [trunc_toNat, hr9]
    show r9 % 2 ^ 32 % 2 ^ 32 / 2 ^ 16 = _
    rw [hr9lo, hr9lo]
    omega

end

/-! ## The entry -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- The op's 48 bytes: region `5` of the entry's walk. -/
abbrev opReg (c : Ctx) (pc : Nat) : Region := (c.ph.ops + BitVec.ofNat 64 (48 * pc), 48)


/-- **The handler's entry** (3497): from `OpPre` of `Op::Keccak { m, tail, b8, cap, out, x, flags }`,
cell `0`'s iteration (3555, `CellLoop`), the placed byte some `pb` (`PlaceByte`). -/
theorem ent_step (hpl : Placed ExecuteMem.code k) {mo : Vector Nat 4} {tail b8 cap out : Nat}
    {xs : Vector Nat 2} {fl : KeccakFlags} (h : OpPre c s L (.keccak mo tail b8 cap out xs fl) m)
    {R : MachineState → Prop}
    (hgo : ∀ (st : MachineState) (pb : Nat), st.pc = Host.addrOf (k + 3555) → PlaceByte fl pb →
      CellLoop c s L m (keccakOffsets mo tail b8 cap out xs) fl pb out 0 st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 3497)⟩ := by
  set a := c.ph.ops + BitVec.ofNat 64 (48 * s.r.pc) with ha
  have hf : keccakFields m.dmem a mo tail b8 cap out xs fl := h.fields
  obtain ⟨hfl, hm0, hm1, hm2, hm3, htail, hb8, hcap, hout, hx0, hx1⟩ := hf
  obtain ⟨fodd, foo, fval, fst, ftwo, ftag, fpb⟩ := hfl
  obtain ⟨hrax, hrcx, -, hmap, -, h10, h9, hbx, h8, hbp, h14⟩ := h.regs
  -- The registers' values.
  have hrbx : (reg m .rbx).toNat = mo[0] + 2 ^ 32 * mo[1] :=
    E3.Xor.word8_of_halves hbx hm0 (by rw [BitVec.add_assoc]; exact hm1)
  have hrbp : (reg m .rbp).toNat = mo[2] + 2 ^ 32 * mo[3] :=
    E3.Xor.word8_of_halves hbp hm2 (by rw [BitVec.add_assoc]; exact hm3)
  have hr14 : (reg m .r14).toNat = tail + 2 ^ 32 * b8 :=
    E3.Xor.word8_of_halves h14 htail (by rw [BitVec.add_assoc]; exact hb8)
  have hm0' : mo[0] < 2 ^ 32 := E1.wordAt_lt hm0
  have hm1' : mo[1] < 2 ^ 32 := E1.wordAt_lt hm1
  have hm2' : mo[2] < 2 ^ 32 := E1.wordAt_lt hm2
  have hm3' : mo[3] < 2 ^ 32 := E1.wordAt_lt hm3
  have ht' : tail < 2 ^ 32 := E1.wordAt_lt htail
  have hb8' : b8 < 2 ^ 32 := E1.wordAt_lt hb8
  have hcap' : cap < 2 ^ 32 := E1.wordAt_lt hcap
  have hout' : out < 2 ^ 32 := E1.wordAt_lt hout
  have hx0' : xs[0] < 2 ^ 32 := E1.wordAt_lt hx0
  have hx1' : xs[1] < 2 ^ 32 := E1.wordAt_lt hx1
  have hr8 : (reg m .r8).toNat = mo[1] := by
    rw [h8, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hrbx]; omega
  have hodd : (reg m .r10).toNat = fl.odd.toNat := wordAt_unique h10 fodd
  set r9 := (reg m .r9).toNat with hr9
  have h9w : WordAt m.dmem (a + 4#64) 4 r9 := h9
  have hr9' : r9 < 2 ^ 32 := E1.wordAt_lt h9w
  have hdig : ∀ {i b : Nat}, i < 4 → WordAt m.dmem (a + 1#64 + BitVec.ofNat 64 (3 + i)) 1 b →
      r9 / 256 ^ i % 256 = b := fun {i b} hi hb ↦ by
    have e : a + 1#64 + BitVec.ofNat 64 (3 + i) = a + 4#64 + BitVec.ofNat 64 i := by
      rw [off_add a 1 (3 + i), off_add a 4 i, show 1 + (3 + i) = 4 + i by omega]
    exact digit_of_byte h9w (e ▸ hb) hi
  have d0 := hdig (i := 0) (by decide) (by simpa using fst)
  have d1 := hdig (i := 1) (by decide) (by simpa using ftwo)
  have d2 := hdig (i := 2) (by decide) (by simpa using ftag)
  set pb := r9 / 2 ^ 24 with hpb
  have hpbP : PlaceByte fl pb := ⟨by omega, fun x hx ↦ by
    have := hdig (i := 3) (by decide) (by simpa using fpb x hx)
    omega⟩
  have hw2 : WordAt m.dmem (a + 2#64) 2 (fl.outOdd.toNat + 256 * fl.val.toNat) := by
    have e1 : a + 1#64 + 1#64 = a + 2#64 := off_add a 1 1
    have e2 : a + 1#64 + 2#64 = a + 2#64 + 1#64 := by rw [off_add a 1 2, off_add a 2 1]
    exact wordAt_two (e1 ▸ foo) (e2 ▸ fval)
  -- The walk's environment.
  have hop := h.opReads
  have hwf : (c.env m [opReg c s.r.pc] [5] 0).WFRo :=
    h.on.env_wf (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hmap, hop.1⟩)
      (fun e he r hr ↦ by
        simp only [List.mem_singleton] at he; subst he
        exact h.on.reads_apart hop.1 (by decide) hop.2 r hr)
      fun j j' e e' hne _ he he' ↦ by
        have h1 := (List.getElem?_eq_some_iff.mp he).1
        have h2 := (List.getElem?_eq_some_iff.mp he').1
        simp at h1 h2; omega
  set env := c.env m [opReg c s.r.pc] [5] 0 with henv
  have hb5 : env.base 5 = a := E1.env_base5
  have hm : Match env sEnt m := by
    refine h.on.handler_match (fun l hl ↦ by cases hl) (fun q hq ↦ by cases hq)
      (fun q hq ↦ by cases hq) (fun w hw ↦ by cases hw) (fun q hq ↦ ?_)
    simp only [List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (m.regs.get64 .rax) (m.regs.get64 .rcx) = _
    rw [hb5]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofInt_ofNat]
    rw [show m.regs.get64 .rax = c.ph.ops from hrax, show m.regs.get64 .rcx = _ from hrcx]
    simp [ha]
  have ld : ∀ {o n v : Nat}, WordAt m.dmem (a + BitVec.ofNat 64 o) n v →
      env.load 5 o n = BitVec.ofNat 64 v := fun hw ↦ E1.load_of_wordAt (by rw [hb5]; exact hw)
  have hxw : WordAt m.dmem (a + 40#64) 8 (xs[0] + 2 ^ 32 * xs[1]) := by
    have hx8 : WordAt m.dmem (a + 40#64) 8 (wordOf m.dmem (a + 40#64) 8) :=
      ⟨fun i hi ↦ by
        have := hmap (40 + i) (by omega)
        rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this, rfl⟩
    have := E3.Xor.word8_of_halves hx8 hx0 (by rw [BitVec.add_assoc]; exact hx1)
    rw [this] at hx8; exact hx8
  obtain ⟨hww, hff, hwrites, hzero, hrsp, hrbx0, hr13, hr12, hr15⟩ := ent_leaf
  have entW : ∀ w ∈ entWords, ∀ t < w.2.1, findWrite 0 (w.1 + t) wEnt.S0.mem = some (w.2.2, t) :=
    fun w hw t ht ↦ by
      have := List.all_eq_true.mp (List.all_eq_true.mp hwrites w hw) t (List.mem_range.mpr ht)
      simpa using this
  refine walk_then hpl wEnt hwf ⟨trivial, trivial⟩ rfl hm
    ⟨fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have wr : ∀ {o n x : Nat} (v : Sym), (o + 8, n, v) ∈ entWords → (v.eval env).toNat = x →
      x < 256 ^ n → WordAt st'.data.dmem (c.slot o) n x := by
    intro o n x v hw hv hx
    have hle : o + 8 + n ≤ frameBytes := by
      simp only [entWords, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
      rcases hw with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ |
        ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ |
        ⟨h1, h2, -⟩ <;> (show _ ≤ 2696; omega)
    have := E3.wordAt_of_write hm' hb0 hle (entW _ hw) (by rw [hv]; exact hx)
    rwa [hv, slot_eq0] at this
  obtain ⟨hon', hkl, hstep⟩ := h.on.leaf hwf hm' hrsp hww (hl := false) hff
  have keep : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      entLim.all (fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
        else decide (q.2.2 ≤ ((fixedSizes ++ [opReg c s.r.pc].map (·.2))[q.1]?).getD 0)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v :=
    fun hle hn hmiss hwv ↦ h.on.slot_kept hwf hm' hww (by simp) hle hn hmiss hwv
  have hit := h.iter
  have kp : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      entLim.all (fun q ↦ decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)) = true →
      WordAt m.dmem (c.slot o) n v → WordAt st'.data.dmem (c.slot o) n v := fun hle hn hmiss hwv ↦
    keep hle hn (by simpa [entLim] using hmiss) hwv
  have hslots : EntSlots c (keccakOffsets mo tail b8 cap out xs) fl pb st'.data.dmem :=
    ent_words wr hrbx hr8 hrbp hr14 (ld hcap) (ld hout) (ld hxw) hm0' hm1' hm2' hm3' ht' hb8'
      hcap' hout' hx0' hx1' hodd (ld hw2) rfl hr9' (by simpa using d0) (by simpa using d1)
      (by simpa using d2)
  -- The row's counts zeroed: fifteen words at `2208(%rsp)`, so thirty `u32`s.
  have hz8 : ∀ q < 15, WordAt st'.data.dmem (c.slot (2208 + 8 * q)) 8 0 := fun q hq ↦ by
    have hq' := List.all_eq_true.mp hzero q (List.mem_range.mpr hq)
    have hv0 : (Sym.lit 0).eval env = BitVec.ofNat 64 0 := rfl
    have := E3.wordAt_of_write hm' hb0 (o := 2216 + 8 * q) (n := 8) (v := .lit 0)
      (by show _ ≤ 2696; omega)
      (fun t ht ↦ by simpa using List.all_eq_true.mp hq' t (List.mem_range.mpr ht))
      (by rw [hv0]; decide)
    rwa [hv0, show 2216 + 8 * q = 2208 + 8 * q + 8 by omega, slot_eq0] at this
  have hz4 : ∀ i < 30, WordAt st'.data.dmem (c.slot (2208 + 4 * i)) 4 0 := fun i hi ↦ by
    have h8 := hz8 (i / 2) (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have := wordAt_low (n := 4) (m := 4) h8
      rw [show 2208 + 4 * i = 2208 + 8 * (i / 2) by omega]
      simpa using this
    · have := wordAt_high (n := 4) (m := 4) h8
      rw [show 2208 + 4 * i = 2208 + 8 * (i / 2) + 4 by omega, c.slot_shift]
      simpa using this
  refine hgo st' pb hpc' hpbP ⟨⟨hon', hstep, fun p hp ↦ hkl p (.inl hp),
      ⟨kp (by decide) (by decide) (by decide) hit.1, kp (by decide) (by decide) (by decide) hit.2.1,
        kp (by decide) (by decide) (by decide) hit.2.2.1,
        kp (by decide) (by decide) (by decide) hit.2.2.2.1,
        kp (by decide) (by decide) (by decide) hit.2.2.2.2.1,
        kp (by decide) (by decide) (by decide) hit.2.2.2.2.2.1,
        kp (by decide) (by decide) (by decide) hit.2.2.2.2.2.2.1,
        kp (by decide) (by decide) (by decide) hit.2.2.2.2.2.2.2⟩,
      kp (by decide) (by decide) (by decide) h.count⟩, hslots,
    fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun i hi ↦ absurd hi (Nat.not_lt_zero _), ?_, ?_, ?_, ?_,
    hz4⟩
  · show st'.data.regs.get64 .rbx = _
    rw [hm'.regs .rbx _ hrbx0]; rfl
  · show st'.data.regs.get64 .r12 = _
    rw [hm'.regs .r12 _ hr12]; exact ld hout
  · show st'.data.regs.get64 .r13 = _
    rw [hm'.regs .r13 _ hr13]
    have := eval_ptr (env := env) (show env.regions[2]? = some (c.ma, memBytes) from rfl) 0
    simpa using this
  · show st'.data.regs.get64 .r15 = _
    rw [hm'.regs .r15 _ hr15]
    apply BitVec.eq_of_toNat_eq
    rw [sym_shr32 _ 24 (by decide), sym_reg, E1.toNat_ofNat_lt (by omega)]
    show r9 % 2 ^ 32 / 2 ^ 24 = pb
    rw [Nat.mod_eq_of_lt hr9']

/-! ## The cells' loop -/

/-- **The cells done** (3730, `w623`): from cell `17`'s state, `out` to `2080(%rsp)`, the placed
byte to `1296(%rsp)`, on to the reads (3736, `CellsDone`). -/
theorem cells_done (hpl : Placed ExecuteMem.code k) {m0 : MachineData} (h0 : On c s L m0)
    {offs : List Nat} {fl : KeccakFlags} {pb out : Nat} (hpb : pb < 256) (hout : out < 2 ^ 32)
    {st : MachineState} (hL : CellLoop c s L m0 offs fl pb out 17 st.data)
    (hpc : st.pc = Host.addrOf (k + 3730)) {R : MachineState → Prop}
    (hgo : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 3736) →
      CellsDone c s L m0 offs fl pb out st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hon := hL.run.on
  have hF : frameBytes = 2696 := rfl
  have hwf : (c.env st.data [] [] 0).WFRo := hon.env_wf (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) fun _ _ _ _ _ _ hj _ ↦ by simp at hj
  have hm : Match (c.env st.data [] [] 0) sNone st.data := hon.handler_match
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
    (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨hww, hff, h15w, h12w, hrsp, hr15, hr14, hr13⟩ := w623_leaf
  refine walk_then hpl w623 hwf ⟨trivial, trivial⟩ hpc hm ⟨fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
  obtain ⟨hon', hkl, hstep⟩ := hon.leaf hwf hm' hrsp hww (hl := false) hff
  have keep : ∀ {o n v : Nat}, o + 8 + n ≤ 2696 → 0 < n → (o + 8 + n ≤ 1304 ∨ 1312 ≤ o + 8) →
      (o + 8 + n ≤ 2088 ∨ 2096 ≤ o + 8) → WordAt st.data.dmem (c.slot o) n v →
      WordAt st'.data.dmem (c.slot o) n v := fun hle hn h1 h2 hwv ↦
    hon.slot_kept hwf hm' hww (by simp) (by rw [hF]; exact hle) hn (by simp; omega) hwv
  have hb0 : (c.env st.data [] [] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have v12 : ((Sym.reg .r12).eval (c.env st.data [] [] 0)).toNat = out := by
    show (reg st.data .r12).toNat = out
    rw [hL.r12]; exact E1.toNat_ofNat_lt (by omega)
  have v15 : ((Sym.reg .r15).eval (c.env st.data [] [] 0)).toNat = pb := by
    show (reg st.data .r15).toNat = pb
    rw [hL.r15]; exact E1.toNat_ofNat_lt (by omega)
  have hw12 := wordAt_of_write hm' hb0 (o := 2088) (n := 8) (by rw [hF]; omega) h12w
    (by rw [v12]; omega)
  rw [v12, show (2088 : Nat) = 2080 + 8 from rfl, slot_eq0] at hw12
  have hw15 := wordAt_of_write hm' hb0 (o := 1304) (n := 8) (by rw [hF]; omega) h15w
    (by rw [v15]; omega)
  rw [v15, show (1304 : Nat) = 1296 + 8 from rfl, slot_eq0] at hw15
  have hit := hL.run.iter
  have hent := hL.ent
  refine hgo st' hpc' ⟨⟨hon', Step.trans h0 hon hL.run.step hstep,
      fun p hp ↦ (hkl p (.inl hp)).trans (hL.run.keeps p hp),
      ⟨keep (by omega) (by omega) (by omega) (by omega) hit.1,
        keep (by omega) (by omega) (by omega) (by omega) hit.2.1,
        keep (by omega) (by omega) (by omega) (by omega) hit.2.2.1,
        keep (by omega) (by omega) (by omega) (by omega) hit.2.2.2.1,
        keep (by omega) (by omega) (by omega) (by omega) hit.2.2.2.2.1,
        keep (by omega) (by omega) (by omega) (by omega) hit.2.2.2.2.2.1,
        keep (by omega) (by omega) (by omega) (by omega) hit.2.2.2.2.2.2.1,
        keep (by omega) (by omega) (by omega) (by omega) hit.2.2.2.2.2.2.2⟩,
      keep (by omega) (by omega) (by omega) (by omega) hL.run.count⟩,
    ⟨fun i hi ↦ keep (by omega) (by omega) (by omega) (by omega) (hent.offs i hi),
      keep (by omega) (by omega) (by omega) (by omega) hent.flags,
      keep (by omega) (by omega) (by omega) (by omega) hent.w1344,
      keep (by omega) (by omega) (by omega) (by omega) hent.w1348⟩,
    fun i hi ↦ keep (by omega) (by omega) (by omega) (by omega) (hL.cells i hi), hL.inr, hw12, hw15,
    ?_, ?_, ?_, fun i hi ↦ keep (by omega) (by omega) (by omega) (by omega) (hL.zs i hi)⟩
  · show st'.data.regs.get64 .r15 = _
    rw [hm'.regs .r15 _ hr15]; rfl
  · show st'.data.regs.get64 .r14 = _
    rw [hm'.regs .r14 _ hr14]; rfl
  · show st'.data.regs.get64 .r13 = _
    rw [hm'.regs .r13 _ hr13]; exact hL.r13

/-- **The 17 cells' loop from cell `j`** (3555): each cell on (`cell_step`), to cell `17`'s state
at 3730; or `OpPost`'s error branch for a cell past `MAX_CELLS`. -/
theorem cells_from (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2}
    {fl : KeccakFlags} {pb : Nat} {m0 : MachineData} (h0 : On c s L m0) {R : MachineState → Prop}
    (herr : ∀ st', OpPost c k s L (.keccak mo tail b8 cap out xs fl) m0 st' →
      Runtime.FailStop (OpFails c s (.keccak mo tail b8 cap out xs fl) ∧ c.Wide) st' ∨ ReadsFail s.mem (keccakOffsets mo tail b8 cap out xs) s.r.fp → R st')
    (hdone : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 3730) →
      CellLoop c s L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out 17 st'.data →
      Eventually (step1 Host.exe) R st') :
    ∀ n j, j + n = 17 → j < 17 → ∀ st : MachineState, st.pc = Host.addrOf (k + 3555) →
      CellLoop c s L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out j st.data →
      Eventually (step1 Host.exe) R st
  | 0, _, hn, hj, _, _, _ => absurd hj (by omega)
  | n + 1, j, hn, hj, st, hpc, hL =>
    cell_step hpl hS hbaby h0 hj hL hpc herr fun st' hpc' hL' ↦ by
      by_cases h16 : j = 16
      · subst h16; exact hdone st' hpc' hL'
      · refine cells_from hpl hS hbaby h0 herr hdone n (j + 1) (by omega) (by omega) st' ?_ hL'
        rw [hpc']; unfold cellNext; simp [h16]

/-- **The entry and the 17 cells** (3497 to 3736): from `OpPre`, `CellsDone` with the placed byte
some `pb` (`PlaceByte`); or `OpPost`'s error branch for a cell past `MAX_CELLS`. -/
theorem cells_ok (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {mo : Vector Nat 4} {tail b8 cap out : Nat} {xs : Vector Nat 2}
    {fl : KeccakFlags} (h : OpPre c s L (.keccak mo tail b8 cap out xs fl) m)
    {R : MachineState → Prop}
    (herr : ∀ st', OpPost c k s L (.keccak mo tail b8 cap out xs fl) m st' →
      Runtime.FailStop (OpFails c s (.keccak mo tail b8 cap out xs fl) ∧ c.Wide) st' ∨ ReadsFail s.mem (keccakOffsets mo tail b8 cap out xs) s.r.fp → R st')
    (hgo : ∀ (st : MachineState) (pb : Nat), st.pc = Host.addrOf (k + 3736) → PlaceByte fl pb →
      CellsDone c s L m (keccakOffsets mo tail b8 cap out xs) fl pb out st.data →
      Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 3497)⟩ := by
  have hout : out < 2 ^ 32 := E1.wordAt_lt h.fields.2.2.2.2.2.2.2.2.1
  refine ent_step hpl h fun st pb hpc hpb hL ↦ ?_
  exact cells_from hpl hS hbaby h.on herr
    (fun st' hpc' hL' ↦ cells_done hpl h.on hpb.1 hout hL' hpc' fun st'' hpc'' hD ↦
      hgo st'' pb hpc'' hpb hD) 17 0 rfl (by decide) st hpc hL

end

#guard_axioms cells_ok

end ProverX64V3Clmul.Execute.WalkMem.E5.Pre
