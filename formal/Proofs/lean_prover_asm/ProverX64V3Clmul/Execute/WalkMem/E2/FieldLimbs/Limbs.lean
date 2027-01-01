module

public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.PutWalks
public import ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs.Get
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutProof

/-!
# `walk::<Mem>`'s `FieldLimbs` handler (x86-64): the limbs' puts

From `GotWord` at 1781 (the run within `MAX_CELLS`), the handler puts limb `0` (`put0`), then, while
`len` is not reached, limbs `1` and `2` (`put1`, `put2`), each through `put_cell`; it ends at the
hint loop's next hint (242), at the error exit, or at a stop (`len > 3`'s bounds panic).

- `limb_put`: one limb's `put_cell`, its stop and error ends as `HintPost`.
- `LimbInv`: the state at limb `1`'s and `2`'s start (1827, 1870).
- `limb_done`: `HintPost` at 242 after `len` limbs.

The chain from each limb's start to `HintPost` is `FieldLimbs/Chain.lean`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec WordE)
open ProverAsm.Model.Execute (RHint maxCells Mem putEach runHint)
open LeanVM.Parameters (E K ofK)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-! ## The model -/

section
variable {T : Type}

/-- **A failed `putEach` stays failed** over more cells. -/
theorem putEach_error_le (x : Mem T) (b : Nat) (f : Nat → E) {n n' : Nat}
    {e : ProverAsm.Model.Execute.Fault} (h : putEach x b n f = .error e) (hle : n ≤ n') :
    putEach x b n' f = .error e := by
  induction hle with
  | refl => exact h
  | step _ ih => rw [putEach_succ, ih]; rfl

end

/-- The limbs `FieldLimbs` puts: the value's word's. -/
abbrev fl (s : LS) (value : Nat) : Nat → E := limbOf (s.mem.word (s.r.fp + value))

/-! ## The values -/

section
variable [Kraken.Labels] {env : Env}

/-- `used ≤ a`. -/
theorem usedLe_eval {t : Sym} {used a : Nat} (hu : env.load 2 736 8 = BitVec.ofNat 64 used)
    (hul : used < 2 ^ 64) (ht : t.eval env = BitVec.ofNat 64 a) (hal : a < 2 ^ 64) :
    (usedLe t).eval env = decide (used ≤ a) := by
  show (CmpOp.apply .ult .W64 (env.load 2 736 8) (t.eval env) ||
    CmpOp.apply .eq .W64 (env.load 2 736 8) (t.eval env)) = _
  rw [ht, hu]
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul,
    Nat.mod_eq_of_lt hal]
  by_cases h : used = a
  · subst h; simp
  · have hne : (BitVec.ofNat 64 used == BitVec.ofNat 64 a) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hul, Nat.mod_eq_of_lt hal] at this
      exact h this
    rw [hne, Bool.or_false]
    exact decide_eq_decide.mpr (by omega)

/-- `r = j` in 32 bits. -/
theorem eqC_eval {r : Reg64} {x j : Nat} (h : env.regs r = BitVec.ofNat 64 x) (hx : x < 2 ^ 32)
    (hj : j < 2 ^ 32) : (eqC r j).eval env = decide (x = j) := by
  show CmpOp.apply .eq .W32 (env.regs r) (BitVec.ofNat 64 j) = _
  rw [h]
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp [low, Width.bits] at this
    omega
  · rintro rfl; rfl

/-- `r & r = 0` in 32 bits. -/
theorem zeroC_eval {r : Reg64} {x : Nat} (h : env.regs r = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (zeroC r).eval env = decide (x = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.regs r) (env.regs r)) (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp [low, ext, Width.bits] at this
    omega
  · rintro rfl; rfl

/-- A 32-bit truncation of a small value. -/
theorem trunc_eval {e : Sym} {x : Nat} (h : e.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 32) :
    (Sym.un .trunc .W32 e).eval env = BitVec.ofNat 64 x := by
  show UnOp.apply .trunc .W32 (e.eval env) = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp [UnOp.apply, low, ext, Width.bits]
  omega

/-- A 64-bit sum with a literal. -/
theorem addLit_eval {e : Sym} {x j : Nat} (h : e.eval env = BitVec.ofNat 64 x) :
    (Sym.bin .add .W64 e (.lit j)).eval env = BitVec.ofNat 64 (x + j) := by
  show BinOp.apply .add .W64 (e.eval env) (BitVec.ofNat 64 j) = _
  rw [h]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

/-- A 32-bit sum of a literal and a small value. -/
theorem add32_eval {e : Sym} {x j : Nat} (h : e.eval env = BitVec.ofNat 64 x)
    (hx : x + j < 2 ^ 32) : (Sym.bin .add .W32 (.lit j) e).eval env = BitVec.ofNat 64 (x + j) := by
  show BinOp.apply .add .W32 (BitVec.ofNat 64 j) (e.eval env) = _
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, low, ext, Width.bits]
  omega

end

/-- A register's value from its number. -/
theorem reg_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  subst h; simp

/-! ## One limb -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L i n : Nat} {hp sp : BitVec 64} {sid : Nat}
  {m : MachineData}

/-- **One limb's put**: `put_cell` of limb `j` at `fp + base + j`, the first `j` put; its stop and
error ends are `HintPost`'s, its continuations put `j + 1` limbs. -/
theorem limb_put (hpl : Placed ExecuteMem.code k) (hG : MemGrowSpec c.rt c.S)
    (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    {value base len : Nat} (hv1 : s.r.fp + value < maxCells)
    (hle : s.r.fp + base + len ≤ maxCells) {P : PutCode} (hW : PutWalks P true) {j : Nat}
    (hj : j < len) {s1 : LS} {m1 : MachineData} (h : PutSt c true s L m P.rs m1 s1 m1)
    (hpe : putEach s.mem (s.r.fp + base) j (fl s value) = .ok s1.mem) {a : Nat}
    (ha : a = s.r.fp + base + j)
    (hr : P.r.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a)
    (hrr : P.rr.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 a)
    (hmr : reg m1 P.mr = c.ma) (hv : WordE m1.dmem (c.slot P.q) (fl s value j))
    (he0 : P.e0.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 (fl s value j).c0.lane.toNat)
    (he8 : P.e8.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 (fl s value j).c1.lane.toNat)
    (he16 : P.e16.eval (c.env m1 [] [] 0) = BitVec.ofNat 64 (fl s value j).c2.lane.toNat)
    {i : Nat} (hi : (i = P.iL ∧ a < s1.mem.used) ∨ (i = P.iG ∧ s1.mem.used ≤ a))
    (hqS : P.qS = P.q := by rfl) :
    Eventually (step1 Host.exe) (fun st ↦ HintPost c k s L (.fieldLimbs value base len) sid m st ∨
      ((st.pc = Host.addrOf (k + P.iN) ∨ st.pc = Host.addrOf (k + P.iN2)) ∧ ∃ s' : LS,
        PutSt c true s L m P.rs m1 s' st.data ∧
        putEach s.mem (s.r.fp + base) (j + 1) (fl s value) = .ok s'.mem ∧
        ∀ x ∈ P.rm, reg st.data x = c.ma)) ⟨m1, Host.addrOf (k + i)⟩ := by
  have ha' : a < maxCells := by omega
  have hstep : ∀ {r}, putEach s.mem (s.r.fp + base) (j + 1) (fl s value) = r ↔
      s1.mem.put a (fl s value j) = r := by
    intro r; rw [putEach_succ, hpe, ha]; rfl
  refine (put_cell k hpl c hG hC hSp P true hW.toPutLookWalks s s1 L m m1 h a (fl s value j) ha' hr
    hrr (fun _ ↦ hmr) hv (by rw [hqS]; exact hv) he0 he8 he16 i (hi.imp_right fun h ↦ ⟨h.1, h.2, hW⟩)).mono fun st hp ↦ ?_
  rcases hp with hstop | ⟨hpc, kl, s', eb, f, hon, hst, herr, hfresh, hput, hks, hes⟩ |
    ⟨hpc, s', hst, hput, hrm, -⟩
  · refine .inl (.inr (hstop.imp (And.imp_left fun ⟨f, he⟩ ↦ ⟨f, ?_⟩)))
    rw [runHint_fieldLimbs, putEach_error_le _ _ _ (hstep.mpr he) (show j + 1 ≤ len by omega)]
    simp only [hv1, hle, ↓reduceIte]; rfl
  · refine .inl (.inl ⟨kl, .inr ⟨hpc, s', eb, f, hon, hst, herr, hfresh, ?_, hks, hes⟩⟩)
    rw [runHint_fieldLimbs, putEach_error_le _ _ _ (hstep.mpr hput) (show j + 1 ≤ len by omega)]
    simp only [hv1, hle, ↓reduceIte]; rfl
  · exact .inr ⟨hpc, s', hst, hstep.mpr hput, hrm⟩

/-- **`HintPost`'s next hint** (242) after `len` limbs. -/
theorem limb_done {value base len : Nat} (hv1 : s.r.fp + value < maxCells)
    (hle : s.r.fp + base + len ≤ maxCells) {s' : LS} {m1 : MachineData} {rs : List Reg64}
    {st : MachineState} (h : PutSt c true s L m rs m1 s' st.data)
    (hpe : putEach s.mem (s.r.fp + base) len (fl s value) = .ok s'.mem)
    (hpc : st.pc = Host.addrOf (k + 242)) :
    HintPost c k s L (.fieldLimbs value base len) sid m st := by
  refine .inl ⟨h.keeps, .inl ⟨hpc, s', h.on, h.step, ?_, h.same.2.1, h.same.2.2.1, h.same.2.2.2.1,
    h.same.2.2.2.2⟩⟩
  rw [runHint_fieldLimbs, hpe, h.same.1]
  simp only [hv1, hle, ↓reduceIte]; rfl

/-- **The state at limb `j`'s start** (1827, 1870), the first `j` limbs put: the loop at `s'`
(`PutSt`), R14 `len`, R15 `fp + base`, RBP the `Mem`, the word's lanes `1` and `2` at `96(%rsp)` and
`112(%rsp)`. -/
structure LimbInv (c : Ctx) (s : LS) (L : Nat) (m : MachineData) (value base len j : Nat)
    (s' : LS) (st : MachineData) : Prop where
  put : PutSt c true s L m [] st s' st
  each : putEach s.mem (s.r.fp + base) j (fl s value) = .ok s'.mem
  v1 : s.r.fp + value < maxCells
  le : s.r.fp + base + len ≤ maxCells
  lt : j < len
  lenLe : len ≤ 3
  r14 : reg st .r14 = BitVec.ofNat 64 len
  r15 : reg st .r15 = BitVec.ofNat 64 (s.r.fp + base)
  rbp : reg st .rbp = c.ma
  w96 : WordAt st.dmem (c.slot 96) 8 (s.mem.word (s.r.fp + value)).c1.lane.toNat
  w112 : WordAt st.dmem (c.slot 112) 8 (s.mem.word (s.r.fp + value)).c2.lane.toNat

end

end ProverX64V3Clmul.Execute.WalkMem.E2.FieldLimbs
