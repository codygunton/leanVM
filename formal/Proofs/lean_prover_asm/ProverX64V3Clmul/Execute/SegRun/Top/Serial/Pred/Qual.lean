module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Val
public import ProverX64V3Clmul.Execute.SegRun.Top.Cuts
public import ProverAsm.Model.Segments.WalkEntries

/-!
# `segments::run`'s serial part (x86-64): the prediction's qualification

The code's four tests (1086 to 1108) of the `Prediction`, on ghosts, as `qualifies`: `segT_ev` the segment count,
`c4_ev` the heap's step, `c6_ev` the frames below the heap's start (`reserved`), `c7_ev` the last `next_free`
(`reach`). `PredM.n6`: the loop's stream is long enough. `PredM.fit`: a qualified prediction's arguments fit.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Trace (add_apply)
open ProverX64V3Clmul.Execute.SegRun.Top

@[expose] public section

/-- `n - k`, as the code adds `2 ^ 64 - k`. -/
def nS (k : Nat) : Sym := .bin .add .W64 (.var 57) (.lit (18446744073709551616 - k))

/-- The threads: `TOPOLOGY`'s two counts. -/
def thT : Sym := .bin .add .W64 (.load 12 8 8) (.load 12 0 8)

/-- The segment count. -/
def segT : Sym :=
  .ite (.not (.cmp .ult .W64 thT (.bin .shr .W64 (nS 6) (.lit 3)))) (.bin .shr .W64 (nS 6) (.lit 3)) thT

/-- `a > b`, as `cmpq` and `ja` test it. -/
def gtC (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))

/-- The frames' end, and `reach`. -/
def resT : Sym := .bin .add .W64 (lo32 220) (.bin .mul .W64 (lo32 224) (nS 2))
def reachT : Sym := .bin .add .W64 (lo32 221) (.bin .mul .W64 (nS 3) (lo32 225))

/-- The code's four tests. -/
def q4C : SBool := .not (.cmp .eq .W32 (lo32 225) (.bin .sub .W32 (lo32 62) (lo32 58)))
def q5C : SBool := .cmp .ult .W64 segT (.lit 2)
def q6C : SBool := gtC resT (lo32 58)
def q7C : SBool := gtC reachT (.lit 268435455)

/-- `Stop::At`'s first word. -/
def stopT : Sym :=
  .bin .or .W64 (.un .trunc .W32 (.load 11 0 8)) (.bin .shl .W64 (lo32 47) (.lit 32))

end

public section

section
variable [Kraken.Labels] {E : Env}

omit [Kraken.Labels] in
theorem ofNat_inj' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h ↦ by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this, fun h ↦ h ▸ rfl⟩

theorem nS_ev {n k : Nat} (h : E.vars 57 = BitVec.ofNat 64 n) (hk : k ≤ n) (hk' : k < 2 ^ 64) :
    (nS k).eval E = BitVec.ofNat 64 (n - k) := by
  show BinOp.apply .add .W64 (E.vars 57) (BitVec.ofNat 64 (18446744073709551616 - k)) = _
  rw [h, add_apply]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem gt_ev {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hb : b.eval E = BitVec.ofNat 64 y)
    (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : (gtC a b).eval E = decide (y < x) := by
  simp only [gtC, SBool.eval, CmpOp.apply, low_W64, ha, hb]
  show (!BitVec.ult (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) && !(BitVec.ofNat 64 x == BitVec.ofNat 64 y)) = _
  unfold BitVec.ult
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Bool.eq_iff_iff,
    Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq,
    ofNat_inj' hx hy, decide_eq_true_iff]
  omega

/-- **The segment count.** -/
theorem segT_ev {n T perf eff : Nat} (h57 : E.vars 57 = BitVec.ofNat 64 n) (hn : 6 ≤ n) (hn' : n < 2 ^ 64)
    (h0 : E.load 12 0 8 = BitVec.ofNat 64 perf) (h8 : E.load 12 8 8 = BitVec.ofNat 64 eff) (hT : T = perf + eff)
    (hT' : T < 2 ^ 64) : segT.eval E = BitVec.ofNat 64 (segmentCount n T) := by
  have e1 : thT.eval E = BitVec.ofNat 64 T := by
    show BinOp.apply .add .W64 (E.load 12 8 8) (E.load 12 0 8) = _
    rw [h0, h8, add_apply, ← BitVec.ofNat_add, hT, Nat.add_comm]
  have e2 : (Sym.bin .shr .W64 (nS 6) (.lit 3)).eval E = BitVec.ofNat 64 ((n - 6) / 8) := by
    show BinOp.apply .shr .W64 ((nS 6).eval E) (BitVec.ofNat 64 3) = _
    rw [nS_ev h57 hn (by decide)]
    simp only [BinOp.apply, low_W64, ext_W64]
    show BitVec.ofNat 64 (n - 6) >>> 3 = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have e3 : segmentCount n T = min ((n - 6) / 8) T := by
    unfold segmentCount
    rw [show n - 1 - firstIter = n - 6 by unfold firstIter; omega]
    rfl
  show (if (!BitVec.ult (thT.eval E) ((Sym.bin .shr .W64 (nS 6) (.lit 3)).eval E)) = true then _ else _) = _
  have e2' : (Sym.bin .shr .W64 (nS 6) (.lit 3)).eval E = BitVec.ofNat 64 ((n - 6) / 8) := e2
  rw [e1, e2', e3]
  unfold BitVec.ult
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hT', Nat.mod_eq_of_lt (by omega)]
  by_cases h : T < (n - 6) / 8
  · rw [ite_eq_right (by simp [h]), Nat.min_eq_right (by omega)]
  · rw [ite_eq_left (by simp [h]), Nat.min_eq_left (by omega)]

theorem q5_ev {s : Nat} (h : segT.eval E = BitVec.ofNat 64 s) (hs : s < 2 ^ 64) : q5C.eval E = decide (s < 2) := by
  simp only [q5C, SBool.eval, CmpOp.apply, low_W64, h]
  show BitVec.ult (BitVec.ofNat 64 s) (BitVec.ofNat 64 2) = _
  unfold BitVec.ult
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (show 2 < 2 ^ 64 by decide)]

theorem q4_ev {d a b : Nat} (hd : (E.vars 225).toNat % 2 ^ 32 = d) (ha : (E.vars 62).toNat % 2 ^ 32 = a)
    (hb : (E.vars 58).toNat % 2 ^ 32 = b) (hab : b ≤ a) : q4C.eval E = !decide (d = a - b) := by
  show (!(b32 ((lo32 225).eval E) == b32 (ext .W32 (b32 ((lo32 62).eval E) - b32 ((lo32 58).eval E))))) = _
  rw [b32_ext, ev_lo32 hd, ev_lo32 ha, ev_lo32 hb, b32_lit, b32_lit, b32_lit]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  have e : BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  rw [e]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; rfl

omit [Kraken.Labels] in
theorem mul_ofNat (a b : Nat) : BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) :=
  ProverX64V3Clmul.Trace.mul_apply a b

theorem resT_ev {n f s : Nat} (h57 : E.vars 57 = BitVec.ofNat 64 n) (hn : 6 ≤ n)
    (hf : (E.vars 220).toNat % 2 ^ 32 = f) (hs : (E.vars 224).toNat % 2 ^ 32 = s) :
    resT.eval E = BitVec.ofNat 64 (f + s * (n - 2)) := by
  show BinOp.apply .add .W64 ((lo32 220).eval E) (BinOp.apply .mul .W64 ((lo32 224).eval E) ((nS 2).eval E)) = _
  rw [ev_lo32 hf, ev_lo32 hs, nS_ev h57 (by omega) (by decide), mul_ofNat, add_apply, ← BitVec.ofNat_add]

theorem reachT_ev {n f d : Nat} (h57 : E.vars 57 = BitVec.ofNat 64 n) (hn : 6 ≤ n)
    (hf : (E.vars 221).toNat % 2 ^ 32 = f) (hd : (E.vars 225).toNat % 2 ^ 32 = d) :
    reachT.eval E = BitVec.ofNat 64 (f + (n - 3) * d) := by
  show BinOp.apply .add .W64 ((lo32 221).eval E) (BinOp.apply .mul .W64 ((nS 3).eval E) ((lo32 225).eval E)) = _
  rw [ev_lo32 hf, ev_lo32 hd, nS_ev h57 (by omega) (by decide), mul_ofNat, add_apply, ← BitVec.ofNat_add]

/-- **`Stop::At`'s first word**: the tag `2`, then the pc. -/
theorem stopT_ev {pc : Nat} (h11 : E.load 11 0 8 = BitVec.ofNat 64 2) (hpc : (E.vars 47).toNat % 2 ^ 32 = pc) :
    stopT.eval E = BitVec.ofNat 64 (2 + 2 ^ 32 * pc) := by
  have hlt : pc < 2 ^ 32 := by omega
  show BinOp.apply .or .W64 (UnOp.apply .trunc .W32 (E.load 11 0 8)) (BinOp.apply .shl .W64 ((lo32 47).eval E) (BitVec.ofNat 64 32)) = _
  rw [h11, ev_lo32 hpc]
  simp only [BinOp.apply, low_W64, ext_W64]
  show UnOp.apply .trunc .W32 (BitVec.ofNat 64 2) ||| BitVec.ofNat 64 pc <<< 32 = _
  rw [show UnOp.apply .trunc .W32 (BitVec.ofNat 64 2) = BitVec.ofNat 64 2 by decide]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have e1 : (pc % 2 ^ 64) <<< 32 % 2 ^ 64 = pc <<< 32 := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  rw [e1, Nat.lor_comm, show 2 % 2 ^ 64 = 2 from rfl, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 2 < 2 ^ 32), Nat.shiftLeft_eq]
  omega

end

/-! ## The model -/

section
variable [Kraken.Labels] {c : Ctx} {X : PredX} {a : List Arg}

omit [Kraken.Labels] in
/-- A serial piece's rows are its steps. -/
theorem reaches_of_rows {S Er α : Type} {I : Interp S Er} {row : S → α} {s t : S} {rs : List α}
    (h : ReachRows I row s t rs) : Reaches I s t := by
  induction h with
  | refl => exact .refl _
  | step h1 h2 _ ih => exact .step h1 h2 ih

/-- **The loop's stream is long enough.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredM.n6 (hM : PredM c X) {es : List ProverAsm.Model.Trace.Emit}
    (hg : GoOk c X.u es) : 21 < X.n := by
  obtain ⟨_, _, _, -, -, -, h2⟩ := hM.rows
  have e := streamLen_congr (reaches_entries (reaches_of_rows h2)) X.ms
  obtain ⟨l, h1, h3⟩ : ∃ l, c.plan.lists X.y.2.1.pc = some l ∧ l.mark = some X.ms := by
    have := hM.mark
    exact Option.bind_eq_some_iff.mp this
  have := hg.marks _ l _ h1 h3
  rw [e, ← hM.nLen] at this
  exact Nat.ble_eq.mp this

/-- `predict`'s arguments come in increasing offsets, below `frame1`'s length. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredM.args (hM : PredM c X)
    (ha : predTo X (X.at1 c) (X.at2 c) X.f1.length = some a) :
    (a.map (·.1)).Nodup ∧ ∀ x ∈ a, x.1 < X.f1.length := by
  rw [← hM.all] at ha
  refine ⟨predictArgs_nodup ha, fun x hx ↦ ?_⟩
  rw [hM.f1Len]
  exact (predictArgs_some ha x hx).1

omit [Kraken.Labels] in
/-- The qualification, spelled out. -/
theorem qual_iff {n nf0 heap0 segs : Nat} {p : Prediction Arg} : qualifies p n nf0 heap0 segs ProverAsm.Model.Execute.maxCells = true ↔
    (2 ≤ segs ∧ p.at2.fp + (n - 3 + 1) * p.stride ≤ nf0) ∧ p.dnf = heap0 ∧ reach p n < 2 ^ 28 := by
  have hm : ProverAsm.Model.Execute.maxCells = 2 ^ 28 := rfl
  rw [hm]
  unfold qualifies
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- **The arguments' cells fit in `u32`** in every segment. -/
theorem _root_.ProverX64V3Clmul.Execute.SegRun.Top.Serial.PredM.fit (hM : PredM c X) (hn : 21 < X.n)
    (hnf : X.y.2.1.nextFree < 2 ^ 32) (ha : predTo X (X.at1 c) (X.at2 c) X.f1.length = some a) {T : Nat}
    (hq : X.u.2.1.fp + (X.n - 3 + 1) * X.f1.length ≤ X.y.2.1.nextFree) :
    ArgsFit (X.pred c a) (Pass.bs X.n T) := by
  obtain ⟨h1, h2⟩ := hM.args ha
  refine ⟨h1, fun b hb x hx ↦ ?_⟩
  have hx' := h2 x hx
  have hst : (X.at2 c).fp - (X.at1 c).fp = X.f1.length := hM.f1Len.symm
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  have hi' : i ≤ segmentCount X.n T := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have hle : bound X.n (segmentCount X.n T) i ≤ X.n - 1 := by
    unfold bound
    have : i * (X.n - 1 - firstIter) / segmentCount X.n T ≤ X.n - 1 - firstIter :=
      Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ hi')
    have hf : firstIter = 5 := rfl
    omega
  show X.u.2.1.fp + (bound X.n (segmentCount X.n T) i - 2) * ((X.at2 c).fp - (X.at1 c).fp) + x.1 < 2 ^ 32
  rw [hst]
  have h3 : (bound X.n (segmentCount X.n T) i - 2) * X.f1.length ≤ (X.n - 3) * X.f1.length :=
    Nat.mul_le_mul_right _ (by omega)
  have h4 : (X.n - 3 + 1) * X.f1.length = (X.n - 3) * X.f1.length + X.f1.length := by rw [Nat.add_mul, Nat.one_mul]
  omega

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
