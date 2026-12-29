module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackQuotValue
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackKit
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Value
public import ProverX64V3Clmul.Execute.WalkMem.E2.PutCell
public import ProverX64V3Clmul.Field.Inv.Contract

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the back-solve's quotient, the kit

- The vector registers' lanes (`VLanes`): from a leaf's symbolic lanes (`vlanes_of`), and as a
  state's (`vecOk_of`, `Match.withV`).
- `F64::inv`'s call as a call on the `Mem` that leaves it (`invPre_of`, `memCallPost_inv`,
  `invSpec'`).
- A word zero by its lanes (`word_zero_iff`, `zeroK_eval`), `k`'s cell's `cmove` (`nullK_eval`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open ProverX64V3Clmul.Runtime (SpecOrAbort)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem
open ProverAsm.FieldE (F192)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)

@[expose] public section

/-! ## Vector lanes -/

/-- Vector register `r`'s 64-bit lanes are `vs`, zero past them. -/
def VLanes (m : MachineData) (r : RegMm) (vs : List (BitVec 64)) : Prop :=
  ∀ j, 64 * j < 512 → lane64 (m.zmms.get512 r) j = vs.getD j 0

section
variable [Kraken.Labels]

theorem vlaneAt_eval (env : Env) (ls : List Sym) (j : Nat) :
    (vlaneAt ls j).eval env = (ls.map (·.eval env)).getD j 0 := by
  unfold vlaneAt
  induction ls generalizing j with
  | nil => rfl
  | cons a l ih =>
    cases j with
    | zero => rfl
    | succ j => rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ, ih]

/-- **A leaf's lanes**: a register whose symbolic lanes evaluate to `vs`. -/
theorem vlanes_of {env : Env} {ls : List Sym} {m : MachineData} {r : RegMm}
    (h : VecOk env ls (m.zmms.get512 r)) {vs : List (BitVec 64)} (hv : ls.map (·.eval env) = vs) :
    VLanes m r vs := fun j hj ↦ by rw [h j hj, vlaneAt_eval, hv]

/-- **A state's lanes** from the register's. -/
theorem vecOk_of {env : Env} {ls : List Sym} {m : MachineData} {r : RegMm}
    {vs : List (BitVec 64)} (h : VLanes m r vs) (hv : ls.map (·.eval env) = vs) :
    VecOk env ls (m.zmms.get512 r) := fun j hj ↦ by rw [h j hj, vlaneAt_eval, hv]

omit [Kraken.Labels] in
theorem vlookup_mem {r : RegMm} {ls : List Sym} :
    ∀ {vs : List (RegMm × List Sym)}, vlookup r vs = some ls → (r, ls) ∈ vs
  | [], h => by cases h
  | (r', ls') :: vs, h => by
    unfold vlookup at h
    split at h
    · subst_vars; cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (vlookup_mem h)

/-- **A state with known vector registers**. -/
theorem Match.withV {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {vs : List (RegMm × List Sym)} (hv : ∀ p ∈ vs, VecOk env p.2 (m.zmms.get512 p.1)) :
    Match env { S with vregs := vs } m :=
  { hm with vregs := fun r ls h ↦ hv (r, ls) (vlookup_mem h) }

end

/-- **A known vector lane**: lane `j` of a register whose lanes are `vs`. -/
theorem vreg_eval [Kraken.Labels] {m : MachineData} {r : RegMm} {vs : List (BitVec 64)}
    (h : VLanes m r vs) {env : Env} (he : env.zmms r = m.zmms.get512 r) {j : Nat}
    (hj : 64 * j < 512) : (Sym.vreg r j).eval env = vs.getD j 0 := by
  show lane64 (env.zmms r) j = _
  rw [he]; exact h j hj

/-! ## The lookup `.LCPI484_0` -/

section
variable [Host] {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **The lookup's words** in region `r`, its base the label's. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.lk_ws (h : On c s L m) {env : Env} {r : Nat}
    (hb : env.base r = addrOf lcpi0Label) :
    ∀ w ∈ lkWords r, ∀ i < w.n, m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval env) i) := by
  have hW := h.held.wconsts
  intro w hw i hi
  simp only [lkWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> simp only at hi ⊢ <;> rw [hb]
  · show m.dmem.get? (addrOf lcpi0Label + BitVec.ofNat 64 (0 + i)) =
      some (Sym.byteOf (BitVec.ofNat 64 Field.Powers.gSpillLo) i)
    rw [hW.2.2.1 (0 + i) (by simp [lcpi0Bytes]; omega)]
    interval_cases i <;> rfl
  · show m.dmem.get? (addrOf lcpi0Label + BitVec.ofNat 64 (8 + i)) =
      some (Sym.byteOf (BitVec.ofNat 64 Field.Powers.gSpillHi) i)
    rw [hW.2.2.1 (8 + i) (by simp [lcpi0Bytes]; omega)]
    interval_cases i <;> rfl

/-- **The lookup 16-aligned** in region `r`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.lk_align (h : On c s L m) {env : Env} {r : Nat}
    (hb : env.base r = addrOf lcpi0Label) :
    ((alignFact r 16).1.eval env).toNat < (alignFact r 16).2 := by
  have hW := h.held.wconsts
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [hb, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add]
  simp only [BitVec.toNat_ofInt]
  have := hW.2.2.2.1
  norm_num
  omega

end

/-! ## `F64::inv` -/

/-- **`F64::inv`'s precondition** from a call on the `Mem` with `S` bytes of stack, `F64::inv`'s
within them. -/
theorem invPre_of [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {ma : BitVec 64}
    {hm : MemHdrs} {x : Mem GPow} {tb : Option Hints.GPowHdr} {m : MachineData}
    (P : MemCallPre rt S σ ma hm x tb m) (hS : Field.Inv.invStack ≤ S) : Field.Inv.InvPre m := by
  have hst := P.rt.1
  have hn := hst.1
  have HC : Hints.HintsConsts σ m Field.Inv.invStack :=
    P.consts.of_agree (fun _ _ ↦ rfl) hn (by omega) (by omega) (le_refl _)
  obtain ⟨hl, hfr, hfa⟩ := HC
  obtain ⟨hb, hal, hca⟩ := hl Field.Inv.spillLabel (by simp [Hints.lookupLabels])
  exact ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst hS, P.align, hfr.1, hfa.1, hfa.2.1.symm, hb, hal,
    hca.1, hca.2.1.symm⟩

/-- **`F64::inv` as a call on the `Mem` that leaves it**: its stack, `F64::inv`'s within the call's
`S` bytes, is the call's scratch; it hands out no block. -/
theorem memCallPost_inv [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {ma : BitVec 64}
    {hm : MemHdrs} {x : Mem GPow} {tb : Option Hints.GPowHdr} {m m' : MachineData}
    (P : MemCallPre rt S σ ma hm x tb m) (hS : Field.Inv.invStack ≤ S)
    (hq : Field.Inv.InvPost m m') {ret : MemHdrs → MachineData → Prop} (hret : ret hm m') :
    MemCallPost rt S σ ma hm x tb x (InRange 0 0) [] ret m m' := by
  obtain ⟨-, hsame, hsv, hdf⟩ := hq
  have hst := P.rt.1
  obtain ⟨hn, htop, -⟩ := hst
  have hW : ∀ p, InRange (rspOf m - BitVec.ofNat 64 Field.Inv.invStack) Field.Inv.invStack p →
      InRange (rspOf m - BitVec.ofNat 64 S) S p := by
    intro p hp
    rw [KeccakGkr.inRange_num (KeccakGkr.toNat_sub_of_le (by omega)) (by omega)] at hp ⊢
    omega
  have hF := (KeccakGkr.Frame.of_writes P.rt hsv.2 hsame (fun p hp ↦ by
    have := hW p hp
    unfold scratchRet
    rw [KeccakGkr.inRange_num (KeccakGkr.toNat_sub_of_le hn) (by omega)] at this ⊢
    omega)).mono (W' := scratch m S) (G' := InRange 0 0) (fun p hp ↦ hW p hp) fun _ h ↦ h.elim
  have hnone : ∀ p, ¬ InRange 0 0 p := fun p hp ↦ Nat.not_lt_zero _ hp
  exact MemCallPost.of_keep P (fun p hp ↦ absurd hp (hnone p)) hF ⟨hsv.1, fun p _ hp ↦ hsv.2 p hp⟩ (hdf.trans P.df)
    (fun p ⟨r, hr, hp⟩ ↦ by
      rw [List.mem_singleton.mp hr] at hp; exact absurd hp (hnone p))
    (fun b ↦ by simp) (fun b hb ↦ absurd hb List.not_mem_nil) hret

/-- **`F64::inv`'s contract** for a call on the `Mem` (`MemCallPre` kept in the postcondition). -/
theorem invSpec' [Host] {l : Label} (hInv : Spec (Kraken.label! l) Field.Inv.InvPre Field.Inv.InvPost)
    {R : MachineData → Prop} :
    SpecOrAbort (Kraken.label! l) (fun m ↦ Field.Inv.InvPre m ∧ R m)
      (fun m m' ↦ Field.Inv.InvPost m m' ∧ R m) := fun m hP ↦
  (hInv m hP.1).mono fun _ h ↦ .inl ⟨h.1, h.2.1, h.2.2, hP.2⟩

/-! ## A word zero -/

/-- A word is zero iff its three lanes are. -/
theorem word_zero_iff (v : E) :
    v = 0 ↔ v.c0.lane.toBitVec = 0#64 ∧ v.c1.lane.toBitVec = 0#64 ∧ v.c2.lane.toBitVec = 0#64 := by
  constructor
  · rintro rfl
    simp only [LeanVM.Parameters.E.c0_zero, LeanVM.Parameters.E.c1_zero,
      LeanVM.Parameters.E.c2_zero, LeanVM.Parameters.K.lane_zero]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    have e : ∀ q : K, q.lane.toBitVec = 0#64 → q = 0 := fun q hq ↦
      LeanVM.Parameters.K.lane_injective (UInt64.toBitVec_inj.mp (hq.trans rfl))
    refine LeanVM.Parameters.E.ext_c ?_ ?_ ?_
    · rw [e _ h0, LeanVM.Parameters.E.c0_zero]
    · rw [e _ h1, LeanVM.Parameters.E.c1_zero]
    · rw [e _ h2, LeanVM.Parameters.E.c2_zero]

theorem or3_eq_zero (x y z : BitVec 64) : (y ||| x ||| z = 0#64) ↔ x = 0#64 ∧ y = 0#64 ∧ z = 0#64 := by
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
  tauto

section
variable [Kraken.Labels] {env : Env}

/-- **The zero test** of `k`'s word `v`, its lanes in RDI, RAX, RSI. -/
theorem zeroK_eval {v : E} (h0 : (BQ.selK 0).eval env = v.c0.lane.toBitVec)
    (h1 : (BQ.selK 8).eval env = v.c1.lane.toBitVec) (h2 : (BQ.selK 16).eval env = v.c2.lane.toBitVec) :
    BQ.zeroC.eval env = decide (v = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (BinOp.apply .or .W64 ((BQ.selK 8).eval env)
    ((BQ.selK 0).eval env)) ((BQ.selK 16).eval env)) (BitVec.ofNat 64 0) = _
  rw [h0, h1, h2]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, word_zero_iff]
  exact or3_eq_zero _ _ _

/-- **The `cmove`'s test**: `k`'s cell's address is not null. -/
theorem nullK_eval {a : BitVec 64} (h : (E4.Deref.cellOf 5 (.reg .r8)).eval env = a) (ha : a ≠ 0) :
    BQ.nullK.eval env = false := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((E4.Deref.cellOf 5 (.reg .r8)).eval env)
    ((E4.Deref.cellOf 5 (.reg .r8)).eval env)) (BitVec.ofNat 64 0) = false
  rw [h]
  simp [CmpOp.apply, BinOp.apply]
  exact ha

/-- The `cmove`'s value, the cell's address not null. -/
theorem selK_eval (h : BQ.nullK.eval env = false) (o : Nat) :
    (BQ.selK o).eval env = env.load 6 o 8 := by
  show (if BQ.nullK.eval env then _ else _) = _
  rw [h]; rfl

end

/-! ## Lanes -/

/-- A word's lanes, read back. -/
theorem laneF_toE (q : F192) : laneF q.toE = q := rfl

/-- `BitVec.ofNat` of a lane's `toNat`. -/
theorem ofNat_laneNat (x : K) : BitVec.ofNat 64 x.lane.toNat = x.lane.toBitVec :=
  ofNat_lane x.lane

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
