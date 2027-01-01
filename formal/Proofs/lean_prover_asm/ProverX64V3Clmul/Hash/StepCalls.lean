module

public import ProverX64V3Clmul.Hash.StepPrep
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the entry and `memmove`

- `FallibleKept`: the contract of `fallible_with_capacity` with the hole left alone; `FallibleFor`: its
  stops at `Stp`, the capacity bounded.
- The step from links' 178 (`memmove` of the first group to the trailing one).
- The entry (`step0`): the items and one more against half the capacity: the in-place rehash's first
  group(s), or `fallible_with_capacity`, whose table is the resize's (`P33`).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- `fallible_with_capacity`'s precondition (`FallibleCapSpec`). -/
def FalliblePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  m.df = false ∧ RtPre rt S σ m ∧ Mapped m.dmem (reg m .rdi) 32 ∧ NoWrap (reg m .rdi) 32 ∧
    (∀ p, InRange (reg m .rdi) 32 p → ¬ σ.own p ∧ ¬ scratchRet m S p) ∧ GotApart (reg m .rdi) 32 ∧
    1 ≤ (reg m .rdx).toNat

/-- `fallible_with_capacity`'s postcondition (`FallibleCapSpec`), the hole left alone. -/
def FalliblePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let size := (reg m .rsi).toNat
  m'.df = false ∧ HoleKept m m' ∧ ∃ σ', ∃ ctrl : BitVec 64, ∃ mask : Nat,
    let blk : Region := (ctrl - BitVec.ofNat 64 (ctrlOff size (mask + 1)),
      ctrlOff size (mask + 1) + mask + 1 + 16)
    RtPost rt S σ σ' (InRange out 32) m m' ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∧
    WordAt m'.dmem out 8 ctrl.toNat ∧ WordAt m'.dmem (out + 8#64) 8 mask ∧
    WordAt m'.dmem (out + 16#64) 8 (capOf mask) ∧ WordAt m'.dmem (out + 24#64) 8 0 ∧
    (∃ b, mask + 1 = 2 ^ b) ∧ 3 ≤ mask ∧ (reg m .rdx).toNat ≤ capOf mask ∧
    ctrl ≠ 0 ∧ ctrl.toNat % 16 = 0 ∧
    (∀ j < mask + 1 + 16, m'.dmem.get? (ctrl + BitVec.ofNat 64 j) = some ctrlEmpty) ∧
    Handed S σ σ' (fun _ ↦ False) m m' blk.1 blk.2 ∧ σ'.live = blk :: σ.live

/-- **`fallible_with_capacity`'s contract under the run `E`, its stops at `Stp`**, the 32 bytes of its result the run's, for a capacity of at most `lim` and
entries of at most 64 bytes. -/
def FallibleFor [Host] (E : RunCfg) (Stp : MachineState → Prop) (lim : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, E.FnOr Stp S (Kraken.label! fallibleCapLabel)
    (fun m ↦ (FalliblePre rt S σ m ∧ (reg m .rdx).toNat ≤ lim ∧ (reg m .rsi).toNat ≤ 64) ∧
      (∀ d q, InRange (reg m .rdi) 32 q → E.Rd d q ∧ E.Wr d q) ∧ Thaw E σ S m (InRange (reg m .rdi) 32))
    (FalliblePost rt S σ)

end

public section

theorem FallibleFor.mono [Host] {E : RunCfg} {Stp : MachineState → Prop} {lim lim' : Nat} {rt : Runtime} {S : Nat}
    (h : FallibleFor E Stp lim rt S) (hle : lim' ≤ lim) : FallibleFor E Stp lim' rt S :=
  fun σ m hm ↦ h σ m ⟨⟨⟨hm.1.1.1, hm.1.1.2.1.trans hle, hm.1.1.2.2⟩, hm.1.2⟩, hm.2⟩

/-- The same with more stops. -/
theorem FallibleFor.weaken [Host] {E : RunCfg} {Stp Stp' : MachineState → Prop} {lim : Nat} {rt : Runtime} {S : Nat}
    (h : FallibleFor E Stp lim rt S) (hs : ∀ st, Stp st → Stp' st) : FallibleFor E Stp' lim rt S :=
  fun σ m hm ↦ Eventually.monoR (h σ m hm) fun _ ↦ Or.imp_right (hs _)

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- `x &&& (2^k - 2^s)`: `x`'s bits from `s` on, `x` below `2^k`. -/
theorem and_high {x s k : Nat} (hsk : s ≤ k) (h : x < 2 ^ k) : x &&& (2 ^ k - 2 ^ s) = x / 2 ^ s * 2 ^ s := by
  have e2 : 2 ^ k - 2 ^ s = (2 ^ (k - s) - 1) <<< s := by
    rw [Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel hsk]
  rw [e2, ← Nat.shiftLeft_eq, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases hi : s ≤ i
  · simp only [ge_iff_le, hi, decide_true, Bool.true_and, show s + (i - s) = i by omega]
    by_cases h2 : i - s < k - s
    · simp [h2]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [hi]

omit [Kraken.Labels] in
theorem shr_nat (x : BitVec 64) {n : Nat} (hn : n < 64) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 n)).toNat = x.toNat / 2 ^ n := by
  have h1 : BinOp.apply .shr .W64 x (BitVec.ofNat 64 n) = x >>> n := by
    simp only [BinOp.apply, low_W64, ext_W64, ProverX64V3Clmul.Pool.Fixups.shiftCount_lit hn]; rfl
  rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

omit [Kraken.Labels] in
theorem ult_nat (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem ite_nat {b : SBool} {x y : Sym} : ((Sym.ite b x y).eval env).toNat =
    if b.eval env = true then (x.eval env).toNat else (y.eval env).toNat := by
  show (if b.eval env = true then x.eval env else y.eval env).toNat = _
  split <;> rfl

/-- `x ≤ y`, as the machine tests it. -/
theorem le_eval {x y : Sym} : (SBool.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)).eval env =
    decide ((x.eval env).toNat ≤ (y.eval env).toNat) := by
  show ((SBool.cmp .ult .W64 x y).eval env || (SBool.cmp .eq .W64 x y).eval env) = _
  rw [eqv, show (SBool.cmp .ult .W64 x y).eval env = _ from ult_nat _ _, Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  omega

variable {m i : Nat} (hM : (eM.eval env).toNat = m) (hm : m + 17 ≤ 2 ^ 64)
  (hI : ((Sym.load 1 24 8).eval env).toNat = i) (hi : i + 1 < 2 ^ 64)

include hM hm in
theorem eB_eval : (eB.eval env).toNat = m + 1 := by
  show (BinOp.apply .add .W64 (eM.eval env) (BitVec.ofNat 64 1)).toNat = _
  rw [add64, toNat_add_of (by rw [toNat_lt64 (by decide), hM]; omega), hM, toNat_lt64 (by decide)]

include hM hm in
/-- The capacity of 8 buckets or more. -/
theorem eC_eval : (eC.eval env).toNat = (m + 1) / 8 * 7 := by
  show (BinOp.apply .sub .W64 (BinOp.apply .and .W64 (eB.eval env) (BitVec.ofNat 64 18446744073709551608))
    (BinOp.apply .shr .W64 (eB.eval env) (BitVec.ofNat 64 3))).toNat = _
  have hb := eB_eval hM hm
  have h1 : (BinOp.apply .and .W64 (eB.eval env) (BitVec.ofNat 64 18446744073709551608)).toNat = (m + 1) / 8 * 8 := by
    rw [and64, BitVec.toNat_and, hb]
    exact and_high (s := 3) (k := 64) (by decide) (by omega)
  have h2 := shr_nat (eB.eval env) (n := 3) (by decide)
  rw [hb] at h2
  rw [sub64, toNat_sub_le (by rw [h1, h2]; omega), h1, h2]
  omega

include hM hm in
theorem capS_eval : ((Sym.ite (.cmp .ult .W64 eM (.lit 8)) eM eC).eval env).toNat = capOf m := by
  rw [ite_nat, show (SBool.cmp .ult .W64 eM (.lit 8)).eval env = _ from ult_nat _ _, hM, eC_eval hM hm]
  unfold capOf
  simp only [decide_eq_true_eq]
  rfl

include hI hi in
theorem eN_eval : (eN.eval env).toNat = i + 1 := by
  show (BinOp.apply .add .W64 ((Sym.load 1 24 8).eval env) (BitVec.ofNat 64 1)).toNat = _
  rw [add64, toNat_add_of (by rw [toNat_lt64 (by decide), hI]; omega), hI, toNat_lt64 (by decide)]

include hM hm hI hi in
/-- **In place**: the items and one more at most half the capacity. -/
theorem eIn_eval : eIn.eval env = decide (i + 1 ≤ capOf m / 2) := by
  rw [show eIn.eval env = _ from le_eval, eN_eval hI hi]
  have := shr_nat ((Sym.ite (.cmp .ult .W64 eM (.lit 8)) eM eC).eval env) (n := 1) (by decide)
  rw [capS_eval hM hm] at this
  rw [show (eH.eval env).toNat = _ from this, Nat.pow_one]

include hM hm in
/-- The groups. -/
theorem eG_eval : (eG.eval env).toNat = (m + 1 + 15) / 16 := by
  have hb := eB_eval hM hm
  have h1 := shr_nat (eB.eval env) (n := 4) (by decide)
  rw [hb] at h1
  have h2 : (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (eB.eval env) (BitVec.ofNat 64 4))
      (BitVec.ofNat 64 18446744073709551615)).toNat = (m + 1) / 16 + 1 := by
    rw [sub64, BitVec.toNat_sub, h1, toNat_lt64 (by decide)]
    omega
  have h3 : (SBool.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 eB) (.lit 15)) (.lit 1)).eval env =
      decide ((m + 1) % 16 = 0) := by
    have h5 : (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (eB.eval env)) (BitVec.ofNat 64 15)).toNat =
        (m + 1) % 16 := by
      rw [← hb]
      generalize eB.eval env = x
      simp only [BinOp.apply, UnOp.apply, low, ext, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
        Width.bits]
      rw [show 15 % 2 ^ 64 % 2 ^ 32 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [show (SBool.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 eB) (.lit 15)) (.lit 1)).eval env = _ from
      ult_nat _ _, show ((Sym.bin .and .W32 (.un .trunc .W32 eB) (.lit 15)).eval env).toNat = _ from h5,
      show ((Sym.lit 1).eval env).toNat = 1 from rfl]
    exact decide_eq_decide.mpr (by omega)
  show (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (eB.eval env) (BitVec.ofNat 64 4))
    (BitVec.ofNat 64 18446744073709551615)) ((Sym.ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 eB)
      (.lit 15)) (.lit 1)) (.lit 1) (.lit 0)).eval env)).toNat = _
  have h4 : ((Sym.ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 eB) (.lit 15)) (.lit 1)) (.lit 1)
      (.lit 0)).eval env).toNat = if (m + 1) % 16 = 0 then 1 else 0 := by
    rw [ite_nat, h3]
    simp only [decide_eq_true_eq]
    rfl
  rw [sub64, toNat_sub_le (by rw [h2, h4]; split <;> omega), h2, h4]
  split <;> omega

include hM hm hI hi in
/-- **The capacity asked for** holds the items and one more. -/
theorem eR_eval : i + 1 ≤ (eR.eval env).toNat := by
  have hn := eN_eval hI hi
  rw [show (eR.eval env).toNat = _ from ite_nat, show (SBool.or (.cmp .ult .W64 eC1 eN) (.cmp .eq .W64 eC1 eN)).eval env = _
    from le_eval, hn]
  simp only [decide_eq_true_eq]
  split <;> omega

include hM hm in
/-- One more than the capacity. -/
theorem eC1_eval : (eC1.eval env).toNat = capOf m + 1 := by
  have hC := eC_eval hM hm
  have hC' : ((Sym.bin .add .W64 eC (.lit 1)).eval env).toNat = (m + 1) / 8 * 7 + 1 := by
    show (BinOp.apply .add .W64 (eC.eval env) (BitVec.ofNat 64 1)).toNat = _
    rw [add64, toNat_add_of (by rw [hC, toNat_lt64 (by decide)]; omega), hC, toNat_lt64 (by decide)]
  rw [show (eC1.eval env).toNat = _ from ite_nat, show (SBool.cmp .ult .W64 eM (.lit 8)).eval env = _ from
    ult_nat _ _, hM, eB_eval hM hm, hC']
  show (if decide (m < 8) = true then m + 1 else (m + 1) / 8 * 7 + 1) = _
  unfold capOf
  simp only [decide_eq_true_eq]
  split <;> rfl

include hM hm hI hi in
/-- **The capacity asked for**, the table not kept: at most twice the items and two. -/
theorem eR_le (hn : eIn.eval env = false) : (eR.eval env).toNat ≤ 2 * i + 2 := by
  have hn' : ¬i + 1 ≤ capOf m / 2 := of_decide_eq_false ((eIn_eval hM hm hI hi).symm.trans hn)
  have hN := eN_eval hI hi
  have hC1 := eC1_eval hM hm
  rw [show (eR.eval env).toNat = _ from ite_nat, show (SBool.or (.cmp .ult .W64 eC1 eN) (.cmp .eq .W64 eC1 eN)).eval env = _
    from le_eval, hN, hC1]
  simp only [decide_eq_true_eq]
  split <;> omega

end

section
variable [Kraken.Labels] {C : Copy} {c : Ctx C}

/-- The old table's mask is far below `2^64`. -/
theorem mask_lt (he : Entry c) : c.t.mask + 17 ≤ 2 ^ 64 := by
  by_cases h0 : c.t.mask = 0
  · omega
  · have := (old_blkN he h0).sz
    omega

/-- The items are at most the capacity. -/
theorem items_lt (he : Entry c) : c.t.items + 1 < 2 ^ 64 := by
  have h1 := he.rep.growth
  have h2 := mask_lt he
  unfold capOf at h1
  split at h1 <;> omega

/-- A byte of the old block is on no callee's stack. -/
theorem blk_scr (he : Entry c) {d : MachineData} (hd : rspOf d = c.base) {a : BitVec 64} (h : InRegions c.blk a) :
    ¬scratch d c.S a := fun hs => by
  obtain ⟨y, hy, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := inRange_off hin
  have h1 := he.scratch_sub hd (scratch_ret hs)
  have hap := he.stack_apart (List.mem_append_left _ (he.blk_regions hy))
  have hlow := he.stack_noWrap
  have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
  unfold scratchRet at h1
  rw [hL] at h1
  exact apart_not_mem hap.symm (he.blk_noWrap hy) hlow hi h1

end

/-! ## The steps -/

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A call leaf whose callee's run may stop** (`At2.callSR`), no region copied. -/
theorem call_stop {tr : MachineState → (MachineState → Prop) → Prop} {rel : Option (BitVec 64 → Prop)} {Stp : MachineState → Prop} {m0 : MachineData} {fsz : Nat} {O : BitVec 64 → Prop} {H H' : (Nat → BitVec 64) → BitVec 64 → Prop}
    {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {S : SState} (hA : At2 k m0 fsz O H A P g st rel)
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} {Qc : MachineData → MachineData → Prop}
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l i)) {Pc : MachineData → Prop}
    (hspec : ∀ m, Pc m → Eventually tr (fun st ↦
      (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st) ⟨m, Kraken.Labels.label! l⟩) (hPc : Pc st1.data) (hi : B.i = i) {σ : List (Nat × Sym)}
    {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat} {lim clim : List (Nat × Nat × Nat)}
    {Rc : BitVec 64 → Prop} (hok : callOk2 σ res resM A B p S lim clim [] = true)
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) O m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim Rc st1.data st2.data rel ∧
      Fresh2 m0 st2.data O B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      (∀ a, InLim (A.envAt k g st.data) (A.dirty ++ lim ++ clim) a ∨ H g a →
        InLim (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty a ∨
          H' (gC σ res resM (A.envAt k g st.data) st2.data) a ∨ O a ∨ Unm m0 a) ∧
      P' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually tr
      (fun st2 => At2 k m0 fsz O H' B P' (gC σ res resM (A.envAt k g st.data) st2.data) st2 rel ∨ Stp st2) st1 :=
  At2.callSR (Stp := Stp) (Pc := Pc) (Qc := Qc) hA hm hpc hspec hPc hi hok fun st2 hq =>
    let ⟨h1, h2, h3, h4, h5, h6⟩ := hB st2 hq
    ⟨h1, (fun _ hq => nomatch hq), h2, h3, h4, h5, h6⟩

/-- **A leaf writing the frame alone.** -/
theorem wr_fr (he : Entry c) {A : Cut2} {ws : List (Nat × Nat)} (cA : CutOk C A ws)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k c.m0 frameSize (Out c) H A P g st c.rel) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 112) :
    Wr c (fun _ => False) st.data st'.data := by
  obtain ⟨h17, h5, -⟩ := base_ghosts he.ok cA hA
  obtain ⟨h0, -⟩ := base_reg (k := k) (A := A) he.ok ⟨ws, cA.rs⟩ h17 h5 st.data
  refine ⟨fun a ha => hm.sameOutside_within hA.wf hw a fun ⟨q, hq, b, sz, hb, h1, h2⟩ => ha (.inl ?_),
    hm.kept_ro hA.wf, hm.df, leaf_hole hA hm⟩
  have hf := he.frame_clean.1
  unfold NoWrap at hf
  obtain ⟨hq0, hq2⟩ := hl q hq
  rw [hq0, h0] at hb
  cases hb
  rw [inRange_iff (by omega)]
  omega

variable (hE : c.E.Ok) (hp : Placed code k) (W : Walks C code jt) (he : Entry c)
include hE hp W he

/-- **The control bytes prepared** (links' 178): `memmove` of the first group to the trailing one. -/
theorem step178 (hmv : MemmoveFn c.E c.S) (hA : AtC k c 14 g st) : Goal k c 14 g st := by
  have hP : P178 c g st.data := hA.p.1
  have h3 := hP.ip.m3 he
  have h0 : c.t.mask ≠ 0 := by omega
  have hN := old_blkN he h0
  have hgr := grps_le c
  have h17 : g 17 = c.base := hA.fixed.base_eq
  obtain ⟨S0, hw, hok⟩ := W.w178
  simp only [Bool.and_eq_true] at hok
  refine walkC hE hp he hA hw ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hww : writesWithin S0 [(0, (0, 8))] = true := by
    have h := hok.2
    simp only [callOk2, Bool.and_eq_true] at h
    exact h.1.1.1.1.2
  have hWr := wr_fr he cut178 hA hm hww (by simp)
  have hrsp := rsp_call ⟨[], rfl⟩ h17 hm hok.1.1.1.1
  have hk1 : KeptRel c.rel c.m0.dmem st1.data.dmem := hA.kept.trans hWr.kept
  have hI1 := hP.ip.frame he hWr
  have hW1 := win_oldBlk he hI1.alive h0
  -- the arguments
  obtain ⟨D, hD⟩ : ∃ D, D = if c.t.mask + 1 < 17 then 16 else c.t.mask + 1 := ⟨_, rfl⟩
  obtain ⟨N, hNn⟩ : ∃ N, N = if c.t.mask + 1 < 16 then c.t.mask + 1 else 16 := ⟨_, rfl⟩
  have hdn : D + N ≤ c.t.mask + 17 ∧ 0 < N ∧ N ≤ 16 ∧ 16 ≤ D := by
    rw [hD, hNn]; split <;> split <;> omega
  have hdst : reg st1.data .rdi = c.ctrl + BitVec.ofNat 64 D := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (of_decide_eq_true hok.1.1.1.2)]
    show BinOp.apply .add .W64 (g 21) _ = _
    rw [add64, hP.ip.base.ctrl]
    congr 1
    refine eq_ofNat ?_
    rw [ite_nat, show (SBool.not (.cmp .ult .W64 (v 43) (.lit 17))).eval ((node C 14).envAt k g st.data) =
      !(CmpOp.apply .ult .W64 (g 43) (BitVec.ofNat 64 17)) from rfl, ult_nat, hP.bk, toNat_lt64 (by decide), hD]
    show (if _ then (g 43).toNat else (BitVec.ofNat 64 16).toNat) = _
    rw [hP.bk, toNat_lt64 (by decide)]
    by_cases h : c.t.mask + 1 < 17 <;> simp [h]
  have hsrc : reg st1.data .rsi = c.ctrl :=
    (hm.regs .rsi _ (of_decide_eq_true hok.1.1.2)).trans hP.ip.base.ctrl
  have hlen : (reg st1.data .rdx).toNat = N := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx _ (of_decide_eq_true hok.1.2), ite_nat,
      show (SBool.cmp .ult .W64 (v 43) (.lit 16)).eval ((node C 14).envAt k g st.data) =
      CmpOp.apply .ult .W64 (g 43) (BitVec.ofNat 64 16) from rfl, ult_nat, hP.bk, toNat_lt64 (by decide), hNn]
    show (if _ then (g 43).toNat else (BitVec.ofNat 64 16).toNat) = _
    rw [hP.bk, toNat_lt64 (by decide)]
    simp only [decide_eq_true_eq]
  have hWd := win_ctrl hW1 hN (o := D) (n := N) hdn.2.1 hdn.1
  have hWs := win_ctrl hW1 hN (o := 0) (n := N) hdn.2.1 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hWs
  have hdblk : ∀ a, InRange (c.ctrl + BitVec.ofNat 64 D) N a → InRange (blkOf C.esz c.ctrl c.t.mask).1
      (blkOf C.esz c.ctrl c.t.mask).2 a := fun a h => by
    obtain ⟨i, hi, rfl⟩ := inRange_off h
    rw [addr_add]
    exact hN.in_ctrl (by omega)
  have hblkin : ∀ a, InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 a → InRegions c.blk a :=
    fun a h => ⟨_, by rw [blk_eq he h0]; exact List.mem_singleton_self _, h⟩
  have hlivb : blkOf C.esz c.ctrl c.t.mask ∈ c.σ.live :=
    (he.live _ (by rw [blk_eq he h0]; exact List.mem_singleton_self _)).1
  have hlv := fun q (hq : InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 q) =>
    (hE.live c.σ st1.data.dmem hI1.rt.at'.1 hI1.rt.at'.2.1 q ⟨_, hlivb, hq⟩).imp_right fun h =>
      h (he.thaw _ (same_leaf he hA hm hww (by simp [BaseLim])) q (.inr (.inr (.inl (.inr (hblkin q hq))))))
  have hrd1 : ∀ q, InRange (reg st1.data .rsi) (reg st1.data .rdx).toNat q → c.E.Rd st1.data.dmem q := fun q hq => by
    rw [hsrc, hlen] at hq
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact (hlv _ (hN.in_ctrl (by omega))).1
  have hwr1 : ∀ q, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q → c.E.Wr st1.data.dmem q := fun q hq => by
    rw [hdst, hlen] at hq
    exact (hlv _ (hdblk q hq)).2
  refine Eventually.monoR (At2.callR (B := node C 15) (H' := heap c 15) (P' := factW c 15) hA hm hpc hmv.spec
    ⟨⟨⟨⟨(he.rtPre_call hI1.rt hrsp hk1).1, by rw [hdst, hlen]; exact hWd.mapped, by rw [hsrc, hlen]; exact hWs.mapped,
      by rw [hdst, hlen]; exact hWd.noWrap, by rw [hsrc, hlen]; exact hWs.noWrap, ?_⟩, .of_rt (by call_rule hI1.base.df) (he.rtPre_call hI1.rt hrsp hk1) fun q hq => by
        rw [hdst, hlen] at hq
        obtain ⟨i, hi, rfl⟩ := inRange_off (hdblk q hq)
        exact (he.rtPre_call hI1.rt hrsp hk1).2.2.1.1 _ hlivb i hi⟩, hrd1, hwr1⟩, he.onStk hrsp⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 5) (lim := [(0, (0, 8))]) (clim := []) (cp := [])
    (Rc := fun a => InRange (c.ctrl + BitVec.ofNat 64 D) N a ∨ scratch st1.data c.S a) hok.2 ?_)
    fun st2 h2 => .inr ⟨15, _, h2, show 6 * TT < 6 * TT + 1 by omega⟩
  · rw [hdst, hlen, hrsp]
    have := hWd.apart (c.base, 120) (by simp [baseRegs])
    unfold Apart at this ⊢
    simp only at this
    omega
  intro st2 ⟨⟨⟨dd, hpost, hsod⟩, hkept⟩, hdf2⟩
  obtain ⟨-, hby, hso, hsv⟩ := hpost
  rw [hdst, hlen] at hby hso
  rw [hsrc] at hby
  have hfr : SameOutside st1.data.dmem st2.data.dmem
      (fun a => InRange (c.ctrl + BitVec.ofNat 64 D) N a ∨ scratch st1.data c.S a) :=
    fun a ha => (hsod a fun hx => ha (.inr hx)).trans (hso a fun hx => ha (.inl hx))
  have hsafe : ∀ a, InRange (c.ctrl + BitVec.ofNat 64 D) N a ∨ scratch st1.data c.S a → Safe c.σ a := fun a ha => by
    rcases ha with h | h
    · obtain ⟨i, hi, rfl⟩ := inRange_off (hdblk a h)
      exact safe_live hI1.rt.at' hlivb hi
    · exact ⟨he.not_own_scratch hI1.rt.own hrsp (scratch_ret h),
        he.not_got_stack (he.scratch_sub hrsp (scratch_ret h))⟩
  have hhole : HoleKept st1.data st2.data := HoleKept.of_sameOutside hfr fun p hp' => by
    rcases hp' with h | h
    · obtain ⟨i, hi, rfl⟩ := inRange_off h
      exact hWd.mapped i hi
    · have hs := (he.rtPre_call hI1.rt hrsp hk1).1
      exact hs.isSome_of_scratch le_rfl h
  have hI2 : Ip c (g 21) (g 22) (g 23) (g 42) st2.data :=
    ⟨⟨hI1.base.ctrl, hI1.base.mask, hI1.base.items, hdf2, hI1.base.hole.trans hhole⟩, hI1.path,
      hI1.rt.keep hfr hkept hsafe, hI1.cap⟩
  -- the bytes
  have hc1 : CtrlAt st1.data.dmem c.ctrl (prepF c.t (16 * grps c)) (c.t.mask + 16) := by
    have hw' : Wr c (WB C.esz c.ctrl [] []) st.data st1.data := hWr.mono fun _ h => h.elim
    exact hP.prep.ctrl.wr hw' he.frame_clean.1 (win_oldBlk he (alive_at hA) h0) hN (by omega) (by simp) (by simp)
      (fun _ _ _ => rfl) (by simp)
  have hgrn : c.t.mask + 1 ≤ 16 * grps c ∧ 16 ≤ 16 * grps c := by unfold grps; omega
  have hctrl : CtrlAt st2.data.dmem c.ctrl c.t.prepare.ctrl (c.t.mask + 16) := fun x hx => by
    have hinb : InRegions c.blk (c.ctrl + BitVec.ofNat 64 x) := hblkin _ (hN.in_ctrl (by omega))
    rw [prepared he (by omega)]
    by_cases hin : D ≤ x ∧ x < D + N
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hin.1
      rw [hsod _ (blk_scr he hrsp hinb), ← addr_add, hby y (by simp [NativeRustcX64.bytesOf]; omega)]
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
      rw [hc1.byte (by omega)]
      have hpy : prepF c.t (16 * grps c) y = prep (c.t.ctrl y) := by simp [prepF, show y < 16 * grps c by omega]
      rw [hpy]
      congr 1
      by_cases h16 : c.t.mask + 1 < 16
      · have : D = 16 := by rw [hD]; simp [show c.t.mask + 1 < 17 by omega]
        simp [h16, this]
      · have : D = c.t.mask + 1 := by rw [hD]; split <;> omega
        simp only [h16, this, ↓reduceIte]
        simp
        omega
    · have hx' : x < 16 * grps c ∧ (c.t.mask + 1 < 16 → x < 16) ∧ (¬c.t.mask + 1 < 16 → x < c.t.mask + 1) := by
        rw [hD, hNn] at hin
        split at hin <;> split at hin <;> omega
      rw [hfr _ ?_, hc1 x hx]
      · have hpx : prepF c.t (16 * grps c) x = prep (c.t.ctrl x) := by simp [prepF, hx'.1]
        rw [hpx]
        by_cases h16 : c.t.mask + 1 < 16
        · simp [h16, hx'.2.1 h16]
        · simp [h16, hx'.2.2 h16]
      · rintro (h | h)
        · obtain ⟨i, hi, he'⟩ := inRange_off h
          rw [addr_add] at he'
          exact hN.ctrl_ne (j := x) (j' := D + i) (by omega) (by omega) (by omega) he'
        · exact blk_scr he hrsp hinb h
  have hel : LiveAt st2.data.dmem c.ctrl c.t.prepare := fun i hi hl j hj => by
    have hi' : i ≤ c.t.mask := hi
    have hj' : j < C.esz := by rw [← he.ok.len]; exact hj
    have hinb := hblkin _ (hN.in_bk hi' hj')
    rw [hfr _ ?_, hWr.win he.frame_clean.1 hW1 (hN.in_bk hi' hj') (fun h => h)]
    · exact hP.prep.elems i hi' (prepare_live hi' hl) j hj
    · rintro (h | h)
      · obtain ⟨y, hy, he'⟩ := inRange_off h
        rw [addr_add] at he'
        exact hN.bk_ctrl hi' (j := D + y) (by omega) hj' he'
      · exact blk_scr he hrsp hinb h
  refine ⟨⟨fun a ha => hfr a fun hx => ha (.inr (.inl hx)), fun a hx => ?_, fun r b n hr i hi hx => ?_, Kept.toRel hkept, hsv.1⟩,
    (fun q hq => by cases hq), fresh2_none (Nat.le_refl 5), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a ha => ?_, ⟨hI2, c.t.prepare, hctrl, hel, he.rep.inv_prepare, rfl, rfl⟩, accW_nil rfl⟩
  · rcases hx with hx | hx
    · exact .inl (.inr (.inr (hblkin a (hdblk a hx))))
    · exact .inl (he.scratch_out hrsp hx)
  · obtain ⟨-, h2, h3'⟩ := clean_call he hI1.rt.own hrsp (base_call he cut178 hA hr) hi
    exact hx.elim (fun h => h3' (hblkin _ (hdblk _ h))) h2
  · rcases ha with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
    · refine .inl ?_
      have hq' : q = (0, 0, 112) ∨ q = (0, 0, 8) := by simpa [node, Copy.c178] using hq
      rcases hq' with rfl | rfl
      · exact ⟨(0, 0, 112), List.mem_cons_self, b, sz, hb, h1, h2⟩
      · exact ⟨(0, 0, 112), List.mem_cons_self, b, sz, hb, h1, by simp only at h2 ⊢; omega⟩
    · exact .inr (.inl h)

end

end ProverX64V3Clmul.Hash
