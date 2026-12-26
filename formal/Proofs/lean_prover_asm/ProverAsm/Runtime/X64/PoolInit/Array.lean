module

public import ProverAsm.Runtime.X64.PoolInit.Closure

/-!
# The workers' array in `POOL`'s closure (x86-64)

`array_run`: from `malloc`'s return with a block for `n ≥ 2` workers to `posix_memalign`'s arguments (directive `88`),
each of the `n` workers' `Once` word `3` (`incomplete`: its thread not started). The code writes four workers a turn
(directive `59`), then the last `n % 4` (directive `82`). `Filled` is what holds with `j` workers written.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul (walk_df)
open ProverX64V3Clmul.KeccakGkr (inRange_num toNat_add_of_lt)
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

set_option Elab.async false

@[expose] public section

/-- After `malloc` returned the array: region `0` the frame, whose word at `40` is the number of threads, `1` the
array's first word. -/
def headS : SState :=
  (init [744, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .var 1), (.r15, .var 2)]).withKnownBytes 0 40 8 (.var 2)

/-- A turn of the loop: region `0` the four workers it writes. -/
def turnS : SState := init [96] [(.rsi, .ptr 0 88), (.rax, .var 0), (.rcx, .var 1), (.rdx, .var 2), (.rbx, .var 3)]

/-- The last `r` workers: region `0`. -/
def tailS (r : Nat) : SState := init [24 * r] [(.rcx, .ptr 0 16), (.rax, .lit (24 * r)), (.rdx, .lit 0)]

sym_walk wH := run code jumpTargets [739, 59, 82] 35 headS
sym_walk wL := run code jumpTargets [59, 88, 82] 59 turnS
sym_walk wT1 := run code jumpTargets [88] 82 (tailS 1)
sym_walk wT2 := run code jumpTargets [88] 82 (tailS 2)
sym_walk wT3 := run code jumpTargets [88] 82 (tailS 3)

/-- The writes that make `r` workers in region `0`: each worker's `Once` word `3`, its parked byte `0`. -/
def rowsW (r : Nat) : List Write :=
  (List.range r).reverse.flatMap fun i ↦ [⟨0, 24 * i + 16, 1, .lit 0⟩, ⟨0, 24 * i + 8, 4, .lit 3⟩]

/-- **Worker `i` of the array at `w` as written**: its `Once` word `3`, its parked byte `0`. -/
def RowNew (d : DataMem) (w : BitVec 64) (i : Nat) : Prop :=
  WordAt d (w + BitVec.ofNat 64 (24 * i + 8)) 4 3 ∧ WordAt d (w + BitVec.ofNat 64 (24 * i + 16)) 1 0

/-- **The array with `j` of its `n` workers written**, at `m`, from `m0`: the block at `w`, only its bytes changed. -/
structure Filled (m0 m : MachineData) (w : BitVec 64) (n j : Nat) : Prop where
  rsp : rspOf m = rspOf m0
  rbx : reg m .rbx = w
  r14 : reg m .r14 = BitVec.ofNat 64 n
  r15 : reg m .r15 = BitVec.ofNat 64 n
  df : m.df = false
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (InRange w (24 * n))
  hole : HoleKept m0 m
  rows : ∀ i < j, RowNew m.dmem w i

end

public section

/-! ## Values -/

theorem and_apply (x y : BitVec 64) : BinOp.apply .and .W64 x y = x &&& y := by simp [BinOp.apply, low, ext]
theorem mul_apply (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by simp [BinOp.apply, low, ext]
theorem eq_apply (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = (x == y) := by simp [CmpOp.apply, low]
theorem ult_apply (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

/-- Two numbers below `2 ^ 64` compared as words. -/
theorem beq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [beq_eq_false_iff_ne.mpr fun e ↦ h (by rw [← toNat_ofNat_lt ha, e, toNat_ofNat_lt hb]), decide_eq_false h]

/-- `n & 3` on 32 bits, for a number of threads. -/
theorem and3 {n : Nat} (hn : n < 2 ^ 32) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 3) =
      BitVec.ofNat 64 (n % 4) := by
  have e1 : low .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) = low .W32 (BitVec.ofNat 64 n) := low_ext .W32 _
  have e2 : (low .W32 (BitVec.ofNat 64 n)).toNat = n := by
    show (BitVec.setWidth 32 (BitVec.ofNat 64 n)).toNat = n
    rw [BitVec.toNat_setWidth, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hn]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.setWidth 64 (low .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) &&& 3#32)).toNat = _
  rw [e1, BitVec.toNat_setWidth, BitVec.toNat_and, e2, show (3#32).toNat = 2 ^ 2 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, toNat_ofNat_lt (by omega)]
  omega

/-- The mask of the loop's end: `n` without its low two bits. -/
theorem and_mask {n : Nat} (hn : n < 2 ^ 32) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 576460752303423484) (BitVec.ofNat 64 n) =
      BitVec.ofNat 64 (4 * (n / 4)) := by
  rw [and_apply]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  have h1 : (576460752303423484 : Nat) = (2 ^ 57 - 1) <<< 2 := by decide
  have h2 : 4 * (n / 4) = (n >>> 2) <<< 2 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases hi : 2 ≤ i
  · by_cases h57 : i - 2 < 57
    · simp [hi, h57]
    · have h0 : n.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hi, h57, h0]
  · simp [hi]

/-- `24 * r`, as the code computes it from the last workers' number `r`. -/
theorem tail_len : ∀ r < 4, BinOp.apply .add .W64 (BinOp.apply .shl .W32 (BitVec.ofNat 64 r) (BitVec.ofNat 64 3))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W32 (BitVec.ofNat 64 r) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * r) := by decide +kernel

/-- The last workers' address, as the code computes it after the turn from `j`. -/
theorem tail_ptr (w : BitVec 64) (j : Nat) :
    BitVec.ofNat 64 16 + (w + (BitVec.ofNat 64 4 + BitVec.ofNat 64 j +
      (BitVec.ofNat 64 4 + BitVec.ofNat 64 j) * BitVec.ofNat 64 2) * BitVec.ofNat 64 8) =
      w + BitVec.ofNat 64 (24 * (j + 4) + 16) := by
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, BitVec.add_comm,
    show (4 + j + (4 + j) * 2) * 8 = 24 * (j + 4) by omega, addr_add]

/-! ## The walks' facts -/

theorem rows_find : ∀ r ≤ 4, ∀ i < r, ∀ t < 4, findWrite 0 (24 * i + 8 + t) (rowsW r) = some (.lit 3, t) := by
  decide +kernel
theorem rows_find_parked : ∀ r ≤ 4, ∀ i < r, ∀ t < 1, findWrite 0 (24 * i + 16 + t) (rowsW r) = some (.lit 0, t) := by
  decide +kernel

/-- A worker's bytes stay as written where memory agrees on them. -/
theorem RowNew.agree {d d' : DataMem} {w : BitVec 64} {i : Nat} (h : RowNew d w i)
    (he : ∀ t < 24, d'.get? (w + BitVec.ofNat 64 (24 * i + t)) = d.get? (w + BitVec.ofNat 64 (24 * i + t))) :
    RowNew d' w i :=
  ⟨h.1.of_agree fun t ht ↦ by rw [addr_add, Nat.add_assoc]; exact he _ (by omega),
    h.2.of_agree fun t ht ↦ by rw [addr_add, Nat.add_assoc]; exact he _ (by omega)⟩

theorem rows_cover : ∀ r ≤ 4, covers (rowsW r) [(0, 0, 24 * r)] = true := by decide +kernel

theorem wH_regs1 : wH.S1.mem = [] ∧ wH.S1.reg .rsp = some (.ptr 0 8) ∧ wH.S1.reg .rbx = some (.ptr 1 0) ∧
    wH.S1.reg .r14 = some (.var 2) ∧ wH.S1.reg .r15 = some (.var 2) ∧ wH.S1.reg .rcx = some (.lit 0) ∧
    wH.S1.reg .rsi = some (.ptr 1 88) ∧
    wH.S1.reg .rax = some (.bin .and .W32 (.un .trunc .W32 (.var 2)) (.lit 3)) ∧
    wH.S1.reg .rdx = some (.bin .and .W64 (.lit 576460752303423484) (.var 2)) := by decide +kernel
theorem wH_regs2 : wH.S2.mem = [] ∧ wH.S2.reg .rsp = some (.ptr 0 8) ∧ wH.S2.reg .rbx = some (.ptr 1 0) ∧
    wH.S2.reg .r14 = some (.var 2) ∧ wH.S2.reg .r15 = some (.var 2) ∧ wH.S2.reg .rcx = some (.ptr 1 16) ∧
    wH.S2.reg .rdx = some (.lit 0) ∧
    wH.S2.reg .rax = some (.bin .add .W64 (.bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.var 2)) (.lit 3)) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.var 2)) (.lit 3)) (.lit 3)) (.lit 2))) := by
  decide +kernel
theorem wH_rsp : wH.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-- A walk of the array keeps RSP, `rbx`, `r14` and `r15`. -/
@[expose] def KeepsRegs (Sy : SState) : Prop :=
  Sy.reg .rsp = some (.reg .rsp) ∧ Sy.reg .r14 = some (.reg .r14) ∧ Sy.reg .r15 = some (.reg .r15)

theorem wL_regs0 : wL.S0.mem = rowsW 4 ∧ KeepsRegs wL.S0 ∧ wL.S0.reg .rbx = some (.var 3) ∧
    wL.S0.reg .rax = some (.var 0) ∧ wL.S0.reg .rcx = some (.bin .add .W64 (.lit 4) (.var 1)) ∧
    wL.S0.reg .rdx = some (.var 2) ∧ wL.S0.reg .rsi = some (.ptr 0 184) := by unfold KeepsRegs; decide +kernel
theorem wL_regs1 : wL.S1.mem = rowsW 4 ∧ KeepsRegs wL.S1 ∧ wL.S1.reg .rbx = some (.var 3) := by
  unfold KeepsRegs; decide +kernel
theorem wL_regs2 : wL.S2.mem = rowsW 4 ∧ KeepsRegs wL.S2 ∧ wL.S2.reg .rbx = some (.var 3) ∧
    wL.S2.reg .rdx = some (.lit 0) ∧
    wL.S2.reg .rax = some (.bin .add .W64 (.bin .shl .W32 (.var 0) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W32 (.var 0) (.lit 3)) (.lit 2))) ∧
    wL.S2.reg .rcx = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 3) (.bin .mul .W64
      (.bin .add .W64 (.bin .add .W64 (.lit 4) (.var 1)) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 1)) (.lit 2)))
      (.lit 8)))) := by unfold KeepsRegs; decide +kernel

theorem wT1_regs : wT1.S0.mem = rowsW 1 ∧ KeepsRegs wT1.S0 ∧ wT1.S0.reg .rbx = some (.reg .rbx) := by
  unfold KeepsRegs; decide +kernel
theorem wT2_regs : wT2.S0.mem = rowsW 2 ∧ KeepsRegs wT2.S0 ∧ wT2.S0.reg .rbx = some (.reg .rbx) := by
  unfold KeepsRegs; decide +kernel
theorem wT3_regs : wT3.S0.mem = rowsW 3 ∧ KeepsRegs wT3.S0 ∧ wT3.S0.reg .rbx = some (.reg .rbx) := by
  unfold KeepsRegs; decide +kernel

/-! ## Some workers written -/

section Run

variable [Host] {k n : Nat} {w : BitVec 64} {m0 : MachineData}

/-- The window of `r` workers from worker `j`, at `m`. -/
abbrev winE (m : MachineData) (w : BitVec 64) (j r : Nat) (vars : Nat → BitVec 64) : Env :=
  Env.ofMachine m [(w + BitVec.ofNat 64 (24 * j), 24 * r)] vars 0

omit [Host] in
/-- The array does not wrap around, so an offset in it is a number. -/
theorem win_toNat (hw : NoWrap w (24 * n)) {o : Nat} (ho : o < 24 * n) :
    (w + BitVec.ofNat 64 o).toNat = w.toNat + o := by
  unfold NoWrap at hw
  exact toNat_add_of_lt (by omega)

omit [Host] in
theorem win_wf {m : MachineData} (hmap : Mapped m.dmem w (24 * n)) (hw : NoWrap w (24 * n)) {j r : Nat} (hr : 0 < r)
    (hj : j + r ≤ n) (vars : Nat → BitVec 64) : (winE m w j r vars).WFRo := by
  refine (Env.wf_of (env := winE m w j r vars) ⟨⟨fun i hi ↦ ?_, ?_⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  · have hi' : i < 24 * r := hi
    show (m.dmem.get? (w + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 i)).isSome
    rw [addr_add]
    exact hmap _ (by omega)
  · show (w + BitVec.ofNat 64 (24 * j)).toNat + 24 * r ≤ 2 ^ 64
    rw [win_toNat hw (by omega)]
    unfold NoWrap at hw
    omega

/-- **`r` more workers written** by a walk over their window. -/
theorem fill_step {m m' : MachineData} {j r : Nat} (h : Filled m0 m w n j) (hmap : Mapped m0.dmem w (24 * n))
    (hw : NoWrap w (24 * n)) (hr : 0 < r) (hr4 : r ≤ 4) (hj : j + r ≤ n) {vars : Nat → BitVec 64} {Sy : SState}
    (hm : Match (winE m w j r vars) Sy m') (hmem : Sy.mem = rowsW r) (hk : KeepsRegs Sy) (hbx : reg m' .rbx = w)
    (hdf : m'.df = m.df) : Filled m0 m' w n (j + r) := by
  have hwf := win_wf (fun i hi ↦ h.kept _ (hmap i hi)) hw hr hj vars
  have hwn : w.toNat + 24 * n ≤ 2 ^ 64 := hw
  have hso : SameOutside m.dmem m'.dmem (InRange (w + BitVec.ofNat 64 (24 * j)) (24 * r)) := by
    refine fun q hq ↦ same_of_covers hm hwf (L := [(0, 0, 24 * r)]) (by rw [hmem]; exact rows_cover r hr4) q
      fun ⟨x, hx, hin⟩ ↦ hq ?_
    rw [List.mem_singleton] at hx
    subst hx
    have hin' : InRange (w + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 0) (24 * r) q := hin
    rwa [BitVec.add_zero] at hin'
  have hwin : ∀ q, InRange (w + BitVec.ofNat 64 (24 * j)) (24 * r) q ↔
      w.toNat + 24 * j ≤ q.toNat ∧ q.toNat < w.toNat + 24 * j + 24 * r := fun q ↦
    inRange_num (win_toNat hw (by omega)) (by omega)
  refine ⟨(hm.regs _ _ hk.1).trans h.rsp, hbx, (hm.regs _ _ hk.2.1).trans h.r14, (hm.regs _ _ hk.2.2).trans h.r15,
    hdf.trans h.df, h.kept.trans (hm.kept_ro hwf), fun q hq ↦ (hso q fun hq' ↦ hq ?_).trans (h.same q hq),
    h.hole.trans (hole_walk hm hwf rfl), fun i hi ↦ ?_⟩
  · rw [hwin] at hq'
    exact (inRange_num rfl hwn).2 (by omega)
  · by_cases hij : i < j
    · refine (h.rows i hij).agree fun t ht ↦ ?_
      refine hso _ fun hq ↦ ?_
      rw [hwin, win_toNat hw (by omega)] at hq
      omega
    · refine ⟨?_, ?_⟩
      rotate_left
      · have := wordAt_leaf hm (r := 0) (o := 24 * (i - j) + 16) (w := 1) (x := 0) (v := .lit 0) rfl
          (show 24 * (i - j) + 16 + 1 ≤ 24 * r by omega) (by decide) (by decide) rfl
          (by rw [hmem]; exact rows_find_parked r hr4 (i - j) (by omega))
        rwa [addr_add, show 24 * j + (24 * (i - j) + 16) = 24 * i + 16 by omega] at this
      have := wordAt_leaf hm (r := 0) (o := 24 * (i - j) + 8) (w := 4) (x := 3) (v := .lit 3) rfl
        (show 24 * (i - j) + 8 + 4 ≤ 24 * r by omega) (by decide) (by decide) rfl
        (by rw [hmem]; exact rows_find r hr4 (i - j) (by omega))
      rwa [addr_add, show 24 * j + (24 * (i - j) + 8) = 24 * i + 8 by omega] at this

/-- **The last `r` workers**, from directive `82`. -/
theorem tail_run (hp : Placed code k) (hdk : DfKept) (hmap : Mapped m0.dmem w (24 * n)) (hw : NoWrap w (24 * n))
    {st : MachineState} {j r : Nat} (hr : 0 < r) (hr4 : r < 4) (hj : j + r = n) (h : Filled m0 st.data w n j)
    (hpc : st.pc = Host.addrOf (k + 82)) (hcx : reg st.data .rcx = w + BitVec.ofNat 64 (24 * j + 16))
    (hax : reg st.data .rax = BitVec.ofNat 64 (24 * r)) (hdx : reg st.data .rdx = 0) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 88) ∧ Filled m0 st'.data w n n) st := by
  have hwf := win_wf (fun i hi ↦ h.kept _ (hmap i hi)) hw hr (Nat.le_of_eq hj) (fun _ ↦ 0)
  have hm : Match (winE st.data w j r fun _ ↦ 0) (tailS r) st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, hax, hdx, trivial⟩ trivial trivial trivial
    show reg st.data .rcx = w + BitVec.ofNat 64 (24 * j) + BitVec.ofInt 64 16
    rw [hcx, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 by decide, addr_add]
  have go : ∀ {S : SState}, run code jumpTargets [88] 82 (tailS r) = some [⟨[], S, .at 88⟩] → S.mem = rowsW r →
      KeepsRegs S → S.reg .rbx = some (.reg .rbx) → Eventually (step1 Host.exe)
        (fun st' ↦ st'.pc = Host.addrOf (k + 88) ∧ Filled m0 st'.data w n n) st := fun {S} hrun h1 h2 h3 ↦ by
    refine (walk_df hp hdk hrun hwf (by
      intro lf hlf
      simp only [List.mem_singleton] at hlf
      subst hlf; trivial) hpc hm).mono fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
    simp only [List.mem_singleton] at hlf
    subst hlf
    have hf := fill_step h hmap hw hr (Nat.le_of_lt hr4) (Nat.le_of_eq hj) hh.1 h1 h2 ((hh.1.regs _ _ h3).trans h.rbx)
      hdf
    rw [hj] at hf
    exact ⟨hh.2.2, hf⟩
  have hr' : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr' with rfl | rfl | rfl
  · exact go wT1 wT1_regs.1 wT1_regs.2.1 wT1_regs.2.2
  · exact go wT2 wT2_regs.1 wT2_regs.2.1 wT2_regs.2.2
  · exact go wT3 wT3_regs.1 wT3_regs.2.1 wT3_regs.2.2

/-- **At the loop's head** with `j` workers written. -/
structure AtTurn (k : Nat) (m0 : MachineData) (w : BitVec 64) (n j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 59)
  fill : Filled m0 st.data w n j
  rax : reg st.data .rax = BitVec.ofNat 64 (n % 4)
  rcx : reg st.data .rcx = BitVec.ofNat 64 j
  rdx : reg st.data .rdx = BitVec.ofNat 64 (4 * (n / 4))
  rsi : reg st.data .rsi = w + BitVec.ofNat 64 (24 * j + 88)

/-- The values a turn starts from. -/
abbrev turnV (n j : Nat) (w : BitVec 64) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 (n % 4)
  | 1 => BitVec.ofNat 64 j
  | 2 => BitVec.ofNat 64 (4 * (n / 4))
  | _ => w

/-- **The loop** with `f + 1` turns left, and the last workers. -/
theorem turns (hp : Placed code k) (hdk : DfKept) (hn : n < 2 ^ 32) (hmap : Mapped m0.dmem w (24 * n))
    (hw : NoWrap w (24 * n)) : ∀ (f j : Nat) (st : MachineState), j + 4 * (f + 1) = 4 * (n / 4) →
      AtTurn k m0 w n j st → Eventually (step1 Host.exe)
        (fun st' ↦ st'.pc = Host.addrOf (k + 88) ∧ Filled m0 st'.data w n n) st := by
  intro f
  induction f with
  | zero => exact fun j st hf h ↦ turn_case hf h (fun h' ↦ by omega)
  | succ f ih => exact fun j st hf h ↦ turn_case hf h (fun _ st' h' ↦ ih (j + 4) st' (by omega) h')
where
  /-- One turn, the later ones given. -/
  turn_case {f j : Nat} {st : MachineState} (hf : j + 4 * (f + 1) = 4 * (n / 4)) (h : AtTurn k m0 w n j st)
      (later : 0 < f → ∀ st', AtTurn k m0 w n (j + 4) st' → Eventually (step1 Host.exe)
        (fun st' ↦ st'.pc = Host.addrOf (k + 88) ∧ Filled m0 st'.data w n n) st') :
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 88) ∧ Filled m0 st'.data w n n) st := by
    have hj4 : j + 4 ≤ n := by omega
    have hwf := win_wf (fun i hi ↦ h.fill.kept _ (hmap i hi)) hw (by decide : 0 < 4) hj4 (turnV n j w)
    have hm : Match (winE st.data w j 4 (turnV n j w)) turnS st.data := by
      refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, h.rax, h.rcx, h.rdx, h.fill.rbx, trivial⟩ trivial trivial trivial
      show reg st.data .rsi = w + BitVec.ofNat 64 (24 * j) + BitVec.ofInt 64 88
      rw [h.rsi, show BitVec.ofInt 64 88 = BitVec.ofNat 64 88 by decide, addr_add]
    -- the loop's test
    have htest : (SBool.not (.cmp .eq .W64 (.var 2) (.bin .add .W64 (.lit 4) (.var 1)))).eval
        (winE st.data w j 4 (turnV n j w)) = !decide (4 * (n / 4) = 4 + j) := by
      simp only [SBool.eval, Sym.eval, eq_apply, add_apply]
      show (!(BitVec.ofNat 64 (4 * (n / 4)) == BitVec.ofNat 64 4 + BitVec.ofNat 64 j)) = _
      rw [← BitVec.ofNat_add, beq_ofNat (by omega) (by omega)]
    have hrest : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 0) (.var 0)) (.lit 0)).eval
        (winE st.data w j 4 (turnV n j w)) = decide (n % 4 = 0) := by
      simp only [SBool.eval, Sym.eval, eq_apply, and_apply, BitVec.and_self]
      show (BitVec.ofNat 64 (n % 4) == BitVec.ofNat 64 0) = _
      rw [beq_ofNat (by omega) (by decide)]
    refine Eventually.bind (walk_df hp hdk wL hwf (by
      intro lf hlf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl | rfl <;> trivial) h.pc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl
    · -- another turn
      obtain ⟨hmem, hk, hbx, hax, hcx, hdx, hsi⟩ := wL_regs0
      have hc := htest.symm.trans hh.2.1.1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      refine later (by omega) st' ⟨hh.2.2, fill_step h.fill hmap hw (by decide) (by decide) hj4 hh.1 hmem hk
        (hh.1.regs _ _ hbx) hdf, hh.1.regs _ _ hax, ?_, hh.1.regs _ _ hdx, ?_⟩
      · refine (hh.1.regs _ _ hcx).trans ((add_apply _ _).trans ?_)
        show BitVec.ofNat 64 4 + BitVec.ofNat 64 j = _
        rw [← BitVec.ofNat_add, Nat.add_comm]
      · refine (hh.1.regs _ _ hsi).trans ?_
        show w + BitVec.ofNat 64 (24 * j) + BitVec.ofInt 64 184 = _
        rw [show BitVec.ofInt 64 184 = BitVec.ofNat 64 184 by decide, addr_add,
          show 24 * j + 184 = 24 * (j + 4) + 88 by omega]
    · -- no worker left
      obtain ⟨hmem, hk, hbx⟩ := wL_regs1
      have hc := hrest.symm.trans hh.2.1.1
      have ht := htest.symm.trans hh.2.1.2.1
      simp only [decide_eq_true_eq] at hc
      simp only [Bool.not_eq_false', decide_eq_true_eq] at ht
      have hf' := fill_step h.fill hmap hw (by decide) (by decide) hj4 hh.1 hmem hk (hh.1.regs _ _ hbx) hdf
      rw [show j + 4 = n by omega] at hf'
      exact .done _ ⟨hh.2.2, hf'⟩
    · -- the last `n % 4`
      obtain ⟨hmem, hk, hbx, hdx, hax, hcx⟩ := wL_regs2
      have hc := hrest.symm.trans hh.2.1.1
      have ht := htest.symm.trans hh.2.1.2.1
      simp only [decide_eq_false_iff_not] at hc
      simp only [Bool.not_eq_false', decide_eq_true_eq] at ht
      refine tail_run hp hdk hmap hw (j := j + 4) (r := n % 4) (by omega) (by omega) (by omega)
        (fill_step h.fill hmap hw (by decide) (by decide) hj4 hh.1 hmem hk (hh.1.regs _ _ hbx) hdf) hh.2.2 ?_ ?_
        (hh.1.regs _ _ hdx)
      · refine (hh.1.regs _ _ hcx).trans ?_
        simp only [Sym.eval, add_apply, mul_apply]
        exact tail_ptr w j
      · exact (hh.1.regs _ _ hax).trans (tail_len (n % 4) (by omega))

/-- **The workers' array written**, from `malloc`'s return with the block at `w`, for `n ≥ 2` threads. The null test
is the code's own (`739` calls `raw_vec::handle_error`). -/
theorem array_run (hp : Placed code k) (hdk : DfKept) (hn2 : 2 ≤ n) (hn : n < 2 ^ 32) {st : MachineState}
    {fr : BitVec 64} (hmap : Mapped st.data.dmem w (24 * n)) (hw : NoWrap w (24 * n))
    (hfm : Mapped st.data.dmem fr 744) (hfw : NoWrap fr 744) (hfa : Apart fr 744 w 8)
    (hpc : st.pc = Host.addrOf (k + 35)) (hr : rspOf st.data = fr + 8#64) (hdf0 : st.data.df = false)
    (h40 : WordAt st.data.dmem (fr + BitVec.ofNat 64 40) 8 n) (hax : reg st.data .rax = w)
    (h15 : reg st.data .r15 = BitVec.ofNat 64 n) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 88) ∧ Filled st.data st'.data w n n) ∨
      (st'.pc = Host.addrOf (k + 739) ∧ rspOf st'.data = rspOf st.data ∧ Kept st.data.dmem st'.data.dmem)) st := by
  have hwn : w.toNat + 24 * n ≤ 2 ^ 64 := hw
  let env : Env := Env.ofMachine st.data [(fr, 744), (w, 8)]
    (fun i ↦ if i = 1 then reg st.data .r14 else BitVec.ofNat 64 n) 0
  have hwf : env.WFRo := by
    refine (Env.wf_of (env := env) ⟨⟨hfm, hfw⟩, ⟨fun i hi ↦ hmap i ?_, ?_⟩, trivial⟩
      (List.pairwise_pair.mpr hfa)).toWFRo
    · have hi' : i < 8 := hi
      omega
    · show w.toNat + 8 ≤ 2 ^ 64
      omega
  have hm : Match env headS st.data := by
    have hb : Match env (init [744, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .var 1), (.r15, .var 2)])
        st.data := by
      refine match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨?_, hax.trans (ptr0_eval env 1).symm, rfl, h15, trivial⟩ trivial
        trivial trivial
      exact hr
    exact hb.withKnownBytes (known_word (x := n) h40 (by decide) rfl)
  refine Eventually.bind (walk_df hp hdk wH hwf (by
    intro lf hlf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial) hpc hm) fun st' ⟨lf, hlf, hh, hdf⟩ ↦ ?_
  have htest : (SBool.not (.cmp .ult .W64 (.var 2) (.lit 4))).eval env = !decide (n < 4) := by
    simp only [SBool.eval, Sym.eval, ult_apply]
    show (!decide ((BitVec.ofNat 64 n).toNat < (BitVec.ofNat 64 4).toNat)) = _
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by decide)]
  -- nothing written yet
  have hfill : ∀ {S : SState}, Match env S st'.data → S.mem = [] → S.reg .rsp = some (.ptr 0 8) →
      S.reg .rbx = some (.ptr 1 0) → S.reg .r14 = some (.var 2) → S.reg .r15 = some (.var 2) →
      Filled st.data st'.data w n 0 := fun hm' h1 h2 h3 h4 h5 ↦ by
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf h1
    exact ⟨(hm'.regs _ _ h2).trans hr.symm, (hm'.regs _ _ h3).trans (ptr0_eval env 1), hm'.regs _ _ h4,
      hm'.regs _ _ h5, hdf.trans hdf0, fun q hq ↦ by rw [hd]; exact hq, fun q _ ↦ by rw [hd],
      hole_walk hm' hwf rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · exact .done _ (.inr ⟨hh.2.2, (hh.1.regs _ _ wH_rsp).trans hr.symm, hh.1.kept_ro hwf⟩)
  · obtain ⟨h1, h2, h3, h4, h5, hcx, hsi, hax', hdx⟩ := wH_regs1
    have hc := htest.symm.trans hh.2.1.1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    refine (turns hp hdk hn hmap hw (n / 4 - 1) 0 st' (by omega) ⟨hh.2.2, hfill hh.1 h1 h2 h3 h4 h5,
      (hh.1.regs _ _ hax').trans (and3 hn), hh.1.regs _ _ hcx, (hh.1.regs _ _ hdx).trans (and_mask hn), ?_⟩).mono
      fun _ h ↦ .inl h
    exact hh.1.regs _ _ hsi
  · obtain ⟨h1, h2, h3, h4, h5, hcx, hdx, hax'⟩ := wH_regs2
    have hc := htest.symm.trans hh.2.1.1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
    refine (tail_run hp hdk hmap hw (j := 0) (r := n) (by omega) hc (Nat.zero_add n) (hfill hh.1 h1 h2 h3 h4 h5) hh.2.2
      ?_ ?_ (hh.1.regs _ _ hdx)).mono fun _ h ↦ .inl h
    · exact hh.1.regs _ _ hcx
    · refine (hh.1.regs _ _ hax').trans ?_
      have e := tail_len n hc
      rw [← Nat.mod_eq_of_lt hc, ← and3 hn] at e
      rw [Nat.mod_eq_of_lt hc] at e
      exact e

end Run

end

#guard_axioms array_run

end ProverAsm.Runtime.X64.PoolInit
