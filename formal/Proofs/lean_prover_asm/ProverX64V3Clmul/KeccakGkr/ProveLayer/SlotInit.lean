module

public import ProverX64V3Clmul.KeccakGkr.Skip.Fresh
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.KeepsBy
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.KeepsBy
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.SkipSite
import ProverAsm.Heavy

/-!
# `prove_layer`'s empty slots of `skip_sums`' dispatch (x86-64)

After the allocation of the `T` slots of `128` bytes (`posix_memalign`, directive `2481`),
`map_reduce_with_state` writes the niche `-1` in each slot's capacity word: eight slots a turn
(`2517`), then the `T % 8` rest one at a time (`2539`). Then it stores the slots' `Vec` and the
job's environment in the frame (`2544`) and reaches the dispatch's head (`2557`).

`slot_init`: from `2498`, the slots allocated (`SlotStart`), to `2557` with every slot empty and the
job's environment `(view, run)` and its view `(slots, 1, T)` in place (`SlotEnd`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Skip (WordsAt)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)

set_option Elab.async false

public section

/-- The loops' cuts. -/
abbrev initCuts : List Nat := [2517, 2532, 2539, 2544, 2557]

/-- The frame. -/
@[expose] def siFr : SState := init [74480] [(.rsp, .ptr 0 16)]

/-- Eight slots, RDX `904` bytes into them. -/
@[expose] def si8 : SState := init [1024] [(.rdx, .ptr 0 904)]

/-- A slot's capacity word. -/
@[expose] def si1 : SState :=
  init [8] [] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .rdx), 0, 0)]

/-- The niche. -/
abbrev niche : Sym := .lit 18446744073709551615

sym_walk kiA := run code jumpTargets initCuts 2498 siFr
sym_walk ki8 := run code jumpTargets initCuts 2517 si8
sym_walk kiB := run code jumpTargets initCuts 2532 (init [])
sym_walk ki1 := run code jumpTargets initCuts 2539 si1
sym_walk kiE := run code jumpTargets initCuts 2544 siFr

/-- The registers `rs` are kept. -/
@[expose] def keepR (rs : List Reg64) (S : SState) : Bool := rs.all fun r ↦ decide (S.reg r = some (.reg r))

/-- A register's test against zero. -/
abbrev zC (r : Reg64) : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0)

/-- Eight slots or more. -/
abbrev geC : SBool :=
  .not (.cmp .ult .W64 (.bin .sub .W64 (.bin .add .W64 (.reg .r15) (.reg .r14)) (.lit 1)) (.lit 7))

/-- The turn's end tests: `ki8`'s (RCX against RSI), `ki1`'s (RDX against RAX). -/
abbrev e8C : SBool := .not (.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.lit 8) (.reg .rcx)))
abbrev e1C : SBool := .not (.cmp .eq .W64 (.reg .rax) (.bin .sub .W64 (.reg .rdx) (.lit 18446744073709551488)))

@[expose] def okA (lf : Leaf) : Bool :=
  decide (lf.S.mem = []) && decide (lf.S.reg .rsp = some (.ptr 0 16)) && keepR [.rbp, .rbx, .r12] lf.S &&
    decide (lf.S.reg .r13 = some (.load 0 208 8)) &&
    ((decide (lf.stop = .at 2544) && decide ((zC .r12, true) ∈ lf.conds)) ||
      (decide ((zC .r12, false) ∈ lf.conds) && decide (lf.S.reg .rcx = some (.lit 0)) &&
        decide (lf.S.reg .rax = some (.bin .and .W32 (.un .trunc .W32 (.reg .r12)) (.lit 7))) &&
        ((decide (lf.stop = .at 2532) && decide ((geC, false) ∈ lf.conds)) ||
          (decide (lf.stop = .at 2517) && decide ((geC, true) ∈ lf.conds) &&
            decide (lf.S.reg .rdx = some (.bin .add .W64 (.load 0 208 8) (.lit 904))) &&
            decide (lf.S.reg .rsi = some (.bin .and .W64 (.lit 144115188075855864) (.reg .r12)))))))

@[expose] def ok8 (lf : Leaf) : Bool :=
  keepR [.rbp, .rbx, .r12, .r13, .rsp, .rsi, .rax] lf.S && writesIn [0] lf.S &&
    (List.range 8).all (fun t ↦ wroteAt 0 (8 + 128 * t) 8 niche lf.S.mem) &&
    decide (lf.S.reg .rcx = some (.bin .add .W64 (.lit 8) (.reg .rcx))) &&
    decide (lf.S.reg .rdx = some (.ptr 0 1928)) &&
    ((decide (lf.stop = .at 2517) && decide ((e8C, true) ∈ lf.conds)) ||
      (decide (lf.stop = .at 2544) && decide ((e8C, false) ∈ lf.conds) && decide ((zC .rax, true) ∈ lf.conds)) ||
      (decide (lf.stop = .at 2532) && decide ((e8C, false) ∈ lf.conds) && decide ((zC .rax, false) ∈ lf.conds)))

@[expose] def okB (lf : Leaf) : Bool :=
  decide (lf.S.mem = []) && keepR [.rbp, .rbx, .r12, .r13, .rsp] lf.S && decide (lf.stop = .at 2539) &&
    decide (lf.S.reg .rdx = some (.lit 0)) &&
    decide (lf.S.reg .rax = some (.bin .shl .W32 (.reg .rax) (.lit 7))) &&
    decide (lf.S.reg .rcx = some (.bin .add .W64 (.lit 8)
      (.bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .rcx) (.lit 7)))))

@[expose] def ok1 (lf : Leaf) : Bool :=
  keepR [.rbp, .rbx, .r12, .r13, .rsp, .rcx, .rax] lf.S && writesIn [0] lf.S && wroteAt 0 0 8 niche lf.S.mem &&
    decide (lf.S.reg .rdx = some (.bin .sub .W64 (.reg .rdx) (.lit 18446744073709551488))) &&
    ((decide (lf.stop = .at 2539) && decide ((e1C, true) ∈ lf.conds)) ||
      (decide (lf.stop = .at 2544) && decide ((e1C, false) ∈ lf.conds)))

@[expose] def okE (lf : Leaf) : Bool :=
  decide (lf.stop = .at 2557) && writesIn [0] lf.S && keepR [.rbp, .rbx, .r12, .r13] lf.S &&
    decide (lf.S.reg .rsp = some (.ptr 0 16)) && decide (lf.S.reg .r14 = some (.load 0 40 8)) &&
    wroteAt 0 1152 8 (.ptr 0 11472) lf.S.mem && wroteAt 0 1160 8 (.ptr 0 3024) lf.S.mem &&
    wroteAt 0 11472 8 (.reg .r13) lf.S.mem && wroteAt 0 11480 8 (.lit 1) lf.S.mem &&
    wroteAt 0 11488 8 (.reg .r12) lf.S.mem &&
    keepsBy 0 74480 [(1152, 1168), (5328, 5352), (11472, 11496)] lf.S.mem

theorem okA_run : ∃ lv, run code jumpTargets initCuts 2498 siFr = some lv ∧ lv.all okA = true :=
  ⟨_, kiA, by heavy_decide⟩
theorem ok8_run : ∃ lv, run code jumpTargets initCuts 2517 si8 = some lv ∧ lv.all ok8 = true :=
  ⟨_, ki8, by heavy_decide⟩
theorem okB_run : ∃ lv, run code jumpTargets initCuts 2532 (init []) = some lv ∧ lv.all okB = true :=
  ⟨_, kiB, by heavy_decide⟩
theorem ok1_run : ∃ lv, run code jumpTargets initCuts 2539 si1 = some lv ∧ lv.all ok1 = true :=
  ⟨_, ki1, by heavy_decide⟩
theorem okE_run : ∃ lv, run code jumpTargets initCuts 2544 siFr = some lv ∧ lv.all okE = true :=
  ⟨_, kiE, by heavy_decide⟩

/-! ## Arithmetic -/

/-- The unrolled loop's count, `T` rounded down to a multiple of eight. -/
theorem and_mask3 {x : Nat} (hx : x < 2 ^ 57) : 144115188075855864 &&& x = 8 * (x / 8) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (144115188075855864 : Nat) = (2 ^ 54 - 1) * 2 ^ 3 by decide, show 8 * (x / 8) =
    (x / 2 ^ 3) * 2 ^ 3 by rw [Nat.mul_comm]; rfl, Nat.testBit_and, Nat.testBit_mul_two_pow,
    Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : 3 ≤ i
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel h]
    by_cases h57 : i < 57
    · simp [h, show i - 3 < 54 by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h]

theorem and3_apply {T : Nat} (hT : T < 2 ^ 57) :
    BinOp.apply .and .W64 (BitVec.ofNat 64 144115188075855864) (BitVec.ofNat 64 T) =
      BitVec.ofNat 64 (8 * (T / 8)) := by
  rw [← and_mask3 hT]
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  apply BitVec.eq_of_toNat_eq
  have h1 : 144115188075855864 &&& T ≤ 144115188075855864 := Nat.and_le_left
  simp only [BitVec.setWidth_eq, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show T < 2 ^ 64 by omega), Nat.mod_eq_of_lt (b := 2 ^ 64) (by decide),
    Nat.mod_eq_of_lt (by omega)]

theorem mod8_apply (T : Nat) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 T)) (BitVec.ofNat 64 7) =
      BitVec.ofNat 64 (T % 8) := by
  simp only [BinOp.apply, UnOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 7 % 2 ^ 64 % 2 ^ 32 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem shl32_apply {x : Nat} (hx : x < 8) :
    BinOp.apply .shl .W32 (BitVec.ofNat 64 x) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * x) := by
  interval_cases x <;> rfl

theorem sub128_apply (i : Nat) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 (128 * i)) (BitVec.ofNat 64 18446744073709551488) =
      BitVec.ofNat 64 (128 * (i + 1)) := by
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.setWidth_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem sub_nat_apply {a c : Nat} (hc : c ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 c) = BitVec.ofNat 64 (a - c) := by
  simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.setWidth_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-! ## The state -/

variable {b p : BitVec 64} {T : Nat} {m0 : MachineData}

/-- **The slots allocated**: `T` slots at `p`, off the frame at `b`. -/
structure SlotStart (b p : BitVec 64) (T : Nat) (m0 : MachineData) : Prop where
  rsp : rspOf m0 = b + 16#64
  r12 : reg m0 .r12 = BitVec.ofNat 64 T
  sum : reg m0 .r15 + reg m0 .r14 = BitVec.ofNat 64 T
  ptr : WordAt m0.dmem (b + BitVec.ofNat 64 208) 8 p.toNat
  frame : Mapped m0.dmem b 74480 ∧ NoWrap b 74480
  slots : Mapped m0.dmem p (128 * T) ∧ NoWrap p (128 * T)
  apart : Apart b 74480 p (128 * T)
  T57 : T < 2 ^ 57

/-- **The first `j` slots are empty**: memory as at the start but in the slots. -/
structure SlotsUpTo (b p : BitVec 64) (T : Nat) (m0 : MachineData) (j : Nat) (m : MachineData) :
    Prop where
  rsp : rspOf m = b + 16#64
  rbp : reg m .rbp = reg m0 .rbp
  rbx : reg m .rbx = reg m0 .rbx
  r12 : reg m .r12 = BitVec.ofNat 64 T
  r13 : reg m .r13 = p
  df : m.df = m0.df
  kept : Kept m0.dmem m.dmem
  same : SameOutside m0.dmem m.dmem (InRange p (128 * T))
  done : ∀ i < j, WordAt m.dmem (p + BitVec.ofNat 64 (128 * i) + 8#64) 8 18446744073709551615

/-- **At the dispatch's head**: every slot empty; the job's environment and its view of the slots;
the frame but the words of the setup, and memory but the frame and the slots, as at the start. -/
structure SlotEnd (b p : BitVec 64) (T : Nat) (m0 : MachineData) (m : MachineData) : Prop where
  up : rspOf m = b + 16#64 ∧ reg m .rbx = reg m0 .rbx ∧ reg m .r12 = BitVec.ofNat 64 T ∧ reg m .r13 = p ∧
    m.df = m0.df
  rbp : reg m .rbp = reg m0 .rbp
  r14 : ∀ v, WordAt m0.dmem (b + BitVec.ofNat 64 40) 8 v → reg m .r14 = BitVec.ofNat 64 v
  empty : ∀ i < T, WordAt m.dmem (p + BitVec.ofNat 64 (128 * i) + 8#64) 8 18446744073709551615
  env : WordsAt m.dmem (b + BitVec.ofNat 64 1152) 2 fun j ↦
    [b + BitVec.ofNat 64 11472, b + BitVec.ofNat 64 3024].getD j 0
  view : WordsAt m.dmem (b + BitVec.ofNat 64 11472) 3 fun j ↦ [p, 1#64, BitVec.ofNat 64 T].getD j 0
  kept : Kept m0.dmem m.dmem
  same : ∀ q, ¬ InRange p (128 * T) q →
    (∀ ab ∈ [(1152, 1168), (5328, 5352), (11472, 11496)], ∀ j, q = b + BitVec.ofNat 64 j →
      ¬ (ab.1 ≤ j ∧ j < ab.2)) → m.dmem.get? q = m0.dmem.get? q

/-- **Every slot is empty for Closure1** (`SkipSite.empty`) at the head. -/
theorem SlotEnd.slotsEmpty {E : Skip.SkipEnv} {M : Skip.SkipModel} {m : MachineData}
    (h : SlotEnd b p T m0 m) (hE : E.slots = p) (hT : M.T = T) : Skip.SlotsEmpty E M m.dmem := by
  subst hE hT
  intro i hi hf
  refine hf ?_
  unfold Skip.wordAt Skip.slotAddr
  rw [(h.empty i hi).2]

/-- A slot's address. -/
theorem slot_toNat (h : NoWrap p (128 * T)) {j : Nat} (hj : j < T) :
    (p + BitVec.ofNat 64 (128 * j)).toNat = p.toNat + 128 * j := by
  unfold NoWrap at h
  exact toNat_add_ofNat _ _ (by omega)

/-- **`c` more slots emptied**, by writes in their lines. -/
theorem SlotsUpTo.grow {j c : Nat} {m m' : MachineData} (h : SlotsUpTo b p T m0 j m)
    (hN : NoWrap p (128 * T)) (hc : 0 < c) (hjc : j + c ≤ T)
    (hr : ∀ r ∈ [Reg64.rbp, .rbx, .r12, .r13, .rsp], reg m' r = reg m r) (hdf : m'.df = m.df)
    (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem (InRange (p + BitVec.ofNat 64 (128 * j)) (128 * c)))
    (hw : ∀ t < c, WordAt m'.dmem (p + BitVec.ofNat 64 (128 * (j + t)) + 8#64) 8 18446744073709551615) :
    SlotsUpTo b p T m0 (j + c) m' := by
  have hj := slot_toNat hN (j := j) (by omega)
  have hN' := hN
  unfold NoWrap at hN'
  refine ⟨(hr .rsp (by simp)).trans h.rsp, (hr .rbp (by simp)).trans h.rbp, (hr .rbx (by simp)).trans h.rbx, (hr .r12 (by simp)).trans h.r12,
    (hr .r13 (by simp)).trans h.r13, hdf.trans h.df, fun q hq ↦ hk q (h.kept q hq), fun q hq ↦ ?_,
    fun i hi ↦ ?_⟩
  · refine (hs q fun hin ↦ hq ?_).trans (h.same q hq)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hj] at hin
    rw [ProverX64V3Clmul.Runtime.inRange_iff hN']
    omega
  · by_cases hij : i < j
    · refine (h.done i hij).of_agree fun t ht ↦ hs _ fun hin ↦ ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hj, BitVec.add_assoc, BitVec.add_assoc,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        toNat_add_ofNat _ _ (by omega)] at hin
      omega
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hij)
      exact hw t (by omega)

/-- A walk's kept registers. -/
theorem keepR_rbp {rs : List Reg64} {S : SState} (h : keepR (.rbp :: rs) S = true) : S.reg .rbp = some (.reg .rbp) :=
  of_decide_eq_true (List.all_eq_true.mp h _ List.mem_cons_self)

theorem keepR_get [Kraken.Labels] {rs : List Reg64} {S : SState} (h : keepR rs S = true) {m m' : MachineData} {env : Env}
    (hm : Match env S m') (he : ∀ r, env.regs r = reg m r) : ∀ r ∈ rs, reg m' r = reg m r := fun r hr ↦
  (hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp h r hr))).trans (he r)

section

variable [Host] {k : Nat}

/-- At the end of the loops, or at the rest's loop's entry with `B` slots done. -/
@[expose] def AfterEight (k : Nat) (b p : BitVec 64) (T : Nat) (m0 : MachineData) (st : MachineState) :
    Prop :=
  (st.pc = Host.addrOf (k + 2544) ∧ SlotsUpTo b p T m0 T st.data) ∨
    ∃ B, B + T % 8 = T ∧ 0 < T % 8 ∧ st.pc = Host.addrOf (k + 2532) ∧ SlotsUpTo b p T m0 B st.data ∧
      reg st.data .rcx = BitVec.ofNat 64 B ∧ reg st.data .rax = BitVec.ofNat 64 (T % 8)

/-- **The unrolled loop**, from the turn at slot `8 j`. -/
theorem eight_loop (hp : Placed code k) (hs : SlotStart b p T m0) (f : Nat) :
    ∀ {j : Nat} {st : MachineState}, T / 8 = j + f + 1 → st.pc = Host.addrOf (k + 2517) →
      SlotsUpTo b p T m0 (8 * j) st.data → reg st.data .rcx = BitVec.ofNat 64 (8 * j) →
      reg st.data .rdx = p + BitVec.ofNat 64 (128 * (8 * j)) + BitVec.ofInt 64 904 →
      reg st.data .rsi = BitVec.ofNat 64 (8 * (T / 8)) → reg st.data .rax = BitVec.ofNat 64 (T % 8) →
      Eventually (step1 Host.exe) (AfterEight k b p T m0) st := by
  have hT57 := hs.T57
  have hN := hs.slots.2
  have hN' := hN
  unfold NoWrap at hN'
  induction f with
  | zero | succ f ih =>
    intro j st hjf hpc hu hcx hdx hsi hax
    have hj := slot_toNat hN (j := 8 * j) (by omega)
    set a := p + BitVec.ofNat 64 (128 * (8 * j)) with ha
    let env : Env := Env.ofMachine st.data [(a, 1024)]
    have hb0 : env.regions[0]? = some (a, 1024) := rfl
    have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ hu.kept _ (by
      have := hs.slots.1 (128 * (8 * j) + i) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this), by show a.toNat + 1024 ≤ 2 ^ 64; omega⟩, trivial⟩
      (List.pairwise_singleton _ _)).toWFRo
    have hm0 : Match env si8 st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hdx, trivial⟩ trivial trivial trivial
    obtain ⟨lv, hw, hall⟩ := ok8_run
    refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st' h' ↦ ?_
    · have := List.all_eq_true.mp hall lf hlf
      simp only [ok8, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this.2 with (h | h) | h
      · rw [h.1]; trivial
      · rw [h.1.1]; trivial
      · rw [h.1.1]; trivial
    obtain ⟨hm', hcs, hpc'⟩ := h'
    have hl := List.all_eq_true.mp hall lf hlf
    simp only [ok8, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨⟨⟨⟨hkr, hwi⟩, hws⟩, hcx'⟩, hdx'⟩, hst⟩ := hl
    have kr := keepR_get hkr hm' (m := st.data) fun _ ↦ rfl
    have hu' : SlotsUpTo b p T m0 (8 * j + 8) st'.data := by
      refine hu.grow hN (by decide) (by omega) (fun r hr ↦ kr r ?_) hm'.df (hm'.kept_ro hwf)
        (fun q hq ↦ get?_of_unwritten hm' hwf hwi fun r hr c sz hc hin ↦ ?_) fun t ht ↦ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        tauto
      · rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hc; cases hc; exact hq hin
      · have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm'.bytesAt_write hb0 (o := 8 + 128 * t) (n := 8)
          (by omega) (wroteAt_get (List.all_eq_true.mp hws t (List.mem_range.mpr ht))))
        rw [ha, BitVec.add_assoc, ← BitVec.ofNat_add] at this
        rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
          show 128 * (8 * j + t) + 8 = 128 * (8 * j) + (8 + 128 * t) by omega]
        exact this
    have hcx1 : reg st'.data .rcx = BitVec.ofNat 64 (8 * (j + 1)) := (hm'.regs .rcx _ hcx').trans (by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rcx) = _
      rw [hcx, ProverX64V3Clmul.Trace.add_ofNat_apply, show 8 + 8 * j = 8 * (j + 1) by omega])
    have hdx1 : reg st'.data .rdx = p + BitVec.ofNat 64 (128 * (8 * (j + 1))) + BitVec.ofInt 64 904 :=
      (hm'.regs .rdx _ hdx').trans (by
        show a + BitVec.ofInt 64 1928 = _
        rw [ha, show 128 * (8 * (j + 1)) = 128 * (8 * j) + 1024 by omega, BitVec.ofNat_add]
        simp only [BitVec.add_assoc]
        rfl)
    have hsi1 := (kr .rsi (by simp)).trans hsi
    have hax1 := (kr .rax (by simp)).trans hax
    have he8 : e8C.eval env = !decide (T / 8 = j + 1) := by
      show (!CmpOp.apply .eq .W64 (reg st.data .rsi)
        (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (reg st.data .rcx))) = _
      rw [hsi, hcx, ProverX64V3Clmul.Trace.add_ofNat_apply, ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)]
      congr 1
      exact decide_eq_decide.mpr (by omega)
    have hz : (zC .rax).eval env = decide (T % 8 = 0) := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .rax) (reg st.data .rax))
        (BitVec.ofNat 64 0) = _
      rw [hax, and64_self', ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    rcases hst with (⟨hs1, hc1⟩ | ⟨⟨hs1, hc1⟩, hc2⟩) | ⟨⟨hs1, hc1⟩, hc2⟩
    · rw [hs1] at hpc'
      have := (he8.symm.trans (mem_of_allOf hcs hc1))
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      first
        | exact absurd hjf this
        | exact ih (j := j + 1) (by omega) hpc' hu' hcx1 hdx1 hsi1 hax1
    · rw [hs1] at hpc'
      have h1 := (he8.symm.trans (mem_of_allOf hcs hc1))
      have h2 := (hz.symm.trans (mem_of_allOf hcs hc2))
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h1 h2
      exact .done _ (.inl ⟨hpc', by rwa [show 8 * j + 8 = T by omega] at hu'⟩)
    · rw [hs1] at hpc'
      have h1 := (he8.symm.trans (mem_of_allOf hcs hc1))
      have h2 := (hz.symm.trans (mem_of_allOf hcs hc2))
      simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
      exact .done _ (.inr ⟨8 * j + 8, by omega, by omega, hpc', hu', by
        rw [hcx1, show 8 * (j + 1) = 8 * j + 8 by omega], hax1⟩)

/-- **The rest's loop**, `i` of its slots done after the first `B`. -/
theorem rest_loop (hp : Placed code k) (hs : SlotStart b p T m0) {B : Nat} (hB : B + T % 8 = T) (f : Nat) :
    ∀ {i : Nat} {st : MachineState}, T % 8 = i + f + 1 → st.pc = Host.addrOf (k + 2539) →
      SlotsUpTo b p T m0 (B + i) st.data →
      reg st.data .rcx = p + BitVec.ofNat 64 (128 * B + 8) →
      reg st.data .rdx = BitVec.ofNat 64 (128 * i) → reg st.data .rax = BitVec.ofNat 64 (128 * (T % 8)) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2544) ∧
        SlotsUpTo b p T m0 T st'.data) st := by
  have hT57 := hs.T57
  have hN := hs.slots.2
  have hN' := hN
  unfold NoWrap at hN'
  induction f with
  | zero | succ f ih =>
    intro i st hif hpc hu hcx hdx hax
    have hj := slot_toNat hN (j := B + i) (by omega)
    set a := p + BitVec.ofNat 64 (128 * (B + i)) + 8#64 with ha
    have haN : a.toNat = p.toNat + 128 * (B + i) + 8 := by
      rw [ha, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by omega), hj]
    let env : Env := Env.ofMachine st.data [(a, 8)]
    have hb0 : env.regions[0]? = some (a, 8) := rfl
    have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun t ht ↦ hu.kept _ (by
      have := hs.slots.1 (128 * (B + i) + (8 + t)) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_add (x := 8), ← BitVec.add_assoc] at this),
      by show a.toNat + 8 ≤ 2 ^ 64; omega⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
    have hm0 : Match env si1 st.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial ⟨by
      show BinOp.apply .add .W64 (reg st.data .rcx) (reg st.data .rdx) = a + BitVec.ofInt 64 0
      rw [hcx, hdx]
      simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 128 * B + 8 + 128 * i = 128 * (B + i) + 8 by omega,
        BitVec.ofNat_add, ← BitVec.add_assoc]
      exact (BitVec.add_zero _).symm, trivial⟩
    obtain ⟨lv, hw, hall⟩ := ok1_run
    refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st' h' ↦ ?_
    · have := List.all_eq_true.mp hall lf hlf
      simp only [ok1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      rcases this.2 with h | h <;> rw [h.1] <;> trivial
    obtain ⟨hm', hcs, hpc'⟩ := h'
    have hl := List.all_eq_true.mp hall lf hlf
    simp only [ok1, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨⟨⟨hkr, hwi⟩, hws⟩, hdx'⟩, hst⟩ := hl
    have kr := keepR_get hkr hm' (m := st.data) fun _ ↦ rfl
    have hu' : SlotsUpTo b p T m0 (B + i + 1) st'.data := by
      refine hu.grow hN (by decide) (by omega) (fun r hr ↦ kr r ?_) hm'.df (hm'.kept_ro hwf)
        (fun q hq ↦ get?_of_unwritten hm' hwf hwi fun r hr c sz hc hin ↦ ?_) fun t ht ↦ ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        tauto
      · rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hc; cases hc
        refine hq ?_
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), haN] at hin
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hj]
        omega
      · obtain rfl : t = 0 := by omega
        have := ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm'.bytesAt_write hb0 (o := 0) (n := 8)
          (by decide) (wroteAt_get hws))
        rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at this
        exact this
    have hdx1 : reg st'.data .rdx = BitVec.ofNat 64 (128 * (i + 1)) := (hm'.regs .rdx _ hdx').trans (by
      show BinOp.apply .sub .W64 (reg st.data .rdx) (BitVec.ofNat 64 18446744073709551488) = _
      rw [hdx, sub128_apply])
    have he : e1C.eval env = !decide (T % 8 = i + 1) := by
      show (!CmpOp.apply .eq .W64 (reg st.data .rax)
        (BinOp.apply .sub .W64 (reg st.data .rdx) (BitVec.ofNat 64 18446744073709551488))) = _
      rw [hax, hdx, sub128_apply, ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega)]
      congr 1
      exact decide_eq_decide.mpr (by omega)
    rcases hst with ⟨hs1, hc1⟩ | ⟨hs1, hc1⟩
    · rw [hs1] at hpc'
      have := (he.symm.trans (mem_of_allOf hcs hc1))
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      first
        | exact absurd hif this
        | exact ih (i := i + 1) (by omega) hpc' hu' ((kr .rcx (by simp)).trans hcx) hdx1
            ((kr .rax (by simp)).trans hax)
    · rw [hs1] at hpc'
      have h1 := (he.symm.trans (mem_of_allOf hcs hc1))
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
      exact .done _ ⟨hpc', by rwa [show B + i + 1 = T by omega] at hu'⟩

/-- **Every slot emptied**: from `2498` to the setup of the job's environment (`2544`). -/
theorem slots_empty (hp : Placed code k) {st : MachineState} (hs : SlotStart b p T st.data)
    (hpc : st.pc = Host.addrOf (k + 2498)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2544) ∧
      SlotsUpTo b p T st.data T st'.data) st := by
  have hT57 := hs.T57
  have hN' := hs.slots.2
  unfold NoWrap at hN'
  suffices h : Eventually (step1 Host.exe) (AfterEight k b p T st.data) st by
    refine Eventually.bind h fun s1 h1 ↦ ?_
    rcases h1 with h1 | ⟨B, hB, hpos, hpc1, hu, hcx, hax⟩
    · exact .done _ h1
    let env : Env := Env.ofMachine s1.data []
    have hwf : env.WFRo := (Env.wf_of (env := env) trivial List.Pairwise.nil).toWFRo
    obtain ⟨lv, hw, hall⟩ := okB_run
    refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc1 (match_ofMachine trivial trivial trivial trivial trivial)
      fun lf hlf st' h' ↦ ?_
    · have := List.all_eq_true.mp hall lf hlf
      simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at this
      rw [this.1.1.1.2]; trivial
    obtain ⟨hm', -, hpc'⟩ := h'
    have hl := List.all_eq_true.mp hall lf hlf
    simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at hl
    obtain ⟨⟨⟨⟨⟨hmem, hkr⟩, hs1⟩, hdx⟩, hax'⟩, hcx'⟩ := hl
    rw [hs1] at hpc'
    have kr := keepR_get hkr hm' (m := s1.data) fun _ ↦ rfl
    have hd : st'.data.dmem = s1.data.dmem := hm'.dmem_eq_ro hwf hmem
    refine rest_loop hp hs hB (T % 8 - 1) (i := 0) (by omega) hpc'
      ⟨(kr .rsp (by simp)).trans hu.rsp, (kr .rbp (by simp)).trans hu.rbp, (kr .rbx (by simp)).trans hu.rbx, (kr .r12 (by simp)).trans hu.r12,
        (kr .r13 (by simp)).trans hu.r13, hm'.df.trans hu.df, hd ▸ hu.kept, hd ▸ hu.same, hd ▸ hu.done⟩
      ((hm'.regs .rcx _ hcx').trans ?_) (hm'.regs .rdx _ hdx) ((hm'.regs .rax _ hax').trans ?_)
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (BinOp.apply .add .W64 (reg s1.data .r13)
        (BinOp.apply .shl .W64 (reg s1.data .rcx) (BitVec.ofNat 64 7))) = _
      rw [hcx, ProverX64V3Clmul.Trace.shl_apply _ _ (by decide), hu.r13]
      simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show (2 : Nat) ^ 7 = 128 from rfl]
    · show BinOp.apply .shl .W32 (reg s1.data .rax) (BitVec.ofNat 64 7) = _
      rw [hax, shl32_apply (by omega)]
  let env : Env := Env.ofMachine st.data [(b, 74480)]
  have hb0 : env.regions[0]? = some (b, 74480) := rfl
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨hs.frame, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env siFr st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hs.rsp, trivial⟩ trivial trivial trivial
  have hld : env.load 0 208 8 = p := by
    rw [ProverX64V3Clmul.Trace.eval_load hs.ptr, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨lv, hw, hall⟩ := okA_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this.2 with h | ⟨-, h | h⟩
    · rw [h.1]; trivial
    · rw [h.1]; trivial
    · rw [h.1.1.1]; trivial
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨hmem, hsp⟩, hkr⟩, h13⟩, hst⟩ := hl
  have kr := keepR_get hkr hm' (m := st.data) fun _ ↦ rfl
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
  have hu : SlotsUpTo b p T st.data 0 st'.data :=
    ⟨hm'.regs .rsp _ hsp, kr .rbp (by simp), kr .rbx (by simp), (kr .r12 (by simp)).trans hs.r12, (hm'.regs .r13 _ h13).trans hld,
      hm'.df, fun q hq ↦ hd ▸ hq, fun q _ ↦ by rw [hd], fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  have hz : (zC .r12).eval env = decide (T = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r12) (reg st.data .r12))
      (BitVec.ofNat 64 0) = _
    rw [hs.r12, and64_self', ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
  rcases hst with ⟨hs1, hc⟩ | ⟨⟨⟨hc, hcx⟩, hax⟩, hst⟩
  · rw [hs1] at hpc'
    have h0 := hz.symm.trans (mem_of_allOf hcs hc)
    simp only [decide_eq_true_eq] at h0
    exact .done _ (.inl ⟨hpc', by rw [h0] at hu ⊢; exact hu⟩)
  have h0 := hz.symm.trans (mem_of_allOf hcs hc)
  simp only [decide_eq_false_iff_not] at h0
  have hax1 : reg st'.data .rax = BitVec.ofNat 64 (T % 8) := (hm'.regs .rax _ hax).trans (by
    show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (reg st.data .r12)) (BitVec.ofNat 64 7) = _
    rw [hs.r12, mod8_apply])
  have hcx1 : reg st'.data .rcx = BitVec.ofNat 64 0 := hm'.regs .rcx _ hcx
  have hlt : geC.eval env = !decide (T - 1 < 7) := by
    show (!CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BinOp.apply .add .W64 (reg st.data .r15)
      (reg st.data .r14)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 7)) = _
    rw [show BinOp.apply .add .W64 (reg st.data .r15) (reg st.data .r14) = BitVec.ofNat 64 T by
      rw [← hs.sum]
      simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq],
      sub_nat_apply (by omega) (by omega),
      ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide)]
  rcases hst with ⟨hs1, hc'⟩ | ⟨⟨⟨hs1, hc'⟩, hdx⟩, hsi⟩
  · rw [hs1] at hpc'
    have h7 := hlt.symm.trans (mem_of_allOf hcs hc')
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h7
    exact .done _ (.inr ⟨0, by omega, by omega, hpc', hu, hcx1, hax1⟩)
  · rw [hs1] at hpc'
    have h7 := hlt.symm.trans (mem_of_allOf hcs hc')
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h7
    refine eight_loop hp hs (T / 8 - 1) (j := 0) (by omega) hpc' hu hcx1
      ((hm'.regs .rdx _ hdx).trans ?_) ((hm'.regs .rsi _ hsi).trans ?_) hax1
    · show BinOp.apply .add .W64 (env.load 0 208 8) (BitVec.ofNat 64 904) = _
      rw [hld]
      simp only [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits, BitVec.setWidth_eq]
      rw [show p + BitVec.ofNat 64 (128 * (8 * 0)) = p from BitVec.add_zero _]
      rfl
    · show BinOp.apply .and .W64 (BitVec.ofNat 64 144115188075855864) (reg st.data .r12) = _
      rw [hs.r12, and3_apply hT57]

/-- **The slots' initialization**: from `2498`, the slots allocated, to the dispatch's head. -/
theorem slot_init (hp : Placed code k) {st : MachineState} (hs : SlotStart b p T st.data)
    (hpc : st.pc = Host.addrOf (k + 2498)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + skipK.head) ∧
      SlotEnd b p T st.data st'.data) st := by
  refine Eventually.bind (slots_empty hp hs hpc) fun s1 ⟨hpc1, hu⟩ ↦ ?_
  let env : Env := Env.ofMachine s1.data [(b, 74480)]
  have hb0 : env.regions[0]? = some (b, 74480) := rfl
  have hfN := hs.frame.2
  have hsN := hs.slots.2
  unfold NoWrap at hfN hsN
  have hap : ∀ q, InRange b 74480 q → ¬ InRange p (128 * T) q := fun q h1 h2 ↦ by
    have := hs.apart
    unfold Apart at this
    rw [ProverX64V3Clmul.Runtime.inRange_iff hfN] at h1
    rw [ProverX64V3Clmul.Runtime.inRange_iff hsN] at h2
    omega
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ hu.kept _ (hs.frame.1 i hi), hs.frame.2⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env siFr s1.data := match_ofMachine ⟨rfl, trivial⟩ ⟨hu.rsp, trivial⟩ trivial trivial trivial
  obtain ⟨lv, hw, hall⟩ := okE_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc1 hm0 fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okE, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1.1.1.1]; trivial
  obtain ⟨hm', -, hpc'⟩ := h'
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hwi⟩, hkr⟩, hsp⟩, h14⟩, w0⟩, w1⟩, v0⟩, v1⟩, v2⟩, hoff⟩ := hl
  rw [hs1] at hpc'
  have kr := keepR_get hkr hm' (m := s1.data) fun _ ↦ rfl
  have hout : ∀ q, ¬ InRange b 74480 q → st'.data.dmem.get? q = s1.data.dmem.get? q := fun q hq ↦
    get?_of_unwritten hm' hwf hwi fun r hr c sz hc hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hc; cases hc; exact hq hin
  have hword : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 74480 → wroteAt 0 o 8 v lf.S.mem = true →
      WordAt st'.data.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hw ↦
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm'.bytesAt_write hb0 ho (wroteAt_get hw))
  have e0 : (Sym.ptr 0 11472).eval env = b + BitVec.ofNat 64 11472 :=
    congrArg (b + ·) (show BitVec.ofInt 64 11472 = BitVec.ofNat 64 11472 by decide)
  have e1 : (Sym.ptr 0 3024).eval env = b + BitVec.ofNat 64 3024 :=
    congrArg (b + ·) (show BitVec.ofInt 64 3024 = BitVec.ofNat 64 3024 by decide)
  refine .done _ ⟨hpc', ⟨(hm'.regs .rsp _ hsp), (kr .rbx (by simp)).trans hu.rbx,
    (kr .r12 (by simp)).trans hu.r12, (kr .r13 (by simp)).trans hu.r13, hm'.df.trans hu.df⟩, (kr .rbp (by simp)).trans hu.rbp, fun v hv ↦ ?_,
    fun i hi ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun q hq ↦ hm'.kept_ro hwf q (hu.kept q hq), fun q hq hq' ↦ ?_⟩
  · refine (hm'.regs .r14 _ h14).trans ?_
    exact ProverX64V3Clmul.Trace.eval_load (hv.of_agree fun i hi ↦ hu.same _ (hap _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_of_lt b (by omega))))
  · refine (hu.done i hi).of_agree fun t ht ↦ hout _ fun h1 ↦ hap _ h1 ?_
    rw [BitVec.add_assoc, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact inRange_of_lt p (by omega)
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [show b + BitVec.ofNat 64 1152 + BitVec.ofNat 64 (8 * 0) = b + BitVec.ofNat 64 1152 from BitVec.add_zero _]
      have := hword (by omega) w0
      rw [e0] at this
      exact this
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := hword (by omega) w1
      rw [e1] at this
      exact this
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [show b + BitVec.ofNat 64 11472 + BitVec.ofNat 64 (8 * 0) = b + BitVec.ofNat 64 11472 from BitVec.add_zero _]
      have := hword (by omega) v0
      rwa [show (Sym.reg .r13).eval env = p from hu.r13] at this
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hword (by omega) v1
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := hword (by omega) v2
      rwa [show (Sym.reg .r12).eval env = BitVec.ofNat 64 T from hu.r12] at this
  · by_cases hin : InRange b 74480 q
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hm'.mem 0 b 74480 hb0 j hj
      unfold memByte at this
      rw [keepsBy_none hoff hj fun ab hab ↦ hq' ab hab j rfl] at this
      exact this.trans (hu.same _ hq)
    · exact (hout q hin).trans (hu.same q hq)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.slot_init
