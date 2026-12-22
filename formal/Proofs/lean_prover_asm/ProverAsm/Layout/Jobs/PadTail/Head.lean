module

public import ProverAsm.Layout.Jobs.PadTail.Exec
public import Elf.X64.Sym.Div

/-!
# The pad tail's task head (x86-64)

`head_spec`: from the task loop's head (`L2`, `b4`) at task `t`, below the task count `⌈n / w⌉`, the trampoline
reaches the call (`b11`) with the view `v` in R8, the width `w` in RCX, the chunk's first slot `w t` in RDI and the
slots left `n - w t` in RSI, memory and the registers it keeps unchanged.

The width and the length are read from the view (region 1 of `headS`'s environment), the count by a 64- or a 32-bit
`div` (`step_div`), as `n` and `w` are below `2 ^ 32` or not: the environment's variables are the quotient and the
remainder of `n` by `w`.
-/

namespace ProverAsm.Layout.Jobs.PadTail

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Witness.SplitStackClosure3Closure0
open ProverX64V3Clmul.Pool.GPowers (keepsAll noneS ofNat_wordOf)

@[expose] public section

/-- What the head leaves: memory unchanged, the registers of `headKept` and R15 kept, the view in R8, the width in
RCX, the chunk's first slot in RDI and the slots left in RSI. -/
def HeadOut (v : BitVec 64) (w n t : Nat) (m m' : MachineData) : Prop :=
  m'.dmem = m.dmem ∧ (∀ r ∈ .r15 :: headKept, reg m' r = reg m r) ∧ reg m' .r8 = v ∧
    reg m' .rcx = BitVec.ofNat 64 w ∧ reg m' .rdi = BitVec.ofNat 64 (w * t) ∧
    reg m' .rsi = BitVec.ofNat 64 (n - w * t)

end

public section

/-- The task count from the quotient and the remainder by `w`. -/
theorem cnt_apply {n w : Nat} (hw : 0 < w) (hn : n < 2 ^ 64) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (n / w))
        (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % w)) (BitVec.ofNat 64 1) then
        BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 ((n + w - 1) / w) := by
  have h1 := Nat.mod_lt n hw
  have hq : n / w ≤ n := Nat.div_le_self n w
  have hd := Nat.div_add_mod n w
  have hcases : (n % w = 0 ∧ (n + w - 1) / w = n / w) ∨ (n % w ≠ 0 ∧ (n + w - 1) / w = n / w + 1) := by
    by_cases h0 : n % w = 0
    · refine .inl ⟨h0, Nat.div_eq_of_lt_le ?_ ?_⟩
      · rw [Nat.mul_comm]; omega
      · rw [Nat.succ_mul, Nat.mul_comm]; omega
    · refine .inr ⟨h0, Nat.div_eq_of_lt_le ?_ ?_⟩
      · rw [Nat.succ_mul, Nat.mul_comm]; omega
      · rw [Nat.succ_mul, Nat.succ_mul, Nat.mul_comm]; omega
  apply BitVec.eq_of_toNat_eq
  rcases hcases with ⟨h0, he⟩ | ⟨h0, he⟩
  · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % w)) (BitVec.ofNat 64 1) = true := by
      simp [CmpOp.apply, h0]
    rw [hc, he]
    simp only [BinOp.apply, low_W64, ext_W64, ite_true, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · have hc : CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % w)) (BitVec.ofNat 64 1) = false := by
      simp [CmpOp.apply, BitVec.ult]
      omega
    rw [hc, he]
    simp only [BinOp.apply, low_W64, ext_W64, Bool.false_eq_true, ite_false, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [CmpOp.apply, BitVec.ult]
  omega

theorem eq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem shr_or_eq_zero {n w : Nat} (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w))
      (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = decide (n < 2 ^ 32 ∧ w < 2 ^ 32) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, shiftCount]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rw [show (BitVec.toNat (low .W8 (BitVec.ofNat 64 32)) &&& shiftMask .W64) = 32 from rfl]
  show ((BitVec.ofNat 64 n ||| BitVec.ofNat 64 w) >>> (32 : Nat)).toNat = (0 : BitVec 64).toNat ↔ _
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hw]
  rw [Nat.shiftRight_eq_div_pow, show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.div_eq_zero_iff]
  constructor
  · intro h
    rcases h with h | h
    · simp at h
    · exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · intro ⟨h1, h2⟩
    exact Or.inr (Nat.or_lt_two_pow h1 h2)

theorem div64_apply {n w : Nat} (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) :
    udivW .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n / w) ∧
      umodW .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n % w) := by
  simp only [udivW, umodW, low_W64]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hw]
  exact ⟨rfl, rfl⟩

theorem div32_apply {n w : Nat} (hn : n < 2 ^ 32) (hw : w < 2 ^ 32) :
    udivW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n / w) ∧
      umodW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 w) =
        BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, UnOp.apply, toNat_low, Width.bits]
  constructor <;> congr 1 <;>
    rw [Nat.mod_eq_of_lt (show n < 4294967296 by omega), Nat.mod_eq_of_lt (show w < 4294967296 by omega)]

/-- Three words from `v` are its 24 bytes. -/
theorem mapped24 {d : DataMem} {v : BitVec 64} (h0 : Mapped d v 8) (h1 : Mapped d (v + 8#64) 8)
    (h2 : Mapped d (v + 16#64) 8) : Mapped d v 24 := by
  intro i hi
  have e8 : ∀ j, v + 8#64 + BitVec.ofNat 64 j = v + BitVec.ofNat 64 (8 + j) := fun j ↦ by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have e16 : ∀ j, v + 16#64 + BitVec.ofNat 64 j = v + BitVec.ofNat 64 (16 + j) := fun j ↦ by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  rcases Nat.lt_or_ge i 8 with h | h
  · exact h0 i h
  rcases Nat.lt_or_ge i 16 with h' | h'
  · have := h1 (i - 8) (by omega)
    rwa [e8, show 8 + (i - 8) = i by omega] at this
  · have := h2 (i - 16) (by omega)
    rwa [e16, show 16 + (i - 16) = i by omega] at this

variable [Host] {k : Nat}

/-- From `b10` (`L7`) on, whichever `div` the count came from: the chunk is not empty, on to the call. -/
private theorem tail (hp : Placed code k) {env : Env} (hwf : env.WFRo) {S S' : SState} {x : Exit}
    (hx : exec b10 S = some (S', x))
    (h10 : x = .cond (.cmp .eq .W64 nS offS) label_9 ∧ S'.reg .rcx = some wS ∧
      S'.reg .rsi = some (.bin .sub .W64 nS offS) ∧ S'.reg .rdi = some offS ∧
      S'.reg .r8 = some viewS ∧ S'.reg .r15 = some (.ptr 0 (-8)) ∧
      keepsAll S' headKept = true ∧ S'.mem = [])
    {m : MachineData} {st : MachineState} (hpc : st.pc = Host.addrOf (k + b10Offset))
    (hm : Match env S st.data) (hmem0 : env.mem0 = m.dmem)
    (hregs : ∀ r, env.regs r = reg m r) (hr15 : (Sym.ptr 0 (-8)).eval env = reg m .r15)
    {v : BitVec 64} {w n t : Nat} (hr14 : env.regs .r14 = BitVec.ofNat 64 t)
    (hv : viewS.eval env = v) (hwS : wS.eval env = BitVec.ofNat 64 w) (hnS : nS.eval env = BitVec.ofNat 64 n)
    (hn : n ≤ 2 ^ 61) (ht : w * t < n) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b11Offset) ∧ HeadOut v w n t m st'.data) st := by
  obtain ⟨hx10, hrcx, hrsi, hrdi, hr8, hr15', hkeep, hmem⟩ := h10
  have hk : b10.IsInfixAt Host.prog (k + b10Offset) := b10_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_at_ro hk hx hwf (fun _ h ↦ by rw [hx10] at h; cases h) hpc hm fun s hm' hp' ↦ ?_
  rw [hx10] at hp'
  have hoff : offS.eval env = BitVec.ofNat 64 (w * t) := by
    simp only [offS, Sym.eval, hwS, hr14, BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
  refine .done _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc_cond_false hp' (by
      simp only [SBool.eval, hnS, hoff]
      rw [eq_ofNat (by omega) (by omega)]
      exact decide_eq_false (by omega)), Nat.add_assoc, b10_next]
  · exact (hm'.dmem_eq_ro hwf hmem).trans hmem0
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact (hm'.regs .r15 _ hr15').trans hr15
    · have := List.all_eq_true.mp hkeep r hr
      simp only [beq_iff_eq] at this
      exact (hm'.regs r _ this).trans (hregs r)
  · exact (hm'.regs .r8 _ hr8).trans hv
  · exact (hm'.regs .rcx _ hrcx).trans hwS
  · exact (hm'.regs .rdi _ hrdi).trans hoff
  · rw [show reg s.data .rsi = _ from hm'.regs .rsi _ hrsi]
    simp only [Sym.eval, hnS, hoff, BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
    have : w * t % 2 ^ 64 = w * t := Nat.mod_eq_of_lt (by omega)
    omega

/-- **A task's head**: from `L2` at task `t < ⌈n / w⌉`, to the call. -/
theorem head_spec (hp : Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset))
    {e v base : BitVec 64} {w n t : Nat} (hr15 : reg st.data .r15 = e)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 t)
    (hv : ProverAsm.Runtime.WordAt st.data.dmem (e + 8#64) 8 v.toNat)
    (hb : ProverAsm.Runtime.WordAt st.data.dmem v 8 base.toNat)
    (hwv : ProverAsm.Runtime.WordAt st.data.dmem (v + 8#64) 8 w)
    (hnv : ProverAsm.Runtime.WordAt st.data.dmem (v + 16#64) 8 n)
    (hev : NoWrap (e + 8#64) 8) (hvw : NoWrap v 24) (hw : 0 < w) (hw64 : w < 2 ^ 64) (hn : n ≤ 2 ^ 61)
    (ht : t < (n + w - 1) / w) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b11Offset) ∧
      HeadOut v w n t st.data st'.data) st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc hr15 hr14 hv hb hwv hnv ⊢
  subst hpc
  have hcnt : (n + w - 1) / w < 2 ^ 64 := (Nat.div_lt_iff_lt_mul hw).2 (by omega)
  have hwt : w * t < n := by
    have h1 : t + 1 ≤ (n + w - 1) / w := ht
    have h2 := (Nat.le_div_iff_mul_le hw).1 h1
    rw [Nat.succ_mul, Nat.mul_comm] at h2
    omega
  -- The environment: the view's address and the view, the quotient and the remainder of `n` by `w`.
  let vars : Nat → BitVec 64 := fun i ↦ if i = 0 then BitVec.ofNat 64 (n / w) else BitVec.ofNat 64 (n % w)
  let env : Env := { Env.ofMachine m [(e + 8#64, 8), (v, 24)] vars with roRegions := [0, 1] }
  have hb0 : env.base 0 = e + 8#64 := rfl
  have hb1 : env.base 1 = v := rfl
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hv.1, hev⟩, ⟨mapped24 hb.1 hwv.1 hnv.1, hvw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr _ h1 _
    have : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    exact absurd (show r ∈ [0, 1] by rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;> simp) hr
  have hword : ∀ (r off : Nat) (x : Nat),
      ProverAsm.Runtime.WordAt m.dmem (env.base r + BitVec.ofNat 64 off) 8 x →
        (Sym.load r off 8).eval env = BitVec.ofNat 64 x := fun r off x h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact congrArg (BitVec.ofNat 64) h.2
  have hview : viewS.eval env = v := by
    rw [viewS, hword 0 0 v.toNat (by rw [hb0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hwidth : wS.eval env = BitVec.ofNat 64 w := hword 1 8 w (by rw [hb1]; exact hwv)
  have hlen : nS.eval env = BitVec.ofNat 64 n := hword 1 16 n (by rw [hb1]; exact hnv)
  have hm : Match env headS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg m .r15 = env.base 0 + BitVec.ofInt 64 (-8)
      rw [hr15, hb0, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
    · show viewS.eval env = env.base 1 + BitVec.ofInt 64 0
      rw [hview, hb1, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
  -- `b4`: the width is not zero.
  refine exec_at_ro (b4_in_code.trans hp.1 (List.cons_ne_nil _ _)) h4.run hwf
    (fun _ h ↦ by rw [h4_exit] at h; cases h) rfl hm fun s4 hm4 hp4 ↦ ?_
  rw [h4_exit] at hp4
  have hp4' := pc_cond_false hp4 (by
    simp only [SBool.eval, Sym.eval, hwidth, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    rw [show (BitVec.ofNat 64 0 : BitVec 64) = BitVec.ofNat 64 0 from rfl, eq_ofNat hw64 (by decide)]
    exact decide_eq_false (by omega))
  rw [Nat.add_assoc, b4_next] at hp4'
  -- `b5`: `n` and `w` below `2 ^ 32` or not.
  refine exec_at_ro (b5_in_code.trans hp.1 (List.cons_ne_nil _ _)) h5.run hwf
    (fun _ h ↦ by rw [h5_exit] at h; cases h) hp4' hm4 fun s5 hm5 hp5 ↦ ?_
  rw [h5_exit] at hp5
  have hc5 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 nS wS) (.lit 32)) (.lit 0)).eval env =
      decide (n < 2 ^ 32 ∧ w < 2 ^ 32) := by
    simp only [SBool.eval, Sym.eval, hlen, hwidth]
    exact shr_or_eq_zero (by omega) hw64
  have hregs : ∀ r, env.regs r = reg m r := fun _ ↦ rfl
  have hr14' : env.regs .r14 = BitVec.ofNat 64 t := hr14
  have hr15e : (Sym.ptr 0 (-8)).eval env = reg m .r15 := by
    simp only [Sym.eval, hb0]
    rw [hr15, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
  have hv0 : env.vars 0 = BitVec.ofNat 64 (n / w) := rfl
  have hv1 : env.vars 1 = BitVec.ofNat 64 (n % w) := rfl
  have hlt : (SBool.cmp .ult .W64 (.reg .r14) cntS).eval env = true := by
    simp only [SBool.eval, Sym.eval, cntS, hr14', hv0, hv1]
    rw [cnt_apply hw (by omega), ult_ofNat (by omega) (by omega)]
    exact decide_eq_true ht
  have hb6 := b6_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hb9 := b9_in_code.trans hp.1 (List.cons_ne_nil _ _)
  by_cases h32 : n < 2 ^ 32 ∧ w < 2 ^ 32
  · -- The 32-bit `div` (`L4`, `b9`).
    have hp5' := pc_cond_true hp5 (by rw [hc5]; exact decide_eq_true h32)
    rw [hp.label label_4_at, show label_4Offset = b9Offset by decide] at hp5'
    refine exec_at_ro (hb9.slice' 0 3 (by decide)) h9a.run hwf
      (fun _ h ↦ by rw [h9a_regs.1] at h; cases h) (by rw [hp5', Nat.add_zero]) hm5 fun s9 hm9 hp9 ↦ ?_
    rw [h9a_regs.1] at hp9
    simp only [PcOk, show (slice b9 0 3).length = 3 by decide] at hp9
    obtain ⟨d9, pc9⟩ := s9
    simp only at hp9 hm9
    subst hp9
    obtain ⟨-, hrax, hrdx, hrcx⟩ := h9a_regs
    have hrax' := hm9.regs .rax _ hrax
    have hrcx' := hm9.regs .rcx _ hrcx
    simp only [Sym.eval, hlen, hwidth] at hrax' hrcx'
    obtain ⟨hq, hrm⟩ := div32_apply h32.1 h32.2
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 0) (j := 1)
      (by have h := hb9.slice' 3 1 (by decide)
          rwa [show slice b9 3 1 = [divDir .W32 .rcx] by decide +kernel] at h)
      hm9 (by rw [hm9.regs .rdx _ hrdx]; rfl)
      (by
        rw [hrcx']
        intro h0
        have := congrArg BitVec.toNat h0
        simp [toNat_low, Width.bits] at this
        omega)
      (by rw [hv0, hrax', hrcx', hq]) (by rw [hv1, hrax', hrcx', hrm])) fun s hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    refine exec_at_ro (hb9.slice' 4 4 (by decide)) h9b.run hwf
      (fun _ h ↦ by rw [h9b_exit] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
    rw [h9b_exit] at hp'
    have hp10 := pc_cond_false hp' (by simp only [SBool.eval] at hlt ⊢; rw [hlt]; rfl)
    rw [show (slice b9 4 4).length = 4 by decide, Nat.add_assoc, Nat.add_assoc,
      show 4 + 4 = b9.length by decide, b9_next] at hp10
    exact tail hp hwf h10b.run h10b_out hp10 hm' rfl hregs hr15e hr14' hview hwidth hlen hn hwt
  · -- The 64-bit `div` (`b6`).
    have hp5' := pc_cond_false hp5 (by rw [hc5]; exact decide_eq_false h32)
    rw [Nat.add_assoc, b5_next] at hp5'
    refine exec_at_ro (hb6.slice' 0 2 (by decide)) h6a.run hwf
      (fun _ h ↦ by rw [h6a_regs.1] at h; cases h) (by rw [hp5', Nat.add_zero]) hm5 fun s6 hm6 hp6 ↦ ?_
    rw [h6a_regs.1] at hp6
    simp only [PcOk, show (slice b6 0 2).length = 2 by decide] at hp6
    obtain ⟨d6, pc6⟩ := s6
    simp only at hp6 hm6
    subst hp6
    obtain ⟨-, hrax, hrdx, hrcx⟩ := h6a_regs
    have hrax' := hm6.regs .rax _ hrax
    have hrcx' := hm6.regs .rcx _ hrcx
    simp only [hlen, hwidth] at hrax' hrcx'
    obtain ⟨hq, hrm⟩ := div64_apply (show n < 2 ^ 64 by omega) hw64
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 0) (j := 1)
      (by have h := hb6.slice' 2 1 (by decide)
          rwa [show slice b6 2 1 = [divDir .W64 .rcx] by decide +kernel] at h)
      hm6 (by rw [hm6.regs .rdx _ hrdx]; rfl)
      (by
        rw [hrcx']
        intro h0
        have := congrArg BitVec.toNat h0
        simp at this
        omega)
      (by rw [hv0, hrax', hrcx', hq]) (by rw [hv1, hrax', hrcx', hrm])) fun s hs ↦ ?_
    obtain ⟨hps, hms⟩ := hs
    refine exec_at_ro (hb6.slice' 3 4 (by decide)) h6b.run hwf
      (fun _ h ↦ by rw [h6b_exit] at h; cases h) (by rw [hps]) hms fun s' hm' hp' ↦ ?_
    rw [h6b_exit] at hp'
    have hp7 := pc_cond_false hp' (by simp only [SBool.eval] at hlt ⊢; rw [hlt]; rfl)
    rw [show (slice b6 3 4).length = 4 by decide, Nat.add_assoc, Nat.add_assoc,
      show 3 + 4 = b6.length by decide, b6_next] at hp7
    -- `b7`: the jump to `L7`.
    refine exec_at_ro (b7_in_code.trans hp.1 (List.cons_ne_nil _ _)) h7.run hwf
      (fun _ h ↦ by rw [h7_exit] at h; cases h) hp7 hm' fun s7 hm7 hp7' ↦ ?_
    rw [h7_exit] at hp7'
    simp only [PcOk] at hp7'
    rw [hp.label label_7_at, show label_7Offset = b10Offset by decide] at hp7'
    exact tail hp hwf h10a.run h10a_out hp7' hm7 rfl hregs hr15e hr14' hview hwidth hlen hn hwt

end

end ProverAsm.Layout.Jobs.PadTail
