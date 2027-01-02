module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.Kit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.SlotKit
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.RunArr
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
import ProverAsm.Heavy

/-!
# The workers' slots of a dispatch are emptied (x86-64)

`rows_and_sums` gives each of the `T` threads that `TOPOLOGY` counts a slot of `128` bytes, whose first word is `0` while the slot is empty. Two dispatches of `open` do so, by the same loops with the slots' address in
another register: four slots a turn, then the last ones one by one.

- `ZLoop`: the loops' places and their walks; `ZI`: the first `j` slots are empty, and what the loops keep;
- `ZLoop.slots`: from the first loop, or from the second with fewer than four threads, to the end of both.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (shl7 mod4_apply decNat nat64)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-! ## The walks' ends -/

/-- Another turn of four slots, or not; no slot is left after them. -/
abbrev z4C : SBool := .not (.cmp .eq .W64 (.reg .rdx) (.bin .add .W64 (.lit 4) (.reg .rcx)))
abbrev zrC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)
def toZ4 (ks : List Reg64) (i : Nat) (cs : List (SBool × Bool)) : To where
  stop := .at i
  conds := cs
  regs := [(.rcx, .bin .add .W64 (.lit 4) (.reg .rcx)), (.rsi, .ptr 1 896)] ++ same (.rax :: .rdx :: ks)
  words := [(1, 0, .lit 0), (1, 128, .lit 0), (1, 256, .lit 0), (1, 384, .lit 0)]
  hp := [(1, [(0, 512)])]

/-- At the last slots' loop. -/
def toZr (p : Reg64) (ks : List Reg64) (i : Nat) : To where
  stop := .at i
  regs := [(.rax, .bin .shl .W32 (.reg .rax) (.lit 7)), (.rcx, .bin .add .W64 (.reg p) (.bin .shl .W64 (.reg .rcx) (.lit 7))), (.rdx, .lit 0)] ++ same ks

/-- One more slot is empty. -/
abbrev z1S : Sym := .bin .sub .W64 (.reg .rdx) (.lit 18446744073709551488)
abbrev z1C : SBool := .not (.cmp .eq .W64 (.reg .rax) z1S)
def toZ1 (ks : List Reg64) (i : Nat) (b : Bool) : To where
  stop := .at i
  conds := [(z1C, b)]
  regs := (.rdx, z1S) :: same (.rax :: .rcx :: ks)
  words := [(1, 0, .lit 0)]
  hp := [(1, [(0, 8)])]

/-- **The two loops**: four slots a turn at `i4`, the last ones from `ir` by the loop at `i1`, the end `ie`; the slots' address is in `p`, and the registers `ks` are kept. -/
structure ZLoop (i4 ir i1 ie : Nat) (p : Reg64) (ks : List Reg64) : Prop where
  four : ∃ lv, run code jumpTargets [i4, ir, ie] i4 (withB [] (withV [] (vS [512] [] [(.rsp, .ptr 0 16), (.rsi, .ptr 1 384)] [] [] []))) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toZ4 ks i4 [(z4C, true)], toZ4 ks ie [(z4C, false), (zrC, true)], toZ4 ks ir [(z4C, false), (zrC, false)]].any (·.ok lf)) = true
  rest : ∃ lv, run code jumpTargets [i1] ir (withB [] (withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] []))) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toZr p ks i1].any (·.ok lf)) = true
  one : ∃ lv, run code jumpTargets [i1, ie] i1 (withB [] (withV [] (vS [8] [] [(.rsp, .ptr 0 16)] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .rdx), 1, 0)]))) = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toZ1 ks i1 true, toZ1 ks ie false].any (·.ok lf)) = true
  kp : p ∈ ks

/-- **The first `j` slots are empty** at `st`, where the loops started at `s0`. -/
structure ZI (c : OCall) (bo : List Region) (sl : BitVec 64) (ks : List Reg64) (s0 : MachineState) (j : Nat) (st : MachineState) : Prop where
  regs : ∀ r ∈ ks, reg st.data r = reg s0.data r
  stay : Stay c bo [(0, 16)] s0.data.dmem st.data.dmem
  zero : ∀ w < j, WordAt st.data.dmem (sl + BitVec.ofNat 64 (128 * w)) 8 0

end

public section

theorem zCode9 : ZLoop 1377 1388 1394 1399 .rdi [.rdi, .rbx, .rbp, .r12, .r13, .r14, .r15] := ⟨ProveLayer.Round.ranOk_get (by heavy_decide), ProveLayer.Round.ranOk_get (by heavy_decide), ProveLayer.Round.ranOk_get (by heavy_decide), by simp⟩
theorem zCode8 : ZLoop 935 946 952 957 .rbx [.rbx, .rbp, .r12, .r13, .r14, .r15] := ⟨ProveLayer.Round.ranOk_get (by heavy_decide), ProveLayer.Round.ranOk_get (by heavy_decide), ProveLayer.Round.ranOk_get (by heavy_decide), by simp⟩

/-- The count of the loop that takes four slots a turn. -/
theorem and_mask4 {x : Nat} (hx : x < 2 ^ 57) : BitVec.ofNat 64 x &&& BitVec.ofNat 64 144115188075855868 = BitVec.ofNat 64 (4 * (x / 4)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, nat64 (by omega), nat64 (by decide), nat64 (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (144115188075855868 : Nat) = (2 ^ 55 - 1) * 2 ^ 2 by decide, show 4 * (x / 4) = (x / 2 ^ 2) * 2 ^ 2 by rw [Nat.mul_comm]; rfl, Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h : 2 ≤ i
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel h]
    by_cases h57 : i < 57
    · simp [h, show i - 2 < 55 by omega]
    · have : x.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [this]
  · simp [h]

theorem shl32_4 {n : Nat} (h : n < 4) : BinOp.apply .shl .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (128 * n) := by
  interval_cases n <;> rfl

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bo : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s0 st st1 : MachineState} {T j : Nat} {sl : BitVec 64} {ks : List Reg64} {p : Reg64} {i4 ir i1 ie : Nat}

/-- A turn that writes `n` bytes from slot `j`. -/
theorem ZI.turn (he : OEntry c) (Z : ZI c bo sl ks s0 j st) {i : Nat} (H : AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ i st) {vs : Nat → BitVec 64} {t : To} {n d : Nat} (hle : 128 * j + n ≤ 128 * T) {l : List (Nat × Nat)} (hhp : t.hp = [(1, l)]) (hfr : t.fr = [])
    (W : Went k c lines ((sl, 128 * T) :: bo) sp pf pv σ (VEnv st.data c.dc [(sl + BitVec.ofNat 64 (128 * j), n)] [] vs) t st st1) (hr : ∀ r ∈ ks, (r, Sym.reg r) ∈ t.regs) (hw : ∀ u < d, (1, 128 * u, Sym.lit 0) ∈ t.words) :
    ZI c bo sl ks s0 (j + d) st1 := by
  have hsl : (sl, 128 * T) ∈ (sl, 128 * T) :: bo := List.mem_cons_self ..
  have hN : NoWrap sl (128 * T) := (H.run.block_reg he hsl).2.2.1
  have hN' : sl.toNat + 128 * T ≤ 2 ^ 64 := hN
  have hsub : Sub (sl, 128 * T) (sl + BitVec.ofNat 64 (128 * j)) n := ⟨128 * j, rfl, hle⟩
  have hsub0 : Sub (sl, 128 * T) sl (128 * T) := .refl _
  refine ⟨fun r h ↦ (W.regs (r, .reg r) (hr r h)).trans (Z.regs r h), Z.stay.trans ((stay_of he H.run W.lst (fun _ h ↦ h) (bl' := bo) (fun _ h ↦ List.mem_cons_of_mem _ h) fun b hb q hq ↦ ⟨id, fun hT ↦ ?_⟩).mono (fun _ h ↦ h) (by rw [hfr]; exact fun _ h ↦ h)), fun w hw' ↦ ?_⟩
  · exact H.run.head_off he hb hq (inRange_sub (heap1 hhp rfl hT) hle)
  by_cases hwj : w < j
  · refine (Z.zero w hwj).of_agree fun u hu ↦ ?_
    rw [Prove.add_add_ofNat]
    exact W.off he H.run hsl hsub0 hhp rfl hle (by omega) (.inl (by omega))
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hwj)
    have := W.words _ (hw u (by omega))
    rw [show (1, 128 * u, Sym.lit 0).1 = 1 from rfl, Env.base_eq (b := sl + BitVec.ofNat 64 (128 * j)) (n := n) rfl, Prove.add_add_ofNat, ← Nat.mul_add] at this
    exact this

/-- At the end of the slots, or at the last ones, fewer than four. -/
def ZI.After (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (bo : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (sl : BitVec 64) (T : Nat) (ks : List Reg64) (ir ie : Nat) (s0 st : MachineState) : Prop :=
  (AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ ie st ∧ ZI c bo sl ks s0 T st) ∨
    AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ ir st ∧ 0 < T % 4 ∧ ZI c bo sl ks s0 (4 * (T / 4)) st ∧ reg st.data .rcx = BitVec.ofNat 64 (4 * (T / 4)) ∧ reg st.data .rax = BitVec.ofNat 64 (T % 4)

/-- **The loop that empties four slots a turn.** -/
theorem ZLoop.fours (L : ZLoop i4 ir i1 ie p ks) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * T < 2 ^ 63) (f : Nat) : ∀ {t : Nat} {st : MachineState}, T / 4 = t + f + 1 → AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ i4 st →
    ZI c bo sl ks s0 (4 * t) st → reg st.data .rcx = BitVec.ofNat 64 (4 * t) → reg st.data .rsi = sl + BitVec.ofNat 64 (128 * (4 * t) + 384) → reg st.data .rdx = BitVec.ofNat 64 (4 * (T / 4)) →
    reg st.data .rax = BitVec.ofNat 64 (T % 4) → Eventually (step1 Host.exe) (ZI.After k c lines bo sp pf pv σ sl T ks ir ie s0) st := by
  induction f with
  | zero | succ f ih =>
    intro t st ht H Z cx si dx ax
    have hle : 128 * (4 * t) + 512 ≤ 128 * T := by omega
    have hsl : (sl, 128 * T) ∈ (sl, 128 * T) :: bo := List.mem_cons_self ..
    have hB : ∀ q, InRange (sl + BitVec.ofNat 64 (128 * (4 * t))) 512 q → Ours c ((sl, 128 * T) :: bo) q := fun q hq ↦ .inr ⟨_, hsl, inRange_sub hq hle⟩
    have main : ∀ {u cs st1}, Went k c lines ((sl, 128 * T) :: bo) sp pf pv σ (VEnv st.data c.dc [(sl + BitVec.ofNat 64 (128 * (4 * t)), 512)] [] (fun _ ↦ 0)) (toZ4 ks u cs) st st1 →
        ZI c bo sl ks s0 (4 * (t + 1)) st1 ∧ reg st1.data .rcx = BitVec.ofNat 64 (4 * (t + 1)) ∧ reg st1.data .rsi = sl + BitVec.ofNat 64 (128 * (4 * (t + 1)) + 384) ∧ reg st1.data .rdx = BitVec.ofNat 64 (4 * (T / 4)) ∧
          reg st1.data .rax = BitVec.ofNat 64 (T % 4) := fun {u cs st1} W ↦ by
      have kr : ∀ r ∈ (.rax :: .rdx :: ks : List Reg64), (r, Sym.reg r) ∈ (toZ4 ks u cs).regs := fun r hr ↦ List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
      refine ⟨Z.turn he H (d := 4) hle rfl rfl W (fun r hr ↦ kr r (by simp [hr])) fun u hu ↦ ?_, ?_, ?_, (W.regs _ (kr .rdx (by simp))).trans dx, (W.regs _ (kr .rax (by simp))).trans ax⟩
      · interval_cases u <;> simp [toZ4]
      · refine (W.regs (.rcx, .bin .add .W64 (.lit 4) (.reg .rcx)) (by simp [toZ4])).trans ?_
        show BitVec.ofNat 64 4 + reg st.data .rcx = _
        rw [cx, ← BitVec.ofNat_add]; exact congrArg _ (by omega)
      · refine (W.regs (.rsi, .ptr 1 896) (by simp [toZ4])).trans ?_
        show Env.base _ 1 + BitVec.ofInt 64 896 = _
        rw [Env.base_eq (b := sl + BitVec.ofNat 64 (128 * (4 * t))) (n := 512) rfl, show BitVec.ofInt 64 896 = BitVec.ofNat 64 896 by decide, Prove.add_add_ofNat]; exact congrArg (sl + BitVec.ofNat 64 ·) (by omega)
    have c4 : z4C.eval (VEnv st.data c.dc [(sl + BitVec.ofNat 64 (128 * (4 * t)), 512)] [] (fun _ ↦ 0)) = !decide (T / 4 = t + 1) := by
      show (!decide (reg st.data .rdx = BitVec.ofNat 64 4 + reg st.data .rcx)) = _
      rw [dx, cx, ← BitVec.ofNat_add, decNat (by omega) (by omega)]
      exact congrArg _ (decide_eq_decide.mpr (by omega))
    have c5 : zrC.eval (VEnv st.data c.dc [(sl + BitVec.ofNat 64 (128 * (4 * t)), 512)] [] (fun _ ↦ 0)) = decide (T % 4 = 0) := by
      show decide (reg st.data .rax &&& reg st.data .rax = BitVec.ofNat 64 0) = _
      rw [BitVec.and_self, ax, decNat (by omega) (by decide)]
    refine H.goW hp he [(sl + BitVec.ofNat 64 (128 * (4 * t)), 512)] (fun _ ↦ 0) (dead := []) L.four ⟨rfl, trivial⟩ rfl ⟨(H.run.block_reg he hsl).sub (by decide) hle, trivial⟩ (ap_one _ _) ⟨?_, trivial⟩ trivial trivial trivial trivial trivial
      ⟨fun q hq ↦ hB q (heap1 rfl rfl hq), fun q hq ↦ hB q (heap1 rfl rfl hq), fun q hq ↦ hB q (heap1 rfl rfl hq), trivial⟩ ⟨fun s1 A1 W ↦ ?_, fun s1 A1 W ↦ ?_, fun s1 A1 W ↦ ?_, trivial⟩
    · show reg st.data .rsi = Env.base _ 1 + BitVec.ofInt 64 384
      rw [si, Env.base_eq (b := sl + BitVec.ofNat 64 (128 * (4 * t))) (n := 512) rfl, show BitVec.ofInt 64 384 = BitVec.ofNat 64 384 by decide, Prove.add_add_ofNat]
    · have q4 := c4.symm.trans (W.conds (z4C, true) (by simp [toZ4]))
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at q4
      obtain ⟨m1, m2, m3, m4, m5⟩ := main W
      first
        | exact absurd ht q4
        | exact ih (by omega) A1 m1 m2 m3 m4 m5
    · have q4 := c4.symm.trans (W.conds (z4C, false) (by simp [toZ4]))
      have q5 := c5.symm.trans (W.conds (zrC, true) (by simp [toZ4]))
      simp only [Bool.not_eq_false', decide_eq_true_eq] at q4 q5
      obtain ⟨m1, -⟩ := main W
      rw [show 4 * (t + 1) = T by omega] at m1
      exact .done _ (.inl ⟨A1, m1⟩)
    · have q4 := c4.symm.trans (W.conds (z4C, false) (by simp [toZ4]))
      have q5 := c5.symm.trans (W.conds (zrC, false) (by simp [toZ4]))
      simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not] at q4 q5
      obtain ⟨m1, m2, -, -, m5⟩ := main W
      rw [← q4] at m1 m2
      exact .done _ (.inr ⟨A1, by omega, m1, m2, m5⟩)

/-- **The loop over the last slots**, `t` of them empty. -/
theorem ZLoop.ones (L : ZLoop i4 ir i1 ie p ks) (hp : Placed openCode k) (he : OEntry c) (f : Nat) : ∀ {t : Nat} {st : MachineState}, T % 4 = t + f + 1 → AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ i1 st →
    ZI c bo sl ks s0 (4 * (T / 4) + t) st → reg st.data .rcx = sl + BitVec.ofNat 64 (128 * (4 * (T / 4))) → reg st.data .rdx = BitVec.ofNat 64 (128 * t) → reg st.data .rax = BitVec.ofNat 64 (128 * (T % 4)) →
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ ie st' ∧ ZI c bo sl ks s0 T st') st := by
  induction f with
  | zero | succ f ih =>
    intro t st ht H Z cx dx ax
    have hle : 128 * (4 * (T / 4) + t) + 8 ≤ 128 * T := by omega
    have hsl : (sl, 128 * T) ∈ (sl, 128 * T) :: bo := List.mem_cons_self ..
    have hB : ∀ q, InRange (sl + BitVec.ofNat 64 (128 * (4 * (T / 4) + t))) 8 q → Ours c ((sl, 128 * T) :: bo) q := fun q hq ↦ .inr ⟨_, hsl, inRange_sub hq hle⟩
    have e1 : z1S.eval (VEnv st.data c.dc [(sl + BitVec.ofNat 64 (128 * (4 * (T / 4) + t)), 8)] [] (fun _ ↦ 0)) = BitVec.ofNat 64 (128 * (t + 1)) := by
      show reg st.data .rdx - BitVec.ofNat 64 18446744073709551488 = _
      rw [dx, show (18446744073709551488 : Nat) = 2 ^ 64 - 128 by decide]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have main : ∀ {u b st1}, Went k c lines ((sl, 128 * T) :: bo) sp pf pv σ (VEnv st.data c.dc [(sl + BitVec.ofNat 64 (128 * (4 * (T / 4) + t)), 8)] [] (fun _ ↦ 0)) (toZ1 ks u b) st st1 →
        ZI c bo sl ks s0 (4 * (T / 4) + (t + 1)) st1 ∧ reg st1.data .rcx = sl + BitVec.ofNat 64 (128 * (4 * (T / 4))) ∧ reg st1.data .rdx = BitVec.ofNat 64 (128 * (t + 1)) ∧ reg st1.data .rax = BitVec.ofNat 64 (128 * (T % 4)) := fun {u b st1} W ↦ by
      have kr : ∀ r ∈ (.rax :: .rcx :: ks : List Reg64), (r, Sym.reg r) ∈ (toZ1 ks u b).regs := fun r hr ↦ List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
      refine ⟨Z.turn he H (d := 1) hle rfl rfl W (fun r hr ↦ kr r (by simp [hr])) fun u hu ↦ ?_, (W.regs _ (kr .rcx (by simp))).trans cx, (W.regs (.rdx, z1S) (by simp [toZ1])).trans e1, (W.regs _ (kr .rax (by simp))).trans ax⟩
      obtain rfl : u = 0 := by omega
      simp [toZ1]
    have c1 : z1C.eval (VEnv st.data c.dc [(sl + BitVec.ofNat 64 (128 * (4 * (T / 4) + t)), 8)] [] (fun _ ↦ 0)) = !decide (T % 4 = t + 1) := by
      show (!decide (reg st.data .rax = z1S.eval _)) = _
      rw [e1, ax, decNat (by omega) (by omega)]
      exact congrArg _ (decide_eq_decide.mpr (by omega))
    refine H.goW hp he [(sl + BitVec.ofNat 64 (128 * (4 * (T / 4) + t)), 8)] (fun _ ↦ 0) (dead := []) L.one ⟨rfl, trivial⟩ rfl ⟨(H.run.block_reg he hsl).sub (by decide) hle, trivial⟩ (ap_one _ _) trivial trivial ⟨?_, trivial⟩ trivial trivial trivial
      ⟨fun q hq ↦ hB q (heap1 rfl rfl hq), fun q hq ↦ hB q (heap1 rfl rfl hq), trivial⟩ ⟨fun s1 A1 W ↦ ?_, fun s1 A1 W ↦ ?_, trivial⟩
    · show reg st.data .rcx + reg st.data .rdx = Env.base _ 1 + BitVec.ofInt 64 0
      rw [cx, dx, Env.base_eq (b := sl + BitVec.ofNat 64 (128 * (4 * (T / 4) + t))) (n := 8) rfl, Prove.add_add_ofNat, ← Nat.mul_add]
      exact (BitVec.add_zero _).symm
    · have q1 := c1.symm.trans (W.conds (z1C, true) (by simp [toZ1]))
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at q1
      obtain ⟨m1, m2, m3, m4⟩ := main W
      first
        | exact absurd ht q1
        | exact ih (by omega) A1 m1 m2 m3 m4
    · have q1 := c1.symm.trans (W.conds (z1C, false) (by simp [toZ1]))
      simp only [Bool.not_eq_false', decide_eq_true_eq] at q1
      obtain ⟨m1, -⟩ := main W
      rw [show 4 * (T / 4) + (t + 1) = T by omega] at m1
      exact .done _ ⟨A1, m1⟩

/-- **The slots are emptied**, from the first loop, or from the second with fewer than four threads. -/
theorem ZLoop.slots (L : ZLoop i4 ir i1 ie p ks) (hp : Placed openCode k) (he : OEntry c) (hT : 128 * T < 2 ^ 63) (h1 : 1 ≤ T) (hsl : reg st.data p = sl) (cx : reg st.data .rcx = 0#64) (ax : reg st.data .rax = BitVec.ofNat 64 (T % 4))
    (h : (AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ i4 st ∧ 4 ≤ T ∧ reg st.data .rsi = sl + BitVec.ofNat 64 384 ∧ reg st.data .rdx = BitVec.ofNat 64 (4 * (T / 4))) ∨ AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ ir st ∧ T < 4) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ ie st' ∧ ZI c bo sl ks st T st') st := by
  have Z0 : ZI c bo sl ks st 0 st := ⟨fun _ _ ↦ rfl, ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  have tail : ∀ {s1}, AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ ir s1 → 0 < T % 4 → ZI c bo sl ks st (4 * (T / 4)) s1 → reg s1.data .rcx = BitVec.ofNat 64 (4 * (T / 4)) → reg s1.data .rax = BitVec.ofNat 64 (T % 4) →
      Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines ((sl, 128 * T) :: bo) sp pf pv σ ie st' ∧ ZI c bo sl ks st T st') s1 := fun {s1} H1 h2 Z1 c1 a1 ↦ by
    refine H1.goW hp he [] (fun _ ↦ 0) (dead := []) L.rest trivial rfl trivial (fun i _ _ _ h ↦ by simp at h) trivial trivial trivial trivial trivial trivial ⟨ours0 rfl, trivial⟩ ⟨fun s2 A2 W ↦ ?_, trivial⟩
    have kr : ∀ r ∈ ks, reg s2.data r = reg s1.data r := fun r hr ↦ W.regs (r, .reg r) (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))
    have Z2 : ZI c bo sl ks st (4 * (T / 4) + 0) s2 := ⟨fun r hr ↦ (kr r hr).trans (Z1.regs r hr), Z1.stay.trans (stay_of he H1.run W.lst (fun _ h ↦ h) (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩),
      fun w hw ↦ (Z1.zero w hw).of_agree fun u hu ↦ by
        rw [Prove.add_add_ofNat]
        exact H1.run.block_keep he (b := (sl, 128 * T)) (List.mem_cons_self ..) W.lst (inRange_of_lt _ (by omega)) id (heap0 rfl)⟩
    refine L.ones hp he (T % 4 - 1) (t := 0) (by omega) A2 Z2 ?_ (W.regs (.rdx, .lit 0) (by simp [toZr])) ?_
    · refine (W.regs (.rcx, .bin .add .W64 (.reg p) (.bin .shl .W64 (.reg .rcx) (.lit 7))) (by simp [toZr])).trans ?_
      show reg s1.data p + BinOp.apply .shl .W64 (reg s1.data .rcx) (BitVec.ofNat 64 7) = _
      rw [Z1.regs p L.kp, hsl, c1, shl7]
      exact congrArg (sl + BitVec.ofNat 64 ·) (by omega)
    · refine (W.regs (.rax, .bin .shl .W32 (.reg .rax) (.lit 7)) (by simp [toZr])).trans ?_
      show BinOp.apply .shl .W32 (reg s1.data .rax) (BitVec.ofNat 64 7) = _
      rw [a1, shl32_4 (Nat.mod_lt _ (by decide))]
  rcases h with ⟨H, h4, si, dx⟩ | ⟨H, h4⟩
  · refine (L.fours hp he hT (T / 4 - 1) (t := 0) (by omega) H Z0 cx si dx ax).bind fun s1 hs ↦ ?_
    rcases hs with hs | ⟨h2, h3, h5, h6, h7⟩
    · exact .done _ hs
    · exact tail h2 h3 h5 h6 h7
  · have h0 : T / 4 = 0 := by omega
    exact tail H (by omega) (by rw [h0]; exact Z0) (by rw [h0]; exact cx) ax

end

end

#guard_axioms ZLoop.slots

end ProverX64V3Clmul.KeccakGkr.OpenFn
