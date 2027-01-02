module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Tables
import ProverAsm.Heavy

/-!
# `open`'s sum of a slot's vector into the accumulator (x86-64)

`xor_vec`: the loop at directive 2362, over the 4096 elements of 48 bytes of two vectors, in chunks of 64 elements: the accumulator's
bytes are the bytewise `xor`. Nothing else changes but the loop's registers.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.Mle.MleEval (bytesVal)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.RowsSums (workerId)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (TaskEnv JobIn slotOf lits rodMasks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.SlotSlices (sliceCalls slotK slotW SlotVec valE accOf slots_total)

set_option Elab.async false

@[expose] public section

/-- The loop's head: the two elements at `.var 1` and `.var 2`. -/
abbrev xvS (kn : List (Reg64 × Sym)) : SState := withB [] (withV [] (vS [48, 48] [2] ((.rsp, .ptr 0 16) :: kn) [] [] [(.var 1, 1, 0), (.var 2, 2, 0)]))
/-- The registers of the two elements, at the vectors' start; at a chunk's start; in a chunk. -/
abbrev xvA : List (Reg64 × Sym) := [(.rdx, .var 1), (.rsi, .var 2), (.r15, .lit 0), (.r10, .lit 0)]
abbrev xvB : List (Reg64 × Sym) := [(.rdx, .var 1), (.rsi, .var 2), (.r15, .var 1), (.r10, .var 2), (.r8, .var 1), (.r13, .var 2)]
abbrev xvC : List (Reg64 × Sym) := [(.r15, .var 1), (.r10, .var 2)]
/-- Element `.var i` is null; is at the end. -/
abbrev xvZ (i : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var i) (.var i)) (.lit 0)
abbrev xvE1 : SBool := .cmp .eq .W64 (.var 1) (.reg .r14)
abbrev xvE2 : SBool := .cmp .eq .W64 (.var 2) (.reg .rcx)
abbrev xvKept : List Reg64 := [.rax, .rbx, .rcx, .r12, .r14]
abbrev xvKp : List (Reg64 × Sym) := xvKept.map fun r ↦ (r, .reg r)
abbrev xvW (o : Nat) : Nat × Nat × Sym := (1, o, .bin .xor .W64 (.load 1 o 8) (.load 2 o 8))
/-- After an element: the next chunk starts at `a` and `b`. -/
abbrev toXv (a b : List (Reg64 × Sym)) : To := { stop := .at 2362, regs := [(.r15, .bin .add .W64 (.var 1) (.lit 48)), (.r10, .bin .add .W64 (.var 2) (.lit 48))] ++ a ++ b ++ xvKp, words := [xvW 0, xvW 8, xvW 16, xvW 24, xvW 32, xvW 40], hp := [(1, [(0, 48)])] }
abbrev toXvN : To := toXv [(.rdx, .bin .add .W64 (.var 1) (.lit 3072)), (.rsi, .bin .add .W64 (.var 2) (.lit 3072))] [(.r8, .bin .add .W64 (.var 1) (.lit 3072)), (.r13, .bin .add .W64 (.var 2) (.lit 3072))]
abbrev toXvI : To := toXv [(.rdx, .reg .rdx), (.rsi, .reg .rsi)] [(.r8, .reg .r8), (.r13, .reg .r13)]
abbrev toXvE : To := { stop := .at 2389, regs := xvKp }
abbrev dXvA : List (SBool × Bool) := [(xvE1, true), (xvE2, true)]
abbrev dXvB : List (SBool × Bool) := [(xvE1, true), (xvE2, true), (xvZ 1, true), (xvZ 2, true), (.not (.cmp .eq .W64 (.var 2) (.var 2)), true), (.cmp .eq .W64 (.var 1) (.var 1), false)]
abbrev dXvC : List (SBool × Bool) := [(xvZ 1, true), (.cmp .eq .W64 (.var 1) (.reg .r8), true), (.not (xvZ 2), false), (.not (.cmp .eq .W64 (.var 2) (.reg .r13)), false)]
abbrev dXvE : List (SBool × Bool) := [(xvE1, false), (xvZ 1, true), (.cmp .eq .W64 (.var 1) (.var 1), false)]

/-- The offset of the chunk after element `j`'s place. -/
def chk (j : Nat) : Nat := 3072 * ((j + 63) / 64)

/-- **The loop's head after `j` elements**, from `s0`, where the accumulator at `acc` has the bytes `b` and the vector at `src` the bytes `a`. -/
structure XorAt [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (acc src : BitVec 64) (b a : Nat → UInt8) (s0 : MachineState) (j : Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp pf pv σ 2362 st
  rdx : reg st.data .rdx = acc + BitVec.ofNat 64 (chk j)
  rsi : reg st.data .rsi = src + BitVec.ofNat 64 (chk j)
  el : (j = 0 ∧ reg st.data .r15 = 0#64 ∧ reg st.data .r10 = 0#64) ∨
    (0 < j ∧ reg st.data .r15 = acc + BitVec.ofNat 64 (48 * j) ∧ reg st.data .r10 = src + BitVec.ofNat 64 (48 * j) ∧ reg st.data .r8 = acc + BitVec.ofNat 64 (chk j) ∧ reg st.data .r13 = src + BitVec.ofNat 64 (chk j))
  bytes : ∀ i < 196608, st.data.dmem.get? (acc + BitVec.ofNat 64 i) = some (if i < 48 * j then b i ^^^ a i else b i)
  ke : Ke c xvKept [(0, 16)] (fun _ ↦ False) (fun q ↦ InRange acc 196608 q) σ σ s0 st
  re : Reaches s0 st

end

public section

theorem okxvA : walkOk [2362, 2389] 2363 (xvS xvA) dXvA [toXvN] = true := by decide +kernel
theorem okxvB : walkOk [2362, 2389] 2363 (xvS xvB) dXvB [toXvN] = true := by decide +kernel
theorem okxvC : walkOk [2362, 2389] 2363 (xvS xvC) dXvC [toXvI] = true := by decide +kernel
theorem okxvE : walkOk [2362, 2389] 2363 (xvS xvB) dXvE [toXvE] = true := by decide +kernel

/-- Two places of one object are not the same. -/
theorem off_ne (a : BitVec 64) {m n : Nat} (hm : m < 2 ^ 64) (hn : n < 2 ^ 64) (h : m ≠ n) : a + BitVec.ofNat 64 m ≠ a + BitVec.ofNat 64 n := fun e ↦ h (by
  have := congrArg BitVec.toNat (BitVec.add_right_inj a |>.mp e)
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at this)

theorem off_pos {a : BitVec 64} {m n : Nat} (hw : NoWrap a n) (h0 : 0 < m) (h : m < n) : a + BitVec.ofNat 64 m ≠ 0#64 := fun e ↦ by
  have hw : a.toNat + n ≤ 2 ^ 64 := hw
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at this
  have h0' : (0#64 : BitVec 64).toNat = 0 := rfl
  omega

/-- A comparison of two different words, and of a word that is not zero. -/
theorem ceq {x y : BitVec 64} (h : x ≠ y) : CmpOp.apply .eq .W64 x y = false := by simp [CmpOp.apply, low_W64, h]
theorem ceq_self (x : BitVec 64) : CmpOp.apply .eq .W64 x x = true := by simp [CmpOp.apply]
theorem ctz {x : BitVec 64} (h : x ≠ 0#64) : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = false := by
  have : BinOp.apply .and .W64 x x = x := by simp [BinOp.apply, low_W64, ext_W64]
  rw [this]; exact ceq h

/-- **The `xor` of two words, byte by byte.** -/
theorem xor_word {d d' : DataMem} {p q r v : BitVec 64} {f g : Nat → UInt8} (hf : ∀ i < 8, d.get? (p + BitVec.ofNat 64 i) = some (f i)) (hg : ∀ i < 8, d.get? (q + BitVec.ofNat 64 i) = some (g i))
    (h : ∀ x y : BitVec 64, WordAt d p 8 x.toNat → WordAt d q 8 y.toNat → WordAt d' r 8 (x ^^^ y).toNat) : ∀ i < 8, d'.get? (r + BitVec.ofNat 64 i) = some (f i ^^^ g i) := fun i hi ↦ by
  have key : ∀ {p : BitVec 64} {f : Nat → UInt8}, (∀ i < 8, d.get? (p + BitVec.ofNat 64 i) = some (f i)) → ∃ x : BitVec 64, WordAt d p 8 x.toNat ∧ ∀ i < 8, UInt8.ofNat (x.toNat / 256 ^ i) = f i := fun {p f} hf ↦ by
    have hw := word_of_bytes (d := d) (a := p) (bs := (List.range 8).map f) fun i hi ↦ by
      have hi : i < 8 := by simpa using hi
      rw [hf i hi]; simp
    rw [show ((List.range 8).map f).length = 8 by simp] at hw
    have hlt := hw.lt
    refine ⟨BitVec.ofNat 64 (bytesVal ((List.range 8).map f)), ?_, fun i hi ↦ ?_⟩ <;> rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by exact hlt)]
    · exact hw
    · exact Option.some.inj ((hw.byte hi).symm.trans (hf i hi))
  obtain ⟨x, hx, ex⟩ := key hf
  obtain ⟨y, hy, ey⟩ := key hg
  rw [(h x y hx hy).byte hi, ← ex i hi, ← ey i hi, BitVec.toNat_xor]
  congr 1
  apply UInt8.toNat_inj.mp
  have e : 256 ^ i = 2 ^ (8 * i) := by rw [Nat.pow_mul]
  rw [UInt8.toNat_xor, e]
  simp only [UInt8.toNat_ofNat', ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
  exact Nat.xor_mod_two_pow

section
variable [Host] {k : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s0 st : MachineState} {acc src : BitVec 64} {b a : Nat → UInt8}

/-- **One element.** `N` says what the walk found in the registers of the chunks' ends. -/
theorem XorAt.step (he : OEntry c) (hA : (acc, 196608) ∈ bl) (hS : (src, 196608) ∈ bl) (hne : acc ≠ src) (R0 : ORun c lines bl sp pf pv σ s0.data) (hs : ∀ i < 196608, s0.data.dmem.get? (src + BitVec.ofNat 64 i) = some (a i))
    {j : Nat} (hj : j < 4096) (H : XorAt k c lines bl sp pf pv σ acc src b a s0 j st) {vs : Nat → BitVec 64} {A B : List (Reg64 × Sym)} {s1 : MachineState}
    (v1 : vs 1 = acc + BitVec.ofNat 64 (48 * j)) (v2 : vs 2 = src + BitVec.ofNat 64 (48 * j))
    (W : Went k c lines bl sp pf pv σ (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (src + BitVec.ofNat 64 (48 * j), 48)] [2] vs 0) (toXv A B) st s1)
    (hB : ∀ q, (toXv A B).Heap (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (src + BitVec.ofNat 64 (48 * j), 48)] [2] vs 0) q → Ours c bl q)
    (r1 : reg s1.data .rdx = acc + BitVec.ofNat 64 (chk (j + 1))) (r2 : reg s1.data .rsi = src + BitVec.ofNat 64 (chk (j + 1))) (r3 : reg s1.data .r8 = acc + BitVec.ofNat 64 (chk (j + 1))) (r4 : reg s1.data .r13 = src + BitVec.ofNat 64 (chk (j + 1))) :
    XorAt k c lines bl sp pf pv σ acc src b a s0 (j + 1) s1 := by
  have hD : ∀ q, (toXv A B).Heap (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (src + BitVec.ofNat 64 (48 * j), 48)] [2] vs 0) q → InRange (acc + BitVec.ofNat 64 (48 * j)) 48 q := fun q hq ↦ heap1 (r := 1) rfl rfl hq
  have hsr : ∀ i < 196608, st.data.dmem.get? (src + BitVec.ofNat 64 i) = some (a i) := fun i hi ↦
    (R0.block_keep he hS H.ke.lst (inRange_of_lt _ hi) id (R0.blk_off he hA hS (fun e ↦ hne (congrArg Prod.fst e)) (inRange_of_lt _ hi))).trans (hs i hi)
  have hw := (R0.block_reg he hA).2.2.1
  have mk : ∀ r ∈ xvKept, (r, Sym.reg r) ∈ (toXv A B).regs := fun r hr ↦ List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  refine
    { at_ := W.at he H.at_ hB
      rdx := r1
      rsi := r2
      el := .inr ⟨by omega, (W.regs (.r15, .bin .add .W64 (.var 1) (.lit 48)) (by simp)).trans ?_, (W.regs (.r10, .bin .add .W64 (.var 2) (.lit 48)) (by simp)).trans ?_, r3, r4⟩
      bytes := fun i hi ↦ ?_
      ke := H.ke.tt (W.kd rfl mk (fun _ h ↦ h) fun q hq ↦ inRange_sub (hD q hq) (by omega))
      re := H.re.trans W.reach }
  · show BinOp.apply .add .W64 (vs 1) (BitVec.ofNat 64 48) = _
    rw [v1, ProverX64V3Clmul.Trace.add_ofNat_apply, Prove.add_add_ofNat]; rfl
  · show BinOp.apply .add .W64 (vs 2) (BitVec.ofNat 64 48) = _
    rw [v2, ProverX64V3Clmul.Trace.add_ofNat_apply, Prove.add_add_ofNat]; rfl
  · by_cases hin : 48 * j ≤ i ∧ i < 48 * j + 48
    · rw [ite_eq_left (show i < 48 * (j + 1) by omega)]
      have ww : ∀ o, xvW o ∈ (toXv A B).words → o + 8 ≤ 48 → ∀ t < 8, s1.data.dmem.get? (acc + BitVec.ofNat 64 (48 * j + o + t)) = some (b (48 * j + o + t) ^^^ a (48 * j + o + t)) := fun o ho h48 t ht ↦ by
        have := xor_word (d := st.data.dmem) (d' := s1.data.dmem) (p := acc + BitVec.ofNat 64 (48 * j + o)) (q := src + BitVec.ofNat 64 (48 * j + o)) (r := acc + BitVec.ofNat 64 (48 * j + o)) (f := fun t ↦ b (48 * j + o + t)) (g := fun t ↦ a (48 * j + o + t))
          (fun t ht ↦ by rw [Prove.add_add_ofNat, H.bytes _ (by omega), ite_eq_right (by omega)]) (fun t ht ↦ by rw [Prove.add_add_ofNat, hsr _ (by omega)]) (v := 0) (fun x y hx hy ↦ ?_) t ht
        · rwa [Prove.add_add_ofNat] at this
        · have h1 := W.words _ ho
          rw [← Prove.add_add_ofNat] at hx hy ⊢
          have ex : (Sym.load 1 o 8).eval (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (src + BitVec.ofNat 64 (48 * j), 48)] [2] vs 0) = BitVec.ofNat 64 x.toNat := ProverX64V3Clmul.Trace.eval_load (env := VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (src + BitVec.ofNat 64 (48 * j), 48)] [2] vs 0) (r := 1) hx
          have ey : (Sym.load 2 o 8).eval (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (src + BitVec.ofNat 64 (48 * j), 48)] [2] vs 0) = BitVec.ofNat 64 y.toNat := ProverX64V3Clmul.Trace.eval_load (env := VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (src + BitVec.ofNat 64 (48 * j), 48)] [2] vs 0) (r := 2) hy
          have e : (Sym.bin .xor .W64 (.load 1 o 8) (.load 2 o 8)).eval (VEnv st.data c.dc [(acc + BitVec.ofNat 64 (48 * j), 48), (src + BitVec.ofNat 64 (48 * j), 48)] [2] vs 0) = x ^^^ y := by
            show BinOp.apply .xor .W64 ((Sym.load 1 o 8).eval _) ((Sym.load 2 o 8).eval _) = _
            rw [ex, ey]
            simp [BinOp.apply, low_W64, ext_W64]
          rw [← e]
          exact h1
      have hd : ∀ o ∈ [0, 8, 16, 24, 32, 40], xvW o ∈ (toXv A B).words := fun o ho ↦ List.mem_map_of_mem (f := xvW) ho
      have ei : i = 48 * j + (i - 48 * j) / 8 * 8 + (i - 48 * j) % 8 := by omega
      rw [ei]
      exact ww _ (hd _ (by have : (i - 48 * j) / 8 < 6 := by omega
                           interval_cases (i - 48 * j) / 8 <;> simp)) (by omega) _ (Nat.mod_lt _ (by decide))
    · rw [(W.lst.keep _ ?_).1]
      · rw [H.bytes i hi]
        by_cases h : i < 48 * j
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
      · sorry

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn
