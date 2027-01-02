module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunVec
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.RunVec
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: one task's weight (x86-64)

`task_sum`: from `227` to `184`. RDX has the block's number `g`, R10 the number of blocks that the witness has, R8 the segment's part of the `eq` table. The weight of a block of the witness is its entry; the padding
block's is the sum of the entries from `g` on, eight at a time in six registers (`261`), then one at a time (`320`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The limb `t` of an element. -/
def lm (x : E) : Nat → BitVec 64
  | 0 => (lE x).c0
  | 1 => (lE x).c1
  | _ => (lE x).c2

/-- The entries `q`, ..., `q + n - 1` of `f`, added. -/
def sumF (f : Nat → E) (q n : Nat) : E := sumRange n fun j ↦ f (q + j)

/-- The registers that the tasks' loop keeps while it makes one weight. -/
def tkR : List Reg64 := [.rsi, .r15, .r13, .r11, .r12, .r14, .rbx, .rdi]

/-- The address of an element of an array: `b + 24 i`. -/
def elS (b i : Reg64) : Sym := .bin .add .W64 (.reg b) (.bin .mul .W64 (.bin .add .W64 (.reg i) (.bin .mul .W64 (.reg i) (.lit 2))) (.lit 8))

/-! ## The walks -/

def tsA : SState := withV [] (vS [24] [1] [(.rsp, .ptr 0 16)] [] [] [(elS .r8 .rdx, 1, 0)])
def nS : Sym := .bin .sub .W64 (.reg .r12) (.reg .rdx)
def tsDead : List (SBool × Bool) := [(.cmp .ult .W64 (.reg .r12) (.reg .rdx), true), (.or (.cmp .ult .W64 (.reg .r12) (.reg .rdx)) (.cmp .eq .W64 (.reg .r12) (.reg .rdx)), true), (.cmp .eq .W64 (.reg .r12) (.reg .rdx), true)]
def toE1 : To where
  stop := .at 184
  regs := same tkR
  conds := [(.not (.cmp .ult .W64 (.reg .rdx) (.reg .r10)), false)]
  more := nrm [(.r10, .load 1 16 8)] [(.mm0, [.load 1 0 8, .load 1 8 8])]
def toV : To where
  stop := .at 261
  regs := same tkR ++ [(.rax, nS), (.rdx, elS .r8 .rdx), (.r8, .bin .and .W64 nS (.lit 18446744073709551608)), (.r10, .lit 0)]
  conds := [(.not (.cmp .ult .W64 nS (.lit 8)), true), (.not (.cmp .ult .W64 (.reg .rdx) (.reg .r10)), true)]
  more := nrm [] [(.mm0, [.lit 0, .lit 0]), (.mm1, [.lit 0, .lit 0]), (.mm2, [.lit 0, .lit 0]), (.mm3, [.lit 0, .lit 0]), (.mm4, [.lit 0, .lit 0]), (.mm5, [.lit 0, .lit 0])]
def toS : To where
  stop := .at 320
  regs := same tkR ++ [(.rax, nS), (.rdx, elS .r8 .rdx), (.r8, .lit 0), (.r10, .lit 0)]
  conds := [(.not (.cmp .ult .W64 (.reg .rdx) (.reg .r10)), true)]
  more := nrm [] [(.mm0, [.lit 0, .lit 0])]

/-- The accumulators: lane `j` of register `t` is the variable `4 t + j`. -/
def acc : List (RegMm × List Sym) :=
  [(.mm0, [.var 0, .var 1, .var 2, .var 3]), (.mm1, [.var 4, .var 5, .var 6, .var 7]), (.mm2, [.var 8, .var 9, .var 10, .var 11]), (.mm3, [.var 12, .var 13, .var 14, .var 15]), (.mm4, [.var 16, .var 17, .var 18, .var 19]),
    (.mm5, [.var 20, .var 21, .var 22, .var 23])]
/-- A lane after a turn: limb `v / 8` of the turn's element `v % 8` added. -/
def xl (v : Nat) : Sym := .bin .xor .W64 (.load 1 (24 * (v % 8) + 8 * (v / 8)) 8) (.var v)
def acc' : List (RegMm × List Sym) :=
  [(.mm0, [xl 0, xl 1, xl 2, xl 3]), (.mm1, [xl 4, xl 5, xl 6, xl 7]), (.mm2, [xl 8, xl 9, xl 10, xl 11]), (.mm3, [xl 12, xl 13, xl 14, xl 15]), (.mm4, [xl 16, xl 17, xl 18, xl 19]), (.mm5, [xl 20, xl 21, xl 22, xl 23])]
def tsV : SState := withV acc (vS [192] [1] [(.rsp, .ptr 0 16)] [] [] [(elS .rdx .r10, 1, 0)])
def toV1 (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same (tkR ++ [.rax, .rdx, .r8]) ++ [(.r10, .bin .add .W64 (.lit 8) (.reg .r10))]
  conds := [(.not (.cmp .eq .W64 (.reg .r8) (.bin .add .W64 (.lit 8) (.reg .r10))), b)]
  more := nrm [] acc'

def xx (a b : Sym) : Sym := .bin .xor .W64 a b
/-- The eight lanes of a limb, added. -/
def x8 (o : Nat) : Sym := xx (xx (xx (.var (o + 4)) (.var o)) (xx (.var (o + 6)) (.var (o + 2)))) (xx (xx (.var (o + 5)) (.var (o + 1))) (xx (.var (o + 7)) (.var (o + 3))))
def tsR : SState := withV acc (vS [] [] [(.rsp, .ptr 0 16)] [] [] [])
def toR (j : Nat) (b : Bool) (rs : List (Reg64 × Sym)) : To where
  stop := .at j
  regs := same (tkR ++ [.rdx, .r8]) ++ rs
  conds := [(.cmp .eq .W64 (.reg .rax) (.reg .r8), b)]
  more := nrm [(.r10, x8 16)] [(.mm0, [x8 0, x8 8])]

def tsT : SState := withV [(.mm0, [.var 0, .var 1])] (vS [24] [1] [(.rsp, .ptr 0 16)] [] [] [(elS .rdx .r8, 1, 0)])
def toT (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same (tkR ++ [.rdx]) ++ [(.rax, .bin .sub .W64 (.reg .rax) (.lit 1)), (.r8, .bin .add .W64 (.reg .r8) (.lit 1)), (.r10, .bin .xor .W64 (.reg .r10) (.load 1 16 8))]
  conds := [(.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rax) (.lit 1)) (.lit 0)), b)]
  more := nrm [] [(.mm0, [.bin .xor .W64 (.var 0) (.load 1 0 8), .bin .xor .W64 (.var 1) (.load 1 8 8)])]

end

public section

sym_walk ktsA := run Rows.layerCode jumpTargets [184, 261, 320, 8177, 10440, 10441] 227 tsA
sym_walk ktsV := run Rows.layerCode jumpTargets [261, 300] 261 tsV
sym_walk ktsR := run Rows.layerCode jumpTargets [184, 320] 300 tsR
sym_walk ktsT := run Rows.layerCode jumpTargets [184, 320] 320 tsT

theorem oktsA : ∃ lv, run Rows.layerCode jumpTargets [184, 261, 320, 8177, 10440, 10441] 227 tsA = some lv ∧ lv.all (fun lf ↦ deadLf tsDead lf || [toE1, toV, toS].any (·.ok lf)) = true := ⟨_, ktsA, by heavy_decide⟩
theorem oktsV : ∃ lv, run Rows.layerCode jumpTargets [261, 300] 261 tsV = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toV1 261 true, toV1 300 false].any (·.ok lf)) = true := ⟨_, ktsV, by heavy_decide⟩
theorem oktsR : ∃ lv, run Rows.layerCode jumpTargets [184, 320] 300 tsR = some lv ∧
    lv.all (fun lf ↦ deadLf [] lf || [toR 184 true [], toR 320 false [(.rax, .bin .sub .W64 (.reg .rax) (.reg .r8))]].any (·.ok lf)) = true := ⟨_, ktsR, by heavy_decide⟩
theorem oktsT : ∃ lv, run Rows.layerCode jumpTargets [184, 320] 320 tsT = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toT 320 true, toT 184 false].any (·.ok lf)) = true := ⟨_, ktsT, by heavy_decide⟩

/-! ## The sums -/

theorem lm_add (x y : E) (t : Nat) : lm (x + y) t = lm x t ^^^ lm y t := by
  unfold lm
  rw [ofE_add]
  split <;> rfl

theorem lm_zero (t : Nat) : lm 0 t = 0 := by unfold lm; split <;> rfl

theorem sumF_zero (f : Nat → E) (q : Nat) : sumF f q 0 = 0 := by simp [sumF, sumRange]

theorem sumF_succ (f : Nat → E) (q n : Nat) : sumF f q (n + 1) = sumF f q n + f (q + n) := by unfold sumF sumRange; rw [Nat.fold_succ]

/-- Eight words added. -/
def xo (a : Nat → BitVec 64) (o : Nat) : BitVec 64 := a (o + 4) ^^^ a o ^^^ (a (o + 6) ^^^ a (o + 2)) ^^^ (a (o + 5) ^^^ a (o + 1) ^^^ (a (o + 7) ^^^ a (o + 3)))

/-- The accumulators after a turn. -/
def turn (f : Nat → E) (q : Nat) (a : Nat → BitVec 64) (v : Nat) : BitVec 64 := lm (f (q + v % 8)) (v / 8) ^^^ a v

theorem xo_turn (f : Nat → E) (q n : Nat) (a : Nat → BitVec 64) {t : Nat} (h : xo a (8 * t) = lm (sumF f q n) t) : xo (turn f (q + n) a) (8 * t) = lm (sumF f q (n + 8)) t := by
  rw [show n + 8 = n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
  simp only [sumF_succ, lm_add]
  rw [← h]
  unfold xo turn
  have e : ∀ j < 8, (8 * t + j) % 8 = j ∧ (8 * t + j) / 8 = t := fun j hj ↦ by omega
  rw [(e 4 (by decide)).1, (e 4 (by decide)).2, (e 6 (by decide)).1, (e 6 (by decide)).2, (e 2 (by decide)).1, (e 2 (by decide)).2, (e 5 (by decide)).1, (e 5 (by decide)).2, (e 1 (by decide)).1, (e 1 (by decide)).2,
    (e 7 (by decide)).1, (e 7 (by decide)).2, (e 3 (by decide)).1, (e 3 (by decide)).2, show 8 * t % 8 = 0 by omega, show 8 * t / 8 = t by omega]
  simp only [Nat.add_zero, Nat.add_assoc]
  ac_rfl

theorem lanes_zero {x : BitVec 512} (h : Lanes x [0, 0]) : Lanes x [0, 0, 0, 0] := fun j hj ↦ (h j hj).trans (by rcases j with _ | _ | _ | _ | j <;> rfl)

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st s : MachineState}

/-- **A weight is made**: at `184`, the element `x` in `xmm0` and R10. -/
structure At184 (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (s : MachineState) (x : E) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc 184 st
  ke : Ke c tkR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st
  lo : Lanes (st.data.zmms.get512 .mm0) [lm x 0, lm x 1]
  hi : reg st.data .r10 = lm x 2

omit [Host] in
/-- A limb of an element of the table, by its place from the element `i`. -/
theorem ld_limb {d : DataMem} {p : BitVec 64} {N : Nat} {f : Nat → E} (h : EsF d p N f) {i j t : Nat} (hi : i + j < N) (ht : t < 3) :
    WordAt d (p + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (24 * j + 8 * t)) 8 (lm (f (i + j)) t).toNat := by
  have h3 := (h _ hi).at3
  rw [Prove.add_add_ofNat, show 24 * i + (24 * j + 8 * t) = 24 * (i + j) + 8 * t by omega, ← Prove.add_add_ofNat]
  match t, ht with
  | 0, _ => exact h3.1
  | 1, _ => exact h3.2.1
  | 2, _ => exact h3.2.2

omit [Host] in
theorem elS_eval [Kraken.Labels] {m : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} {b i : Reg64} {p : BitVec 64} {u v : Nat} (h1 : reg m b = p + BitVec.ofNat 64 u)
    (h2 : reg m i = BitVec.ofNat 64 v) : (elS b i).eval (VEnv m c.dc rs ro vs ret) = p + BitVec.ofNat 64 (u + 24 * v) := by
  unfold elS
  ev [h1, h2]
  congr 2
  omega

variable {p : BitVec 64} {sz N q n : Nat} {f : Nat → E}

/-- **The last entries**, one a turn. -/
theorem sum_tail (hp : Placed Rows.layerCode k) (he : LEntry c) {is : Nat} (Hs : AtL k c lines bl sp' pf' pv σc is s) (hb : (p, sz) ∈ bl) (hsz : 24 * N ≤ sz) (hE : EsF s.data.dmem p N f) (hN : N < 2 ^ 59) (hq : q + n ≤ N) :
    ∀ m i, m + 1 + i = n → ∀ st, AtL k c lines bl sp' pf' pv σc 320 st → Ke c tkR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st → reg st.data .rdx = p + BitVec.ofNat 64 (24 * q) →
      reg st.data .r8 = BitVec.ofNat 64 i → reg st.data .rax = BitVec.ofNat 64 (m + 1) → Lanes (st.data.zmms.get512 .mm0) [lm (sumF f q i) 0, lm (sumF f q i) 1] → reg st.data .r10 = lm (sumF f q i) 2 →
      Eventually (step1 Host.exe) (At184 k c lines bl sp' pf' pv σc s (sumF f q n)) st := by
  intro m
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro i hi st H K rdx r8 rax lo hi2
    have hEt := hE.same (K.blk he Hs.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) hb hsz
    have hR := H.run.block_reg he hb
    have w : ∀ t < 3, WordAt st.data.dmem (p + BitVec.ofNat 64 (24 * (q + i)) + BitVec.ofNat 64 (8 * t)) 8 (lm (f (q + i)) t).toNat := fun t ht ↦ by
      have := ld_limb hEt (i := q + i) (j := 0) (by omega) ht
      rwa [show 24 * 0 + 8 * t = 8 * t by omega] at this
    refine H.goR hp he [(p + BitVec.ofNat 64 (24 * (q + i)), 24)] (vals [lm (sumF f q i) 0, lm (sumF f q i) 1]) oktsT ⟨rfl, trivial⟩ rfl rfl ⟨hR.sub (by decide) (by omega), trivial⟩ trivial trivial
      ⟨(elS_eval rdx r8).trans ?_, trivial⟩ ⟨lo, trivial⟩ trivial ?_
    · show _ = p + BitVec.ofNat 64 (24 * (q + i)) + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      congr 2
      omega
    have key : ∀ j b st', AtL k c lines bl sp' pf' pv σc j st' → Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc [(p + BitVec.ofNat 64 (24 * (q + i)), 24)] [1] (vals [lm (sumF f q i) 0, lm (sumF f q i) 1])) (toT j b) st st' →
        Ke c tkR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st' ∧ reg st'.data .rdx = p + BitVec.ofNat 64 (24 * q) ∧ reg st'.data .r8 = BitVec.ofNat 64 (i + 1) ∧
          Lanes (st'.data.zmms.get512 .mm0) [lm (sumF f q (i + 1)) 0, lm (sumF f q (i + 1)) 1] ∧ reg st'.data .r10 = lm (sumF f q (i + 1)) 2 := fun j b st' H' W ↦ by
      refine ⟨K.tf (W.kf (by simp [toT, same, tkR])), W.sam rdx (by simp [toT, same, tkR]), W.reg (v := .bin .add .W64 (.reg .r8) (.lit 1)) (by simp [toT]) (by ev [r8]), ?_, ?_⟩
      · have := W.lanes (T := toT j b) (rg := []) rfl (List.mem_singleton_self _)
        simp only [List.map_cons, List.map_nil, ev_bin, ev_loadE, ev_var, env_var, xor_ap] at this
        rw [load_ap rfl (w 0 (by decide)), load_ap rfl (w 1 (by decide))] at this
        rw [sumF_succ, lm_add, lm_add]
        exact this
      · refine W.reg (v := .bin .xor .W64 (.reg .r10) (.load 1 16 8)) (by simp [toT]) ?_
        rw [ev_bin, xor_ap, ev_loadE, load_ap rfl (w 2 (by decide)), sumF_succ, lm_add]
        exact congrArg (· ^^^ _) hi2
  · refine ⟨fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · have := W.conds _ (List.mem_singleton_self _)
      ev [rax] at this
      simp at this
    · obtain ⟨k1, -, -, k4, k5⟩ := key _ _ st' H' W
      obtain rfl : i + 1 = n := by omega
      exact .done _ ⟨H', k1, k4, k5⟩
  · refine ⟨fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · obtain ⟨k1, k2, k3, k4, k5⟩ := key _ _ st' H' W
      exact ih (i + 1) (by omega) st' H' k1 k2 k3 (W.reg (v := .bin .sub .W64 (.reg .rax) (.lit 1)) (by simp [toT]) (by ev [rax]; rfl)) k4 k5
    · have := W.conds _ (List.mem_singleton_self _)
      ev [rax] at this
      simp at this

/-- **The entries eight a turn**, from the accumulators `a`, to the rest. -/
theorem sum_vec (hp : Placed Rows.layerCode k) (he : LEntry c) {is : Nat} (Hs : AtL k c lines bl sp' pf' pv σc is s) (hb : (p, sz) ∈ bl) (hsz : 24 * N ≤ sz) (hE : EsF s.data.dmem p N f) (hN : N < 2 ^ 59) (hq : q + n ≤ N) :
    ∀ m i, 8 * (m + 1) + i = n / 8 * 8 → ∀ a st, AtL k c lines bl sp' pf' pv σc 261 st → Ke c tkR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st → reg st.data .rdx = p + BitVec.ofNat 64 (24 * q) →
      reg st.data .r8 = BitVec.ofNat 64 (n / 8 * 8) → reg st.data .rax = BitVec.ofNat 64 n → reg st.data .r10 = BitVec.ofNat 64 i →
      AllOf (fun e ↦ Lanes (st.data.zmms.get512 e.1) (e.2.map (·.eval (VEnv st.data c.dc [(p + BitVec.ofNat 64 (24 * (q + i)), 192)] [1] a)))) acc → (∀ t < 3, xo a (8 * t) = lm (sumF f q i) t) →
      Eventually (step1 Host.exe) (At184 k c lines bl sp' pf' pv σc s (sumF f q n)) st := by
  intro m
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro i hi a st H K rdx r8 rax r10 ha hx
    have hEt := hE.same (K.blk he Hs.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) hb hsz
    have hR := H.run.block_reg he hb
    have w : ∀ v < 24, (xl v).eval (VEnv st.data c.dc [(p + BitVec.ofNat 64 (24 * (q + i)), 192)] [1] a) = turn f (q + i) a v := fun v hv ↦ by
      unfold xl turn
      rw [ev_bin, xor_ap, ev_loadE, load_ap rfl (ld_limb hEt (i := q + i) (j := v % 8) (by omega) (by omega))]
      rfl
    refine H.goR hp he [(p + BitVec.ofNat 64 (24 * (q + i)), 192)] a oktsV ⟨rfl, trivial⟩ rfl rfl ⟨hR.sub (by decide) (by omega), trivial⟩ trivial trivial ⟨(elS_eval rdx r10).trans ?_, trivial⟩ ha trivial ?_
    · show _ = p + BitVec.ofNat 64 (24 * (q + i)) + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      congr 2
      omega
    have key : ∀ j b st', AtL k c lines bl sp' pf' pv σc j st' → Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc [(p + BitVec.ofNat 64 (24 * (q + i)), 192)] [1] a) (toV1 j b) st st' →
        Ke c tkR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st' ∧ reg st'.data .rdx = p + BitVec.ofNat 64 (24 * q) ∧ reg st'.data .r8 = BitVec.ofNat 64 (n / 8 * 8) ∧ reg st'.data .rax = BitVec.ofNat 64 n ∧
          reg st'.data .r10 = BitVec.ofNat 64 (i + 8) ∧ ∀ rs ro, AllOf (fun e ↦ Lanes (st'.data.zmms.get512 e.1) (e.2.map (·.eval (VEnv st'.data c.dc rs ro (turn f (q + i) a))))) acc := fun j b st' H' W ↦ by
      refine ⟨K.tf (W.kf (by simp [toV1, same, tkR])), W.sam rdx (by simp [toV1, same, tkR]), W.sam r8 (by simp [toV1, same, tkR]), W.sam rax (by simp [toV1, same, tkR]),
        W.reg (v := .bin .add .W64 (.lit 8) (.reg .r10)) (by simp [toV1]) (by ev [r10]; rw [Nat.add_comm]), fun rs ro ↦ ?_⟩
      have l := fun e (h : e ∈ acc') ↦ W.lanes (T := toV1 j b) (rg := []) rfl h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
      · have := l (.mm0, _) (by unfold acc'; exact List.mem_cons_self ..)
        simp only [List.map_cons, List.map_nil, w 0 (by decide), w 1 (by decide), w 2 (by decide), w 3 (by decide)] at this
        exact this
      · have := l (.mm1, [xl 4, xl 5, xl 6, xl 7]) (by simp [acc'])
        simp only [List.map_cons, List.map_nil, w 4 (by decide), w 5 (by decide), w 6 (by decide), w 7 (by decide)] at this
        exact this
      · have := l (.mm2, [xl 8, xl 9, xl 10, xl 11]) (by simp [acc'])
        simp only [List.map_cons, List.map_nil, w 8 (by decide), w 9 (by decide), w 10 (by decide), w 11 (by decide)] at this
        exact this
      · have := l (.mm3, [xl 12, xl 13, xl 14, xl 15]) (by simp [acc'])
        simp only [List.map_cons, List.map_nil, w 12 (by decide), w 13 (by decide), w 14 (by decide), w 15 (by decide)] at this
        exact this
      · have := l (.mm4, [xl 16, xl 17, xl 18, xl 19]) (by simp [acc'])
        simp only [List.map_cons, List.map_nil, w 16 (by decide), w 17 (by decide), w 18 (by decide), w 19 (by decide)] at this
        exact this
      · have := l (.mm5, [xl 20, xl 21, xl 22, xl 23]) (by simp [acc'])
        simp only [List.map_cons, List.map_nil, w 20 (by decide), w 21 (by decide), w 22 (by decide), w 23 (by decide)] at this
        exact this
    have hx' : ∀ t < 3, xo (turn f (q + i) a) (8 * t) = lm (sumF f q (i + 8)) t := fun t ht ↦ xo_turn f q i a (hx t ht)
  · refine ⟨fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · have := W.conds _ (List.mem_singleton_self _)
      ev [r8, r10] at this
      simp at this
      omega
    · obtain ⟨k1, k2, k3, k4, -, k6⟩ := key _ _ st' H' W
      have hi8 : i + 8 = n / 8 * 8 := by omega
      rw [hi8] at hx'
      refine H'.goR hp he [] (turn f (q + i) a) oktsR trivial rfl rfl trivial trivial trivial trivial (k6 [] []) trivial ?_
      have fin : ∀ j b rs st2, AtL k c lines bl sp' pf' pv σc j st2 → Went k c lines bl sp' pf' pv σc (VEnv st'.data c.dc [] [] (turn f (q + i) a)) (toR j b rs) st' st2 →
          Ke c tkR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st2 ∧ reg st2.data .rdx = p + BitVec.ofNat 64 (24 * q) ∧ reg st2.data .r8 = BitVec.ofNat 64 (n / 8 * 8) ∧
            Lanes (st2.data.zmms.get512 .mm0) [lm (sumF f q (n / 8 * 8)) 0, lm (sumF f q (n / 8 * 8)) 1] ∧ reg st2.data .r10 = lm (sumF f q (n / 8 * 8)) 2 := fun j b rs st2 H2 W2 ↦ by
        refine ⟨k1.tf (W2.kf (by simp [toR, same, tkR])), W2.sam k2 (by simp [toR, same, tkR]), W2.sam k3 (by simp [toR, same, tkR]), ?_, ?_⟩
        · have := W2.lanes (T := toR j b rs) rfl (List.mem_singleton_self _)
          simp only [List.map_cons, List.map_nil, x8, xx, ev_bin, ev_var, env_var, xor_ap] at this
          rw [← hx' 0 (by decide), ← hx' 1 (by decide)]
          exact this
        · have := W2.nreg (T := toR j b rs) rfl (List.mem_singleton_self _)
          simp only [x8, xx, ev_bin, ev_var, env_var, xor_ap] at this
          rw [← hx' 2 (by decide)]
          exact this
      refine ⟨fun st2 H2 W2 ↦ ?_, fun st2 H2 W2 ↦ ?_, trivial⟩
      · have := W2.conds _ (List.mem_singleton_self _)
        ev [k3, k4] at this
        have e : n / 8 * 8 = n := (of_decide_eq_true this).symm
        obtain ⟨g1, -, -, g4, g5⟩ := fin _ _ _ st2 H2 W2
        rw [e] at g4 g5
        exact .done _ ⟨H2, g1, g4, g5⟩
      · have := W2.conds _ (List.mem_singleton_self _)
        ev [k3, k4] at this
        have e : n ≠ n / 8 * 8 := of_decide_eq_false this
        obtain ⟨g1, g2, g3, g4, g5⟩ := fin _ _ _ st2 H2 W2
        exact sum_tail hp he Hs hb hsz hE hN hq (n - n / 8 * 8 - 1) (n / 8 * 8) (by omega) st2 H2 g1 g2 g3
          (W2.reg (v := .bin .sub .W64 (.reg .rax) (.reg .r8)) (by simp [toR]) (by ev [k3, k4]; congr 1; omega)) g4 g5
  · refine ⟨fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
    · obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key _ _ st' H' W
      exact ih (i + 8) (by omega) _ st' H' k1 k2 k3 k4 k5 (k6 _ _) hx'
    · have := W.conds _ (List.mem_singleton_self _)
      ev [r8, r10] at this
      simp at this
      omega

/-- **The weight of the block `g`**, from the segment's part of the table, which starts at the entry `u`: its entry, or for the padding block the sum of the entries of the blocks from it on. -/
theorem task_sum (hp : Placed Rows.layerCode k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc 227 s) (hb : (p, sz) ∈ bl) (hsz : 24 * N ≤ sz) (hE : EsF s.data.dmem p N f) (hN : N < 2 ^ 59) {u g nb w : Nat} (hg : g < nb)
    (hu : u + nb ≤ N) (hw : w ≤ nb) (r8 : reg s.data .r8 = p + BitVec.ofNat 64 (24 * u)) (rdx : reg s.data .rdx = BitVec.ofNat 64 g) (r12 : reg s.data .r12 = BitVec.ofNat 64 nb) (r10 : reg s.data .r10 = BitVec.ofNat 64 w) :
    Eventually (step1 Host.exe) (At184 k c lines bl sp' pf' pv σc s (if g < w then f (u + g) else sumF f (u + g) (nb - g))) s := by
  have hR := H.run.block_reg he hb
  have w0 : ∀ t < 3, WordAt s.data.dmem (p + BitVec.ofNat 64 (24 * (u + g)) + BitVec.ofNat 64 (8 * t)) 8 (lm (f (u + g)) t).toNat := fun t ht ↦ by
    have := ld_limb hE (i := u + g) (j := 0) (by omega) ht
    rwa [show 24 * 0 + 8 * t = 8 * t by omega] at this
  have K0 := Ke.refl he H tkR
  refine H.goR hp he [(p + BitVec.ofNat 64 (24 * (u + g)), 24)] (fun _ ↦ 0) oktsA ⟨rfl, trivial⟩ rfl rfl ⟨hR.sub (by decide) (by omega), trivial⟩ trivial trivial ⟨(elS_eval r8 rdx).trans ?_, trivial⟩ trivial ?_ ?_
  · show _ = p + BitVec.ofNat 64 (24 * (u + g)) + BitVec.ofInt 64 0
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    congr 2
    omega
  · refine ⟨?_, ?_, ?_, trivial⟩ <;> dsimp only
    · ev [r12, rdx]; simp; omega
    · ev [r12, rdx]; simp; omega
    · ev [r12, rdx]; simp; omega
  have hn : nS.eval (VEnv s.data c.dc [(p + BitVec.ofNat 64 (24 * (u + g)), 24)] [1] fun _ ↦ 0) = BitVec.ofNat 64 (nb - g) := by unfold nS; ev [r12, rdx]
  have hr : (elS .r8 .rdx).eval (VEnv s.data c.dc [(p + BitVec.ofNat 64 (24 * (u + g)), 24)] [1] fun _ ↦ 0) = p + BitVec.ofNat 64 (24 * (u + g)) := (elS_eval r8 rdx).trans (by congr 2; omega)
  refine ⟨fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, fun st' H' W ↦ ?_, trivial⟩
  · have hc := W.conds _ (List.mem_singleton_self _)
    ev [r10, rdx] at hc
    rw [ite_eq_left (by simpa using hc)]
    refine .done _ ⟨H', K0.tf (W.kf (by simp [toE1, same, tkR])), ?_, ?_⟩
    · have := W.lanes (T := toE1) rfl (List.mem_singleton_self _)
      simp only [List.map_cons, List.map_nil, ev_loadE] at this
      rw [load_ap rfl (w0 0 (by decide)), load_ap rfl (w0 1 (by decide))] at this
      exact this
    · have := W.nreg (T := toE1) rfl (List.mem_singleton_self _)
      rw [ev_loadE, load_ap rfl (w0 2 (by decide))] at this
      exact this
  · have hc := W.conds (.not (.cmp .ult .W64 (.reg .rdx) (.reg .r10)), true) (by simp [toV])
    have hc8 := W.conds (.not (.cmp .ult .W64 nS (.lit 8)), true) (by simp [toV])
    ev [r10, rdx] at hc
    ev [hn] at hc8
    rw [ite_eq_right (by simpa using hc)]
    have h8 : 8 ≤ nb - g := by simpa using hc8
    have l := fun e h ↦ W.lanes (T := toV) (rg := []) rfl (r := e) (ls := [.lit 0, .lit 0]) h
    refine sum_vec hp he H hb hsz hE hN (by omega) ((nb - g) / 8 - 1) 0 (by omega) (fun _ ↦ 0) st' H' (K0.tf (W.kf (by simp [toV, same, tkR]))) ((W.reg (by simp [toV]) rfl).trans hr) (W.reg (v := .bin .and .W64 nS (.lit 18446744073709551608)) (by simp [toV]) (by ev [hn]))
      ((W.reg (by simp [toV]) rfl).trans hn) (W.reg (v := .lit 0) (by simp [toV]) rfl)
      ⟨lanes_zero (l _ (by simp)), lanes_zero (l _ (by simp)), lanes_zero (l _ (by simp)), lanes_zero (l _ (by simp)), lanes_zero (l _ (by simp)), lanes_zero (l _ (by simp)), trivial⟩ fun t _ ↦ ?_
    rw [sumF_zero, lm_zero]
    simp [xo]
  · have hc := W.conds (.not (.cmp .ult .W64 (.reg .rdx) (.reg .r10)), true) (by simp [toS])
    ev [r10, rdx] at hc
    rw [ite_eq_right (by simpa using hc)]
    refine sum_tail hp he H hb hsz hE hN (by omega) (nb - g - 1) 0 (by omega) st' H' (K0.tf (W.kf (by simp [toS, same, tkR]))) ((W.reg (by simp [toS]) rfl).trans hr) (W.reg (v := .lit 0) (by simp [toS]) rfl)
      ((W.reg (by simp [toS]) rfl).trans (hn.trans (by congr 1; omega))) ?_ ?_
    · have := W.lanes (T := toS) (rg := []) rfl (List.mem_singleton_self _)
      rw [sumF_zero, lm_zero, lm_zero]
      exact this
    · rw [sumF_zero, lm_zero]
      exact W.reg (v := .lit 0) (by simp [toS]) rfl

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.task_sum
