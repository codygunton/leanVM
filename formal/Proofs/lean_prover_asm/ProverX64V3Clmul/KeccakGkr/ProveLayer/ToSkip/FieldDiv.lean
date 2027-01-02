module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Field
import ProverAsm.Heavy

/-!
# `prove_layer` divides for the field's constant (x86-64)

`div_run`: the long division of `x^384` by the modulus, a bit at a time, from `1993` to `2016`: Barrett's constant at `5312(%rsp)`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Protocol.Compile

set_option Elab.async false

public section

/-! ## The words of a step -/

theorem shl_cnt : ∀ r < 64, shiftCount .W64 (BitVec.ofNat 64 r) = r := by decide +kernel
theorem shr_cnt : ∀ r < 64, r ≠ 0 → shiftCount .W64 (BitVec.ofNat 64 (256 - r)) = 64 - r := by decide +kernel

theorem shl_ap (x : BitVec 64) {r : Nat} (hr : r < 64) : BinOp.apply .shl .W64 x (BitVec.ofNat 64 r) = x <<< r := by
  simp only [BinOp.apply, low_W64, ext_W64, shl_cnt r hr]
theorem shr_ap (x : BitVec 64) {r : Nat} (hr : r < 64) (h0 : r ≠ 0) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 (256 - r)) = x >>> (64 - r) := by
  simp only [BinOp.apply, low_W64, ext_W64, shr_cnt r hr h0]
  rfl
theorem or_ap (x y : BitVec 64) : BinOp.apply .or .W64 x y = x ||| y := by simp only [BinOp.apply, low_W64, ext_W64]

theorem shW_zero (f : Nat → BitVec 64) (j : Nat) : shW f 0 j = f j := by
  cases j with
  | zero => exact BitVec.shiftLeft_zero _
  | succ j => rw [shW, BitVec.shiftLeft_zero, BitVec.ushiftRight_eq_zero (by omega), BitVec.xor_zero]

section
variable [Kraken.Labels] {env : Env} {D M b : Nat}

/-- **The words that a step writes.** -/
theorem dv_word (hb : 192 ≤ b) (hb' : b < 385) (hl : ∀ n < 7, (lS (11472 + 8 * n)).eval env = wOf D n) (h0 : env.regs .r14 = wOf M 0) (h1 : env.regs .r12 = wOf M 1) (h2 : env.regs .rbx = wOf M 2) (h3 : wOf M 3 = 0) :
    ∀ j < 4, ∃ v, (11472 + 8 * (b / 64 - 3 + j), v) ∈ dvW b ∧ v.eval env = wOf (D ^^^ 1 <<< b ^^^ M <<< (b - 192)) (b / 64 - 3 + j) := by
  intro j hj
  have hr : b % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [wOf_step D M hb, ite_eq_right (c := b / 64 - 3 + j < b / 64 - 3) (by omega), show b / 64 - 3 + j - (b / 64 - 3) = j by omega]
  have hL := hl (b / 64 - 3 + j) (by omega)
  have e3 : ∀ j < 3, (if b / 64 - 3 + j = b / 64 then BitVec.ofNat 64 (2 ^ (b % 64)) else 0) = 0#64 := fun j hj ↦ ite_eq_right (by omega)
  by_cases hz : b % 64 = 0
  · unfold dvW
    dsimp only
    rw [ite_eq_left hz]
    have sh := shW_zero (wOf M)
    rw [← hz] at sh
    match j, hj with
    | 0, _ => exact ⟨_, .head _, by rw [e3 0 (by decide), sh, xS, ev_bin, xor_ap, hL, ev_reg, h0, BitVec.xor_zero, BitVec.xor_comm]⟩
    | 1, _ => exact ⟨_, .tail _ (.head _), by rw [e3 1 (by decide), sh, xS, ev_bin, xor_ap, hL, ev_reg, h1, BitVec.xor_zero, BitVec.xor_comm]⟩
    | 2, _ => exact ⟨_, .tail _ (.tail _ (.head _)), by rw [e3 2 (by decide), sh, xS, ev_bin, xor_ap, hL, ev_reg, h2, BitVec.xor_zero]⟩
    | 3, _ => exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by rw [ite_eq_left (by omega), sh, h3, xS, ev_bin, xor_ap, hL, ev_lit]; exact (BitVec.xor_comm ..).trans (BitVec.xor_zero).symm⟩
  · unfold dvW
    dsimp only
    rw [ite_eq_right hz]
    match j, hj with
    | 0, _ => exact ⟨_, .head _, by rw [e3 0 (by decide), xS, ev_bin, xor_ap, hL, shL, ev_bin, ev_reg, ev_lit, shl_ap _ hr, h0, BitVec.xor_zero, BitVec.xor_comm, shW]⟩
    | 1, _ => exact ⟨_, .tail _ (.head _), by rw [e3 1 (by decide), xS, ev_bin, xor_ap, hL, xS, ev_bin, xor_ap, shL, shR, ev_bin, ev_bin, ev_reg, ev_reg, ev_lit, ev_lit, shl_ap _ hr, shr_ap _ hr hz, h0, h1, BitVec.xor_zero, BitVec.xor_comm, shW]⟩
    | 2, _ => exact ⟨_, .tail _ (.tail _ (.head _)), by rw [e3 2 (by decide), xS, ev_bin, xor_ap, hL, xS, ev_bin, xor_ap, shL, shR, ev_bin, ev_bin, ev_reg, ev_reg, ev_lit, ev_lit, shl_ap _ hr, shr_ap _ hr hz, h1, h2, BitVec.xor_zero, BitVec.xor_comm, shW]⟩
    | 3, _ => exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by rw [ite_eq_left (by omega), xS, ev_bin, xor_ap, xS, ev_bin, xor_ap, hL, shR, ev_bin, ev_reg, ev_lit, ev_lit, shr_ap _ hr hz, h2, shW, h3, show (0 : BitVec 64) <<< (b % 64) = 0#64 from BitVec.zero_shiftLeft _, BitVec.zero_xor]; ac_rfl⟩

omit [Kraken.Labels] in
/-- The other words stay. -/
theorem dv_other (hb : 192 ≤ b) (hM : ∀ j, 3 ≤ j → wOf M j = 0) {n : Nat} (h : n < b / 64 - 3 ∨ b / 64 < n) : wOf (D ^^^ 1 <<< b ^^^ M <<< (b - 192)) n = wOf D n := by
  rw [wOf_step D M hb, ite_eq_right (by omega)]
  split
  · exact BitVec.xor_zero.trans BitVec.xor_zero
  · obtain ⟨j, hj⟩ : ∃ j, n - (b / 64 - 3) = j + 4 := ⟨n - (b / 64 - 3) - 4, by omega⟩
    rw [hj, shW, hM _ (by omega), hM _ (by omega)]
    simp

end

/-! ## The run -/

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {s st : MachineState} {M n : Nat} {D : Nat × Nat}

/-- **The division before bit `b - 1`**: the dividend and the quotient so far, `D`, in the frame; the modulus in three registers. -/
structure DvAt (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (M : Nat) (s : MachineState) (j b : Nat) (D : Nat × Nat) (st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc j st
  ke : Ke c [.rbx, .r12, .r13, .r14, .r15] [(0, 16), (5328, 5352), (11472, 11528)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st
  rcx : reg st.data .rcx = BitVec.ofNat 64 b
  rax : reg st.data .rax = 1#64
  r14 : reg st.data .r14 = wOf M 0
  r12 : reg st.data .r12 = wOf M 1
  rbx : reg st.data .rbx = wOf M 2
  v0 : XmmAt st.data .mm0 (wOf M 0) (wOf M 1)
  rem : Arr 8 st.data.dmem (c.l + BitVec.ofNat 64 11472) 7 fun n ↦ (wOf D.1 n).toNat
  quo : Arr 8 st.data.dmem (c.l + BitVec.ofNat 64 5328) 3 fun n ↦ (wOf D.2 n).toNat

theorem dv_step (hp : Placed Rows.layerCode k) (he : LEntry c) (hM : ∀ j, 3 ≤ j → wOf M j = 0) (hn : n < 193) (P : DvAt k c lines bl sp' pf' pv σc M s 1993 (192 + n + 1) D st) :
    Eventually (step1 Host.exe) (DvAt k c lines bl sp' pf' pv σc M s (if n = 0 then 2016 else 1993) (192 + n) (divStep M D (192 + n))) st := by
  have hw := walkOk.ex (List.all_eq_true.mp okdv n (List.mem_range.mpr hn))
  have hs : (if 192 + n = 192 then 2016 else 1993) = if n = 0 then 2016 else 1993 := by split <;> split <;> omega
  have ld : ∀ {o : Nat} {y : BitVec 64}, WordAt st.data.dmem (c.l + BitVec.ofNat 64 o) 8 y.toNat → (lS o).eval (VEnv st.data c.dc [] [] fun _ ↦ 0) = y := fun {o y} h ↦ load_ap (b := c.l) (sz := 74480) rfl h
  have hl : ∀ i < 7, (lS (11472 + 8 * i)).eval (VEnv st.data c.dc [] [] fun _ ↦ 0) = wOf D.1 i := fun i hi ↦ ld (by rw [← Prove.add_add_ofNat]; exact P.rem i hi)
  have cnd : ∀ v, (dvC (192 + n)).eval (VEnv st.data c.dc [] [] fun _ ↦ 0) = v → D.1.testBit (192 + n) = !v := fun v h ↦ by
    rw [← h, dvC, ev_not, ev_cmp, hl _ (by omega), ev_lit, bit_ap _ (by omega), wOf_bit _ _ (by omega), Bool.not_not]
    exact congrArg _ (by omega)
  have sv : ∀ {T : To} {st' : MachineState}, Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc [] [] fun _ ↦ 0) T st st' → T.regs = (dvG (192 + n) true).regs → T.more = (dvG (192 + n) true).more →
      (∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], (r, Sym.reg r) ∈ T.regs) ∧ reg st'.data .rcx = BitVec.ofNat 64 (192 + n) ∧ reg st'.data .rax = 1#64 ∧ reg st'.data .r14 = wOf M 0 ∧ reg st'.data .r12 = wOf M 1 ∧ reg st'.data .rbx = wOf M 2 ∧ XmmAt st'.data .mm0 (wOf M 0) (wOf M 1) := by
    intro T st' W e1 e2
    have l0 := W.lanes (rg := []) (vr := [(.mm0, [.reg .r14, .reg .r12])]) e2 (r := .mm0) (ls := [.reg .r14, .reg .r12]) (List.mem_singleton_self _)
    have v14 : (Sym.reg .r14).eval (VEnv st.data c.dc [] [] fun _ ↦ 0) = wOf M 0 := P.r14
    have v12 : (Sym.reg .r12).eval (VEnv st.data c.dc [] [] fun _ ↦ 0) = wOf M 1 := P.r12
    rw [List.map_cons, List.map_cons, v14, v12] at l0
    exact ⟨by rw [e1]; simp [dvG, same], W.reg (v := .lit (192 + n)) (by rw [e1]; simp [dvG]) rfl, W.reg (v := .lit 1) (by rw [e1]; simp [dvG]) rfl, W.reg (v := .reg .r14) (by rw [e1]; simp [dvG, same]) P.r14, W.reg (v := .reg .r12) (by rw [e1]; simp [dvG, same]) P.r12,
      W.reg (v := .reg .rbx) (by rw [e1]; simp [dvG, same]) P.rbx, l0⟩
  refine P.at_.goW hp he [] (fun _ ↦ 0) (known := [(.rcx, .lit (192 + n + 1)), (.rax, .lit 1)]) hw trivial (by simp only [dvTs, dvT, dvG, List.all_cons, List.all_nil, Bool.and_true, To.body, decide_true]) trivial (fun _ _ _ _ h ↦ by cases h)
    ⟨P.rcx, P.rax, trivial⟩ trivial trivial ⟨?_, trivial⟩ trivial trivial ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun st1 H1 W1 ↦ .done _ ?_, fun st1 H1 W1 ↦ .done _ ?_, trivial⟩
  · have v14 : (Sym.reg .r14).eval (VEnv st.data c.dc [] [] fun _ ↦ 0) = wOf M 0 := P.r14
    have v12 : (Sym.reg .r12).eval (VEnv st.data c.dc [] [] fun _ ↦ 0) = wOf M 1 := P.r12
    dsimp only
    rw [List.map_cons, List.map_cons, v14, v12]
    exact P.v0
  · -- the bit is clear
    have hb := cnd _ (W1.conds (dvC (192 + n), true) (by simp [dvG]))
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := sv W1 rfl rfl
    have e : divStep M D (192 + n) = D := by unfold divStep; rw [hb]; rfl
    have K := W1.kf q1
    rw [e, ← hs]
    exact ⟨H1, P.ke.tt (K.mono (fun _ h ↦ h) (by simp) (fun _ h ↦ h) fun _ h ↦ h), q2, q3, q4, q5, q6, q7, P.rem.fr K.lst (by decide) (fun ab hab ↦ by obtain rfl := List.mem_singleton.mp hab; exact .inl (by decide)),
      P.quo.fr K.lst (by decide) fun ab hab ↦ by obtain rfl := List.mem_singleton.mp hab; exact .inl (by decide)⟩
  · -- the bit is set
    have hb := cnd _ (W1.conds (dvC (192 + n), false) (by simp [dvT, dvG]))
    obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := sv W1 rfl rfl
    have e : divStep M D (192 + n) = (D.1 ^^^ 1 <<< (192 + n) ^^^ M <<< (192 + n - 192), if 192 + n - 192 < 192 then D.2 ||| 1 <<< (192 + n - 192) else D.2) := by unfold divStep; rw [hb]; rfl
    have K := (W1.ke (T := dvT (192 + n)) rfl q1).mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ heap0 rfl h
    have hfr : ∀ ab ∈ (0, 16) :: (dvT (192 + n)).fr, ab = (0, 16) ∨ ab = (11472 + 8 * ((192 + n) / 64 - 3), 11504 + 8 * ((192 + n) / 64 - 3)) ∨ 192 + n < 384 ∧ ab = (5328 + 8 * ((192 + n) / 64 - 3), 5336 + 8 * ((192 + n) / 64 - 3)) := fun ab h ↦ by
      rcases List.mem_cons.mp h with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (.inl h)
        · split at h
          · exact .inr (.inr ⟨by assumption, List.mem_singleton.mp h⟩)
          · cases h
    rw [e, ← hs]
    refine ⟨H1, P.ke.tt (K.cover (by simp) fun ab hab ↦ ?_), q2, q3, q4, q5, q6, q7, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases hfr ab hab with rfl | rfl | ⟨h, rfl⟩
      · exact ⟨(0, 16), by simp, by simp, by simp⟩
      · exact ⟨(11472, 11528), by simp, by simp, by dsimp only; omega⟩
      · exact ⟨(5328, 5352), by simp, by simp, by dsimp only; omega⟩
    · by_cases hi' : i < (192 + n) / 64 - 3 ∨ (192 + n) / 64 < i
      · dsimp only
        rw [dv_other (by omega) hM hi']
        refine (P.rem i hi).of_agree fun t ht ↦ ?_
        rw [Prove.add_add_ofNat, Prove.add_add_ofNat]
        refine K.lst.frame _ (by omega) fun ab hab hin ↦ ?_
        rcases hfr ab hab with rfl | rfl | ⟨_, rfl⟩ <;> dsimp only at hin <;> omega
      · obtain ⟨v, hv, ev⟩ := dv_word (D := D.1) (by omega : 192 ≤ 192 + n) (by omega) hl P.r14 P.r12 P.rbx (hM 3 (Nat.le_refl _)) (i - ((192 + n) / 64 - 3)) (by omega)
        rw [show (192 + n) / 64 - 3 + (i - ((192 + n) / 64 - 3)) = i by omega] at hv ev
        rw [Prove.add_add_ofNat]
        exact W1.fw (T := dvT (192 + n)) (List.mem_append_left _ (List.mem_map.mpr ⟨_, hv, rfl⟩)) ev
    · by_cases hi' : 192 + n < 384 ∧ i = (192 + n) / 64 - 3
      · obtain ⟨h1, rfl⟩ := hi'
        dsimp only
        rw [ite_eq_left (by omega), wOf_quot _ (by omega), ite_eq_left rfl, Prove.add_add_ofNat]
        refine W1.fw (T := dvT (192 + n)) (v := .bin .or .W64 (lS (5328 + 8 * ((192 + n) / 64 - 3))) (.lit (2 ^ ((192 + n) % 64)))) (List.mem_append_right _ ?_) ?_
        · rw [ite_eq_left h1]; exact List.mem_singleton_self _
        · rw [ev_bin, or_ap, ev_lit, ld (by rw [← Prove.add_add_ofNat]; exact P.quo _ hi)]
      · have e2 : wOf (if 192 + n - 192 < 192 then D.2 ||| 1 <<< (192 + n - 192) else D.2) i = wOf D.2 i := by
          split
          · rw [wOf_quot _ (by omega), ite_eq_right (by omega)]
            exact BitVec.or_zero
          · rfl
        dsimp only
        rw [e2]
        refine (P.quo i hi).of_agree fun t ht ↦ ?_
        rw [Prove.add_add_ofNat, Prove.add_add_ofNat]
        refine K.lst.frame _ (by omega) fun ab hab hin ↦ ?_
        rcases hfr ab hab with rfl | rfl | ⟨_, rfl⟩ <;> dsimp only at hin <;> omega

/-- **The long division.** -/
theorem div_run (hp : Placed Rows.layerCode k) (he : LEntry c) (hM : ∀ j, 3 ≤ j → wOf M j = 0) : ∀ n < 193, ∀ D st, DvAt k c lines bl sp' pf' pv σc M s 1993 (192 + n + 1) D st →
    Eventually (step1 Host.exe) (DvAt k c lines bl sp' pf' pv σc M s 2016 192 (divLoop M (n + 1) D)) st := by
  intro n
  induction n with
  | zero => exact fun h D st P ↦ dv_step hp he hM h P
  | succ n ih =>
    intro h D st P
    refine (dv_step hp he hM h P).bind fun st' P ↦ ?_
    rw [ite_eq_right (by omega)] at P
    exact ih (by omega) _ st' P

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.div_run
