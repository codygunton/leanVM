module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.TaskSum
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.S1Head
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.TaskSum
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.S1Head
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`: the tasks' weights (x86-64)

`weights_run`: from directive `132` to `328`: a block has the weight of each of the `2 * held` tasks, `taskW`.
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

/-! ## The values -/

/-- The blocks that a round's tasks walk: those of the witness, `w` of `nb`, and the padding block if there is one. -/
def heldOf (w nb : Nat) : Nat := w + if w < nb then 1 else 0

/-- **The weight of task `t`**, from the table `f` over the blocks of both rounds: its block's entry, or for the padding block the sum of those that it stands for. -/
def taskW (f : Nat → E) (w nb t : Nat) : E :=
  if t % heldOf w nb < w then f (nb * (t / heldOf w nb) + t % heldOf w nb) else sumF f (nb * (t / heldOf w nb) + t % heldOf w nb) (nb - t % heldOf w nb)

/-- The entries of the table over the blocks. -/
def eqF (c : LCall) : Nat → E := ProverAsm.Mle.eqWeight (c.cl.point.drop 5)

/-- The words that `132` to `328` write in the frame. -/
def Wtw (c : LCall) : List (Nat × BitVec 64) := [(112, c.wit), (528, 2#64), (576, c.pb.1)]

/-- **At `328`**. -/
structure At328 [Host] (k : Nat) (c : LCall) (P d : Nat) (rounds eqb wt : BitVec 64) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (st : MachineState) : Prop where
  at_ : AtL k c lines [(wt, 24 * (2 * heldOf c.w.written (2 ^ (P - 5)))), (eqb, 24 * 2 ^ (P - 4)), (rounds, 16)] c.sp c.pf c.h.proof σc 328 st
  words : FWs c st.data.dmem (Wtw c ++ W132 c P rounds eqb)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (2 * heldOf c.w.written (2 ^ (P - 5)))
  r13 : reg st.data .r13 = BitVec.ofNat 64 (2 * heldOf c.w.written (2 ^ (P - 5)))
  r14 : reg st.data .r14 = eqb
  r15 : reg st.data .r15 = wt
  rounds : RoundsAt d st.data.dmem rounds
  weights : EsF st.data.dmem wt (2 * heldOf c.w.written (2 ^ (P - 5))) (taskW (eqF c) c.w.written (2 ^ (P - 5)))

/-! ## The walks -/

/-- `n_blocks` from the witness's `n_log`, the variable `i`. -/
def nbS (i : Nat) : Sym := .bin .shr .W64 (.bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var i)))) (.lit 9)
def heldS (a b : Sym) : Sym := .bin .add .W64 a (.ite (.cmp .ult .W64 a b) (.lit 1) (.lit 0))

def twA : SState := withV [] (vS [88] [1] [(.rsp, .ptr 0 16)] [⟨0, 1120, 8, .lit 2⟩, ⟨0, 1128, 8, .ptr 1 0⟩, ⟨0, 11480, 8, .var 0⟩, ⟨1, 64, 8, .var 1⟩, ⟨1, 80, 8, .var 2⟩] [] [])
def toTwA : To where
  stop := .at 143
  regs := same [.r15] ++ [(.rdx, .lit 2), (.rdi, .ptr 1 0), (.r14, .var 0), (.r12, nbS 1), (.r13, .bin .mul .W64 (heldS (.var 2) (nbS 1)) (.lit 2))]

/-- `24` times R13. -/
def s24 : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .r13) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.reg .r13) (.lit 8)) (.lit 2))
def twB : SState := vS [8] [1] [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "malloc"⟩, ⟨0, 11488, 8, .var 0⟩] [] [(.label "malloc@GOTPCREL", 1, 0)]
def twBdead : List (SBool × Bool) := [(.or (.cmp .ult .W64 (.reg .r13) (.lit 384307168202282325)) (.cmp .eq .W64 (.reg .r13) (.lit 384307168202282325)), false), (.cmp .eq .W64 (.bin .and .W64 s24 s24) (.lit 0), true)]
def toTwB : To where
  stop := .call "malloc" 163
  rsp := 8
  regs := same [.r12, .r13, .r14] ++ [(.rdi, s24), (.rbx, .var 0)]
  words := [(0, 112, .reg .rdi), (0, 528, .reg .rdx), (0, 576, .reg .r15)]
  fr := [(80, 88), (112, 120), (528, 536), (576, 584)]

def twC : SState := withV [] (vS [] [] [(.rsp, .ptr 0 16)] [] [] [])
def twCdead : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0), true), (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .r13) (.reg .r13)) (.lit 0)), false)]
def toTwC : To where
  stop := .at 191
  regs := same [.r12, .r13, .r14, .rbx] ++ [(.rdi, .reg .r13), (.rsi, .lit 0), (.r11, .lit 1), (.r15, .reg .rax)]

/-- A task's numbers, to the division. -/
def twD : SState := withV [] (vS [88] [1] [(.rsp, .ptr 0 16), (.r11, .lit 1)] [⟨0, 112, 8, .ptr 1 0⟩, ⟨1, 64, 8, .var 0⟩, ⟨1, 80, 8, .var 1⟩] [] [])
def hS : Sym := heldS (.var 1) (nbS 0)
def twDdead : List (SBool × Bool) := [(.cmp .eq .W64 hS (.lit 0), true)]
def toTwD (j : Nat) (b : Bool) (ax : Sym) : To where
  stop := .stuck j
  regs := same [.rsi, .r15, .r13, .r12, .r14, .rbx, .rdi] ++ [(.r11, .lit 1), (.rax, ax), (.rdx, .lit 0), (.r8, hS), (.r10, .var 1)]
  conds := [(.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg .rsi) hS) (.lit 32)) (.lit 0), b)]

/-- The segment's part of the table. -/
def mS : Sym := .bin .mul .W64 (.reg .rax) (.reg .r12)
def twEdead : List (SBool × Bool) := [(.and (.not (.cmp .ult .W64 (.reg .r12) (.bin .sub .W64 (.reg .rbx) mS))) (.not (.cmp .eq .W64 (.reg .r12) (.bin .sub .W64 (.reg .rbx) mS))), true), (.not (.cmp .ult .W64 (.reg .rbx) mS), false),
  (.cmp .ult .W64 (.reg .rbx) mS, true)]
def toTwE : To where
  stop := .at 227
  regs := same [.rsi, .r15, .r13, .r11, .r12, .r14, .rbx, .rdi, .rdx, .r10] ++ [(.r8, .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.bin .add .W64 mS (.bin .mul .W64 mS (.lit 2))) (.lit 8)))]

/-- The weight's store. -/
def twF : SState := withV [(.mm0, [.var 0, .var 1])] (vS [24] [] [(.rsp, .ptr 0 16)] [] [] [(elS .r15 .rsi, 1, 0)])
def toTwF (j : Nat) (b : Bool) : To where
  stop := .at j
  regs := same [.r15, .r13, .r11, .r12, .r14, .rbx, .rdi] ++ [(.rsi, .bin .add .W64 (.reg .rsi) (.lit 1))]
  words := [(1, 0, .var 0), (1, 8, .var 1), (1, 16, .reg .r10)]
  hp := [(1, [(0, 24)])]
  conds := [(.cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.reg .r13), b)]

end

public section

sym_walk ktwA := run Row.layerCode jumpTargets [143] 132 twA
sym_walk ktwB := run Row.layerCode jumpTargets [151, 191, 328] 143 twB
sym_walk ktwB' := run Row.layerCode jumpTargets [] 163 rf51
sym_walk ktwC := run Row.layerCode jumpTargets [191, 328, 10513, 10514] 163 twC
sym_walk ktwD := run Row.layerCode jumpTargets [10419, 10420] 191 twD
sym_walk ktwE := run Row.layerCode jumpTargets [227, 8146, 8147, 8149, 8150] 208 twC
sym_walk ktwE' := run Row.layerCode jumpTargets [227, 8146, 8147, 8149, 8150] 218 twC
sym_walk ktwF := run Row.layerCode jumpTargets [191, 328] 184 twF

theorem oktwA : ∃ lv, run Row.layerCode jumpTargets [143] 132 twA = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toTwA].any (·.ok lf)) = true := ⟨_, ktwA, by heavy_decide⟩
theorem oktwB : ∃ lv, run Row.layerCode jumpTargets [151, 191, 328] 143 twB = some lv ∧ lv.all (fun lf ↦ deadLf twBdead lf || [toTwB].any (·.ok lf)) = true := ⟨_, ktwB, by heavy_decide⟩
theorem oktwB' : ∃ lv, run Row.layerCode jumpTargets [] 163 rf51 = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 152 8].any (·.ok lf)) = true := ⟨_, ktwB', by heavy_decide⟩
theorem oktwC : ∃ lv, run Row.layerCode jumpTargets [191, 328, 10513, 10514] 163 twC = some lv ∧ lv.all (fun lf ↦ deadLf twCdead lf || [toTwC].any (·.ok lf)) = true := ⟨_, ktwC, by heavy_decide⟩
theorem oktwD : ∃ lv, run Row.layerCode jumpTargets [10419, 10420] 191 twD = some lv ∧
    lv.all (fun lf ↦ deadLf twDdead lf || [toTwD 207 false (.reg .rsi), toTwD 217 true (.un .trunc .W32 (.reg .rsi))].any (·.ok lf)) = true := ⟨_, ktwD, by heavy_decide⟩
theorem oktwE : ∃ lv, run Row.layerCode jumpTargets [227, 8146, 8147, 8149, 8150] 208 twC = some lv ∧ lv.all (fun lf ↦ deadLf twEdead lf || [toTwE].any (·.ok lf)) = true := ⟨_, ktwE, by heavy_decide⟩
theorem oktwE' : ∃ lv, run Row.layerCode jumpTargets [227, 8146, 8147, 8149, 8150] 218 twC = some lv ∧ lv.all (fun lf ↦ deadLf twEdead lf || [toTwE].any (·.ok lf)) = true := ⟨_, ktwE', by heavy_decide⟩
theorem oktwF : ∃ lv, run Row.layerCode jumpTargets [191, 328] 184 twF = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toTwF 191 false, toTwF 328 true].any (·.ok lf)) = true := ⟨_, ktwF, by heavy_decide⟩

theorem call162 : (162, some "malloc@GOTPCREL") ∈ callsIn Row.layerCode 0 Row.layerCode.length := by decide +kernel

/-! ## The numbers -/

/-- `2 ^ n_log / 512`, as the code computes it. -/
theorem nb_eval {P : Nat} (h : 5 ≤ P) (h' : P ≤ 51) : BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 (P + 4))))) (BitVec.ofNat 64 9) =
    BitVec.ofNat 64 (2 ^ (P - 5)) := by
  have : ∀ P < 52, 5 ≤ P → BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 (P + 4))))) (BitVec.ofNat 64 9) =
    BitVec.ofNat 64 (2 ^ (P - 5)) := by decide +kernel
  exact this P (by omega) h

theorem nb_lt {P : Nat} (h' : P ≤ 51) : 2 ^ (P - 5) ≤ 2 ^ 46 := Nat.pow_le_pow_right (by decide) (by omega)

theorem held_pos {w nb : Nat} (h : w ≤ nb) (h0 : 0 < nb) : 0 < heldOf w nb := by unfold heldOf; split <;> omega

theorem held_le {w nb : Nat} (h : w ≤ nb) : heldOf w nb ≤ nb := by unfold heldOf; split <;> omega

theorem held_ap {w nb : Nat} (h : w ≤ nb) (hn : nb ≤ 2 ^ 46) : BinOp.apply .add .W64 (BitVec.ofNat 64 w) (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 nb) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
    BitVec.ofNat 64 (heldOf w nb) := by
  rw [ProverX64V3Clmul.Trace.ult_apply (by omega) (by omega)]
  unfold heldOf
  by_cases h1 : w < nb
  · simp [h1, ProverX64V3Clmul.Trace.add_ofNat_apply]
  · simp [h1, ProverX64V3Clmul.Trace.add_ofNat_apply]

/-- The high half of two numbers together is zero only where both are below `2 ^ 32`. -/
theorem or_hi {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true) :
    a < 2 ^ 32 ∧ b < 2 ^ 32 := by
  have e : BinOp.apply .or .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a ||| b) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]
  rw [e, ProverX64V3Clmul.Trace.shr_apply (Nat.or_lt_two_pow ha hb) 32 (by decide), ProverX64V3Clmul.Trace.eq_apply (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.or_lt_two_pow ha hb)) (by decide)] at h
  have h1 : (a ||| b) / 2 ^ 32 = 0 := of_decide_eq_true h
  have h2 := @Nat.left_le_or a b
  have h3 := @Nat.right_le_or a b
  omega

theorem trunc_ap {a : Nat} (h : a < 2 ^ 32) : UnOp.apply .trunc .W32 (BitVec.ofNat 64 a) = BitVec.ofNat 64 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  omega

theorem low_nat {w : Width} (hw : w = .W32 ∨ w = .W64) {a : Nat} (h : a < 2 ^ 32 ∨ w = .W64 ∧ a < 2 ^ 64) : (low w (BitVec.ofNat 64 a)).toNat = a := by
  rcases hw with rfl | rfl <;> simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
  · rcases h with h | h
    · omega
    · cases h.1
  · omega

section
variable [Host] {k : Nat} {c : LCall} {P d S : Nat} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {st s : MachineState} {rounds eqb wt : BitVec 64} {bl : List Region}

omit [Host] in
/-- A pointer's word, by the pointer itself. -/
theorem ptrW {d : DataMem} {a x : BitVec 64} (h : WordAt d a 8 x.toNat) : WordAt d a 8 (x + BitVec.ofInt 64 0).toNat := by rwa [ProverX64V3Clmul.Trace.add_ofInt_zero]

omit [Host] in
/-- One region is apart from the others. -/
theorem ap_one (r : BitVec 64 × Nat) (ro : List Nat) : ∀ i j a b, [r][i]? = some a → [r][j]? = some b → i ≠ j → i + 1 ∉ ro → Apart a.1 a.2 b.1 b.2
  | 0, 0, _, _, _, _, h, _ => absurd rfl h
  | 0, _ + 1, _, _, _, h, _, _ => by cases h
  | _ + 1, _, _, _, h, _, _, _ => by cases h

/-- What the tasks' loop keeps. -/
def twR : List Reg64 := [.r15, .r13, .r11, .r12, .r14, .rbx, .rdi]

/-- **The division of a task's number** by the number of blocks, at either width, to the segment's part of the table. -/
theorem tw_div (hp : Placed Row.layerCode k) (he : LEntry c) {w : Width} (hw : w = .W32 ∨ w = .W64) {i t held nb : Nat} {code : Row.layerCode[i]? = some (divDir w .r8)} (hh : 0 < held) (hhn : held ≤ nb) (hn : nb ≤ 2 ^ 46) (ht : t < 2 * held)
    (hlt : (t < 2 ^ 32 ∧ held < 2 ^ 32) ∨ w = .W64) (H : AtL k c lines bl c.sp c.pf c.h.proof σc i st)
    (hwk : ∃ lv, run Row.layerCode jumpTargets [227, 8146, 8147, 8149, 8150] (i + 1) twC = some lv ∧ lv.all (fun lf ↦ deadLf twEdead lf || [toTwE].any (·.ok lf)) = true)
    (rax : reg st.data .rax = BitVec.ofNat 64 t) (rdx : reg st.data .rdx = 0) (r8 : reg st.data .r8 = BitVec.ofNat 64 held) (r12 : reg st.data .r12 = BitVec.ofNat 64 nb) (rbx : reg st.data .rbx = BitVec.ofNat 64 (2 * nb))
    (r14 : reg st.data .r14 = eqb) :
    Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines bl c.sp c.pf c.h.proof σc 227 st' ∧ Ke c tkR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' ∧ reg st'.data .r10 = reg st.data .r10 ∧
      reg st'.data .rdx = BitVec.ofNat 64 (t % held) ∧ reg st'.data .r8 = eqb + BitVec.ofNat 64 (24 * (nb * (t / held)))) st := by
  have lt : (low w (BitVec.ofNat 64 t)).toNat = t := low_nat hw (by rcases hlt with h | h; exact .inl h.1; exact .inr ⟨h, by omega⟩)
  have lh : (low w (BitVec.ofNat 64 held)).toNat = held := low_nat hw (by rcases hlt with h | h; exact .inl h.2; exact .inr ⟨h, by omega⟩)
  refine H.div hp he hw (r := .r8) code (by rw [rdx]; rcases hw with rfl | rfl <;> rfl) (fun h0 ↦ ?_) fun st1 H1 hd q1 q2 kr re ↦ ?_
  · rw [r8] at h0
    have := congrArg BitVec.toNat h0
    rw [lh] at this
    simp at this
    omega
  rw [rax, r8, udivW, lt, lh] at q1
  rw [rax, r8, umodW, lt, lh] at q2
  have hq : t / held < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hm : nb * (t / held) + nb ≤ 2 * nb := by
    have : t / held = 0 ∨ t / held = 1 := (show ∀ a < 2, a = 0 ∨ a = 1 by omega) _ hq
    rcases this with e | e <;> rw [e] <;> omega
  have r12' := (kr .r12 (by decide) (by decide)).trans r12
  have rbx' := (kr .rbx (by decide) (by decide)).trans rbx
  have r14' := (kr .r14 (by decide) (by decide)).trans r14
  have K1 : Ke c (tkR ++ [.r10]) [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st1 := by
    have L := H1.run.lst he H1.rsp H1.df
    have L0 := H.run.lst he H.rsp H.df
    have hdm : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := hd
    refine ⟨fun r hr ↦ kr r ?_ ?_, L.fr, fun q hq ↦ hq.1.2.2, L.rsp, L.df, L.stk, L.rt, fun q hq ↦ ⟨hdm q, by rw [hdm]; exact hq.1.1, hq.1.2.1⟩, L.low, fun j _ _ ↦ hdm _, .of_sameOutside (R := fun _ ↦ False) (fun q _ ↦ hdm q) fun _ h ↦ h.elim⟩
    · rintro rfl; simp [tkR] at hr
    · rintro rfl; simp [tkR] at hr
  have mE : mS.eval (VEnv st1.data c.dc [] [] fun _ ↦ 0) = BitVec.ofNat 64 (nb * (t / held)) := by unfold mS; ev [q1, r12']; rw [Nat.mul_comm]
  refine H1.goR hp he [] (fun _ ↦ 0) hwk trivial rfl rfl trivial trivial trivial trivial trivial ⟨?_, ?_, ?_, trivial⟩ ⟨fun st2 H2 W ↦ .done _ ⟨H2, ?_, ?_, ?_, ?_⟩, trivial⟩
  · dsimp only; ev [mE, r12', rbx']; simp; omega
  · dsimp only; ev [mE, rbx']; simp; omega
  · dsimp only; ev [mE, rbx']; simp; omega
  · exact (K1.mono (by simp [tkR]) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h).tf (W.kf (by simp [toTwE, same, tkR]))
  · exact W.sam (kr .r10 (by decide) (by decide)) (by simp [toTwE, same])
  · exact W.sam q2 (by simp [toTwE, same])
  · refine W.reg (v := .bin .add .W64 (.reg .r14) (.bin .mul .W64 (.bin .add .W64 mS (.bin .mul .W64 mS (.lit 2))) (.lit 8))) (by simp [toTwE]) ?_
    ev [mE, r14']
    rw [ProverX64V3Clmul.Trace.add_apply]
    congr 2
    omega

/-- **The tasks' loop**, one weight a turn. -/
theorem tw_loop (hp : Placed Row.layerCode k) (he : LEntry c) (N : Nums c P d) {nb held : Nat} (hnb : nb = 2 ^ (P - 5)) (hh : held = heldOf c.w.written nb) {bl0 : List Region} (Hs : AtL k c lines ((wt, 24 * (2 * held)) :: bl0) c.sp c.pf c.h.proof σc 191 s)
    (hb : (eqb, 24 * (2 * nb)) ∈ bl0) (hE : EsF s.data.dmem eqb (2 * nb) (eqF c)) (f0 : FWs c s.data.dmem [(112, c.wit)]) (r11 : reg s.data .r11 = BitVec.ofNat 64 1) (r12 : reg s.data .r12 = BitVec.ofNat 64 nb)
    (r13 : reg s.data .r13 = BitVec.ofNat 64 (2 * held)) (r14 : reg s.data .r14 = eqb) (r15 : reg s.data .r15 = wt) (rbx : reg s.data .rbx = BitVec.ofNat 64 (2 * nb)) :
    ∀ m i, m + 1 + i = 2 * held → ∀ st, AtL k c lines ((wt, 24 * (2 * held)) :: bl0) c.sp c.pf c.h.proof σc 191 st → Ke c twR [(0, 16)] (fun _ ↦ False) (InRange wt (24 * (2 * held))) σc σc s st → reg st.data .rsi = BitVec.ofNat 64 i →
      EsF st.data.dmem wt i (taskW (eqF c) c.w.written nb) → Eventually (step1 Host.exe) (fun st' ↦ AtL k c lines ((wt, 24 * (2 * held)) :: bl0) c.sp c.pf c.h.proof σc 328 st' ∧
        Ke c twR [(0, 16)] (fun _ ↦ False) (InRange wt (24 * (2 * held))) σc σc s st' ∧ EsF st'.data.dmem wt (2 * held) (taskW (eqF c) c.w.written nb)) st := by
  have hn : nb ≤ 2 ^ 46 := hnb ▸ nb_lt N.high
  have hw : c.w.written ≤ nb := hnb ▸ N.written
  have h0 : 0 < nb := hnb ▸ Nat.pow_pos (by decide)
  have hh0 : 0 < held := hh ▸ held_pos hw h0
  have hhn : held ≤ nb := hh ▸ held_le hw
  have hN := N.high
  intro m
  induction m with
  | zero | succ m ih => ?_
  all_goals
    intro i hi st H K rsi hW
    have f1 := K.fw f0
    obtain ⟨w1, -, w3⟩ := H.run.wit_words he N
    have t4 : (BitVec.ofNat 64 (P + 4)).toNat = P + 4 := by rw [BitVec.toNat_ofNat]; omega
    have t5 : (BitVec.ofNat 64 c.w.written).toNat = c.w.written := by rw [BitVec.toNat_ofNat]; omega
    rw [← t4] at w1
    rw [← t5] at w3
    have kr : ∀ r ∈ twR, reg st.data r = reg s.data r := K.regs
    have hS' : hS.eval (VEnv st.data c.dc [(c.wit, 88)] [1] (vals [BitVec.ofNat 64 (P + 4), BitVec.ofNat 64 c.w.written])) = BitVec.ofNat 64 held := by
      simp only [hS, heldS, nbS, ev_bin, ev_un, ev_lit, ev_var, ev_ite, ev_cmp, env_var, vals, List.getD_cons_zero, List.getD_cons_succ]
      rw [nb_eval N.low N.high, ← hnb, held_ap hw hn, hh]
    have step : Eventually (step1 Host.exe) (fun st2 ↦ AtL k c lines ((wt, 24 * (2 * held)) :: bl0) c.sp c.pf c.h.proof σc 227 st2 ∧ Ke c tkR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st2 ∧
        reg st2.data .r10 = BitVec.ofNat 64 c.w.written ∧ reg st2.data .rdx = BitVec.ofNat 64 (i % held) ∧ reg st2.data .r8 = eqb + BitVec.ofNat 64 (24 * (nb * (i / held)))) st := by
      refine H.goR hp he [(c.wit, 88)] (vals [BitVec.ofNat 64 (P + 4), BitVec.ofNat 64 c.w.written]) oktwD ⟨rfl, trivial⟩ rfl rfl ⟨H.run.wit_reg he N, trivial⟩ ⟨(kr .r11 (by simp [twR])).trans r11, trivial⟩
        ⟨ptrW (f1.get 0 rfl), w1, w3, trivial⟩ trivial trivial ⟨?_, trivial⟩ ⟨fun st1 H1 W ↦ ?_, fun st1 H1 W ↦ ?_, trivial⟩
      · dsimp only; ev [hS']; simp; omega
      all_goals
        have K1 := W.kf (rs := [.rsi, .r15, .r13, .r12, .r14, .rbx, .rdi]) (by simp [toTwD, same])
        have k11 : reg st1.data .r11 = BitVec.ofNat 64 1 := W.reg (v := .lit 1) (by simp [toTwD, same]) rfl
        have K1' : Ke c tkR [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st1 := ⟨fun r hr ↦ by
          by_cases h : r = .r11
          · subst h; exact k11.trans ((kr .r11 (by simp [twR])).trans r11).symm
          · exact K1.regs r (by simp [tkR, h] at hr ⊢; tauto), K1.lst⟩
        have e8 : reg st1.data .r8 = BitVec.ofNat 64 held := W.reg (v := hS) (by simp [toTwD]) hS'
        have e10 : reg st1.data .r10 = BitVec.ofNat 64 c.w.written := W.reg (v := .var 1) (by simp [toTwD]) rfl
        have ed : reg st1.data .rdx = 0 := W.reg (v := .lit 0) (by simp [toTwD]) rfl
        have e12 := (K1'.regs .r12 (by simp [tkR])).trans ((kr .r12 (by simp [twR])).trans r12)
        have e14 := (K1'.regs .r14 (by simp [tkR])).trans ((kr .r14 (by simp [twR])).trans r14)
        have eb := (K1'.regs .rbx (by simp [tkR])).trans ((kr .rbx (by simp [twR])).trans rbx)
      · refine (tw_div hp he (.inr rfl) (i := 207) (code := rfl) hh0 hhn hn (t := i) (by omega) (.inr rfl) H1 oktwE (W.reg (v := .reg .rsi) (by simp [toTwD]) rsi) ed e8 e12 eb e14).mono fun st2 ⟨g1, g2, g3, g4, g5⟩ ↦ ⟨g1, K1'.tf g2, g3.trans e10, g4, g5⟩
      · have hc := W.conds _ (List.mem_singleton_self _)
        simp only [ev_cmp, ev_bin, ev_lit, hS', ev_reg, env_reg, rsi] at hc
        have hlt := or_hi (by omega) (by omega) hc
        refine (tw_div hp he (.inl rfl) (i := 217) (code := rfl) hh0 hhn hn (t := i) (by omega) (.inl hlt) H1 oktwE' (W.reg (v := .un .trunc .W32 (.reg .rsi)) (by simp [toTwD]) ?_) ed e8 e12 eb e14).mono fun st2 ⟨g1, g2, g3, g4, g5⟩ ↦
          ⟨g1, K1'.tf g2, g3.trans e10, g4, g5⟩
        rw [ev_un, ev_reg, env_reg, rsi]
        exact trunc_ap hlt.1
    refine step.bind fun st2 ⟨H2, K2, e10, ed, e8⟩ ↦ ?_
    have hg : i % held < held := Nat.mod_lt _ hh0
    have hq : i / held < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hm : nb * (i / held) + nb ≤ 2 * nb := by
      rcases (show ∀ a < 2, a = 0 ∨ a = 1 by omega) _ hq with e | e <;> rw [e] <;> omega
    have hE2 : EsF st2.data.dmem eqb (2 * nb) (eqF c) :=
      (hE.same (K.blk he Hs.run (bl' := [(eqb, 24 * (2 * nb))]) (fun b h ↦ List.mem_singleton.mp h ▸ List.mem_cons_of_mem _ hb) fun b h q hq ↦ ⟨id, by obtain rfl := List.mem_singleton.mp h; exact Hs.run.head_off he hb hq⟩) (List.mem_singleton_self _)
        (Nat.le_refl _)).same (K2.blk he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) (List.mem_cons_of_mem _ hb) (Nat.le_refl _)
    refine (task_sum hp he H2 (List.mem_cons_of_mem _ hb) (Nat.le_refl _) hE2 (by omega) (by omega) hm hw e8 ed ((K2.regs .r12 (by simp [tkR])).trans ((kr .r12 (by simp [twR])).trans r12)) e10).bind fun st3 Q ↦ ?_
    have K3 := K2.tf Q.ke
    rw [show (if i % held < c.w.written then eqF c (nb * (i / held) + i % held) else sumF (eqF c) (nb * (i / held) + i % held) (nb - i % held)) = taskW (eqF c) c.w.written nb i by unfold taskW; rw [← hh]] at Q
    have hR := Q.at_.run.block_reg he (List.mem_cons_self ..)
    have hnw : wt.toNat + 24 * (2 * held) ≤ 2 ^ 64 := hR.2.2.1
    have e15 := (K3.regs .r15 (by simp [tkR])).trans ((kr .r15 (by simp [twR])).trans r15)
    have e13 := (K3.regs .r13 (by simp [tkR])).trans ((kr .r13 (by simp [twR])).trans r13)
    have esi := (K3.regs .rsi (by simp [tkR])).trans rsi
    have hsub : ∀ j b q, (toTwF j b).Heap (VEnv st3.data c.dc [(wt + BitVec.ofNat 64 (24 * i), 24)] [] (vals [lm (taskW (eqF c) c.w.written nb i) 0, lm (taskW (eqF c) c.w.written nb i) 1])) q → InRange wt (24 * (2 * held)) q := fun j b q hq ↦
      inRange_sub (heap1 rfl rfl hq) (by omega)
    refine Q.at_.goV hp he [(wt + BitVec.ofNat 64 (24 * i), 24)] [] (vals [lm (taskW (eqF c) c.w.written nb i) 0, lm (taskW (eqF c) c.w.written nb i) 1]) 0 oktwF ⟨rfl, trivial⟩ ⟨hR.sub (by decide) (by omega), trivial⟩
      (ap_one _ _) trivial trivial trivial ⟨?_, trivial⟩ ⟨Q.lo, trivial⟩ trivial ⟨trivial, trivial, trivial⟩
      ⟨fun q hq ↦ .inr ⟨_, List.mem_cons_self .., hsub _ _ q hq⟩, fun q hq ↦ .inr ⟨_, List.mem_cons_self .., hsub _ _ q hq⟩, trivial⟩ ?_
    · refine (elS_eval (p := wt) (u := 0) (e15.trans (BitVec.add_zero _).symm) esi).trans ?_
      show _ = wt + BitVec.ofNat 64 (24 * i) + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero, Nat.zero_add]
    have key : ∀ j b st', Went k c lines ((wt, 24 * (2 * held)) :: bl0) c.sp c.pf c.h.proof σc (VEnv st3.data c.dc [(wt + BitVec.ofNat 64 (24 * i), 24)] [] (vals [lm (taskW (eqF c) c.w.written nb i) 0, lm (taskW (eqF c) c.w.written nb i) 1])) (toTwF j b) st3 st' →
        AtL k c lines ((wt, 24 * (2 * held)) :: bl0) c.sp c.pf c.h.proof σc j st' ∧ Ke c twR [(0, 16)] (fun _ ↦ False) (InRange wt (24 * (2 * held))) σc σc s st' ∧ reg st'.data .rsi = BitVec.ofNat 64 (i + 1) ∧
          EsF st'.data.dmem wt (i + 1) (taskW (eqF c) c.w.written nb) := fun j b st' W ↦ by
      have KW : Ke c twR [(0, 16)] (fun _ ↦ False) (InRange wt (24 * (2 * held))) σc σc st3 st' := (W.ke rfl (by simp [toTwF, same, twR])).mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) (hsub j b)
      have K3' : Ke c twR [(0, 16)] (fun _ ↦ False) (InRange wt (24 * (2 * held))) σc σc st st3 := K3.mono (by simp [tkR, twR]) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h.elim
      refine ⟨W.at he Q.at_ (fun q hq ↦ .inr ⟨_, List.mem_cons_self .., hsub _ _ q hq⟩) (.inl rfl) rfl, ((K.trans K3').trans KW).mono (fun _ h ↦ h) (fun _ h ↦ by simpa using h) (fun _ h ↦ h.elim (·.elim id id) id) (fun _ h ↦ h.elim (·.elim id id) id),
        W.reg (v := .bin .add .W64 (.reg .rsi) (.lit 1)) (by simp [toTwF]) (by ev [esi]), fun j' hj' ↦ ?_⟩
      have hW3 : EsF st3.data.dmem wt i (taskW (eqF c) c.w.written nb) := hW.agree fun j' hj' ↦ (K3.blk he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩) _ (List.mem_cons_self ..) _ (inRange_of_lt _ (by omega))
      have hW4 : EsF st'.data.dmem wt i (taskW (eqF c) c.w.written nb) := hW3.agree fun j' hj' ↦ Q.at_.run.block_keep he (List.mem_cons_self ..) W.lst (inRange_of_lt _ (by omega)) id fun hq ↦
        not_part (.inl hj') (by omega) (by omega) (heap1 rfl rfl hq)
      rcases Nat.lt_or_ge j' i with h | h
      · exact hW4 j' h
      obtain rfl : j' = i := by omega
      exact eAt_of3 (W.words (1, 0, .var 0) (by simp [toTwF])) (W.words (1, 8, .var 1) (by simp [toTwF])) (by have h := W.words (1, 16, .reg .r10) (by simp [toTwF]); simp only [ev_reg, env_reg, Q.hi] at h; exact h)
  · refine ⟨fun st' W _ ↦ ?_, fun st' W _ ↦ ?_, trivial⟩
    · have := W.conds _ (List.mem_singleton_self _)
      ev [esi, e13] at this
      simp at this
      omega
    · obtain ⟨g1, g2, -, g4⟩ := key _ _ st' W
      rw [show i + 1 = 2 * held by omega] at g4
      exact .done _ ⟨g1, g2, g4⟩
  · refine ⟨fun st' W _ ↦ ?_, fun st' W _ ↦ ?_, trivial⟩
    · obtain ⟨g1, g2, g3, g4⟩ := key _ _ st' W
      exact ih (i + 1) (by omega) st' g1 g2 g3 g4
    · have := W.conds _ (List.mem_singleton_self _)
      ev [esi, e13] at this
      simp at this
      omega

omit [Host] in
theorem RoundsAt.same {bl : List Region} {dm dm' : DataMem} (h : RoundsAt d dm rounds) (hs : BlSame bl dm dm') (hb : (rounds, 16) ∈ bl) : RoundsAt d dm' rounds := by
  refine ⟨?_, hs.word hb (o := 8) (n := 8) (by decide) h.2⟩
  have := hs.word hb (o := 0) (n := 8) (by decide) (by rw [show rounds + BitVec.ofNat 64 0 = rounds from BitVec.add_zero _]; exact h.1)
  rwa [show rounds + BitVec.ofNat 64 0 = rounds from BitVec.add_zero _] at this

/-- **The weights of the tasks**, in a block of their own. -/
theorem weights_run (hp : Placed Row.layerCode k) (L : Lib c S) (he : LEntry c) (N : Nums c P d) (Q : At132 k c P d rounds eqb lines σc st) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ wt σ', At328 k c P d rounds eqb wt lines σ' st') st := by
  have hP := N.low
  have hN := N.high
  have h2 : 2 ^ (P - 4) = 2 * 2 ^ (P - 5) := by rw [show P - 4 = P - 5 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hn : 2 ^ (P - 5) ≤ 2 ^ 46 := nb_lt N.high
  have hw := N.written
  have h0 : 0 < 2 ^ (P - 5) := Nat.pow_pos (by decide)
  have hh0 := held_pos hw h0
  have hhn := held_le hw
  have H := Q.at_
  obtain ⟨w1, -, w3⟩ := H.run.wit_words he N
  have t4 : (BitVec.ofNat 64 (P + 4)).toNat = P + 4 := by rw [BitVec.toNat_ofNat]; omega
  have t5 : (BitVec.ofNat 64 c.w.written).toNat = c.w.written := by rw [BitVec.toNat_ofNat]; omega
  rw [← t4] at w1
  rw [← t5] at w3
  have hE : EsF st.data.dmem eqb (2 * 2 ^ (P - 5)) (eqF c) := h2 ▸ Q.eq
  rw [h2] at H
  refine H.goR hp he [(c.wit, 88)] (vals [eqb, BitVec.ofNat 64 (P + 4), BitVec.ofNat 64 c.w.written]) oktwA ⟨rfl, trivial⟩ rfl rfl ⟨H.run.wit_reg he N, trivial⟩ trivial
    ⟨Q.words.get 9 rfl, ptrW (Q.words.get 10 rfl), Q.words.get 1 rfl, w1, w3, trivial⟩ trivial trivial trivial ⟨fun st1 H1 W1 ↦ ?_, trivial⟩
  have hnbS : (nbS 1).eval (VEnv st.data c.dc [(c.wit, 88)] [1] (vals [eqb, BitVec.ofNat 64 (P + 4), BitVec.ofNat 64 c.w.written])) = BitVec.ofNat 64 (2 ^ (P - 5)) := by
    simp only [nbS, ev_bin, ev_un, ev_lit, ev_var, env_var, vals, List.getD_cons_zero, List.getD_cons_succ]
    exact nb_eval N.low N.high
  have e13 : reg st1.data .r13 = BitVec.ofNat 64 (2 * heldOf c.w.written (2 ^ (P - 5))) := W1.reg (v := .bin .mul .W64 (heldS (.var 2) (nbS 1)) (.lit 2)) (by simp [toTwA]) (by
    simp only [heldS, ev_bin, ev_lit, ev_ite, ev_cmp, hnbS, ev_var, env_var, vals, List.getD_cons_zero, List.getD_cons_succ]
    rw [held_ap hw hn, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm])
  have e12 : reg st1.data .r12 = BitVec.ofNat 64 (2 ^ (P - 5)) := W1.reg (v := nbS 1) (by simp [toTwA]) hnbS
  have e14 : reg st1.data .r14 = eqb := W1.reg (v := .var 0) (by simp [toTwA]) rfl
  have edi : reg st1.data .rdi = c.wit := W1.reg (v := .ptr 1 0) (by simp [toTwA]) (ProverX64V3Clmul.Trace.add_ofInt_zero _)
  have edx : reg st1.data .rdx = 2#64 := W1.reg (v := .lit 2) (by simp [toTwA]) rfl
  have e15 : reg st1.data .r15 = c.pb.1 := W1.sam Q.r15 (by simp [toTwA, same])
  have f1 : FWs c st1.data.dmem (W132 c P rounds eqb) := W1.fwKeep Q.words
  have B1 := (W1.kf (rs := []) (fun _ h ↦ absurd h List.not_mem_nil)).blk he H.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have g := H1.got he (f := "malloc") (by decide)
  generalize hT : 2 * heldOf c.w.written (2 ^ (P - 5)) = T at e13 ⊢
  have hs24 : ∀ rs ro vs ret, s24.eval (VEnv st1.data c.dc rs ro vs ret) = BitVec.ofNat 64 (24 * T) := fun rs ro vs ret ↦ by
    unfold s24
    ev [e13]
    congr 1
    omega
  refine H1.go hp he [(gotAddr "malloc", 8)] [1] (vals [BitVec.ofNat 64 (2 * 2 ^ (P - 5))]) (Host.addrOf (k + 163)).toBitVec (known := []) oktwB ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial
    ⟨g.2, h2 ▸ f1.get 2 rfl, trivial⟩ trivial ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st3 W3 _ ↦ ?_, trivial⟩
  · dsimp only; ev [e13]; simp; omega
  · dsimp only; ev [hs24]; simp; omega
  have H3 := W3.call he H1 (ours0 rfl) (l := "malloc") (j := 163) rfl rfl
  have f3 : FWs c st3.data.dmem (Wtw c ++ W132 c P rounds eqb) := (W3.fws [(112, .reg .rdi, c.wit), (528, .reg .rdx, 2#64), (576, .reg .r15, c.pb.1)] (by simp [toTwB]) ⟨edi, edx, e15, trivial⟩).append (W3.fwKeep f1)
  have B3 := W3.blocks he H1.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have hdi3 : (reg st3.data .rdi).toNat = 24 * T := by rw [W3.reg (r := .rdi) (v := s24) (by simp [toTwB]) (hs24 _ _ _ _), BitVec.toNat_ofNat]; omega
  refine H3.malloc L hp he (W1.reach.trans W3.reach) (i := 162) hdi3 (by omega) call162 (by decide) oktwB' fun st4 σ4 H4 hne K4 _ B4 _ ↦ ?_
  generalize hwt : reg st4.data .rax = wt at H4 hne
  have r4 : ∀ r ∈ [Reg64.r12, .r13, .r14], reg st4.data r = reg st1.data r := fun r hr ↦ (K4.regs r (by simp at hr; rcases hr with rfl | rfl | rfl <;> rfl)).trans (W3.sam rfl (by simp [toTwB, same] at hr ⊢; tauto))
  have b4 : reg st4.data .rbx = BitVec.ofNat 64 (2 * 2 ^ (P - 5)) := (K4.regs .rbx rfl).trans (W3.reg (v := .var 0) (by simp [toTwB]) rfl)
  have n13 := (r4 .r13 (by simp)).trans e13
  refine H4.goR hp he [] (fun _ ↦ 0) oktwC trivial rfl rfl trivial trivial trivial trivial trivial ⟨?_, ?_, trivial⟩ ⟨fun st5 H5 W5 ↦ ?_, trivial⟩
  · dsimp only
    simp only [ev_cmp, ev_bin, ev_reg, env_reg, ev_lit, and_self_ap, hwt]
    intro h
    exact hne (by simpa [CmpOp.apply, low] using h)
  · dsimp only; ev [n13]; simp; omega
  have B5 := W5.blocks he H4.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have f5 : FWs c st5.data.dmem (Wtw c ++ W132 c P rounds eqb) := W5.fwKeep (K4.fw f3)
  have hm1 : (eqb, 24 * (2 * 2 ^ (P - 5))) ∈ [(eqb, 24 * (2 * 2 ^ (P - 5))), (rounds, 16)] := List.mem_cons_self ..
  have B15 := ((B1.trans B3).trans B4).trans (B5.sub fun _ h ↦ List.mem_cons_of_mem _ h)
  have hE5 := hE.same B15 hm1 (Nat.le_refl _)
  have hR5 := Q.rounds.same B15 (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  subst hT
  refine (tw_loop hp he N rfl rfl H5 hm1 hE5 (f5.sub fun _ h ↦ by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self ..) (W5.reg (v := .lit 1) (by simp [toTwC]) rfl) (W5.sam ((r4 .r12 (by simp)).trans e12) (by simp [toTwC, same]))
    (W5.sam n13 (by simp [toTwC, same])) (W5.sam ((r4 .r14 (by simp)).trans e14) (by simp [toTwC, same])) (W5.reg (v := .reg .rax) (by simp [toTwC]) hwt) (W5.sam b4 (by simp [toTwC, same])) (2 * heldOf c.w.written (2 ^ (P - 5)) - 1) 0 (by omega) st5 H5
    ((Ke.refl he H5 twR).mono (fun _ h ↦ h) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h.elim) (W5.reg (v := .lit 0) (by simp [toTwC]) rfl) fun _ h ↦ absurd h (Nat.not_lt_zero _)).mono fun st6 ⟨H6, K6, E6⟩ ↦ .inl ⟨wt, σ4, ?_⟩
  have g6 : ∀ r ∈ twR, reg st6.data r = reg st5.data r := K6.regs
  refine ⟨by rw [h2]; exact H6, K6.fw f5, (g6 .rdi (by simp [twR])).trans (W5.reg (v := .reg .r13) (by simp [toTwC]) n13), (g6 .r13 (by simp [twR])).trans (W5.sam n13 (by simp [toTwC, same])),
    (g6 .r14 (by simp [twR])).trans (W5.sam ((r4 .r14 (by simp)).trans e14) (by simp [toTwC, same])), (g6 .r15 (by simp [twR])).trans (W5.reg (v := .reg .rax) (by simp [toTwC]) hwt), ?_, E6⟩
  exact hR5.same (K6.blk he H5.run (bl' := [(rounds, 16)]) (fun b h ↦ by obtain rfl := List.mem_singleton.mp h; simp) fun b h q hq ↦ ⟨id, by obtain rfl := List.mem_singleton.mp h; exact H5.run.head_off he (by simp) hq⟩) (List.mem_singleton_self _)

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.weights_run
