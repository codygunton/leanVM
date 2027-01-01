module

public import ProverX64V3Clmul.Ntt.Rebuild.Loops
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `Rebuild::run`'s closure: the rows of a coset

- `dstV_eval`: the code's address of a line in the rows built.
- `head_call`: a line's first `memcpy`. `row_start`, `row_step`: from a row, and from a line, to the next first one.
- `row_full`: a line's second part, with the words written.
- `rows_run`: **the loop over the live rows of a coset** (226 to 168).
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)
open ProverX64V3Clmul.Ntt.GatheredRun (regsOk toRun reserveSym keep_byte scratchF_congr lines_words reserve_at Bare
  lineTok_pos lineTok_zero live_apart wf3 apart_of)
open ProverX64V3Clmul.Ntt.Deep
open ProverX64V3Clmul.Ntt.RunClosure02 (code)
open ProverAsm.Witness.X64.Tramp (Copied)
open LeanVM.Parameters ProverAsm.Model.Ntt

set_option Elab.async false

@[expose] public section

/-- **At row `j` of coset `i`** (226). -/
structure RowAt [Host] (D : Disp) (x : RbArgs) (k ka kf kr kl N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (len : Nat) (d0 : DataMem) (t o i j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 226)
  rbx : reg st.data .rbx = BitVec.ofNat 64 j
  loop : Loop D x k ka kf kr kl N0 c m0 γ line len d0 (cosL x m0 (cellOf D c) line.1 t o i) t o (x.start i + j) 0
    st.data
  cooked : Cooked x line.1 t o i st.data.dmem

/-- **After line `s` of a row**: the line is in the rows built. -/
structure RowDone [Host] (D : Disp) (x : RbArgs) (k ka kf kr kl N0 : Nat) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (len : Nat) (d0 : DataMem) (t o i j s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + (lineW s).ret)
  loop : Loop D x k ka kf kr kl N0 c m0 γ line len d0
    ((264, BitVec.ofNat 64 j) :: cosL x m0 (cellOf D c) line.1 t o i) t o (x.start i + j) (s + 1) st.data
  cooked : Cooked x line.1 t o i st.data.dmem
  next : s ≠ 7 → reg st.data .rbx = (Kraken.label! "memcpy").toBitVec ∧ reg st.data .rbp = x.srcAt line.1 i j ∧
    reg st.data .r12 = BitVec.ofNat 64 (x.start i + j)
  last : s = 7 → reg st.data .rbx = BitVec.ofNat 64 (j + 1)

end

public section

section
variable [Host] {D : Disp} {x : RbArgs} {k ka kf kr kl N0 : Nat} {c : Claim} {m0 : MachineData} {γ : Ghost}
  {d : DataMem} {st s : MachineState} {t o i j e ℓ : Nat} {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64}
  {nc q : BitVec 64}
  {ws : List (Nat × BitVec 64)} {d0 : DataMem} {len : Nat} {pos : Nat}

omit [Host] in
/-- **The code's address of a line in the rows built.** -/
theorem dstV_eval [Kraken.Labels] {env : Env} {b slot : Nat} {w : Sym}
    (h1 : env.load 0 40 8 = BitVec.ofNat 64 (64 * o)) (h2 : env.load b 0 8 = x.out)
    (h3 : w.eval env = BitVec.ofNat 64 (x.subLen * (x.start i + j)))
    (h4 : env.load 0 slot 8 = BitVec.ofNat 64 ((8 * t + ℓ) * x.n)) :
    (dstV b w slot).eval env = x.lineAt t o i j ℓ := by
  show BinOp.apply .add .W64 (env.load 0 40 8) (BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.load b 0 8)
    ((Sym.bin .shl .W64 w (.lit 3)).eval env)) (BinOp.apply .mul .W64 (env.load 0 slot 8) (BitVec.ofNat 64 8))) = _
  rw [h1, h2, h4, ProverX64V3Clmul.Ntt.Transpose.shl3_eval h3, ProverX64V3Clmul.Trace.mul_apply,
    ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply,
    ProverAsm.Runtime.add_ofNat_add, BitVec.add_comm]
  unfold RbArgs.lineAt RbArgs.rowAt
  congr 3
  unfold RbArgs.outRow RbArgs.subLen
  ring

omit [Host] in
/-- The registers of a line are callee-saved. -/
theorem lineW_saved (hs : ℓ < 8) : calleeSaved (lineW ℓ).d = true ∧ calleeSaved (lineW ℓ).h = true ∧
    calleeSaved (lineW ℓ).s = true ∧ calleeSaved (lineW ℓ).r = true := by
  match ℓ, hs with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide

/-- **A line's first `memcpy`**, from the machine `st` before the walk to its call `s`. -/
theorem head_call (H : Loop D x k ka kf kr kl N0 c m0 γ line len d0 ws t o pos e st.data) (L : LineIx x c t o i j)
    (hs : ℓ < 8)
    (Hc : Cooked x line.1 t o i st.data.dmem) (hh : Held x c t o (x.start i + j) ℓ st.data.dmem)
    (hpc : s.pc = Kraken.label! "memcpy") (hret : retOf s.data = Host.addrOf (k + (lineW ℓ).mid))
    (hsp : rspOf s.data = fr m0 0) (hdf : s.data.df = false) (hk : Kept st.data.dmem s.data.dmem)
    (hsame : SameOutside st.data.dmem s.data.dmem (InRange (fr m0 0) 328))
    (F : Frame ((264, BitVec.ofNat 64 j) :: cosL x m0 (cellOf D c) line.1 t o i) m0 s.data.dmem) {a b : BitVec 64}
    (ha : a = x.lineAt t o i j ℓ) (hb : b = x.srcAt line.1 i j + BitVec.ofNat 64 (64 * ℓ))
    (hdi : reg s.data .rdi = a) (hsi : reg s.data .rsi = b) (hdx : reg s.data .rdx = BitVec.ofNat 64 (headOf a))
    (g1 : reg s.data (lineW ℓ).d = a) (g2 : reg s.data (lineW ℓ).h = BitVec.ofNat 64 (headOf a))
    (g3 : reg s.data (lineW ℓ).s = b) (g4 : reg s.data (lineW ℓ).r = BitVec.ofNat 64 (64 - headOf a))
    (g5 : ℓ ≠ 7 → reg s.data .rbp = x.srcAt line.1 i j ∧ reg s.data .r12 = BitVec.ofNat 64 (x.start i + j)) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
      (RowMid D x k ka kf kr kl N0 c m0 γ line len d0 t o i j ℓ) s := by
  have C := H.cx
  have C1 := C.move hk (hsame.mono fun q hq => jWr_stk (C.frame_stk hq))
  obtain ⟨l1, l2, l3⟩ := L.dst C hs
  obtain ⟨k1, v, k2, k3, k4⟩ := L.src C.at_.shape hs H.tok H.words
  have hlnw := H.lnw
  rw [← ha] at l1 l2 l3
  rw [← hb] at k1
  have hroom : D.rt.budget + 320 ≤ D.S := Nat.le_trans (by omega) C.at_.roomRt
  have hn : headOf a ≤ 64 := by unfold headOf; omega
  have hbt : b.toNat + 64 ≤ 2 ^ 64 := by
    rw [hb, k3, ProverAsm.Runtime.add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega
  have sub : ∀ q, InRange a (headOf a) q → InRange a 64 q := fun q hq => Nat.lt_of_lt_of_le hq hn
  have ab : Apart a 64 b 64 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun u hu h' =>
    (C.w_off (l1 _ h')).2.1 (k1 u hu)
  have af : Apart (fr m0 0) 328 a 64 := C.frame_apart (by decide) fun q hq => (C.w_off (l1 q hq)).1
  refine (C1.memcpy hpc hsp hdf hdi hsi (by rw [hdx]; exact toNat_ofNat_lt (by omega)) (fun q hq => l1 q (sub q hq))
    (fun u hu => k1 u (by omega)) (by unfold NoWrap; omega) (by unfold NoWrap; omega) (by unfold Apart at ab ⊢; omega)
    (by unfold Apart at af ⊢; omega)).monoR ?_
  rintro s2 ⟨u1, u2, u3, u4, u5, u6, u7⟩
  have hsame2 : SameOutside st.data.dmem s2.data.dmem fun q => InRange a (headOf a) q ∨ scratchRet m0 D.S q :=
    fun q hq => (u6 q fun h => hq (h.imp_right C.low)).trans (hsame q fun h => hq (.inr (C.frame_stk h)))
  have hW : SameOutside st.data.dmem s2.data.dmem fun q => scratchRet m0 D.S q ∨ x.W c q := hsame2.mono fun q hq =>
    hq.symm.imp_right fun hq => l1 q (sub q hq)
  have hk2 : Kept st.data.dmem s2.data.dmem := fun q hq => u7 q (hk q hq)
  obtain ⟨r1, r2, r3, r4⟩ := lineW_saved hs
  refine ⟨u1.trans hret, H.next hk2 (hW.mono fun q hq => hq.imp_right .inr) u2 u3
    (Frame.keep F (fun _ hw => cosL_at hw) fun u h8 hu => u6 _ fun h => ?_) (hh.keep fun r hr h1 l hl hp u hu => ?_),
    ?_, Hc.keep H L.coset hW L.lo L.hi L.oct⟩
  · exact h.elim (fun h => (C.w_off (l1 _ (sub _ h))).1 (C.fr_stk hu)) (fr_off_low C.pre.stack hroom h8 hu)
  · refine hsame2 _ fun h => ?_
    rcases h with h | h
    · obtain ⟨rfl, h2⟩ := line_cell C L hs hr hl hu (ha ▸ sub _ h)
      exact prog_not hs (L.res_lt C hs) hp h2
    · have hq := word_in (x := x) (r := r) hl hu
      exact (C.at_.outU (row_in hr hq)).1 (C.loc h)
  · rw [← ha, ← hb]
    refine ⟨u2, u3, (u4 _ r1).trans g1, (u4 _ r2).trans g2, (u4 _ r3).trans g3, (u4 _ r4).trans g4,
      fun h7 => ⟨(u4 _ rfl).trans (g5 h7).1, (u4 _ rfl).trans (g5 h7).2⟩, fun u hu => (u5 u hu).trans ?_⟩
    have hq := k1 u (by omega)
    exact (u6 _ fun h => h.elim (fun h => (C.w_off (l1 _ (sub _ h))).2.1 hq) fun h => C.tok_stk hq (C.low h)).symm

/-- The addresses and the numbers of a line's first part, from its registers. -/
theorem first_get {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {L : LineW} {a s : Sym}
    {rs : List (Reg64 × Sym)} (hrs : regsOk rs S = true) (hsub : ∀ w ∈ firstRs L a s, w ∈ rs) {A B : BitVec 64}
    (ha : a.eval env = A) (hb : s.eval env = B) (h8 : A.toNat % 8 = 0) (hA : A.toNat + 64 ≤ 2 ^ 64) :
    (reg m .rdi = A ∧ reg m .rsi = B ∧ reg m .rdx = BitVec.ofNat 64 (headOf A)) ∧ reg m L.d = A ∧
      reg m L.h = BitVec.ofNat 64 (headOf A) ∧ reg m L.s = B ∧ reg m L.r = BitVec.ofNat 64 (64 - headOf A) := by
  have g : ∀ {r : Reg64} {v : Sym}, (r, v) ∈ firstRs L a s → reg m r = v.eval env := fun h => regs_get hm hrs (hsub _ h)
  have h1 := headV_eval ha h8 hA
  have h2 := tailV_eval ha h8 hA
  exact ⟨⟨(g (r := .rdi) (v := a) (by simp [firstRs])).trans ha, (g (r := .rsi) (v := s) (by simp [firstRs])).trans hb,
    (g (r := .rdx) (v := headV a) (by simp [firstRs])).trans h1⟩, (g (r := L.d) (v := a) (by simp [firstRs])).trans ha,
    (g (r := L.h) (v := headV a) (by simp [firstRs])).trans h1, (g (r := L.s) (v := s) (by simp [firstRs])).trans hb,
    (g (r := L.r) (v := tailV a) (by simp [firstRs])).trans h2⟩

/-- **From a row to its first line.** -/
theorem row_start (R : RowAt D x k ka kf kr kl N0 c m0 γ line len d0 t o i j st) (L : LineIx x c t o i j) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
        (RowMid D x k ka kf kr kl N0 c m0 γ line len d0 t o i j 0) st := by
  have H := R.loop
  have C := H.cx
  have hS := C.at_.shape
  have W := C.at_.words
  have I := W.coset i L.coset
  have hrow := (hS.coset i L.coset).row _ (List.getElem_mem L.row)
  obtain ⟨l1, l2, l3⟩ := L.dst C (ℓ := 0) (by decide)
  have hw62 := hS.words_le
  have hw : x.words = x.rows * 128 := rfl
  have eg : (x.live i).getD j 0 = (x.live i)[j]'L.row := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem L.row, Option.getD_some]
  have hlp : (x.lp i, 8 * (x.live i).length) ∈ x.rs := List.mem_append_right _ (List.mem_append_right _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr L.coset, rfl⟩))
  have hsub : (x.aSub, 8) ∈ x.rs := env_rs (by simp)
  have hout : (x.aOut, 8) ∈ x.rs := env_rs (by simp)
  have hj := L.row
  have hrs : ∀ p ∈ [(gotAddr "memcpy", 8), (x.aSub, 8), (x.aOut, 8), (x.lp i + BitVec.ofNat 64 (8 * j), 8)],
      RoReg D x c m0 γ st.data.dmem p := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact C.ro_got.1
    · exact C.ro hsub (Nat.zero_lt_succ _)
    · exact C.ro hout (Nat.zero_lt_succ _)
    · exact C.ro_sub hlp (by decide) (show 8 * j + 8 ≤ 8 * (x.live i).length by omega)
  have hro : ∀ r, 0 < r → r ≤ [(gotAddr "memcpy", 8), (x.aSub, 8), (x.aOut, 8),
      (x.lp i + BitVec.ofNat 64 (8 * j), 8)].length → r ∈ [1, 2, 3, 4] := fun r h1 h2 => by
    simp only [List.length_cons, List.length_nil] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data ((fr m0 0, 328) :: [(gotAddr "memcpy", 8), (x.aSub, 8), (x.aOut, 8),
    (x.lp i + BitVec.ofNat 64 (8 * j), 8)]) [1, 2, 3, 4] (fun _ => 0) (Host.addrOf (k + 258)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ wf_ro C.stk_fr hrs hro
  have fl : ∀ {o' : Nat} {v : BitVec 64}, (o', v) ∈ cosL x m0 (cellOf D c) line.1 t o i → E.load 0 o' 8 = v :=
      fun h => by
    rw [hE]
    exact H.frame.load rfl h
  have f1 : E.load 0 240 8 = x.lp i := fl (by simp [cosL, cosW])
  have f2 : E.load 0 256 8 = BitVec.ofNat 64 (x.start i) := fl (by simp [cosL, cosW])
  have f3 : E.load 0 40 8 = BitVec.ofNat 64 (64 * o) := fl (by simp [cosL, octL, octW])
  have f4 : E.load 0 232 8 = BitVec.ofNat 64 ((8 * t + 0) * x.n) :=
    fl (octL_sub (taskL_sub (List.mem_append_left _ (taskW_mem (ℓ := 0) (by decide)))))
  have f5 : E.load 0 48 8 = BitVec.ofNat 64 (x.rows * 64) := fl (by simp [cosL, octL, bodyW, restW])
  have f6 : E.load 0 104 8 = x.scr line.1 := fl (by simp [cosL, octL, bodyW, restW])
  have f7 : E.load 0 24 8 = x.aSub := fl (by simp [cosL, octL, bodyW, restW, proW])
  have f8 : E.load 0 32 8 = x.aOut := fl (by simp [cosL, octL, bodyW, restW, proW])
  have g1 : E.load 1 0 8 = (Kraken.label! "memcpy").toBitVec := by
    rw [hE]
    exact load_addr C.ro_got.2
  have g2 : E.load 2 0 8 = BitVec.ofNat 64 x.subLen := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aSub) (r := 8) hsub W.sub (by decide))
  have g3 : E.load 3 0 8 = x.out := by
    rw [hE]
    exact load_addr (C.word0 (a := x.aOut) (r := 8) hout W.out (by decide))
  have g4 : E.load 4 0 8 = BitVec.ofNat 64 ((x.live i)[j]'L.row) := by
    rw [hE]
    refine ProverX64V3Clmul.Trace.eval_load ?_
    have h := ProverAsm.Bus.X64.wordAt_of_usizeAt (C.usize (I.live j L.row) hlp
      (show 8 * j + 8 ≤ 8 * (x.live i).length by omega))
    show WordAt st.data.dmem (x.lp i + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact h
  have hv : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (fr m0 0, 328) := by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have elive : liveI.eval E = x.lp i + BitVec.ofNat 64 (8 * j) := by
    show BinOp.apply .add .W64 (E.load 0 240 8) (BinOp.apply .mul .W64 (E.regs .rbx) (BitVec.ofNat 64 8)) = _
    rw [f1, hv, R.rbx, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm]
  have hm : Match E sS st.data := by
    rw [hE] at f7 f8 elive ⊢
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨H.rsp.trans (fr_add m0 0 8).symm, trivial⟩
      ⟨rfl, trivial⟩ trivial ⟨f7.trans (ofInt_zero _), f8.trans (ofInt_zero _), elive.trans (ofInt_zero _), trivial⟩
  have epos : posV.eval E = BitVec.ofNat 64 (x.start i + j) := by
    show BinOp.apply .add .W64 (E.load 0 256 8) (E.regs .rbx) = _
    rw [f2, hv, R.rbx, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
  have erow : rowV.eval E = BitVec.ofNat 64 (64 * (x.live i)[j]'L.row) :=
    ProverX64V3Clmul.Ntt.Transpose.shl6_eval (v := .load 4 0 8) g4
  have emore : (cMoreV rowV (.load 0 48 8)).eval E = false := by
    rw [cMoreV_eval erow (show (Sym.load 0 48 8).eval E = _ from f5) (by omega) (by omega)]
    exact decide_eq_false (by omega)
  have eeq : cRowEqV.eval E = false := by
    show (low .W64 (rowV.eval E) == low .W64 (E.load 0 48 8)) = false
    rw [low_W64, low_W64, erow, f5, beq_eq_false_iff_ne]
    intro h
    have := congrArg BitVec.toNat h
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
    omega
  have edst : (dstV 3 (.bin .mul .W64 (.load 2 0 8) posV) 232).eval E = x.lineAt t o i j 0 := by
    refine dstV_eval f3 g3 ?_ f4
    show BinOp.apply .mul .W64 (E.load 2 0 8) (posV.eval E) = _
    rw [g2, epos, ProverX64V3Clmul.Trace.mul_apply]
  have esrc : (Sym.bin .add .W64 (.load 0 104 8) (.bin .mul .W64 rowV (.lit 8))).eval E =
      x.srcAt line.1 i j + BitVec.ofNat 64 (64 * 0) := by
    show BinOp.apply .add .W64 (E.load 0 104 8) (BinOp.apply .mul .W64 (rowV.eval E) (BitVec.ofNat 64 8)) = _
    rw [f6, erow, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, RbArgs.srcAt, eg,
      Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      show 64 * (x.live i)[j]'L.row * 8 = 8 * ((x.live i)[j]'L.row * 64) by omega]
  have hF := H.frame
  obtain ⟨S0, S1, hw', ok, hr⟩ := wS_ok
  have fin : ∀ s1 : MachineState, Match E S1 s1.data → s1.pc = Kraken.label! "memcpy" →
      retOf s1.data = Host.addrOf (k + 258) → Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
        (RowMid D x k ka kf kr kl N0 c m0 γ line len d0 t o i j 0) s1 := by
    intro s1 hm' hpc' hret'
    have hbx : (Sym.reg .rbx).eval E = BitVec.ofNat 64 j := (hv _).trans R.rbx
    obtain ⟨u3, u1, u2⟩ := leaf_frame (s := 0) hm' hwf (fun u => by rw [fr_add, Nat.zero_add, Nat.zero_add]) hb0 ok
      (by rw [hE0]; exact hF) (nw := [(264, BitVec.ofNat 64 j)])
      (fun n hn => ⟨_, List.mem_cons_self,
          (by rw [List.mem_singleton.mp hn]; rfl), by rw [List.mem_singleton.mp hn]; exact hbx⟩)
      (fun v hv => .inr ⟨_, List.mem_cons_self, by rw [List.mem_singleton.mp hv]; rfl⟩) rfl
    rw [hE0] at u1 u2
    obtain ⟨⟨q1, q2, q3⟩, q4, q5, q6, q7⟩ := first_get hm' hr (fun w hw => List.mem_cons_of_mem _ hw) edst esrc l2 l3
    refine head_call H L (by decide) R.cooked H.held hpc' hret' ?_ (hm'.df.trans (hdE.trans H.df)) u1 u2 u3 rfl rfl
      q1 q2 q3 q4 q5 q6 q7 fun _ => ⟨?_, (regs_get hm' hr (r := .r12) (v := posV) (by simp)).trans epos⟩
    · refine (regs_get hm' hr (r := .rsp) (v := .ptr 0 0) (by simp [firstRs])).trans ?_
      rw [hE]
      exact (ofInt_zero _).symm
    · refine (regs_get hm' hr (r := .rbp) (v := .bin .add .W64 (.load 0 104 8) (.bin .mul .W64 rowV (.lit 8)))
        (by simp [firstRs, lineW])).trans (esrc.trans ?_)
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  subst hE
  refine Eventually.bindR (toRun (go C.at_.code hw' hwf ⟨trivial, trivial, rfl, trivial⟩ (rd_ro C.stk_fr hrs)
    (wr_ro C.stk_fr hro) R.pc hm (R := fun s1 => Match (wenv st.data ((fr m0 0, 328) :: [(gotAddr "memcpy", 8),
      (x.aSub, 8), (x.aOut, 8), (x.lp i + BitVec.ofNat 64 (8 * j), 8)]) [1, 2, 3, 4] (fun _ => 0)
      (Host.addrOf (k + 258)).toBitVec) S1 s1.data ∧ s1.pc = Kraken.label! "memcpy" ∧
      retOf s1.data = Host.addrOf (k + 258)) ⟨?_, ?_, ?_, trivial⟩)) fun s1 ⟨h1, h2, h3⟩ => fin s1 h1 h2 h3
  · rintro s ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (emore.symm.trans h1) (by decide)
  · rintro s ⟨-, ⟨h1, -⟩, -⟩
    exact absurd (eeq.symm.trans h1) (by decide)
  · rintro s ⟨hm', -, hpc'⟩
    refine .done _ ⟨hm', hpc'.1.trans ?_, hpc'.2⟩
    show Int64.ofBitVec (Env.load _ 1 0 8) = _
    rw [g1]
    exact Int64.ofBitVec_toBitVec _

/-- **A line's second part**: the line is in the rows built. -/
theorem row_full (R : RowMid D x k ka kf kr kl N0 c m0 γ line len d0 t o i j ℓ st) (L : LineIx x c t o i j)
    (hs : ℓ < 8) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
      (RowDone D x k ka kf kr kl N0 c m0 γ line len d0 t o i j ℓ) st := by
  have H := R.loop
  have C := H.cx
  obtain ⟨l1, l2, l3⟩ := L.dst C hs
  obtain ⟨k1, v, k2, k3, k4⟩ := L.src C.at_.shape hs H.tok H.words
  have hlnw := H.lnw
  have hr := H.frame.words _ List.mem_cons_self
  refine (line_run C hs R.pc R.half hr l2 l3 (by
    rw [k3, ProverAsm.Runtime.add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
    omega) l1 k1).monoR ?_
  rintro s ⟨hpc, F⟩
  have hW : SameOutside st.data.dmem s.data.dmem fun q => scratchRet m0 D.S q ∨ x.W c q := F.same.mono fun q hq =>
    hq.symm.imp_right (l1 q)
  refine ⟨hpc, H.next F.kept (hW.mono fun q hq => hq.imp_right .inr) F.rsp F.df
    (Frame.keep H.frame (fun _ hw => cosL_at hw) F.frame) fun r hr l hl hp u hu => ?_,
    R.cooked.keep H L.coset hW L.lo L.hi L.oct, F.next, F.last⟩
  have hu8 : u < 8 := by rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hu
  by_cases hin : InRange (x.lineAt t o i j ℓ) 64 (off (x.rowAt r) (8 * l) + BitVec.ofNat 64 u)
  · -- a word of the line
    obtain ⟨rfl, rfl⟩ := line_cell C L hs hr hl hu8 hin
    have ea : off (x.rowAt (x.outRow t i j ℓ)) (8 * l) + BitVec.ofNat 64 u =
        x.lineAt t (l / 8) i j ℓ + BitVec.ofNat 64 (8 * (l % 8) + u) := by
      unfold RbArgs.lineAt off
      rw [ProverAsm.Runtime.add_ofNat_add, ProverAsm.Runtime.add_ofNat_add,
        show 64 * (l / 8) + (8 * (l % 8) + u) = 8 * l + u by omega]
    have hc := R.cooked.2 j L.row ℓ hs (l % 8) (Nat.mod_lt _ (by decide)) u (by
      rwa [ProverAsm.Commit.X64.Keep.length_toBytes])
    rw [ProverAsm.Runtime.add_ofNat_add] at hc
    rw [ea, F.copied _ (by omega), hc]
    simp only [show 8 * (l / 8) + l % 8 = l by omega]
  · -- a word behind
    refine ((F.same _ fun h => h.elim hin fun h => ?_).trans ?_)
    · exact (C.at_.outU (row_in hr (word_in hl hu8))).1 (C.loc h)
    · rcases prog_line hp with hp | ⟨rfl, h2⟩
      · exact H.held r hr l hl hp u hu
      · -- it would be in the line
        refine absurd ?_ hin
        subst h2
        unfold RbArgs.lineAt off
        rw [show (x.start i + j) * 2 ^ x.ls + (8 * t + ℓ) = x.outRow t i j ℓ from rfl, ProverAsm.Runtime.add_ofNat_add,
          show 8 * l + u = 64 * (l / 8) + (8 * (l % 8) + u) by omega, ← ProverAsm.Runtime.add_ofNat_add]
        exact ProverAsm.Runtime.inRange_ofLt (by omega)

/-- **From a line to the next one.** -/
theorem row_step (R : RowDone D x k ka kf kr kl N0 c m0 γ line len d0 t o i j ℓ st) (L : LineIx x c t o i j)
    (hs : ℓ < 7) :
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
      (RowMid D x k ka kf kr kl N0 c m0 γ line len d0 t o i j (ℓ + 1)) st := by
  have H := R.loop
  have C := H.cx
  have W := C.at_.words
  obtain ⟨n1, n2, n3⟩ := R.next (by omega)
  obtain ⟨l1, l2, l3⟩ := L.dst C (ℓ := ℓ + 1) (by omega)
  have hsub : (x.aSub, 8) ∈ x.rs := env_rs (by simp)
  have hout : (x.aOut, 8) ∈ x.rs := env_rs (by simp)
  have hrs : ∀ p ∈ [(x.aSub, 8), (x.aOut, 8)], RoReg D x c m0 γ st.data.dmem p := fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact C.ro hsub (Nat.zero_lt_succ _)
    · exact C.ro hout (Nat.zero_lt_succ _)
  have hro : ∀ r, 0 < r → r ≤ [(x.aSub, 8), (x.aOut, 8)].length → r ∈ [1, 2] := fun r h1 h2 => by
    simp only [List.length_cons, List.length_nil] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨E, hE⟩ : ∃ E, E = wenv st.data ((fr m0 0, 328) :: [(x.aSub, 8), (x.aOut, 8)]) [1, 2] (fun _ => 0)
    (Host.addrOf (k + (lineW (ℓ + 1)).mid)).toBitVec := ⟨_, rfl⟩
  have hwf : E.WFRo := hE ▸ wf_ro C.stk_fr hrs hro
  have fl : ∀ {o' : Nat} {v : BitVec 64}, (o', v) ∈ cosL x m0 (cellOf D c) line.1 t o i → E.load 0 o' 8 = v :=
      fun h => by
    rw [hE]
    exact H.frame.load rfl (cosL_sub h)
  have f3 : E.load 0 40 8 = BitVec.ofNat 64 (64 * o) := fl (by simp [cosL, octL, octW])
  have f4 : E.load 0 (224 - 8 * ℓ : Nat) 8 = BitVec.ofNat 64 ((8 * t + (ℓ + 1)) * x.n) := by
    rw [show 224 - 8 * ℓ = 232 - 8 * (ℓ + 1) by omega]
    exact fl (octL_sub (taskL_sub (List.mem_append_left _ (taskW_mem (by omega)))))
  have f7 : E.load 0 24 8 = x.aSub := fl (by simp [cosL, octL, bodyW, restW, proW])
  have f8 : E.load 0 32 8 = x.aOut := fl (by simp [cosL, octL, bodyW, restW, proW])
  have g2 : E.load 1 0 8 = BitVec.ofNat 64 x.subLen := by
    rw [hE]
    exact ProverX64V3Clmul.Trace.eval_load (C.word0 (a := x.aSub) (r := 8) hsub W.sub (by decide))
  have g3 : E.load 2 0 8 = x.out := by
    rw [hE]
    exact load_addr (C.word0 (a := x.aOut) (r := 8) hout W.out (by decide))
  have hv : ∀ r, E.regs r = reg st.data r := fun r => by rw [hE]; rfl
  have hb0 : E.regions[0]? = some (fr m0 0, 328) := by rw [hE]; rfl
  have hE0 : E.mem0 = st.data.dmem := by rw [hE]; rfl
  have hdE : E.df = st.data.df := by rw [hE]; rfl
  have hm : Match E sP st.data := by
    rw [hE] at f7 f8 ⊢
    exact match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨H.rsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial
      ⟨f7.trans (ofInt_zero _), f8.trans (ofInt_zero _), trivial⟩
  obtain ⟨S0, w, b, hw', ok, hr, hwv, hbv⟩ := wP_ok hs
  have ew : w.eval E = BitVec.ofNat 64 (x.subLen * (x.start i + j)) := by
    rcases hwv with rfl | rfl
    · show BinOp.apply .mul .W64 (E.load 1 0 8) (E.regs .r12) = _
      rw [g2, hv, n3, ProverX64V3Clmul.Trace.mul_apply]
    · show BinOp.apply .mul .W64 (E.regs .r12) (E.load 1 0 8) = _
      rw [g2, hv, n3, ProverX64V3Clmul.Trace.mul_apply, Nat.mul_comm]
  have eb : b.eval E = x.srcAt line.1 i j + BitVec.ofNat 64 (64 * (ℓ + 1)) := by
    rcases hbv with rfl | rfl
    · show BinOp.apply .add .W64 (E.regs .rbp) (BitVec.ofNat 64 (64 * (ℓ + 1))) = _
      rw [hv, n2, ProverX64V3Clmul.Trace.add_apply]
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 (64 * (ℓ + 1))) (E.regs .rbp) = _
      rw [hv, n2, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm]
  have edst : (dstV 2 w (224 - 8 * ℓ)).eval E = x.lineAt t o i j (ℓ + 1) := dstV_eval f3 g3 ew f4
  have fin : ∀ s1 : MachineState, Match E S0 s1.data → s1.pc = Kraken.label! "memcpy" →
      retOf s1.data = Host.addrOf (k + (lineW (ℓ + 1)).mid) →
      Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
        (RowMid D x k ka kf kr kl N0 c m0 γ line len d0 t o i j (ℓ + 1)) s1 := by
    intro s1 hm' hpc' hret'
    obtain ⟨u1, u2, -, u4⟩ := slots_leaf hm' hwf hb0 ok
    rw [hE0] at u1 u2 u4
    obtain ⟨⟨q1, q2, q3⟩, q4, q5, q6, q7⟩ := first_get hm' hr (fun w hw => List.mem_append_left _ hw) edst eb l2 l3
    refine head_call H L (by omega) R.cooked H.held hpc' hret' ?_ (hm'.df.trans (hdE.trans H.df)) u1 u2
      (Frame.keep H.frame (fun w hw => cosL_at hw) fun u h8 hu => ?_) rfl rfl q1 q2 q3 q4 q5 q6 q7 fun h7 => ⟨?_, ?_⟩
    · refine (regs_get hm' hr (r := .rsp) (v := .ptr 0 0) (by simp [firstRs])).trans ?_
      rw [hE]
      exact (ofInt_zero _).symm
    · have h := u4 u hu (by omega) fun w hw => absurd hw List.not_mem_nil
      rwa [fr_add, Nat.zero_add] at h
    · exact (regs_get hm' hr (r := .rbp) (v := .reg .rbp) (by simp [keepM, h7])).trans ((hv _).trans n2)
    · exact (regs_get hm' hr (r := .r12) (v := .reg .r12) (by simp [keepM, h7])).trans ((hv _).trans n3)
  subst hE
  refine Eventually.bindR (toRun (go C.at_.code hw' hwf ⟨rfl, trivial⟩ (rd_ro C.stk_fr hrs)
    (wr_ro C.stk_fr hro) R.pc hm (R := fun s1 => Match (wenv st.data ((fr m0 0, 328) :: [(x.aSub, 8), (x.aOut, 8)])
      [1, 2] (fun _ => 0) (Host.addrOf (k + (lineW (ℓ + 1)).mid)).toBitVec) S0 s1.data ∧
      s1.pc = Kraken.label! "memcpy" ∧ retOf s1.data = Host.addrOf (k + (lineW (ℓ + 1)).mid)) ⟨?_, trivial⟩))
    fun s1 ⟨h1, h2, h3⟩ => fin s1 h1 h2 h3
  rintro s ⟨hm', -, hpc'⟩
  refine .done _ ⟨hm', hpc'.1.trans ?_, hpc'.2⟩
  show Int64.ofBitVec (Env.regs _ .rbx) = _
  rw [hv, n1]
  exact Int64.ofBitVec_toBitVec _

/-- **The lines of a row**, from its line `ℓ`. -/
theorem row_lines (L : LineIx x c t o i j) : ∀ (n ℓ : Nat) (st : MachineState), ℓ + n = 7 →
    RowMid D x k ka kf kr kl N0 c m0 γ line len d0 t o i j ℓ st →
    Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ))
        (RowDone D x k ka kf kr kl N0 c m0 γ line len d0 t o i j 7) st
  | 0, ℓ, st, h, R => by
    obtain rfl : ℓ = 7 := h
    exact row_full R L (by decide)
  | n + 1, ℓ, st, h, R =>
    (row_full R L (by omega)).bindR fun s1 R1 => (row_step R1 L (by omega)).bindR fun s2 R2 =>
      row_lines L n (ℓ + 1) s2 (by omega) R2

omit [Host] in
/-- A test of two numbers. -/
theorem eq_eval [Kraken.Labels] {env : Env} {a b : Sym} {u v : Nat} (ha : a.eval env = BitVec.ofNat 64 u)
    (hb : b.eval env = BitVec.ofNat 64 v) (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval env = decide (u = v) := by
  show (low .W64 (a.eval env) == low .W64 (b.eval env)) = _
  rw [low_W64, low_W64, ha, hb, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg BitVec.toNat h
  rwa [toNat_ofNat_lt hu, toNat_ofNat_lt hv] at this

/-- **The environment of a walk over the frame only.** -/
theorem Cx.fr_only (C : Cx D x k ka kf kr kl N0 c m0 γ st.data.dmem) (hrsp : rspOf st.data = fr m0 8)
    {ret : BitVec 64} :
    (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) ret).WFRo ∧
      Match (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) ret) sJ st.data ∧
      (∀ p ∈ [(fr m0 0, 328)], ∀ q, InRange p.1 p.2 q → Rd1 D x c m0 γ q) ∧
      ∀ (r : Nat) (p : BitVec 64 × Nat), [(fr m0 0, 328)][r]? = some p → r ∉ ([] : List Nat) →
        ∀ q, InRange p.1 p.2 q → Wr1 D x c m0 γ q :=
  have hro : ∀ r, 0 < r → r ≤ ([] : List (BitVec 64 × Nat)).length → r ∈ ([] : List Nat) := fun r h1 h2 => by
    simp only [List.length_nil] at h2
    omega
  have hrs : ∀ p ∈ ([] : List (BitVec 64 × Nat)), RoReg D x c m0 γ st.data.dmem p := fun p hp =>
    absurd hp List.not_mem_nil
  ⟨wf_ro C.stk_fr hrs hro, match_ofMachine_ro ⟨rfl, trivial⟩ ⟨hrsp.trans (fr_add m0 0 8).symm, trivial⟩ trivial trivial
    trivial, rd_ro C.stk_fr hrs, wr_ro C.stk_fr hro⟩

/-- **After the last line of a row**: the next row, or the end of the coset. -/
theorem row_next (R : RowDone D x k ka kf kr kl N0 c m0 γ line len d0 t o i j 7 st) (L : LineIx x c t o i j) :
    Eventually (step1Acc (Rd1 D x c m0 γ) (Wr1 D x c m0 γ) Host.exe) (fun s =>
      (j + 1 < (x.live i).length ∧ RowAt D x k ka kf kr kl N0 c m0 γ line len d0 t o i (j + 1) s) ∨
        (j + 1 = (x.live i).length ∧ s.pc = Host.addrOf (k + 168) ∧
          Loop D x k ka kf kr kl N0 c m0 γ line len d0 (cosL x m0 (cellOf D c) line.1 t o i) t o (x.start i + (j + 1))
              0 s.data ∧ Staged x line.1 t o s.data.dmem)) st := by
  have H := R.loop
  have C := H.cx
  have hlen := (C.at_.words.coset i L.coset).len.1
  have hj := L.row
  obtain ⟨hwf, hm, hRd, hWr⟩ := C.fr_only (ret := 0) H.rsp
  have hbx := R.last rfl
  have f1 : (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0).load 0 248 8 = BitVec.ofNat 64 (x.live i).length :=
    H.frame.load rfl (cosL_sub (by simp [cosL, cosW]))
  have hcond := eq_eval (env := wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0) (a := .load 0 248 8) (b := .reg .rbx)
    f1 hbx hlen (by omega)
  obtain ⟨S0, hw, m1, r1⟩ := wU_ok
  have fin : ∀ s : MachineState, Match (wenv st.data [(fr m0 0, 328)] [] (fun _ => 0) 0) S0 s.data →
      Loop D x k ka kf kr kl N0 c m0 γ line len d0 (cosL x m0 (cellOf D c) line.1 t o i) t o (x.start i + (j + 1)) 0
          s.data ∧
        reg s.data .rbx = BitVec.ofNat 64 (j + 1) ∧ ∀ q, s.data.dmem.get? q = st.data.dmem.get? q := fun s hm' => by
    have hd : ∀ q, s.data.dmem.get? q = st.data.dmem.get? q := same_leaf hm' hwf m1
    refine ⟨H.next (fun q hq => by rw [hd]; exact hq) (fun q _ => hd q)
      ((regs_get hm' r1 (r := .rsp) (v := .ptr 0 8) (by simp)).trans (fr_add m0 0 8)) (hm'.df.trans H.df)
      ((Frame.keep H.frame (fun _ hw => cosL_at hw) fun u _ _ => hd _).sub fun w hw => cosL_sub hw) ?_,
      (regs_get hm' r1 (r := .rbx) (v := .reg .rbx) (by simp)).trans hbx, hd⟩
    refine (H.held.of_iff fun r _ l _ hp => ?_).keep fun r _ _ l _ _ u _ => hd _
    unfold Prog at hp ⊢
    omega
  refine go C.at_.code hw hwf ⟨trivial, trivial, trivial⟩ hRd hWr R.pc hm ⟨?_, ?_, trivial⟩
  · rintro s ⟨hm', ⟨h1, -⟩, hpc⟩
    have h1 : (SBool.cmp .eq .W64 (.load 0 248 8) (.reg .rbx)).eval _ = true := h1
    rw [hcond, decide_eq_true_iff] at h1
    obtain ⟨a1, a2, a3⟩ := fin s hm'
    exact .done _ (.inr ⟨h1.symm, hpc, a1, (R.cooked.keep H L.coset (fun q _ => a3 q) L.lo L.hi L.oct).1⟩)
  · rintro s ⟨hm', ⟨h1, -⟩, hpc⟩
    have h1 : (SBool.cmp .eq .W64 (.load 0 248 8) (.reg .rbx)).eval _ = false := h1
    rw [hcond, decide_eq_false_iff_not] at h1
    obtain ⟨a1, a2, a3⟩ := fin s hm'
    exact .done _ (.inl ⟨by omega, hpc, a2, a1, R.cooked.keep H L.coset (fun q _ => a3 q) L.lo L.hi L.oct⟩)

/-- **The loop over the live rows of a coset**, from its row `j`. -/
theorem rows_run (hlo : c.start ≤ t) (hhi : t < c.stop) (ho : o < x.n / 8) (hi : i < x.cnt) :
    ∀ (n j : Nat) (st : MachineState), j + n + 1 = (x.live i).length →
        RowAt D x k ka kf kr kl N0 c m0 γ line len d0 t o i j st →
      Eventually (RunStepIn Host.exe D.rt.loose (Rd1 D x c m0 γ) (Wr1 D x c m0 γ)) (fun s => s.pc = Host.addrOf (k + 168) ∧
        Loop D x k ka kf kr kl N0 c m0 γ line len d0 (cosL x m0 (cellOf D c) line.1 t o i) t o (x.start (i + 1)) 0
            s.data ∧
          Staged x line.1 t o s.data.dmem) st := by
  intro n
  induction n with
  | zero =>
    intro j st hj R
    have L : LineIx x c t o i j := ⟨hlo, hhi, ho, hi, by omega⟩
    refine (row_start R L).bindR fun s1 R1 => (row_lines L 7 0 s1 rfl R1).bindR fun s2 R2 =>
      (toRun (row_next R2 L)).monoR fun s3 h => ?_
    rcases h with ⟨h, -⟩ | ⟨h, h1, h2, h3⟩
    · omega
    · refine ⟨h1, ?_, h3⟩
      rw [(h2.cx.at_.shape.coset i hi).next, ← h]
      exact h2
  | succ n ih =>
    intro j st hj R
    have L : LineIx x c t o i j := ⟨hlo, hhi, ho, hi, by omega⟩
    refine (row_start R L).bindR fun s1 R1 => (row_lines L 7 0 s1 rfl R1).bindR fun s2 R2 =>
      (toRun (row_next R2 L)).bindR fun s3 h => ?_
    rcases h with ⟨h, R3⟩ | ⟨h, -⟩
    · exact ih (j + 1) s3 (by omega) R3
    · omega

end

end

#guard_axioms rows_run

end ProverX64V3Clmul.Ntt.Rebuild
