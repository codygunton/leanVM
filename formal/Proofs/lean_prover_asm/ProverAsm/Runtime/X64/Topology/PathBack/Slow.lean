module

public import ProverX64V3Clmul.Shim.StartK.FromUtf8
public import ProverAsm.Runtime.X64.Topology.PathBack.PopContract
public import ProverAsm.Runtime.X64.Topology.PathBack.Val
public import ProverAsm.Runtime.X64.Topology.PathBack.SlowWalks
-- The registers' indices, and the walks' states, which this file unfolds.
import all Kraken.X64.Semantics
import all ProverAsm.Runtime.X64.Topology.PathBack.SlowWalks

/-!
# `os_str::Slice::try_check_public_boundary::slow_path` meets its contract

`utf8Mem`: what the function takes of `from_utf8`, from `FromUtf8Spec`. `utf8_call`: a call on some bytes of the path.
`At39` is the loop over the lengths `i = 2, …, min(x, 4)` of a character that ends at the index `x`; `slow_spec` the
contract.
-/

namespace ProverAsm.Runtime.Topo.PathBack.Slow

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)
open ProverX64V3Clmul.Runtime.OsStrBoundary (code jumpTargets)
open ProverX64V3Clmul.Shim (utf8WidthLabel utf8WidthBytes)

public section

/-- Bytes off a call's stack, as a range apart from it. -/
theorem off_apart {S : Nat} {m : MachineData} {a : BitVec 64} {n : Nat} (h : Off S m a n) (hs : StackOk m S)
    (h0 : 0 < n) : Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
  refine apart_of_off h0 (Nat.succ_pos _) h.2.1 ?_ h.2.2
  have h1 := hs.1
  have h2 := hs.2.1
  unfold NoWrap
  rw [toNat_sub_of_le h1]
  omega

/-- **`from_utf8`'s contract, without its answer.** -/
theorem utf8Mem [Host] {S : Nat} (h : ProverX64V3Clmul.Shim.StartK.FromUtf8Spec S) (hS : 24 ≤ S) : Utf8Mem S := by
  intro m ⟨h1, h2, h3, h4, h5, h6⟩
  have hl : (NativeRustcX64.bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat).length = (reg m .rdx).toNat := by
    rw [NativeRustcX64.bytesOf, List.length_map, List.length_range]
  refine Eventually.mono (h (NativeRustcX64.bytesOf m.dmem (reg m .rsi) (reg m .rdx).toNat) m
    ⟨h2, h1, hS, h3.1, h3.2.1, off_apart h3 h1 (by decide), fun i hi ↦ ?_, hl, by rw [hl]; exact h5,
      by rw [hl]; exact h4.2.1, fun h7 ↦ ?_, h6⟩) fun st ⟨h7, h8, h9, h10, h11, _⟩ ↦
    ⟨h7, h8, h9, h10, out_mono h11 fun q hq ↦ hq.symm⟩
  · rw [hl] at hi
    have h7 := h4.1 i hi
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
    cases h8 : m.dmem.get? (reg m .rsi + BitVec.ofNat 64 i) with
    | none => rw [h8] at h7; cases h7
    | some v => rfl
  · rw [hl]
    refine off_apart h4 h1 (Nat.pos_of_ne_zero fun h8 ↦ h7 ?_)
    exact List.length_eq_zero_iff.mp (hl.trans h8)

/-- `from_utf8`'s table at a call from a function's body. -/
theorem _root_.ProverAsm.Runtime.Topo.PathBack.In.table [Kraken.Labels] {S S' f lo : Nat} {G : BitVec 64 → Prop}
    {rs : List (Nat × Reg64)} {kp : List Reg64} {m0 m : MachineData} (F : Fn S f lo G rs m0) (h : In S f G rs kp m0 m)
    (hr : rspOf m = fr f m0) (hS : f + S' ≤ S) (ht : Utf8Table S m0)
    (hG : ∀ i < utf8WidthBytes.length, ¬ G ((Kraken.label! utf8WidthLabel).toBitVec + BitVec.ofNat 64 i)) :
    Utf8Table S' m := fun t htm ↦ by
  rw [List.mem_singleton] at htm
  subst htm
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := ht _ (List.mem_singleton_self _)
  have hoff : Off S m0 (Kraken.label! utf8WidthLabel).toBitVec utf8WidthBytes.length := by
    refine ⟨h3, h4, fun i hi hs ↦ ?_⟩
    refine not_inRange_of_apart h4 ?_ h5 (Hrk.inRange_at h4 hi) hs
    have h6 := F.stk.1
    have h7 := F.stk.2.1
    unfold NoWrap ProverAsm.Statement.stackOf
    rw [toNat_sub_of_le h6]
    omega
  have h0 : 0 < utf8WidthBytes.length := by
    unfold utf8WidthBytes
    repeat rw [List.length_append]
    repeat rw [List.length_replicate]
    decide
  have hoff' := h.off F hr hS hoff
  exact ⟨⟨fun i hi ↦ (h.get F hoff hi (hG i hi)).trans (h1 i hi), h2⟩, hoff'.1, hoff'.2.1,
    off_apart hoff' (h.stack F hr hS) h0⟩

section
variable [Host] {S S0 k : Nat} {p : BitVec 64} {n x : Nat} {m0 : MachineData}

/-- What the function's run reaches. -/
def Goal (S : Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ MemEff S NoG m0 st.data

/-- **A state of the body.** -/
structure St (S : Nat) (m0 m : MachineData) : Prop where
  i : In S 80 NoG rs kp m0 m
  rsp : reg m .rsp = fr 80 m0 + 8#64
  rbp : reg m .rbp = fr 80 m0 + 72#64

omit [Host] in
theorem fn0 (h : StackOk m0 S) (hS : 80 ≤ S) : Fn S 80 80 NoG [] m0 :=
  ⟨h, hS, Nat.le_refl _, fun _ h ↦ (nomatch h), fun _ hp ↦ hp.elim⟩

omit [Host] in
theorem fn (h : StackOk m0 S) (hS : 80 ≤ S) : Fn S 80 40 NoG rs m0 := (fn0 h hS).re (by decide) (by decide)

omit [Host] in
/-- The body's registers, as the walks name them. -/
theorem St.regs [Kraken.Labels] {m : MachineData} (h : St S m0 m) {E : Env} (hE : EnvOf E m (regsOf 80 m0 [] [])) :
    AllOf (fun q : Reg64 × Sym ↦ m.regs.get64 q.1 = q.2.eval E) body :=
  ⟨h.rsp.trans (hE.ptr (r := 0) (o := 8) rfl rfl).symm, h.rbp.trans (hE.ptr (r := 0) (o := 72) rfl rfl).symm, trivial⟩

/-- **A call of `from_utf8`** on the `len` bytes of the path from its byte `o`. -/
theorem utf8_call (hU : Utf8Mem S0) (hP : SlowPre S p n x m0) (hS : 80 + S0 ≤ S) {st : MachineState} {E : Env} {i : Nat}
    (h : In S 80 NoG rs kp m0 st.data) (hsp : reg st.data .rsp = fr 80 m0) (hbp : reg st.data .rbp = fr 80 m0 + 72#64)
    (hdi : reg st.data .rdi = fr 80 m0 + 16#64) {o len : Nat} (hsi : reg st.data .rsi = p + BitVec.ofNat 64 o)
    (hdx : (reg st.data .rdx).toNat = len) (ho : o + len ≤ n) (hl : len ≤ 4)
    (hpc : Stop.Ok E k st (.call ProverX64V3Clmul.Isa.ConvertsFromUtf8.entryLabel i)) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → St S m0 st'.data → Saved st.data st'.data →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have F := fn hP.stk (Nat.le_trans (Nat.le_add_right 80 S0) hS)
  have hout : Off S0 st.data (fr 80 m0 + BitVec.ofNat 64 16) 24 :=
    h.frameOff F hsp hS (by decide) (by decide) (by decide)
  have hsrc : Off S0 st.data (p + BitVec.ofNat 64 o) len := by
    by_cases h0 : len = 0
    · subst h0
      exact ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), Nat.le_of_lt (BitVec.isLt _), fun _ hi ↦ absurd hi
        (Nat.not_lt_zero _)⟩
    · exact h.off F hsp hS (hP.path.part ho (Nat.pos_of_ne_zero h0))
  refine Eventually.bind (Spec.apply hU hpc.1 ⟨h.stack F hsp hS, h.df, by rw [hdi]; exact hout, by
    rw [hsi, hdx]; exact hsrc, by rw [hdx]; exact Nat.lt_of_le_of_lt hl (by decide), h.table F hsp hS hP.table
      fun _ _ ↦ not_false⟩)
    fun st' ⟨h1, h2, h3⟩ ↦ cont st' (h1.trans hpc.2) ⟨h.call F hsp hS h3 (fun q hq ↦ .inl ?_)
      (by decide), ?_, ?_⟩ h3.saved
  · rw [hdi] at hq
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
    unfold Low
    rw [F.at_ (by omega)]
    omega
  · exact h2.trans (congrArg (· + 8#64) hsp)
  · exact (h3.saved.1 .rbp rfl).trans hbp

/-- **A return** from the body. -/
theorem ret_body {st st1 : MachineState} (h : In S 80 NoG rs kp m0 st.data)
    {E : Env} {L : SState} (hE : EnvOf E st.data (regsOf 80 m0 [] [])) (hm : Match E L st1.data)
    (h1 : In S 80 NoG rs kp m0 st1.data) (hx : exitChk L 80 rs kp = true)
    (hpc : st1.pc = Int64.ofBitVec ((Sym.load 0 80 8).eval E)) : Eventually (step1 Host.exe) (Goal S m0) st1 :=
  .done _ (h.done (Os := []) (Rs := []) hE hm h1 hx hpc)

/-- **The loop's state**: `j` bytes before the index `x` are the next to try, `t` the last length. -/
structure At39 (S : Nat) (p : BitVec 64) (x : Nat) (m0 : MachineData) (t j : Nat) (m : MachineData) : Prop
    extends St S m0 m where
  rbx : reg m .rbx = p + BitVec.ofNat 64 (x - j)
  r12 : reg m .r12 = 1#64 - BitVec.ofNat 64 t
  r14 : (reg m .r14).toNat = j
  r15 : reg m .r15 = fr 80 m0 + 16#64
  it : j ≤ t
  t4 : t ≤ 4
  tx : t ≤ x

omit [Host] in
/-- One byte less from the start. -/
theorem start_dec (p : BitVec 64) {x i : Nat} (h : i + 1 ≤ x) :
    p + BitVec.ofNat 64 (x - i) - 1#64 = p + BitVec.ofNat 64 (x - (i + 1)) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + (i + 1) := ⟨x - (i + 1), by omega⟩
  rw [show y + (i + 1) - i = y + 1 by omega, Nat.add_sub_cancel, BitVec.ofNat_add, ← BitVec.add_assoc]
  exact BitVec.add_sub_cancel _ _

omit [Host] in
theorem last_iff {r t i : Nat} (ht : t ≤ 4) (hi : i ≤ 4) (hr : r = i) :
    1#64 - BitVec.ofNat 64 t + BitVec.ofNat 64 r + 1#64 = 2#64 ↔ i = t := by
  subst hr
  have h1 : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  have h2 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **The loop**, `d` lengths left after this one. -/
theorem at39 (hp : NativeRustcX64.Placed code k) (hU : Utf8Mem S0) (hP : SlowPre S p n x m0) (hS : 80 + S0 ≤ S) (hx : x ≤ n) (t : Nat)
    (d : Nat) : ∀ i (st : MachineState), i + d = t → st.pc = Host.addrOf (k + 39) → At39 S p x m0 t i st.data →
      Eventually (step1 Host.exe) (Goal S m0) st := by
  have hS' : 80 ≤ S := Nat.le_trans (Nat.le_add_right 80 S0) hS
  have F := fn hP.stk hS'
  induction d with
  | zero | succ d ih =>
  intro i st hd hpc h
  have hit := h.it
  have ht4 := h.t4
  have htx := h.tx
  refine h.i.walk hp F [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w39 44 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.toSt.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 hs ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  have hdx : (reg st1.data .rdx).toNat = i := by
    rw [show reg st1.data .rdx = _ from (hm.regs .rdx _ rfl).trans (hE.regv .r14)]; exact h.r14
  refine utf8_call hU hP hS h1 (hE.ptrR hm (r := 0) rfl rfl) ((hm.regs .rbp _ rfl).trans (hE.ptr (r := 0)
    (o := 72) rfl rfl))
    (((hm.regs .rdi _ rfl).trans (hE.regv .r15)).trans h.r15) (o := x - i) (len := i)
    (((hm.regs .rsi _ rfl).trans (hE.regv .rbx)).trans h.rbx) hdx (by omega) (by omega) hpc1 fun st2 hpc2 h2 hsv ↦ ?_
  have rbx2 : reg st2.data .rbx = p + BitVec.ofNat 64 (x - i) :=
    (hsv.1 .rbx rfl).trans ((hE.keepR hm rfl).trans h.rbx)
  have r12' : reg st2.data .r12 = 1#64 - BitVec.ofNat 64 t := (hsv.1 .r12 rfl).trans ((hE.keepR hm rfl).trans h.r12)
  have r14' : reg st2.data .r14 = BitVec.ofNat 64 i :=
    (hsv.1 .r14 rfl).trans ((hE.keepR hm rfl).trans (eq_ofNat h.r14))
  have r15' : reg st2.data .r15 = fr 80 m0 + 16#64 := (hsv.1 .r15 rfl).trans ((hE.keepR hm rfl).trans h.r15)
  clear hm hc hs hE
  refine h2.i.walk hp F [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w44 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc2 (fun E hE ↦ h2.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st3 hE ⟨hm, hc, hpc3⟩ h3 hs ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  have e1 : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r12) (.reg .r14)) (.lit 1)) (.lit 2))).eval
      E = !decide (i = t) := by
    show (!(SBool.cmp .eq .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r12) (.reg .r14)) (.lit 1)) (.lit 2)).eval E) = _
    rw [eq64, add64, add64, hE.regv, hE.regv, show st2.data.regs.get64 .r12 = _ from r12',
      show st2.data.regs.get64 .r14 = _ from r14']
    exact congrArg (!·) (decide_eq_decide.mpr (last_iff ht4 (by omega) rfl))
  rcases hlf with rfl | rfl | rfl
  · exact ret_body h2.i hE hm h3 (by decide) hpc3
  · have h4 := e1.symm.trans hc.1
    have h5 : i ≠ t := fun h5 ↦ by rw [decide_eq_true h5] at h4; exact absurd h4 (by decide)
    first
      | exact absurd hd (by omega)
      | refine ih (i + 1) st3 (by omega) hpc3
          { i := h3
            rsp := (hm.regs .rsp _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
            rbp := (hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 72) rfl rfl)
            rbx := by
              rw [show reg st3.data .rbx = _ from hm.regs .rbx _ rfl, sub64, hE.regv,
                show st2.data.regs.get64 .rbx = _ from rbx2]
              exact start_dec p (by omega)
            r12 := (hE.keepR hm rfl).trans r12'
            r14 := by
              rw [show reg st3.data .r14 = _ from hm.regs .r14 _ rfl]
              refine add_val (hE.regN ((congrArg BitVec.toNat r14').trans ?_)) (lit_toNat (by decide))
                (Nat.lt_of_le_of_lt (show i + 1 ≤ 5 by omega) (by decide))
              rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show i ≤ 4 by omega) (by decide))
            r15 := (hE.keepR hm rfl).trans r15'
            it := by omega
            t4 := ht4
            tx := htx }
  · exact ret_body h2.i hE hm h3 (by decide) hpc3

omit [Host] in
theorem ofNat_neg_two {N : Nat} (hN : N + 2 = 2 ^ 64) : BitVec.ofNat 64 N = -2#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The first length to try, `2`, before the index. -/
theorem first_start (p : BitVec 64) {x : Nat} (h : 2 ≤ x) :
    BitVec.ofNat 64 18446744073709551614 + (BitVec.ofNat 64 x + p) = p + BitVec.ofNat 64 (x - 2) := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 := ⟨x - 2, by omega⟩
  rw [Nat.add_sub_cancel, BitVec.ofNat_add, ofNat_neg_two (N := 18446744073709551614) (by decide)]
  bv_omega

/-- **After the first call.** -/
theorem at22 (hp : NativeRustcX64.Placed code k) (hU : Utf8Mem S0) (hP : SlowPre S p n x m0) (hS : 80 + S0 ≤ S) (hx : x ≤ n)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 22)) (h : St S m0 st.data) (hbx : reg st.data .rbx = p)
    (h14 : (reg st.data .r14).toNat = x) : Eventually (step1 Host.exe) (Goal S m0) st := by
  have hS' : 80 ≤ S := Nat.le_trans (Nat.le_add_right 80 S0) hS
  have F := fn hP.stk hS'
  refine h.i.walk hp F [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w22 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc (fun E hE ↦ h.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 hs ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · exact ret_body h.i hE hm h1 (by decide) hpc1
  · exact ret_body h.i hE hm h1 (by decide) hpc1
  have h2 : St S m0 st1.data := ⟨h1, (hm.regs .rsp _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl),
    (hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 72) rfl rfl)⟩
  have hbx1 : reg st1.data .rbx = p := (hE.keepR hm rfl).trans hbx
  have h141 : (reg st1.data .r14).toNat = x := hE.keepN hm rfl h14
  clear hm hc hs hE
  refine h2.i.walk hp F [] [] (fun _ hr ↦ nomatch hr) .nil (fun _ hr ↦ nomatch hr) w27 0 [] (by decide)
    ⟨rfl, trivial⟩ rfl hpc1 (fun E hE ↦ h2.regs hE) (fun _ _ ↦ trivial) (fun _ _ _ hw ↦ nomatch hw)
    (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st2 hE ⟨hm, hc, hpc2⟩ h3 hs ↦ ?_
  have v14 : ((Sym.reg .r14).eval E).toNat = x := hE.regN h141
  have e1 := ult_val (env := E) (w := .W64) (b := .lit 2) (w64 v14) (w64 (lit_toNat (by decide)))
  have e2 := ult_val (env := E) (w := .W64) (b := .lit 4) (w64 v14) (w64 (lit_toNat (by decide)))
  have hmin : (Sym.ite (.cmp .ult .W64 (.reg .r14) (.lit 4)) (.reg .r14) (.lit 4)).eval E =
      BitVec.ofNat 64 (min x 4) := by
    show (if (SBool.cmp .ult .W64 (.reg .r14) (.lit 4)).eval E = true then (Sym.reg .r14).eval E
      else BitVec.ofNat 64 4) = _
    rw [e2]
    by_cases h4 : x < 4
    · rw [ite_eq_left (decide_eq_true h4), Nat.min_eq_left (by omega)]
      exact eq_ofNat v14
    · rw [ite_eq_right (by rw [decide_eq_false h4]; decide), Nat.min_eq_right (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact ret_body h2.i hE hm h3 (by decide) hpc2
  have h4 := of_decide_eq_false (e1.symm.trans hc.1)
  refine at39 hp hU hP hS hx (min x 4) (min x 4 - 2) 2 st2 (by omega) hpc2
    { i := h3
      rsp := (hm.regs .rsp _ rfl).trans (hE.ptr (r := 0) (o := 8) rfl rfl)
      rbp := (hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 72) rfl rfl)
      rbx := by
        rw [show reg st2.data .rbx = _ from hm.regs .rbx _ rfl, add64, add64, eq_ofNat v14, hE.regv,
          show st1.data.regs.get64 .rbx = p from hbx1]
        exact first_start p (by omega)
      r12 := by
        rw [show reg st2.data .r12 = _ from hm.regs .r12 _ rfl, sub64, hmin]
        rfl
      r14 := by rw [show reg st2.data .r14 = _ from hm.regs .r14 _ rfl]; exact lit_toNat (by decide)
      r15 := (hm.regs .r15 _ rfl).trans (hE.ptr (r := 0) (o := 16) rfl rfl)
      it := by omega
      t4 := by omega
      tx := by omega }

/-- **The function's run.** -/
theorem run_ok (hp : NativeRustcX64.Placed code k) (hU : Utf8Mem S0) (hP : SlowPre S p n x m0) (hS : 80 + S0 ≤ S) :
    Eventually (step1 Host.exe) (Goal S m0) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hS' : 80 ≤ S := Nat.le_trans (Nat.le_add_right 80 S0) hS
  have F0 := fn0 hP.stk hS'
  refine (In.start (kp := kp) F0 hP.df).walk hp F0 (st := ⟨m0, Host.addrOf (k + 0)⟩) [] [] (fun _ hr ↦ nomatch hr) .nil
    (fun _ hr ↦ nomatch hr) wEntry 22 [] (by decide) ⟨rfl, trivial⟩ rfl rfl
    (fun E hE ↦ ⟨fr_top.symm.trans (hE.ptr (r := 0) (o := 80) rfl rfl).symm, trivial⟩) (fun _ _ ↦ trivial)
    (fun _ _ _ hw ↦ nomatch hw) (fun _ _ _ hq ↦ absurd hq inLim_nil) fun lf hlf E st1 hE ⟨hm, hc, hpc1⟩ h1 hs ↦ ?_
  have vsi : ((Sym.reg .rsi).eval E).toNat = n := hE.regN hP.rsi
  have vdx : ((Sym.reg .rdx).eval E).toNat = x := hE.regN hP.rdx
  have e0 : (SBool.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = !decide (n < x) := by
    show (!(SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx)).eval E) = _
    rw [ult_val (w := .W64) (w64 vsi) (w64 vdx)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · -- The first call: the bytes after the index, at most four.
    have hx : x ≤ n := by
      have h2 := e0.symm.trans hc.1
      refine Nat.not_lt.mp fun h3 ↦ ?_
      rw [decide_eq_true h3] at h2
      exact absurd h2 (by decide)
    have vk : ((Sym.bin .sub .W64 (.reg .rsi) (.reg .rdx)).eval E).toNat = n - x := sub_val vsi vdx hx
    have h2 : In S 80 NoG rs kp m0 st1.data := h1.save (saves_written (Os := []) (Rs := []) hE hm (rs := rs) (by decide)
      (by decide))
    have hdx : (reg st1.data .rdx).toNat = min (n - x) 4 := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx _ rfl]
      show (if (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .rsi) (.reg .rdx)) (.lit 4)).eval E = true then
        (Sym.bin .sub .W64 (.reg .rsi) (.reg .rdx)).eval E else BitVec.ofNat 64 4).toNat = _
      rw [ult_val (w := .W64) (b := .lit 4) (w64 vk) (w64 (lit_toNat (by decide)))]
      by_cases h4 : n - x < 4
      · rw [ite_eq_left (decide_eq_true h4), vk, Nat.min_eq_left (by omega)]
      · rw [ite_eq_right (by rw [decide_eq_false h4]; decide), Nat.min_eq_right (by omega)]
        rfl
    refine utf8_call hU hP hS h2 (hE.ptrR hm (r := 0) rfl rfl)
      ((hm.regs .rbp _ rfl).trans (hE.ptr (r := 0) (o := 72) rfl rfl))
      ((hm.regs .rdi _ rfl).trans (hE.ptr (r := 0) (o := 16) rfl rfl)) (o := x) (len := min (n - x) 4) ?_ hdx (by omega)
      (by omega) hpc1 fun st2 hpc2 h3 hsv ↦ ?_
    · rw [show reg st1.data .rsi = _ from hm.regs .rsi _ rfl, add64, hE.regv, eq_ofNat vdx]
      exact congrArg (· + _) hP.rdi
    · refine at22 hp hU hP hS hx hpc2 h3 ((hsv.1 .rbx rfl).trans (((hm.regs .rbx _ rfl).trans
        (hE.regv .rdi)).trans hP.rdi)) ?_
      exact (congrArg BitVec.toNat ((hsv.1 .r14 rfl).trans (hm.regs .r14 _ rfl))).trans vdx
  · -- An index past the end.
    have h2 : In S 80 NoG [] [.rbx, .rbp, .r12, .r13, .r14, .r15] m0 st1.data :=
      ⟨h1.kept, h1.same, h1.ret, fun _ h ↦ (nomatch h), fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hE.keepR hm rfl, h1.df⟩
    exact .done _ ((In.start (kp := [.rbx, .rbp, .r12, .r13, .r14, .r15]) F0 hP.df).done (Os := []) (Rs := []) hE hm h2
      (by decide) hpc1)

/-- **`slow_path` meets its contract.** -/
theorem slow_spec (hp : NativeRustcX64.Placed code k) (hU : Utf8Mem S0) (hS : 80 + S0 ≤ S) : SlowPathSpec S := by
  intro p n x m0 hP
  rw [show Kraken.label! slowPathLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  exact run_ok hp hU hP hS

end

end

end ProverAsm.Runtime.Topo.PathBack.Slow
