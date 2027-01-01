module

public import ProverAsm.Bus.X64.Table.Jobs.BlockStep
import Elf.X64.Sym.Div

/-!
# Control code between stretches, by one check a segment

- `goes` checks a walk: each leaf either has one of the conditions `bad`, or stops at `j`, changes no register but `ch`, writes only the ranges, and has the
  given values in registers and places. `PSt.to` is its use: what the machine holds at `j`, the conditions `bad` excluded by the proof.
- `quot_step`: a division as the compiler writes it, by 64 bits or, when both numbers are below `2^32`, by 32.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Bus
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- **The check of a segment** from `i` to `j`. -/
def goes (p : Ph) (cs : List Nat) (i j : Nat) (ch : List Reg64) (regs : List (Reg64 × Sym)) (mem : List (Loc × Sym)) (bad : List (SBool × Bool)) : Bool :=
  match run code (jumpTable code) cs i (p.S []) with
  | some lv => lv.all fun lf ↦ (match lf.stop with | .at _ => true | _ => false) && (lf.conds.any (fun c ↦ bad.any fun c' ↦ decide (c = c')) ||
      (decide (lf.stop = .at j) && writesWithin lf.S p.lim && sameRegs (p.S []) lf.S ch && regs.all (fun q ↦ decide (lf.S.reg q.1 = some q.2)) &&
        mem.all fun q ↦ decide (symAt lf.S q.1 = some q.2)))
  | none => false

/-- The sites of a division of the register `n` by `d`: the choice at `i`, then `div` of 64 bits at `s`, or of 32 at `s'`. -/
def quotOk (i s s' : Nat) (n d : Reg64) : Bool :=
  let c : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg n) (.reg d)) (.lit 32)) (.lit 0)
  goes cp [s, s'] i s [.rax, .rdx] [(.rax, .reg n), (.rdx, .lit 0)] [] [(c, true), (.not c, false)] &&
    goes cp [s, s'] i s' [.rax, .rdx] [(.rax, .un .trunc .W32 (.reg n)), (.rdx, .lit 0)] [] [(c, false), (.not c, true)] &&
    decide (FoldAndMessageClosure0Closure1.code[s]? = some (divDir .W64 d)) && decide (FoldAndMessageClosure0Closure1.code[s']? = some (divDir .W32 d)) && !(d == .rax) && !(d == .rdx)

end

public section

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState}

/-- **A segment of control code.** -/
theorem PSt.to (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) {p : Ph} {bs : List (BitVec 64 × Nat)} (hr : Rgs x p bs) (h : Good x) {i : Nat}
    {b : Nat → BitVec 64} {tab : Tab} (s : PSt p bs k i st.data [] b tab st) {cs : List Nat} {j : Nat} {ch : List Reg64} {regs : List (Reg64 × Sym)} {mem : List (Loc × Sym)}
    {bad : List (SBool × Bool)} (hc : goes p cs i j ch regs mem bad = true) (hbad : ∀ q ∈ bad, q.1.eval (p.env bs st.data) ≠ q.2) {L : List (Nat × Nat)} (hl : ∀ q ∈ p.lim, q.1 = 0 → q.2 ∈ L)
    {W : BitVec 64 → Prop} (hW : ∀ q ∈ p.lim, 0 < q.1 → ∀ a n, bs[q.1]? = some (a, n) → ∀ u, a.toNat + q.2.1 ≤ u.toNat → u.toNat < a.toNat + q.2.2 → W u) {R : MachineState → Prop}
    (cont : ∀ st', Did x (Host.addrOf (k + j)) ch L W st st' → (∀ q ∈ regs, reg st'.data q.1 = q.2.eval (p.env bs st.data)) →
      (∀ q ∈ mem, p.at bs st'.data q.1 = q.2.eval (p.env bs st.data)) → Eventually tr R st') : Eventually tr R st := by
  unfold goes at hc
  split at hc
  · rename_i lv hw
    rw [List.all_eq_true] at hc
    refine s.walk hlift hpl (hr.inB h) hw (allOf_of_forall fun lf hlf ↦ ?_) (allOf_of_forall fun lf hlf st' ⟨hm, hcs, hpc⟩ ↦ ?_)
    · have := hc lf hlf
      rw [Bool.and_eq_true] at this
      cases hs : lf.stop <;> rw [hs] at this <;> first | trivial | (exact absurd this.1 Bool.false_ne_true)
    · have := hc lf hlf
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, List.all_eq_true] at this
      rcases this.2 with ⟨c, h1, c', h2, rfl⟩ | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
      · exact absurd (mem_of_allOf hcs h1) (hbad c h2)
      · rw [h1] at hpc
        have D := leaf_did hr h s hm h2 h3 hl hW
        rw [show st'.pc = _ from hpc] at D
        exact cont st' D (fun q hq ↦ hm.regs _ _ (h4 q hq)) fun q hq ↦ s.sym_eq hm (h5 q hq)
  · cases hc

/-- **A division step**, on the machine: the high half of the dividend is zero, the divisor is not. -/
theorem div_m {Rd Wr : BitVec 64 → Prop} {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} {i : Nat} (hk : [divDir w r].IsInfixAt Host.prog i) {m : MachineData}
    (hdx : low w (m.regs.get64 .rdx) = 0) (hb : low w (m.regs.get64 r) ≠ 0) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (i + 1) ∧ reg st'.data .rax = udivW w (m.regs.get64 .rax) (m.regs.get64 r) ∧
      reg st'.data .rdx = umodW w (m.regs.get64 .rax) (m.regs.get64 r) ∧ (∀ q, q ≠ .rax → q ≠ .rdx → st'.data.regs.get64 q = m.regs.get64 q) ∧
      st'.data.dmem = m.dmem ∧ st'.data.df = m.df) ⟨m, Host.addrOf i⟩ := by
  let env : Env := Env.ofMachine m [] fun n ↦ if n = 0 then udivW w (m.regs.get64 .rax) (m.regs.get64 r) else umodW w (m.regs.get64 .rax) (m.regs.get64 r)
  have hm : Match env (Sym.init []) m := match_init (fun _ _ ↦ rfl) (fun _ _ h ↦ by cases h) rfl (fun _ _ h ↦ by simp at h) (fun _ _ h ↦ by cases h) (fun _ _ h ↦ by cases h)
    (fun _ _ _ h ↦ by cases h) rfl
  refine (step_divAcc (i := 0) (j := 1) hw hk hm hdx hb rfl rfl).monoR fun st' ⟨h1, h2⟩ ↦ ⟨h1, h2.regs .rax _ rfl, h2.regs .rdx _ rfl, fun q h3 h4 ↦ ?_, ?_, h2.df⟩
  · have : (afterDiv 0 1 (Sym.init [])).reg q = some (.reg q) := by cases q <;> first | rfl | exact absurd rfl h3 | exact absurd rfl h4
    exact h2.regs q _ this
  · exact Std.ExtHashMap.ext_getElem? fun a ↦ h2.outside a fun _ _ _ h ↦ by simp [env, Env.ofMachine] at h

omit [Host] in
theorem placed_at {i : Nat} {d : Directive} [Host] (hp : Placed code k) (h : FoldAndMessageClosure0Closure1.code[i]? = some d) : [d].IsInfixAt Host.prog (k + i) :=
  NativeRustcX64.Sym.Cfg.placed_infix hp h

/-- **A division as the compiler writes it.** -/
theorem quot_step (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed code k) {i s s' : Nat} {n d : Reg64} (hc : quotOk i s s' n d = true) (h : AtF x k i st) {N D : Nat}
    (hn : reg st.data n = BitVec.ofNat 64 N) (hd : reg st.data d = BitVec.ofNat 64 D) (hN : N < 2 ^ 64) (hD : D < 2 ^ 64) (h0 : 0 < D) {R : MachineState → Prop}
    (cont : ∀ st' e, e = s + 1 ∨ e = s' + 1 → Did x (Host.addrOf (k + e)) [.rax, .rdx] [] (fun _ ↦ False) st st' → reg st'.data .rax = BitVec.ofNat 64 (N / D) →
      reg st'.data .rdx = BitVec.ofNat 64 (N % D) → Eventually tr R st') : Eventually tr R st := by
  unfold quotOk at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  obtain ⟨hr, s0⟩ := h.ctl (vl := []) (fun _ hm ↦ by cases hm)
  let env := cp.env [(rspOf x.m0 - 2080#64, 2088)] st.data
  have ec : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg n) (.reg d)) (.lit 32)) (.lit 0)).eval env = decide (N < 2 ^ 32 ∧ D < 2 ^ 32) := by
    have e1 : (Sym.bin .shr .W64 (.bin .or .W64 (.reg n) (.reg d)) (.lit 32)).eval env = (BitVec.ofNat 64 N ||| BitVec.ofNat 64 D) >>> 32 := by
      show BinOp.apply .shr .W64 (BinOp.apply .or .W64 (reg st.data n) (reg st.data d)) 32#64 = _
      simp only [BinOp.apply, low_W64, ext_W64, hn, hd]
      rfl
    have e2 : ((BitVec.ofNat 64 N ||| BitVec.ofNat 64 D) >>> 32 = 0#64) ↔ (N < 2 ^ 32 ∧ D < 2 ^ 32) := by
      constructor
      · intro he
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hD, Nat.shiftRight_eq_div_pow, Nat.zero_mod] at this
        have hh := (Nat.div_eq_zero_iff_lt (by decide)).1 this
        exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or hh, Nat.lt_of_le_of_lt Nat.right_le_or hh⟩
      · rintro ⟨a, b⟩
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hD, Nat.shiftRight_eq_div_pow, Nat.zero_mod]
        exact Nat.div_eq_of_lt (Nat.or_lt_two_pow a b)
    simp only [SBool.eval, CmpOp.apply, low_W64]
    rw [e1]
    by_cases hh : N < 2 ^ 32 ∧ D < 2 ^ 32
    · simp only [e2.2 hh, hh, and_self, decide_true]; rfl
    · simp only [hh, decide_false, beq_eq_false_iff_ne, ne_eq]
      exact fun he ↦ hh (e2.1 he)
  have ec' : (SBool.not (.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg n) (.reg d)) (.lit 32)) (.lit 0))).eval env = !decide (N < 2 ^ 32 ∧ D < 2 ^ 32) := by
    rw [← ec]; simp only [SBool.eval]
  have fin : ∀ (w : Width) (_ : w = .W32 ∨ w = .W64) (sx : Nat) (_ : sx = s ∨ sx = s') (_ : FoldAndMessageClosure0Closure1.code[sx]? = some (divDir w d)) (s1 : MachineState),
      Did x (Host.addrOf (k + sx)) [.rax, .rdx] [] (fun _ ↦ False) st s1 → (low w (reg s1.data .rax)).toNat = N → (low w (BitVec.ofNat 64 D)).toNat = D → reg s1.data .rdx = 0 → Eventually tr R s1 := by
    intro w hw sx hsx hcode s1 d1 ha hb hx
    have ed : s1.data.regs.get64 d = BitVec.ofNat 64 D := (d1.regs _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h ↦ (by rw [h] at h5; cases h5), fun h ↦ (by rw [h] at h6; cases h6)⟩)).trans hd
    obtain ⟨m1, p1⟩ := s1
    obtain rfl : p1 = Host.addrOf (k + sx) := d1.pc
    refine eventually_trans _ _ _ _ ((div_m (Rd := x.Rd) (Wr := x.Wr) hw (placed_at hpl hcode) (by rw [show m1.regs.get64 .rdx = 0 from hx]; simp [low]) (by
      rw [ed]
      intro he
      rw [he] at hb
      simp at hb
      omega)).of_imp hlift) fun s2 ⟨a1, a2, a3, a4, a5, a6⟩ ↦ ?_
    refine cont s2 (sx + 1) (by omega) ⟨a1, fun q hq ↦ ?_, a6.trans d1.df, fun a ha ↦ by rw [a5]; exact d1.kept a ha, fun a ha ↦ by rw [a5]; exact d1.same a ha⟩ (a2.trans ?_) (a3.trans ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
      exact (a4 q hq.1 hq.2).trans (d1.regs q (by simp [hq]))
    · rw [udivW, show (low w (m1.regs.get64 .rax)).toNat = N from ha, ed, hb]
    · rw [umodW, show (low w (m1.regs.get64 .rax)).toNat = N from ha, ed, hb]
  by_cases hh : N < 2 ^ 32 ∧ D < 2 ^ 32
  · refine PSt.to (L := []) (W := fun _ ↦ False) hlift hpl hr h.good s0 h2 ?_ (by simp [cp]) (by simp [cp]) fun s1 d1 r1 _ ↦ fin .W32 (.inl rfl) s' (.inr rfl) h4 s1 d1 ?_ ?_ (r1 (.rdx, .lit 0) (by simp))
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [show SBool.eval _ _ = _ from ec, decide_eq_true hh]; exact Bool.false_ne_true.symm
      · rw [show SBool.eval _ _ = _ from ec', decide_eq_true hh]; exact Bool.false_ne_true
    · rw [r1 (.rax, .un .trunc .W32 (.reg n)) (by simp)]
      show (low .W32 (UnOp.apply .trunc .W32 (reg st.data n))).toNat = N
      rw [hn]
      simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    · simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  · refine PSt.to (L := []) (W := fun _ ↦ False) hlift hpl hr h.good s0 h1 ?_ (by simp [cp]) (by simp [cp]) fun s1 d1 r1 _ ↦ fin .W64 (.inr rfl) s (.inl rfl) h3 s1 d1 ?_ ?_ (r1 (.rdx, .lit 0) (by simp))
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [show SBool.eval _ _ = _ from ec, decide_eq_false hh]; exact Bool.false_ne_true
      · rw [show SBool.eval _ _ = _ from ec', decide_eq_false hh]; exact Bool.false_ne_true.symm
    · rw [r1 (.rax, .reg n) (by simp), low_W64]
      show (reg st.data n).toNat = N
      rw [hn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
    · rw [low_W64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hD]

end

public theorem quots_ok : (quotOk 102 108 128 .rcx .rdi && quotOk 142 148 168 .rdi .r8 && quotOk 182 188 208 .r8 .r9 && quotOk 222 228 248 .r9 .r11 && quotOk 262 268 283 .rcx .rsi &&
    quotOk 270 277 292 .rdi .rsi && quotOk 285 277 292 .rdi .rsi && quotOk 296 302 317 .r8 .rsi && quotOk 304 311 326 .r9 .rsi && quotOk 319 311 326 .r9 .rsi) = true := by decide +kernel

end ProverAsm.Bus.X64.Table.Fold
