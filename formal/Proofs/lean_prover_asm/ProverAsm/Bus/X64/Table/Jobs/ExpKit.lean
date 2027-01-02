module

public import ProverAsm.Bus.X64.Table.Jobs.EntFin
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure6Closure0Closure1
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::expand`: the kit of its proof

The trampoline aligns its frame to 32 bytes, so how far the frame lies under the claim's entry depends on the entry. The proof takes the frame as that of a stretch of its
own: its 1888 bytes and the 32 below are region `0`, and RSP is at `32` (`AtX`). `FV` is a word of the frame by RSP's offset, `quot_x` a division as the compiler writes it.
-/

namespace ProverAsm.Bus.X64.Table.Exp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE ProverAsm.Runtime
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Whir.Slots
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus
open ProverAsm.Bus.X64.Table.Ent (rgs_of)

@[expose] public section

/-- At the directive `i`, in the aligned frame. -/
structure AtX [Host] (x : Cx) (k i : Nat) (st : MachineState) : Prop where
  good : Good x
  fsz : x.fsz = 1912
  al : (rspOf x.m0 - 1912#64).toNat % 32 = 0
  kept : Kept x.m0.dmem st.data.dmem
  pc : st.pc = Host.addrOf (k + i)
  rsp : rspOf st.data = rspOf x.m0 - 1880#64

/-- The frame's word at RSP's offset `o`. -/
def FV (x : Cx) (d : MachineData) (o : Nat) (v : BitVec 64) : Prop := rdF x d (.mem 0 (32 + o)) = v

/-- The frame alone. -/
def cx : Ph where
  sizes := [1920]
  ro := []
  regs := [(.rsp, .ptr 0 32)]
  lim := []

abbrev fr (x : Cx) (rest : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := (rspOf x.m0 - 1912#64, 1920) :: rest

/-- The sites of a division: the choice at `i`, then `div` of 64 bits at `s`, or of 32 at `s'`. -/
def xquotOk (i s s' : Nat) (n d : Reg64) (tr32 : Bool) : Bool :=
  let c : SBool := .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.reg n) (.reg d)) (.lit 32)) (.lit 0)
  goesX Closure6Closure0Closure1.code cx [] [] [] [s, s'] i s [.rax, .rdx] [(.rax, .reg n), (.rdx, .lit 0)] [] [] [] [(c, true), (.not c, false)] &&
    goesX Closure6Closure0Closure1.code cx [] [] [] [s, s'] i s' [.rax, .rdx] [(.rax, if tr32 then .un .trunc .W32 (.reg n) else .reg n), (.rdx, .lit 0)] [] [] [] [(c, false), (.not c, true)] &&
    decide (Closure6Closure0Closure1.code[s]? = some (divDir .W64 d)) && decide (Closure6Closure0Closure1.code[s']? = some (divDir .W32 d)) && !(d == .rax) && !(d == .rdx)

end

public section

variable [Host] {x : Cx} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st st' : MachineState}

theorem AtX.next {i j : Nat} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} (h : AtX x k i st) (hD : Did x (Host.addrOf (k + j)) ch L W st st') (hr : Reg64.rsp ∉ ch) : AtX x k j st' :=
  ⟨h.good, h.fsz, h.al, h.kept.trans hD.kept, hD.pc, (hD.regs _ hr).trans h.rsp⟩

theorem AtX.rgs {i : Nat} (h : AtX x k i st) {p : Ph} {rest : List (BitVec 64 × Nat)} (h0 : 0 ∉ p.ro)
    (ho : ∀ r a n, rest[r]? = some (a, n) → (r + 1 ∈ p.ro → Obj x a n) ∧ (r + 1 ∉ p.ro → WObj x a n))
    (h1 : ∀ r < rest.length, ∀ r' < rest.length, r + 1 ∉ p.ro → r' + 1 ∉ p.ro → r = r') : Rgs x p (fr x rest) := rgs_of (F := 1912) h.fsz h0 ho h1

omit [Host] in
theorem rsp_x (x : Cx) : rspOf x.m0 - 1880#64 = rspOf x.m0 - 1912#64 + 32#64 := by bv_omega

/-- A stretch without vectors. -/
theorem AtX.start {i : Nat} (h : AtX x k i st) {p : Ph} {rest : List (BitVec 64 × Nat)} (hr : Rgs x p (fr x rest)) (sz : RegionsOk p.sizes (fr x rest)) (hl : p.labels = []) (hw : p.words = []) (hbd : p.bounds = [])
    (hregs : ∀ q ∈ p.regs, st.data.regs.get64 q.1 = q.2.eval (p.env (fr x rest) st.data))
    (ha : ∀ q ∈ p.aliases, q.1.eval (p.env (fr x rest) st.data) = (p.env (fr x rest) st.data).base q.2.1 + BitVec.ofInt 64 q.2.2) : PSt p (fr x rest) k i st.data [] (fun _ ↦ 0) [] st :=
  hr.start h.good h.kept h.pc sz (by rw [hl]; simp) hregs (by rw [hbd]; simp) ha (by rw [hw]; simp) (by simp) (by simp)

theorem AtX.ctl {i : Nat} (h : AtX x k i st) : Rgs x cx (fr x []) ∧ PSt cx (fr x []) k i st.data [] (fun _ ↦ 0) [] st := by
  have hr : Rgs x cx (fr x []) := h.rgs (by decide) (fun r a n h ↦ by cases h) fun r h ↦ by cases h
  refine ⟨hr, h.start hr ⟨rfl, trivial⟩ rfl rfl rfl ?_ (fun _ hm ↦ by cases hm)⟩
  simp only [cx, List.mem_singleton, forall_eq]
  exact h.rsp.trans (rsp_x x)

theorem fv_eval {i : Nat} (h : AtX x k i st) {p : Ph} {bs : List (BitVec 64 × Nat)} (hr : Rgs x p bs) {o : Nat} {v : BitVec 64} (hf : FV x st.data o v) (ho : o ≤ 1880) :
    (Sym.load 0 (32 + o) 8).eval (p.env bs st.data) = v := (at_rdF hr (hr.wf h.good h.kept) (l := .mem 0 (32 + o)) (by simp [frOk, h.fsz]; omega)).trans hf

omit [Host] in
theorem FV.did {pc : Int64} {ch : List Reg64} {L : List (Nat × Nat)} {W : BitVec 64 → Prop} {o : Nat} {v : BitVec 64} (hf : FV x st.data o v) (hD : Did x pc ch L W st st')
    (h : Good x) (hz : x.fsz = 1912) (hW : ∀ a, W a → x.O a) (ho : (offL L (32 + o) && decide (o ≤ 1880)) = true) : FV x st'.data o v := by
  rw [Bool.and_eq_true, decide_eq_true_eq] at ho
  exact (rdF_did hD h hW ho.1 (by omega)).trans hf

/-- A word that a stretch left in the frame. -/
theorem fv_of {i : Nat} (h : AtX x k i st) {p : Ph} {bs : List (BitVec 64 × Nat)} (hr : Rgs x p bs) {o : Nat} {v : BitVec 64} (ho : o ≤ 1880) (hv : p.at bs st.data (.mem 0 (32 + o)) = v) : FV x st.data o v :=
  (at_rdF hr (hr.wf h.good h.kept) (l := .mem 0 (32 + o)) (by simp [frOk, h.fsz]; omega)).symm.trans hv

/-- **A division as the compiler writes it.** -/
theorem quot_x (hlift : ∀ s P, step1Acc x.Rd x.Wr Host.exe s P → tr s P) (hpl : Placed Closure6Closure0Closure1.code k) {i s s' : Nat} {n d : Reg64} {tr32 : Bool} (hc : xquotOk i s s' n d tr32 = true) (h : AtX x k i st) {N D : Nat}
    (hn : reg st.data n = BitVec.ofNat 64 N) (hd : reg st.data d = BitVec.ofNat 64 D) (hN : N < 2 ^ 64) (hD : D < 2 ^ 64) (h0 : 0 < D) {R : MachineState → Prop}
    (cont : ∀ st' e, e = s + 1 ∨ e = s' + 1 → Did x (Host.addrOf (k + e)) [.rax, .rdx] [] (fun _ ↦ False) st st' → reg st'.data .rax = BitVec.ofNat 64 (N / D) →
      reg st'.data .rdx = BitVec.ofNat 64 (N % D) → Eventually tr R st') : Eventually tr R st := by
  unfold xquotOk at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
  obtain ⟨hr, s0⟩ := h.ctl
  let env := cx.env [(rspOf x.m0 - 1912#64, 1920)] st.data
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
  have fin : ∀ (w : Width) (_ : w = .W32 ∨ w = .W64) (sx : Nat) (_ : sx = s ∨ sx = s') (_ : Closure6Closure0Closure1.code[sx]? = some (divDir w d)) (s1 : MachineState),
      Did x (Host.addrOf (k + sx)) [.rax, .rdx] [] (fun _ ↦ False) st s1 → (low w (reg s1.data .rax)).toNat = N → (low w (BitVec.ofNat 64 D)).toNat = D → reg s1.data .rdx = 0 → Eventually tr R s1 := by
    intro w hw sx hsx hcode s1 d1 ha hb hx
    have ed : s1.data.regs.get64 d = BitVec.ofNat 64 D := (d1.regs _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h ↦ (by rw [h] at h5; cases h5), fun h ↦ (by rw [h] at h6; cases h6)⟩)).trans hd
    obtain ⟨m1, p1⟩ := s1
    obtain rfl : p1 = Host.addrOf (k + sx) := d1.pc
    refine eventually_trans _ _ _ _ ((div_m (Rd := x.Rd) (Wr := x.Wr) hw (NativeRustcX64.Sym.Cfg.placed_infix hpl hcode) (by rw [show m1.regs.get64 .rdx = 0 from hx]; simp [low]) (by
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
  · refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr h.good s0 (by simp) h2 ?_ (by simp [cx]) (by simp [cx]) fun s1 d1 r1 _ _ _ ↦ fin .W32 (.inl rfl) s' (.inr rfl) h4 s1 d1 ?_ ?_ (r1 (.rdx, .lit 0) (by simp))
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [show SBool.eval _ _ = _ from ec, decide_eq_true hh]; exact Bool.false_ne_true.symm
      · rw [show SBool.eval _ _ = _ from ec', decide_eq_true hh]; exact Bool.false_ne_true
    · rw [r1 (.rax, if tr32 then .un .trunc .W32 (.reg n) else .reg n) (by simp)]
      cases tr32
      · show (low .W32 (reg st.data n)).toNat = N
        rw [hn]
        simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
      · show (low .W32 (UnOp.apply .trunc .W32 (reg st.data n))).toNat = N
        rw [hn]
        simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega
    · simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
  · refine PSt.toX (vc := []) (L := []) (W := fun _ ↦ False) hlift hpl hr h.good s0 (by simp) h1 ?_ (by simp [cx]) (by simp [cx]) fun s1 d1 r1 _ _ _ ↦ fin .W64 (.inr rfl) s (.inl rfl) h3 s1 d1 ?_ ?_ (r1 (.rdx, .lit 0) (by simp))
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

public theorem xquots_ok : (xquotOk 56 62 82 .r9 .rcx true && xquotOk 96 102 108 .r10 .rcx true && xquotOk 178 184 190 .rdi .rsi true && xquotOk 257 262 268 .rax .r8 false &&
    xquotOk 272 277 282 .rax .r8 false && xquotOk 292 298 304 .rdi .r9 true) = true := by decide +kernel

end ProverAsm.Bus.X64.Table.Exp
