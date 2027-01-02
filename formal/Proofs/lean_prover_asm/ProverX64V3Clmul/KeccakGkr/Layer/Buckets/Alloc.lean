module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Enter
import ProverAsm.Heavy

/-!
# A new slot's blocks (x86-64)

`Hs`: the blocks that the claim holds. `Cl.slot` (`20 → 39`, `75`): the worker's slot, empty or full. `Cl.call`: a call of `calloc`, the end of a segment.
`Cl.test`: what follows it, the claim's stop if it failed. `Cl.store` (`62 → 75`): the slot's words.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)

@[expose] public section

/-- **The blocks `bs` in the claim's hands**: data memory off its own bytes, and apart. -/
structure Hs [Host] (S : Nat) (R W : BitVec 64 → Prop) (m0 : MachineData) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop where
  each : ∀ b ∈ bs, 0 < b.2 ∧ Mapped d b.1 b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 ∧ ∀ q, InRange b.1 b.2 q → ¬ AllocRd S R W m0 [] q
  pw : bs.Pairwise fun a b ↦ ∀ q, InRange a.1 a.2 q → ¬ InRange b.1 b.2 q

/-- The words of the worker's slot `sl`, its blocks at `p1`, `p2`, `p3`. -/
def slW (p1 p2 p3 : BitVec 64) (j : Nat) : BitVec 64 := [1#64, p1, 1#64, 1#64, p2, 1#64, 1536#64, p3, 1536#64].getD j 0

end

public section

section
variable [Host] {rt : Runtime} {S S' k : Nat} {R W : BitVec 64 → Prop} {m0 : MachineData} {bs : List (BitVec 64 × Nat)}

theorem Own.at {d : DataMem} {r : BitVec 64 × Nat} (h : Own R W m0.dmem r) (pm : Pm S R W m0 d) : Own R W d r :=
  ⟨h.pos, fun i hi ↦ by rw [pm.fix _ (h.mem i hi)]; exact h.map i hi, h.nw, h.mem⟩

theorem Own.word {d : DataMem} {r : BitVec 64 × Nat} (h : Own R W m0.dmem r) (pm : Pm S R W m0 d) {o : Nat} (ho : o + 8 ≤ r.2) :
    wordAt d (r.1 + BitVec.ofNat 64 o) = wordAt m0.dmem (r.1 + BitVec.ofNat 64 o) := by
  unfold wordAt
  refine congrArg _ (wordOf_congr fun i hi ↦ ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact pm.fix _ (h.mem _ (by omega))

/-- A word that a walk leaves. -/
theorem gE_w {m m' : MachineData} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {ret : BitVec 64} {Sx : SState} (hwf : (gE m rs ro ret).WFRo) (h : Match (gE m rs ro ret) Sx m')
    {r o n : Nat} {a : BitVec 64} (hr : rs[r]? = some (a, n)) (ho : o + 8 ≤ n) : wordAt m'.dmem (a + BitVec.ofNat 64 o) = (loadSym Sx.mem r o 8).eval (gE m rs ro ret) := by
  have h1 := (h.loadSym_ro hwf (r := r) (b := a) (sz := n) hr ho (Nat.le_refl 8)).1
  have h2 : Mapped m'.dmem (a + BitVec.ofNat 64 o) 8 := fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.kept_ro hwf _ (hwf.mapped r _ _ hr (o + j) (by omega))
  have e : word m'.dmem (a + BitVec.ofNat 64 o) = (loadSym Sx.mem r o 8).eval (gE m rs ro ret) := by
    unfold word
    rw [h1, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (word_eq h2).symm.trans e

omit [Host] in
theorem and_self_eq (x : BitVec 64) : ext .W64 (low .W64 x &&& low .W64 x) = x := by rw [BitVec.and_self, low_W64, ext_W64]

namespace Cl
variable (c : Cl rt S S' R W m0)
include c

/-- **The worker's slot** (`20 → 39`, `75`). -/
theorem slot (hp : Placed code k) {st : MachineState} (h : Bd S k R W m0 20 st) {tb ev vw rn sl : BitVec 64} {w T : Nat} (hax : reg st.data .rax = tb) (hbx : reg st.data .rbx = vw)
    (h15 : reg st.data .r15 = ev) (ov : Own R W m0.dmem (vw, 24)) (on : Own R W m0.dmem (tb + addrOf workerIdDtpoffLabel, 8)) (oe : Own R W m0.dmem (ev, 16))
    (orn : Own R W m0.dmem (rn + 16#64, 8)) (osl : Own R W m0.dmem (sl, 72)) (v1 : wordAt m0.dmem (vw + BitVec.ofNat 64 8) = 1#64) (v2 : wordAt m0.dmem (vw + BitVec.ofNat 64 16) = BitVec.ofNat 64 T)
    (vn : wordAt m0.dmem (tb + addrOf workerIdDtpoffLabel) = BitVec.ofNat 64 w) (ve : wordAt m0.dmem (ev + BitVec.ofNat 64 8) = rn) (hw : w < T) (hT : T < 2 ^ 64)
    (hsl : sl = wordAt m0.dmem vw + BitVec.ofNat 64 (128 * w)) (hlt : (reg m0 .rsi).toNat < (reg m0 .rdx).toNat) {P : MachineState → Prop}
    (cont : ∀ st1, reg st1.data .rbx = sl → reg st1.data .r13 = wordAt m0.dmem (rn + 16#64) → SameOutside st.data.dmem st1.data.dmem (Lo S' m0) → Kept st.data.dmem st1.data.dmem →
      (Bd S k R W m0 39 st1 ∧ wordAt m0.dmem sl = 18446744073709551615#64 ∨ Bd S k R W m0 75 st1 ∧ wordAt m0.dmem sl ≠ 18446744073709551615#64) →
      Eventually (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).tr P st1) : Eventually (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).tr P st := by
  have pm := h.pm
  let rs : List (BitVec 64 × Nat) := [(vw, 24), (tb + addrOf workerIdDtpoffLabel, 8), (ev, 16), (rn + 16#64, 8), (sl, 72)]
  have hrs : ∀ r ∈ rs, Own R W st.data.dmem r := fun r hr ↦ by
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ov.at pm
    · exact on.at pm
    · exact oe.at pm
    · exact orn.at pm
    · exact osl.at pm
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  generalize hE : gE st.data ((frm m0 - 8#64, 10760) :: rs) (List.range' 1 rs.length) 0 = E
  have L0 : (Sym.load 1 0 8).eval E = wordAt m0.dmem vw := by subst hE; rw [gE_ld (a := vw) (n := 24) rfl, ov.word pm (o := 0) (Nat.le_of_ble_eq_true rfl)]; simp only [z]
  have L1 : (Sym.load 1 8 8).eval E = 1#64 := by subst hE; rw [gE_ld (a := vw) (n := 24) rfl, ov.word pm (o := 8) (Nat.le_of_ble_eq_true rfl)]; exact v1
  have L2 : (Sym.load 1 16 8).eval E = BitVec.ofNat 64 T := by subst hE; rw [gE_ld (a := vw) (n := 24) rfl, ov.word pm (o := 16) (Nat.le_of_ble_eq_true rfl)]; exact v2
  have Ln : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 w := by subst hE; rw [gE_ld (a := tb + addrOf workerIdDtpoffLabel) (n := 8) rfl, on.word pm (o := 0) (Nat.le_of_ble_eq_true rfl)]; simp only [z]; exact vn
  have Le : (Sym.load 3 8 8).eval E = rn := by subst hE; rw [gE_ld (a := ev) (n := 16) rfl, oe.word pm (o := 8) (Nat.le_of_ble_eq_true rfl)]; exact ve
  have Lr : (Sym.load 4 0 8).eval E = wordAt m0.dmem (rn + 16#64) := by subst hE; rw [gE_ld (a := rn + 16#64) (n := 8) rfl, orn.word pm (o := 0) (Nat.le_of_ble_eq_true rfl)]; simp only [z]
  have Ls : (Sym.load 5 0 8).eval E = wordAt m0.dmem sl := by subst hE; rw [gE_ld (a := sl) (n := 72) rfl, osl.word pm (o := 0) (Nat.le_of_ble_eq_true rfl)]; simp only [z]
  have l0 : E.load 1 0 8 = wordAt m0.dmem vw := L0
  have l1 : E.load 1 8 8 = 1#64 := L1
  have l2 : E.load 1 16 8 = BitVec.ofNat 64 T := L2
  have ln : E.load 2 0 8 = BitVec.ofNat 64 w := Ln
  have Lsl : slotA.eval E = sl := by
    simp only [slotA, Sym.eval, BinOp.apply, low_W64, ext_W64, l0, l1, ln, hsl]
    refine congrArg (wordAt m0.dmem vw + ·) ?_
    show (BitVec.ofNat 64 w * 1#64) <<< 7 = BitVec.ofNat 64 (128 * w)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hm : Match E slS st.data := by
    subst hE
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, ?_, trivial⟩
    · show rspOf st.data = frm m0 - 8#64 + 8#64
      rw [h.rsp, BitVec.sub_add_cancel]
    · exact hbx.trans (BitVec.add_zero _).symm
    · exact h15.trans (BitVec.add_zero _).symm
    · show reg st.data .rax + addrOf workerIdDtpoffLabel = _ + 0#64
      rw [hax, BitVec.add_zero]; rfl
    · refine Le.trans ?_
      show rn = rn + 16#64 + BitVec.ofInt 64 (-16)
      bv_omega
    · exact Lsl.trans (BitVec.add_zero _).symm
  subst hE
  refine Cl.run (rt := rt) hp (c.regs pm hrs) uSl h.pc hm (fun lf hlf ↦ ?_) fun hwf lf hlf st1 h1 h2 h3 h4 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl <;> trivial
  have hz : ∀ b, SBool.eval (gE st.data ((frm m0 - 8#64, 10760) :: rs) (List.range' 1 rs.length) 0) (.cmp .eq .W64 (.load 5 0 8) (.lit 18446744073709551615)) = b →
      (b = true ↔ wordAt m0.dmem sl = 18446744073709551615#64) := fun b hb ↦ by
    rw [← hb]
    show (low .W64 (Sym.eval _ _) == low .W64 (BitVec.ofNat 64 18446744073709551615)) = true ↔ _
    rw [Ls, low_W64, low_W64, beq_iff_eq]
  have fin : ∀ i, lf.S ∈ [uSl.S1, uSl.S2] → lf.stop = .at i → Bd S k R W m0 i st1 ∧ reg st1.data .rbx = sl ∧ reg st1.data .r13 = wordAt m0.dmem (rn + 16#64) ∧
      SameOutside st.data.dmem st1.data.dmem (Lo S' m0) ∧ Kept st.data.dmem st1.data.dmem := fun i hS hs ↦ by
    obtain ⟨r1, r2, r3, r4, r5⟩ := sl_regs _ hS
    obtain ⟨s1, s2⟩ := c.chg hwf h1 (lim := []) (by simp [writesWithin, r1]) rfl
    have h3 : st1.pc = Host.addrOf (k + i) := by rw [hs] at h3; exact h3
    exact ⟨⟨h3, (h1.regs _ _ r2).trans (by show frm m0 - 8#64 + 8#64 = _; rw [BitVec.sub_add_cancel]), h4.trans h.df, (h1.regs _ _ (r5 .rbp (by simp))).trans h.rbp,
      (h1.regs _ _ (r5 .r12 (by simp))).trans h.r12, (h1.regs _ _ (r5 .r14 (by simp))).trans h.r14, c.step pm s1 s2⟩, (h1.regs _ _ r3).trans Lsl, (h1.regs _ _ r4).trans Lr, s1, s2⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · exfalso
    have hc := h2.1
    have key : BitVec.ofNat 64 T - BitVec.ofNat 64 w ≠ 0#64 := fun e ↦ by
      have e1 : (BitVec.ofNat 64 T).toNat = T := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hT
      have e2 : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      bv_omega
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, l1, l2, ln, BitVec.mul_one, beq_iff_eq] at hc
    split at hc
    · exact absurd hc (by decide)
    · exact key hc
  · obtain ⟨a1, a2, a3, a4, a5⟩ := fin 39 (by simp) rfl
    exact cont st1 a2 a3 a4 a5 (.inl ⟨a1, (hz _ h2.1).1 rfl⟩)
  · obtain ⟨a1, a2, a3, a4, a5⟩ := fin 75 (by simp) rfl
    exact cont st1 a2 a3 a4 a5 (.inr ⟨a1, fun e ↦ absurd ((hz _ h2.2.1).2 e) (by decide)⟩)
  · exfalso
    have hc := h2.1
    change (low .W64 (reg st.data .r14)).ult (low .W64 (reg st.data .r12)) = false at hc
    rw [low_W64, low_W64, h.r14, h.r12, BitVec.ult_eq_decide, decide_eq_false_iff_not] at hc
    exact hc hlt

/-- **What follows a call of `calloc`**: it failed, and the claim stops; or the code goes on. -/
theorem test {stop P : MachineState → Prop} (hp : Placed code k) (hst : ∀ s, ClaimNull (partCalls k) s → stop s) (hP : ∀ s, stop s → P s) {j pf nx jf v : Nat} {Sx Sf : SState}
    (hw : Sym.run code jumps [pf, nx] j fmS = some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0), true)], Sx, .at pf⟩,
      ⟨[(.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0), false)], Sx, .at nx⟩])
    (hS : Sx.mem = [] ∧ Sx.reg .rsp = some (.ptr 0 8) ∧ ∀ r ∈ allRegs, r ≠ .rsp → Sx.reg r = some (.reg r))
    (hf : Sym.run code jumps [] pf fmS = some [⟨[], Sf, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" jf⟩]) (hv : Sf.reg .rdi = some (.lit v)) (hv0 : BitVec.ofNat 64 v ≠ 0#64)
    (hs : .c "calloc" (Host.addrOf (k + j)) VecExit ∈ partCalls k) {st : MachineState} (h : Bd S k R W m0 j st) (why : reg st.data .rax = 0#64 → Host.refuses)
    (cont : ∀ st1, reg st.data .rax ≠ 0#64 → Bd S k R W m0 nx st1 → (∀ r, reg st1.data r = reg st.data r) → (∀ q, st1.data.dmem.get? q = st.data.dmem.get? q) → Kept st.data.dmem st1.data.dmem →
      Eventually (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).tr P st1) : Eventually (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).tr P st := by
  have mt : ∀ {st : MachineState} {ret : BitVec 64}, rspOf st.data = frm m0 → Match (gE st.data [(frm m0 - 8#64, 10760)] [] ret) fmS st.data := fun h ↦
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨by show rspOf _ = frm m0 - 8#64 + 8#64; rw [h, BitVec.sub_add_cancel], trivial⟩ trivial trivial trivial
  by_cases h0 : reg st.data .rax = 0#64
  · have zr : ∀ {st : MachineState} {b : Bool}, reg st.data .rax = 0#64 →
        (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval (gE st.data [(frm m0 - 8#64, 10760)] (List.range' 1 ([] : List (BitVec 64 × Nat)).length) 0) = b → b = true :=
      fun {st b} h0 hb ↦ by
        rw [← hb]
        show (low .W64 (ext .W64 (low .W64 (reg st.data .rax) &&& low .W64 (reg st.data .rax))) == low .W64 (BitVec.ofNat 64 0)) = true
        rw [and_self_eq, h0]
        rfl
    refine ((ClaimNull.of_run (Rd := AllocRd S R W m0 bs) (Wr := AllocWr S W m0 bs) hs h.pc h0 (why h0) ?_).of_lift fun _ P h ↦ .step _ P (.inl (step1Acc_iff.mp h)) fun _ h ↦ .done _ h).monoR fun s hs ↦ hP s (hst s hs)
    refine Cl.runL (fun _ P h ↦ .step _ P h fun _ h ↦ .done _ h) hp (c.regs h.pm (rs := []) fun _ h ↦ (nomatch h)) (ret := 0) hw h.pc (mt h.rsp) (fun lf hlf ↦ ?_) fun hwf lf hlf st1 h1 h2 h3 h4 ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    swap
    · exact absurd (zr h0 h2.1) (by decide)
    obtain ⟨r1, r2, r3⟩ := hS
    obtain ⟨s1, s2⟩ := c.chg hwf h1 (lim := []) (by simp [writesWithin, r1]) rfl
    have e1 : rspOf st1.data = frm m0 := (h1.regs _ _ r2).trans (by show frm m0 - 8#64 + 8#64 = _; rw [BitVec.sub_add_cancel])
    refine Cl.runL (fun _ P h ↦ .step _ P h fun _ h ↦ .done _ h) hp (c.regs (c.step h.pm s1 s2) (rs := []) fun _ h ↦ (nomatch h)) (ret := (Host.addrOf (k + jf)).toBitVec) hf h3 (mt e1) (fun lf hlf ↦ ?_) fun hwf lf hlf st2 h1 h2 h3 h4 ↦ ?_
    · obtain rfl := List.mem_singleton.1 hlf
      rfl
    obtain rfl := List.mem_singleton.1 hlf
    refine .done _ ⟨h3.1, ?_⟩
    rw [show reg st2.data .rdi = _ from h1.regs .rdi _ hv]
    exact ⟨hv0, why h0⟩
  · refine Cl.run (rt := rt) hp (c.regs h.pm (rs := []) fun _ h ↦ (nomatch h)) (ret := 0) hw h.pc (mt h.rsp) (fun lf hlf ↦ ?_) fun hwf lf hlf st1 h1 h2 h3 h4 ↦ ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
      rcases hlf with rfl | rfl <;> trivial
    have hc : ∀ b, (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval (gE st.data [(frm m0 - 8#64, 10760)] (List.range' 1 ([] : List (BitVec 64 × Nat)).length) 0) = b → b = false := fun b hb ↦ by
      rw [← hb]
      show (low .W64 (ext .W64 (low .W64 (reg st.data .rax) &&& low .W64 (reg st.data .rax))) == low .W64 (BitVec.ofNat 64 0)) = false
      rw [and_self_eq, low_W64, low_W64]
      exact beq_false_of_ne h0
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl
    · exact absurd (hc _ h2.1) (by decide)
    obtain ⟨r1, r2, r3⟩ := hS
    obtain ⟨s1, s2⟩ := c.chg hwf h1 (lim := []) (by simp [writesWithin, r1]) rfl
    have e1 : rspOf st1.data = frm m0 := (h1.regs _ _ r2).trans (by show frm m0 - 8#64 + 8#64 = _; rw [BitVec.sub_add_cancel])
    have er : ∀ r, reg st1.data r = reg st.data r := fun r ↦ by
      by_cases hr : r = .rsp
      · rw [hr]; exact e1.trans h.rsp.symm
      · exact h1.regs r _ (r3 r (mem_allRegs r) hr)
    refine cont st1 h0 ⟨h3, e1, h4.trans h.df, (er _).trans h.rbp, (er _).trans h.r12, (er _).trans h.r14, c.step h.pm s1 s2⟩ er (fun q ↦ ?_) s2
    exact h1.sameOutside_within hwf (lim := []) (by simp [writesWithin, r1]) q fun ⟨_, h, _⟩ ↦ (nomatch h)

/-- **A call of `calloc`** ends a segment; the blocks in the claim's hands stay. -/
theorem call {N : Nat} {tb : BitVec 64} {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop} (hp : Placed code k)
    {j j' : Nat} {Sx : SState} (hw : Sym.run code jumps [] j caS = some [⟨[], Sx, .call "calloc" j'⟩])
    (hS : Sx.reg .rsp = some (.ptr 0 0) ∧ Sx.reg .rsi = some (.lit 1) ∧ writesWithin Sx [(0, 0, 8), (0, 7656, 7704)] = true ∧ ∀ r ∈ [Reg64.rbp, .rbx, .r12, .r13, .r14], Sx.reg r = some (.reg r))
    {n : Nat} (hdi : Sx.reg .rdi = some (.lit n)) (h0 : 16 ≤ n) (hn : n < 2 ^ 32) {st : MachineState} (h : Bd S k R W m0 j st) (hb : Hs S R W m0 bs st.data.dmem)
    (next : ∀ (st1 st2 : MachineState) (bs' : List (BitVec 64 × Nat)), Match (gE st.data [(frm m0 - 8#64, 10760), (gotAddr "calloc", 8)] [1] (Host.addrOf (k + j')).toBitVec) Sx st1.data → (gE st.data [(frm m0 - 8#64, 10760), (gotAddr "calloc", 8)] [1] (Host.addrOf (k + j')).toBitVec).WFRo →
      Bd S k R W m0 j' st2 → reg st2.data .rbx = reg st.data .rbx → reg st2.data .r13 = reg st.data .r13 → reg st2.data .r15 = reg st1.data .r15 →
      (∀ o, o + 8 ≤ 10752 → wordAt st2.data.dmem (frm m0 + BitVec.ofNat 64 o) = wordAt st1.data.dmem (frm m0 + BitVec.ofNat 64 o)) → Hs S R W m0 bs' st2.data.dmem →
      (reg st2.data .rax = 0#64 ∧ bs' = bs ∧ Host.refuses ∨ reg st2.data .rax ≠ 0#64 ∧ bs' = (reg st2.data .rax, n) :: bs ∧ (reg st2.data .rax).toNat % 16 = 0 ∧
        ∀ i < n, st2.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) = some 0) → Mid bs' st2.data.dmem ∧ AllocGo rt S tb R W m0 Mid stop End N bs' st2) :
    AllocGo rt S tb R W m0 Mid stop End (N + 1) bs st := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  obtain ⟨r1, r2, r3, r4⟩ := hS
  have og : Own R W m0.dmem (gotAddr "calloc", 8) := ⟨show 0 < 8 by decide, (c.got _ (by decide)).1.1, (c.got _ (by decide)).2, fun i hi ↦ .inr (.inr ⟨"calloc", by decide, by decide, inRange_ofNat hi (by decide)⟩)⟩
  have hm : Match (gE st.data [(frm m0 - 8#64, 10760), (gotAddr "calloc", 8)] [1] (Host.addrOf (k + j')).toBitVec) caS st.data := by
    have h1 := match_ofMachine_ro (m := st.data) (regions := [(frm m0 - 8#64, 10760), (gotAddr "calloc", 8)]) (vars := fun _ ↦ 0) (ret := (Host.addrOf (k + j')).toBitVec) (ro := [1])
      (sregions := [10760, 8]) (known := [(.rsp, .ptr 0 8)]) (labels := []) (bounds := []) (aliases := [(.label "calloc@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by show rspOf st.data = frm m0 - 8#64 + 8#64; rw [h.rsp, BitVec.sub_add_cancel], trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h1.withKnownBytes ?_
    have hw' : WordAt st.data.dmem (gotAddr "calloc") 8 (Kraken.label! "calloc").toBitVec.toNat := (c.got _ (by decide)).1.of_agree fun i hi ↦ h.pm.fix _ (og.mem i hi)
    intro i hi
    show st.data.dmem.get? (gotAddr "calloc" + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add]
    have e := ProverAsm.Runtime.WordAt.get? hw' hi
    rwa [show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]] at e
  rw [AllocGo]
  refine Cl.run (rt := rt) hp (c.regs h.pm (rs := [(gotAddr "calloc", 8)]) fun r hr ↦ by obtain rfl := List.mem_singleton.1 hr; exact og.at h.pm) hw h.pc hm (fun lf hlf ↦ ?_)
    fun hwf lf hlf st1 h1 h2 h3 h4 ↦ ?_
  · obtain rfl := List.mem_singleton.1 hlf
    rfl
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨s1, s2⟩ := c.chg hwf h1 r3 rfl
  have ca : Ca S k R W m0 j' st1 := ⟨h3.2, (h1.regs _ _ r1).trans (BitVec.add_zero _), h4.trans h.df, (h1.regs _ _ (r4 .rbp (by simp))).trans h.rbp, (h1.regs _ _ (r4 .r12 (by simp))).trans h.r12,
    (h1.regs _ _ (r4 .r14 (by simp))).trans h.r14, c.step h.pm s1 s2⟩
  have e1 : reg st1.data .rdi = BitVec.ofNat 64 n := h1.regs _ _ hdi
  have e2 : reg st1.data .rsi = BitVec.ofNat 64 1 := h1.regs _ _ r2
  have en : (reg st1.data .rdi).toNat * (reg st1.data .rsi).toNat = n := by
    rw [e1, e2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
    exact Nat.mul_one n
  refine .done _ (.inr ⟨c.ran s1 s2, .calloc (c.heapCall ca) h3.1 (by rw [en]; omega) fun st2 bs' ⟨hc, hr⟩ ↦ ?_⟩)
  rw [en] at hr
  obtain ⟨b2, hsame⟩ := c.back ca hc
  have hb1 : Hs S R W m0 bs st2.data.dmem := ⟨fun b hm ↦ by
    obtain ⟨x1, x2, x3, x4⟩ := hb.each b hm
    exact ⟨x1, fun i hi ↦ hc.mapped _ (.inr (.inr (.inr (.inr ⟨b, hm, inRange_ofNat hi (by omega)⟩)))) (s2 _ (x2 i hi)), x3, x4⟩, hb.pw⟩
  refine next st1 st2 bs' h1 hwf b2 ((hc.regs _ rfl).trans (h1.regs _ _ (r4 .rbx (by simp)))) ((hc.regs _ rfl).trans (h1.regs _ _ (r4 .r13 (by simp)))) (hc.regs _ rfl) (fun o ho ↦ ?_) ?_ ?_
  · unfold wordAt
    refine congrArg _ (wordOf_congr fun i hi ↦ ?_)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (frm m0 + BitVec.ofNat 64 (o + i)).toNat = (frm m0).toNat + (o + i) := Sym.toNat_add_ofNat _ _ (by omega)
    exact hsame _ (.inr (.inr (.inl (by rw [c.stk_iff, e]; omega)))) (.inr (by rw [e]; omega))
  · rcases hr with ⟨-, rfl, -⟩ | ⟨hN, -, -, rfl⟩
    · exact hb1
    · refine ⟨fun b hm ↦ ?_, List.pairwise_cons.2 ⟨fun b hm q h1 h2 ↦ hN.off q h1 (.inr (.inr (.inr (.inr ⟨b, hm, h2⟩)))), hb1.pw⟩⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨hN.pos, hN.mapped, hN.top, fun q hq h ↦ hN.off q hq (by
          rcases h with h | h | h | h | ⟨b, h, -⟩
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr (.inl h)))
          · cases h)⟩
      · exact hb1.each b hm
  · rcases hr with ⟨h0, h1, why⟩ | ⟨hN, hA, hZ, h1⟩
    · exact .inl ⟨h0, h1, why⟩
    · exact .inr ⟨hN.ne, h1, hA 4 (Nat.le_refl 4) h0, fun i hi ↦ by have := hZ i (by rw [List.length_replicate]; exact hi); rwa [List.getElem_replicate] at this⟩

/-- **The slot's words** (`62 → 75`). -/
theorem store (hp : Placed code k) {st : MachineState} (h : Bd S k R W m0 62 st) {sl p1 p2 p3 : BitVec 64} (hbx : reg st.data .rbx = sl) (hax : reg st.data .rax = p3) (hm : Mapped m0.dmem sl 72)
    (hnw : NoWrap sl 72) (hW : ∀ i < 72, W (sl + BitVec.ofNat 64 i)) (hRW : ∀ q, R q ∨ HeapGot q → ¬ InRange sl 72 q)
    (hf : ∀ j < 6, wordAt st.data.dmem (frm m0 + BitVec.ofNat 64 (7648 + 8 * j)) = slW p1 p2 p3 j) (hlt : (reg m0 .rsi).toNat < (reg m0 .rdx).toNat) {P : MachineState → Prop}
    (cont : ∀ st1, Bd S k R (fun _ ↦ False) m0 75 st1 → reg st1.data .rbx = sl → reg st1.data .r13 = reg st.data .r13 → (∀ j < 9, wordAt st1.data.dmem (sl + BitVec.ofNat 64 (8 * j)) = slW p1 p2 p3 j) →
      SameOutside st.data.dmem st1.data.dmem (fun q ↦ Lo S' m0 q ∨ InRange sl 72 q) → Kept st.data.dmem st1.data.dmem →
      Eventually (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).tr P st1) : Eventually (Conf.claim rt (AllocRd S R W m0 bs) (AllocWr S W m0 bs)).tr P st := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := c.geo
  have i0 : ∀ j < 10752, scratchRet m0 S (frm m0 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [c.stk_iff, Sym.toNat_add_ofNat _ _ (by omega)]; omega
  have ap : Apart (frm m0) 10752 sl 72 := FoldGroup.apart_of_outside (by decide) (by decide) (by omega) fun j hj hx ↦ c.off _ (.inr (.inl (hW j hj))) (by rw [c.stk_iff]; omega)
  let rs : List (BitVec 64 × Nat) := [(frm m0, 10752), (sl, 72)]
  have hr : ∀ i r, rs[i]? = some r → RgOk S R W m0 bs st.data.dmem rs [] i r := fun i r hi ↦ by
    rcases i with _ | _ | i <;> cases hi
    · refine ⟨fun j hj ↦ h.pm.stk _ (i0 j hj), by show (frm m0).toNat + 10752 ≤ 2 ^ 64; omega, fun j hj ↦ .inr (.inr (.inl (i0 j hj))), .inr ⟨fun j hj ↦ .inr (.inl (i0 j hj)), fun i' r' hne h' ↦ ?_⟩⟩
      rcases i' with _ | _ | i' <;> cases h'
      · exact absurd rfl hne
      · exact ap
    · refine ⟨fun j hj ↦ by rw [h.pm.fix _ (.inr (.inl (hW j hj)))]; exact hm j hj, hnw, fun j hj ↦ .inr (.inl (hW j hj)), .inr ⟨fun j hj ↦ .inl (hW j hj), fun i' r' hne h' ↦ ?_⟩⟩
      rcases i' with _ | _ | i' <;> cases h'
      · exact ap.symm
      · exact absurd rfl hne
  have hM : Match (gE st.data rs [] 0) wsS st.data := match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨h.rsp.trans (BitVec.add_zero _).symm, hbx.trans (BitVec.add_zero _).symm, trivial⟩ trivial
    ⟨ProverAsm.Witness.X64.Lanes.align_bound (r := 0) (k := 5) (by decide) g1, trivial⟩ trivial
  refine Cl.run (rt := rt) hp hr uWs h.pc hM (fun lf hlf ↦ ?_) fun hwf lf hlf st1 h1 h2 h3 h4 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exfalso
    have hc := h2.1
    change (!(low .W64 (reg st.data .r14)).ult (low .W64 (reg st.data .r12))) = true at hc
    rw [Bool.not_eq_true'] at hc
    rw [low_W64, low_W64, h.r14, h.r12, BitVec.ult_eq_decide, decide_eq_false_iff_not] at hc
    exact hc hlt
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := ws_regs
  have hk : Kept st.data.dmem st1.data.dmem := h1.kept_ro hwf
  have hs : SameOutside st.data.dmem st1.data.dmem (fun q ↦ Lo S' m0 q ∨ InRange sl 72 q) := (h1.sameOutside_within hwf r2).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> cases hb
    · left; unfold Lo; dsimp only at h1 h2; omega
    · right; dsimp only at h1 h2; exact (Sym.inRange_iff hnw).2 ⟨by omega, h2⟩
  have fr : ∀ q, scratchRet m0 S q → (q.toNat < (frm m0).toNat - 8 - S' ∨ (frm m0).toNat + 10752 ≤ q.toNat) → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ho ↦ hs q fun hx ↦ by
    rcases hx with hx | hx
    · unfold Lo at hx; omega
    · obtain ⟨u, hu, rfl⟩ := addr_of_range ((Sym.inRange_iff hnw).1 hx).1 ((Sym.inRange_iff hnw).1 hx).2
      exact c.off _ (.inr (.inl (hW u hu))) hq
  have e48 : (rspOf m0 - 48#64).toNat = (rspOf m0).toNat - 48 := by bv_omega
  have hi : ∀ i < 56, st1.data.dmem.get? (rspOf m0 - 48#64 + BitVec.ofNat 64 i) = st.data.dmem.get? (rspOf m0 - 48#64 + BitVec.ofNat 64 i) := fun i hi ↦
    fr _ (c.push_stk hi) (.inr (by rw [Sym.toNat_add_ofNat _ _ (by omega), e48]; omega))
  refine cont st1 ⟨h3, (h1.regs _ _ r1).trans (BitVec.add_zero _), h4.trans h.df, (h1.regs _ _ (r3 .rbp (mem_allRegs _) (by decide) (by decide))).trans h.rbp,
    (h1.regs _ _ (r3 .r12 (mem_allRegs _) (by decide) (by decide))).trans h.r12, (h1.regs _ _ (r3 .r14 (mem_allRegs _) (by decide) (by decide))).trans h.r14,
    ⟨fun q hq ↦ hk q (h.pm.stk q hq), fun q hq ↦ (hs q fun hx ↦ ?_).trans (h.pm.fix q (hq.imp_right fun h ↦ h.elim (fun h ↦ h.elim) .inr)), fun p hp ↦ (h.pm.top p hp).of_agree fun i hi' ↦ ?_, fun i hi' ↦ ?_⟩⟩
    ((h1.regs _ _ r4).trans (BitVec.add_zero _)) (h1.regs _ _ (r3 .r13 (mem_allRegs _) (by decide) (by decide))) (fun j hj ↦ ?_) hs hk
  · have hq' : R q ∨ HeapGot q := hq.imp_right fun h ↦ h.elim (fun h ↦ h.elim) id
    rcases hx with hx | hx
    · exact c.off q (hq'.imp_right .inr) (c.lo_stk hx)
    · exact hRW q hq' hx
  · have : p.1 ≤ 40 := by revert p; decide
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hi _ (by omega)
  · have := hi (48 + i) (by omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    exact this.trans (h.pm.ret i hi')
  · have key : ∀ {o : Nat}, o + 8 ≤ 72 → wordAt st1.data.dmem (sl + BitVec.ofNat 64 o) = (loadSym uWs.S0.mem 1 o 8).eval (gE st.data rs [] 0) := fun ho ↦ gE_w hwf h1 (r := 1) (n := 72) rfl ho
    rcases (by omega : j < 6 ∨ j = 6 ∨ j = 7 ∨ j = 8) with hj | rfl | rfl | rfl
    · rw [key (by omega), r5 j hj, gE_ld (a := frm m0) (n := 10752) rfl]
      exact hf j hj
    · exact (key (o := 48) (by decide)).trans (by rw [r6]; rfl)
    · exact (key (o := 56) (by decide)).trans (by rw [r7]; exact hax)
    · exact (key (o := 64) (by decide)).trans (by rw [r8]; rfl)

end Cl

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
