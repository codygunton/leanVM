module

public import ProverX64V3Clmul.Pool.AtValue.Common
public import ProverAsm.Runtime.Sites.MleEvalParModel

/-!
# `AtInstance::value`'s trampoline: a task's steps (x86-64)

`StepAt`: the machine at a step's head (`L8`) of task `i`, step `t`, the accumulator
`accStep i t` in R12, R10, XMM0 and the slot. `EndAt`: at a task's end (`L11`), the accumulator
`accTask (i + 1)`. `step_loop`: from a step's head, the task's end, or a panic (`AtStop`): each step
adds `eq[t]·sums[t][0]` (`avProd`) into the accumulator (`step_acc`).
-/

namespace ProverX64V3Clmul.Pool.AtValue

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.KeccakGkr.OpenAtInstanceClosure1
open ProverAsm.Runtime (WordAt wordOf AvLayout AvOk AvInv avProd f192At byte384 u384 AtStop
  stopEntries Claim ClaimOf)
open ProverAsm.FieldE (F192 mulUnreduced)

@[expose] public section

/-- At a step's head of task `i`, step `t`. -/
structure StepAt [Host] (k : Nat) (y : AvLayout) (c : Claim) (m : MachineData) (dT : DataMem)
    (i t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 76)
  rsp : rspOf st.data = stackBelow m 72
  rdi : reg st.data .rdi = BitVec.ofNat 64 t
  r9 : reg st.data .r9 = BitVec.ofNat 64 ((i + 1) * y.chunk - t)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (24 * t)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (i + 1)
  r13 : reg st.data .r13 = y.eqp
  rsi : reg st.data .rsi = BitVec.ofNat 64 y.eqLen
  rbp : reg st.data .rbp = y.selfp
  rcx : reg st.data .rcx = slotOf y c
  r8 : reg st.data .r8 = y.fcap
  rdx : reg st.data .rdx = BitVec.ofNat 64 y.chunk
  r11 : reg st.data .r11 = BitVec.ofNat 64 (24 * y.chunk * i)
  r12 : reg st.data .r12 = lane64 (accStep y c m.dmem i t) 0
  r10 : reg st.data .r10 = lane64 (accStep y c m.dmem i t) 1
  vec : ∀ j < 4, lane64 (st.data.zmms.get512 .mm0) j = lane64 (accStep y c m.dmem i t) (j + 2)
  mem : MemAt y c m dT st.data.dmem (accStep y c m.dmem i t)
  df : st.data.df = false

/-- At task `i`'s end. -/
structure EndAt [Host] (k : Nat) (y : AvLayout) (c : Claim) (m : MachineData) (dT : DataMem)
    (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 56)
  rsp : rspOf st.data = stackBelow m 72
  r14 : reg st.data .r14 = BitVec.ofNat 64 (i + 1)
  rcx : reg st.data .rcx = slotOf y c
  r8 : reg st.data .r8 = y.fcap
  rdx : reg st.data .rdx = BitVec.ofNat 64 y.chunk
  r11 : reg st.data .r11 = BitVec.ofNat 64 (24 * y.chunk * i)
  r10 : reg st.data .r10 = lane64 (accTask y c m.dmem (i + 1)) 1
  vec : ∀ j < 4, lane64 (st.data.zmms.get512 .mm0) j = lane64 (accTask y c m.dmem (i + 1)) (j + 2)
  mem : MemAt y c m dT st.data.dmem (accTask y c m.dmem (i + 1))
  df : st.data.df = false

end

public section

/-! ## Facts of the layout -/

section
variable [Kraken.Labels] {y : AvLayout} {c : Claim} {m : MachineData} {dT : DataMem}

theorem slot_lt (hB : Base y c m dT) : (slotOf y c).toNat + 56 < 2 ^ 64 := by
  have h1 := hB.inv.ok.slots_lt
  have h2 := hB.claim.2.2
  simp only [slotOf, AvLayout.slot, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- What the products read is not the slot. -/
theorem notSlot_reads (hB : Base y c m dT) {p : BitVec 64} (h : y.Reads p) :
    ¬ InRange (slotOf y c) 56 p := fun hs ↦
  hB.inv.ok.apart p (ProverAsm.Runtime.av_slot_in hB.inv.ok hB.claim.2.2 hs) h

/-- A byte of a layout word is not the slot. -/
theorem notSlot_word (hB : Base y c m dT) {a : BitVec 64} {v : Nat} (hw : (a, v) ∈ y.words)
    {i : Nat} (hi : i < 8) : ¬ InRange (slotOf y c) 56 (a + BitVec.ofNat 64 i) := fun hs ↦
  (hB.inv.words_apart _ hw).2 i hi (ProverAsm.Runtime.av_slot_in hB.inv.ok hB.claim.2.2 hs)

/-- At a cut, what the trampoline reads outside its slot is `m`'s. -/
theorem MemAt.read {d : DataMem} {acc : BitVec 384} (h : MemAt y c m dT d acc)
    (hB : Base y c m dT) {p : BitVec 64} (hp : AvR y c p) (hs : ¬ InRange (slotOf y c) 56 p) :
    d.get? p = m.dmem.get? p :=
  (h.out p (hB.notFr p hp) hs).trans (hB.agree p hp)

/-- **A layout word at a cut.** -/
theorem MemAt.word {d : DataMem} {acc : BitVec 384} (h : MemAt y c m dT d acc)
    (hB : Base y c m dT) {a : BitVec 64} {v : Nat} (hw : (a, v) ∈ y.words) : WordAt d a 8 v :=
  (hB.inv.words _ hw).of_agree fun i hi ↦
    h.read hB (.inr (.inl ⟨_, hw, ProverAsm.Runtime.inRange_add_ofNat _ hi (by decide)⟩))
      (notSlot_word hB hw hi)

/-- The frame stays mapped at a cut. -/
theorem MemAt.fr0 {d : DataMem} {acc : BitVec 384} (h : MemAt y c m dT d acc)
    (hB : Base y c m dT) : Mapped d (stackBelow m 80) 88 := fun j hj ↦ h.kept _ (hB.fmap j hj)

/-- The slot is mapped. -/
theorem slot_mapped (hB : Base y c m dT) : Mapped m.dmem (slotOf y c) 56 := fun j hj ↦ by
  have h1 := hB.inv.ok.slots_lt
  have h2 := hB.claim.2.2
  have := hB.inv.slots_mapped (128 * c.worker + j) (by omega)
  rwa [slotOf, AvLayout.slot, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The products' bound: every step of every task has its entries, in tables that do not wrap. -/
theorem steps_lt (hB : Base y c m dT) :
    y.tasks * y.chunk ≤ y.eqLen ∧ y.tasks * y.chunk ≤ y.sl ∧ 24 * y.eqLen < 2 ^ 64 ∧
      48 * y.sl < 2 ^ 64 := by
  have := hB.inv.ok
  exact ⟨this.eq_le, this.sums_le, by have := this.eq_lt; omega, by have := this.sums_lt; omega⟩

end

theorem ofNat_toNat_eq {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [Host] {k : Nat}

/-- **A panic block reaches a stop entry.** -/
theorem panic_at (hp : Placed code k) {i j : Nat} {S : SState}
    (hw : run code (jumpTable code) cuts i frameS = some [⟨[], S, .call panicBounds j⟩])
    {m : MachineData} {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hrsp : rspOf st.data = stackBelow m 72) (hf : Mapped st.data.dmem (stackBelow m 80) 88)
    (hnf : NoWrap (stackBelow m 80) 88) :
    Eventually (step1 Host.exe) AtStop st := by
  let env := aenv m st.data [] [] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec
  have hwf : env.WFRo := aenv_wf hf hnf (by simp) (by simp)
  have hm0 : Match env (init [88] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine_ro (ro := []) ⟨rfl, trivial⟩ ⟨aenv_rsp hrsp, trivial⟩ trivial trivial trivial
  have hm : Match env frameS st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  exact walk_then hp hw hwf ⟨rfl, trivial⟩ hpc hm
    ⟨fun st' ⟨_, _, hpc'⟩ ↦ .done _ ⟨panicBounds, by simp [stopEntries, panicBounds], hpc'.1⟩, trivial⟩


/-! ## A step -/

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
theorem eval_xS (a b : Sym) : (xS a b).eval env = a.eval env ^^^ b.eval env := by
  simp [xS, Sym.eval, BinOp.apply]

omit [Host] in
theorem eval_clS (a b : Sym) : (clS a b).eval env = lo (a.eval env) (b.eval env) := by
  simp [clS, Sym.eval, BinOp.apply, lo]

omit [Host] in
theorem eval_chS (a b : Sym) : (chS a b).eval env = hi (a.eval env) (b.eval env) := by
  simp [chS, Sym.eval, BinOp.apply, AtValue.hi]

omit [Host] in
/-- A load of 8 bytes that memory `d` holds as `env.mem0` does. -/
theorem load_f {r o : Nat} {b : BitVec 64} {d : DataMem} (hb : env.base r = b)
    (hd : ∀ i < 8, env.mem0.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    (Sym.load r o 8).eval env = BitVec.ofNat 64 (wordOf d (b + BitVec.ofNat 64 o) 8) := by
  show env.load r o 8 = _
  rw [load_eq_wordOf, hb, ProverAsm.Runtime.wordOf_congr hd]

end

omit [Host] in
theorem ofNat_sub_one {n : Nat} (h1 : 1 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [Host] in
theorem ofNat_add' {a b : Nat} : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

/-- **A step**: from a step's head of task `i`, step `t`, the next step's head or the task's end.
-/
theorem step_run (hp : Placed code k) {y : AvLayout} {c : Claim} {m : MachineData} {dT : DataMem}
    (hB : Base y c m dT) {i t : Nat} (hi0 : c.start ≤ i) (hi : i < c.stop)
    (ht1 : i * y.chunk ≤ t) (ht2 : t < (i + 1) * y.chunk) {st : MachineState}
    (h : StepAt k y c m dT i t st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ StepAt k y c m dT i (t + 1) st' ∨ EndAt k y c m dT i st') st := by
  obtain ⟨hN1, hN2, hE, hS⟩ := steps_lt hB
  have hstop := hB.claim.2.1
  have hiN : (i + 1) * y.chunk ≤ y.tasks * y.chunk := Nat.mul_le_mul_right _ (by omega)
  have hte : t < y.eqLen := by omega
  have hts : t < y.sl := by omega
  have hok := hB.inv.ok
  have hslt := slot_lt hB
  have hmem := h.mem
  let eB := y.eqp + BitVec.ofNat 64 (24 * t)
  let sB' := y.sp + BitVec.ofNat 64 (48 * t)
  let sl := slotOf y c
  -- The bytes the step reads.
  have heR : ∀ j < 24, y.Reads (eB + BitVec.ofNat 64 j) := fun j hj ↦
    .inl (ProverAsm.Runtime.inRange_off hok.eq_lt (by omega))
  have hsR : ∀ j < 48, y.Reads (sB' + BitVec.ofNat 64 j) := fun j hj ↦
    .inr (ProverAsm.Runtime.inRange_off hok.sums_lt (by omega))
  obtain ⟨-, -, -, hgS⟩ := hB.inv.groups_noWrap
  have hw1 : (y.selfp + 8#64, y.sp.toNat) ∈ y.words := by simp [AvLayout.words]
  have hw2 : (y.selfp + 16#64, y.sl) ∈ y.words := by simp [AvLayout.words]
  have hwE : (y.fcap + 16#64, y.eqLen) ∈ y.words := by simp [AvLayout.words]
  have hW1 := hmem.word hB hw1
  have hW2 := hmem.word hB hw2
  have e816 : y.selfp + 8#64 + BitVec.ofNat 64 8 = y.selfp + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  -- Bytes of `selfp + 8`'s two words.
  have hS16 : ∀ j < 16, AvR y c (y.selfp + 8#64 + BitVec.ofNat 64 j) ∧
      ¬ InRange sl 56 (y.selfp + 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    by_cases hj8 : j < 8
    · exact ⟨.inr (.inl ⟨_, hw1, ProverAsm.Runtime.inRange_add_ofNat _ hj8 (by decide)⟩),
        notSlot_word hB hw1 hj8⟩
    · have e : y.selfp + 8#64 + BitVec.ofNat 64 j = y.selfp + 16#64 + BitVec.ofNat 64 (j - 8) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [e]
      exact ⟨.inr (.inl ⟨_, hw2, ProverAsm.Runtime.inRange_add_ofNat _ (by omega) (by decide)⟩),
        notSlot_word hB hw2 (by omega)⟩
  have hReadE : ∀ j < 24, st.data.dmem.get? (eB + BitVec.ofNat 64 j) =
      m.dmem.get? (eB + BitVec.ofNat 64 j) := fun j hj ↦
    hmem.read hB (.inl (heR j hj)) (notSlot_reads hB (heR j hj))
  have hReadS : ∀ j < 48, st.data.dmem.get? (sB' + BitVec.ofNat 64 j) =
      m.dmem.get? (sB' + BitVec.ofNat 64 j) := fun j hj ↦
    hmem.read hB (.inl (hsR j hj)) (notSlot_reads hB (hsR j hj))
  have hmapE : Mapped st.data.dmem eB 24 := fun j hj ↦ by
    rw [hReadE j hj, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hB.inv.eq_mapped _ (by omega)
  have hmapS : Mapped st.data.dmem sB' 48 := fun j hj ↦ by
    rw [hReadS j hj, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hB.inv.sums_mapped _ (by omega)
  have hmap16 : Mapped st.data.dmem (y.selfp + 8#64) 16 := fun j hj ↦ by
    by_cases hj8 : j < 8
    · exact hW1.1 j hj8
    · have := hW2.1 (j - 8) (by omega)
      rwa [← e816, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (j - 8) = j by omega] at this
  have hnwE : NoWrap eB 24 := by
    unfold NoWrap; have := hok.eq_lt
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hnwS : NoWrap sB' 48 := by
    unfold NoWrap; have := hok.sums_lt
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hnw16 : NoWrap (y.selfp + 8#64) 16 := by
    unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hnwSl : NoWrap sl 56 := by show (slotOf y c).toNat + 56 ≤ _; omega
  -- Apart from the frame, from the slot.
  have hfr : ∀ {b : BitVec 64} {n : Nat}, 0 < n → (∀ j < n, AvR y c (b + BitVec.ofNat 64 j)) →
      Apart (stackBelow m 80) 88 b n := fun hn hR ↦
    Fixups.apart_of_bytes hB.nw (by decide) hn fun j hj hin ↦ hB.notFr _ (hR j hj) hin
  have hsl : ∀ {b : BitVec 64} {n : Nat}, 0 < n →
      (∀ j < n, ¬ InRange sl 56 (b + BitVec.ofNat 64 j)) → Apart sl 56 b n := fun hn hR ↦
    Fixups.apart_of_bytes hnwSl (by decide) hn fun j hj hin ↦ hR j hj hin
  have hslR : ∀ j < 56, AvR y c (sl + BitVec.ofNat 64 j) := fun j hj ↦
    .inr (.inr (ProverAsm.Runtime.inRange_add_ofNat _ hj (by decide)))
  let rs : List (BitVec 64 × Nat) :=
    [(y.selfp + 8#64, 16), (eB, 24), (sB', 48), (sl, 56)]
  have hwf : (aenv m st.data rs [1, 2, 3]).WFRo := by
    refine aenv_wf (hmem.fr0 hB) hB.nw (fun e he ↦ ?_) (fun r r' hr hr' hne hro e e' he he' ↦ ?_)
    · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨hmap16, hnw16, hfr (by simp) fun j hj ↦ (hS16 j hj).1⟩
      · exact ⟨hmapE, hnwE, hfr (by simp) fun j hj ↦ .inl (heR j hj)⟩
      · exact ⟨hmapS, hnwS, hfr (by simp) fun j hj ↦ .inl (hsR j hj)⟩
      · have hm56 : Mapped st.data.dmem sl 56 := fun j hj ↦ by
          refine hmem.kept _ ?_
          rw [hB.agree _ (hslR j hj)]
          exact slot_mapped hB j hj
        exact ⟨hm56, hnwSl, hfr (by simp) hslR⟩
    · have hr3 : r = 3 := by
        simp only [rs, List.length_cons, List.length_nil] at hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hro
        omega
      subst hr3
      simp only [rs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at he
      subst he
      simp only [rs, List.length_cons, List.length_nil] at hr'
      interval_cases r' <;> simp only [rs, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at he' <;> subst he'
      · exact hsl (by simp) fun j hj ↦ (hS16 j hj).2
      · exact hsl (by simp) fun j hj ↦ notSlot_reads hB (heR j hj)
      · exact hsl (by simp) fun j hj ↦ notSlot_reads hB (hsR j hj)
      · exact absurd rfl hne
  let env := aenv m st.data rs [1, 2, 3]
  have hb1 : env.base 1 = y.selfp + 8#64 := aenv_base (r := 0) rfl
  have hb2 : env.base 2 = eB := aenv_base (r := 1) rfl
  have hb3 : env.base 3 = sB' := aenv_base (r := 2) rfl
  have hb4 : env.base 4 = sl := aenv_base (r := 3) rfl
  have hsp : (Sym.load 1 0 8).eval env = y.sp := by
    rw [load_at hb1 (by rw [BitVec.add_zero]; exact hW1), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hslv : (Sym.load 1 8 8).eval env = BitVec.ofNat 64 y.sl := load_at hb1 (by rw [e816]; exact hW2)
  have e8 : y.selfp + 8#64 + BitVec.ofInt 64 (-8) = y.selfp := by
    rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 0 by decide]
    exact BitVec.add_zero _
  have hm0 : Match env (initRo [1, 2, 3] [88, 16, 24, 48, 56]
      [(.rsp, .ptr 0 8), (.rbp, .ptr 1 (-8)), (.rcx, .ptr 4 0)] [] [] [(eqA, 2, 0), (sumsA, 3, 0)])
      st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
      ⟨aenv_rsp h.rsp, ?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
    · show reg st.data .rbp = env.base 1 + BitVec.ofInt 64 (-8)
      rw [h.rbp, hb1, e8]
    · show reg st.data .rcx = env.base 4 + BitVec.ofInt 64 0
      rw [h.rcx, hb4]; simp [sl]
    · show (eqA).eval env = env.base 2 + BitVec.ofInt 64 0
      rw [eqA, eval_mkAdd64, hb2]
      show reg st.data .r13 + reg st.data .r15 = _
      rw [h.r13, h.r15]; simp [eB]
    · show (sumsA).eval env = env.base 3 + BitVec.ofInt 64 0
      rw [sumsA, eval_mkAdd64, eval_mkBin, hsp, hb3]
      show y.sp + BinOp.apply .mul .W64 (reg st.data .r15) (BitVec.ofNat 64 2) = _
      rw [h.r15]
      simp only [BinOp.apply, low_W64, ext_W64, sB', BitVec.ofInt_ofNat, BitVec.add_zero]
      rw [← BitVec.ofNat_mul, show 24 * t * 2 = 48 * t by omega]
  have hm : Match env stepS st.data := hm0.withVReg .mm0 (vecOk_vreg .mm0)
  -- The conditions.
  have hrdi : (Sym.reg .rdi).eval env = BitVec.ofNat 64 t := h.rdi
  have hcE : cE.eval env = false := by
    simp only [cE, SBool.eval, Sym.eval]
    change (!CmpOp.apply .ult .W64 (reg st.data .rdi) (reg st.data .rsi)) = false
    rw [h.rdi, h.rsi, ult_ofNat (by omega) (by omega)]
    simp [hte]
  have hcS : cS.eval env = false := by
    simp only [cS, SBool.eval]
    change (!CmpOp.apply .ult .W64 (reg st.data .rdi) ((Sym.load 1 8 8).eval env)) = false
    rw [h.rdi, hslv, ult_ofNat (by omega) (by omega)]
    simp [hts]
  have hR1 : 1 ≤ (i + 1) * y.chunk - t := by omega
  have hRlt : (i + 1) * y.chunk - t < 2 ^ 64 := by omega
  have hcM : cMore.eval env = decide (t + 1 ≠ (i + 1) * y.chunk) := by
    simp only [cMore, SBool.eval]
    change (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (reg st.data .r9) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0)) = _
    rw [h.r9]
    simp only [BinOp.apply, CmpOp.apply, low_W64, ext_W64]
    rw [ofNat_sub_one hR1 hRlt]
    by_cases he : t + 1 = (i + 1) * y.chunk
    · simp only [he, ne_eq, not_true_eq_false, decide_false]
      rw [show (i + 1) * y.chunk - t - 1 = 0 by omega]; rfl
    · simp only [he, ne_eq, not_false_eq_true, decide_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        beq_eq_false_iff_ne]
      intro hc
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      omega
  sorry

end

end ProverX64V3Clmul.Pool.AtValue
