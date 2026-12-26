module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.WalkSlot
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Probe
public import ProverAsm.Model.HashTable.Insert
import ProverAsm.Heavy

/-!
# `Segment::over` (x86-64): the insert slot's search on the machine

`slot_spec`: from the search's next group (`.LBB522_24`, directive `213`) or its slot (`174`), the
machine reaches the writes (`177`) with RDX `findInsertSlot`'s bucket and R8 its control byte
(`SlotDone`), memory and the registers of `slotKept` kept. The groups' masks are the bytes' top
bits (`slotMask_testBit`); the lowest is `firstSpecial`'s (`firstSpecial_of_bits`). A slot found
through a small table's trailing bytes is full: the fix-up takes the group at `ctrl`'s lowest
special byte (`RawTable.fixup`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentOver
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime (WordAt)
open ProverX64V3Clmul.Pool.Fixups (byteV ctz_spec movmskB_getLsbD testBit7_of_getLsbD load0_eval
  wordAt_lt and_mask_mod reg_of_keepsAll)

@[expose] public section

/-- **The search's facts at `st`**, the frame at `F`, the segment at `sa`, the overlay's table `t`
(control bytes at `ctrl`, 16-aligned): RSP, RDI; RAX the mask, RCX `ctrl`; the control bytes in
memory, each group and byte apart from the frame and the segment; a bucket not full. -/
structure SlotAt {K V : Type} (F sa ctrl : BitVec 64) (t : RawTable K V) (st : MachineData) :
    Prop where
  base : Base F sa st.dmem
  rsp : rspOf st = F + 8#64
  rdi : reg st .rdi = sa
  rax : reg st .rax = BitVec.ofNat 64 t.mask
  rcx : reg st .rcx = ctrl
  ctrlB : ∀ j < t.mask + 16, st.dmem.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)
  grpR : ∀ pos ≤ t.mask, Off F sa st.dmem (ctrl + BitVec.ofNat 64 pos) 16
  align : ctrl.toNat % 16 = 0
  shape : t.Shape
  notFull : ∃ e ≤ t.mask, ¬ t.Full e
  maskLt : t.mask < 2 ^ 64

/-- The search done, from `st0`: at `177`, RDX the slot `I` and R8 its control byte. -/
def SlotDone [Host] (k : Nat) {K V : Type} (t : RawTable K V) (st0 : MachineData) (I : Nat)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 177) ∧ SameOn slotKept st0 st.data ∧
    reg st.data .rdx = BitVec.ofNat 64 I ∧ reg st.data .r8 = BitVec.ofNat 64 (t.ctrl I).toNat

end

public section

variable {K V : Type}

theorem SameOn.sub {ks ks' : List Reg64} {a b : MachineData} (h : SameOn ks a b)
    (hsub : ∀ r ∈ ks', r ∈ ks) : SameOn ks' a b :=
  ⟨h.1, h.2.1, h.2.2.1, fun r hr ↦ h.2.2.2.1 r (hsub r hr), h.2.2.2.2⟩

theorem SlotAt.of_same {F sa ctrl : BitVec 64} {t : RawTable K V} {st0 st : MachineData}
    (h : SlotAt F sa ctrl t st0) (hs : SameOn slotKept st0 st) : SlotAt F sa ctrl t st := by
  obtain ⟨hd, hr, hdi, hk, -⟩ := hs
  exact ⟨hd ▸ h.base, hr.trans h.rsp, hdi.trans h.rdi, (hk .rax (by simp [slotKept])).trans h.rax,
    (hk .rcx (by simp [slotKept])).trans h.rcx, hd ▸ h.ctrlB, hd ▸ h.grpR, h.align, h.shape,
    h.notFull, h.maskLt⟩

/-- The lowest set bit of a mask of the group's special bytes is `firstSpecial`'s. -/
theorem firstSpecial_of_bits {t : RawTable K V} {pos R : Nat}
    (hR : ∀ j, R.testBit j = (decide (j < 16) && decide (0x80 ≤ (t.ctrl (pos + j)).toNat)))
    {b : Nat} (hb : R.testBit b = true) (hlow : ∀ j < b, R.testBit j = false) :
    t.firstSpecial pos = some b := by
  rw [hR] at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  unfold firstSpecial
  exact ProverX64V3Clmul.Pool.Fixups.find?_range_of_first 16 b hb.1 (by simpa using hb.2)
    fun j hj ↦ by
      have := hlow j hj
      rw [hR] at this
      simpa [show j < 16 by omega] using this

/-- A mask of no special byte: `firstSpecial` finds none. -/
theorem firstSpecial_of_zero {t : RawTable K V} {pos : Nat}
    (hR : ∀ j, (0 : Nat).testBit j = (decide (j < 16) && decide (0x80 ≤ (t.ctrl (pos + j)).toNat))) :
    t.firstSpecial pos = none := by
  unfold firstSpecial
  refine List.find?_eq_none.2 fun j hj ↦ ?_
  have := hR j
  simp only [Nat.zero_testBit, List.mem_range.1 hj, decide_true, Bool.true_and] at this
  have h2 : ¬ 0x80 ≤ (t.ctrl (pos + j)).toNat := by simpa using this.symm
  simpa using h2

variable [Kraken.Labels] {env : Env}

/-- **The group's special mask**: bit `j` set exactly when `j < 16` and byte `j`'s top bit is. -/
theorem slotMask_testBit (j : Nat) :
    ((slotMask.eval env).toNat).testBit j =
      (decide (j < 16) && decide (0x80 ≤ byteV env grpL j)) := by
  rw [← BitVec.getLsbD, slotMask, movmskB_getLsbD (by decide)]
  congr 1
  have := Nat.mod_lt (((vlaneAt grpL (j / 8)).eval env).toNat / 2 ^ (8 * (j % 8))) (show 0 < 256 by decide)
  rw [show byteV env grpL j = ((vlaneAt grpL (j / 8)).eval env).toNat / 2 ^ (8 * (j % 8)) % 256 from rfl]
  generalize ((vlaneAt grpL (j / 8)).eval env).toNat / 2 ^ (8 * (j % 8)) % 256 = x at this ⊢
  rcases Nat.lt_or_ge x 0x80 with h | h
  · rw [Nat.testBit_lt_two_pow (by omega : x < 2 ^ 7)]; simp [h]
  · have : x.testBit 7 = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have : x / 2 ^ 7 = 1 := by omega
      rw [this]; rfl
    simp [this, h]

theorem slotMask_lt : (slotMask.eval env).toNat < 2 ^ 16 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [slotMask_testBit]
  simp [show ¬ j < 16 by omega]

theorem eval_zS : zS.eval env = decide ((slotMask.eval env).toNat = 0) :=
  eval_maskZero slotMask_lt

theorem eval_not_zS : zS.not.eval env = !decide ((slotMask.eval env).toNat = 0) := by
  show (!zS.eval env) = _
  rw [eval_zS]

/-- The slot's bucket, `(pos + tzcnt) & mask`. -/
theorem eval_slotIdx {pos mask R : Nat} {P M : Sym} (hP : P.eval env = BitVec.ofNat 64 pos)
    (hM : M.eval env = BitVec.ofNat 64 mask) (hm : mask < 2 ^ 64)
    (hR : (slotMask.eval env).toNat = R) :
    (slotIdx P M).eval env = BitVec.ofNat 64 ((pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask) := by
  have hlow : low .W32 (slotMask.eval env) = BitVec.ofNat 32 R := by
    apply BitVec.eq_of_toNat_eq
    have := slotMask_lt (env := env)
    rw [toNat_low, hR] at *
    simp only [BitVec.toNat_ofNat, Width.bits]
  simp only [slotIdx, Sym.eval, BinOp.apply, UnOp.apply, low_W64, ext_W64, hP, hM, hlow]
  apply BitVec.eq_of_toNat_eq
  have hc : (ext .W32 (BitVec.ofNat 32 R).ctz).toNat = (BitVec.ofNat 32 R).ctz.toNat :=
    toNat_ext _ _
  have hlt : (pos + (BitVec.ofNat 32 R).ctz.toNat) &&& mask < 2 ^ 64 :=
    Nat.lt_of_le_of_lt Nat.and_le_right hm
  simp only [BitVec.toNat_and, BitVec.toNat_add, hc, BitVec.toNat_ofNat, Width.bits]
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hm, Nat.mod_add_mod, and_mask_mod hm]

omit [Kraken.Labels] in
/-- A byte zero-extended is itself. -/
theorem zext8_ofNat {b : Nat} (hb : b < 256) :
    UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
  have key : ∀ b < 256, UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b) = BitVec.ofNat 64 b := by
    decide +kernel
  exact key b hb

/-- The control byte's test: full exactly when below `0x80`. -/
theorem eval_zFull {b : Nat} (hb : b < 256) (h : env.load 2 0 1 = BitVec.ofNat 64 b) :
    zFull.eval env = decide (b < 0x80) := by
  have key : ∀ b < 256, (!(low .W8 (BinOp.apply .and .W8
      (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b))
      (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 b)))).msb) = decide (b < 0x80) := by
    decide +kernel
  rw [← key b hb]
  show (!(low .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 0 1))
    (UnOp.apply (.zext .W8) .W32 (env.load 2 0 1)))).msb) = _
  rw [h]

end

public section

variable {K V : Type}

/-- A byte in memory, as a one-byte word. -/
theorem wordAt_byte {d : DataMem} {a : BitVec 64} {b : UInt8} (h : d.get? a = some b) :
    WordAt d a 1 b.toNat :=
  ProverAsm.Runtime.wordAt_of_digits (n := 1) (by have := b.toNat_lt; simpa using this) fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, h]
    simp

/-- A prefix of a region apart from the frame and the segment. -/
theorem Off.prefix {F sa b : BitVec 64} {d : DataMem} {n k : Nat} (h : Off F sa d b n)
    (hk : k ≤ n) : Off F sa d b k := by
  obtain ⟨hm, hnw, h1, h2⟩ := h
  refine ⟨fun i hi ↦ hm i (by omega), by unfold NoWrap at *; omega, ?_, ?_⟩ <;>
    unfold Apart at * <;> omega

/-- The region of byte `j` of the group at `pos`. -/
theorem Off.byte {F sa b : BitVec 64} {d : DataMem} {j : Nat} (h : Off F sa d b 16) (hj : j < 16) :
    Off F sa d (b + BitVec.ofNat 64 j) 1 := by
  obtain ⟨hm, hnw, h1, h2⟩ := h
  unfold NoWrap at hnw
  have hb : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi ↦ ?_, by unfold NoWrap; omega, ?_, ?_⟩
  · obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero]; exact hm j hj
  all_goals unfold Apart at *; rw [hb]; omega

variable [Host] {k : Nat}

/-- **From the slot's byte** (`174`): its control byte read; a full one (through a small table's
trailing bytes) sends the machine through the fix-up to the group at `ctrl`'s lowest special
byte. -/
theorem slot_tail (hp : Placed code k) {F sa ctrl : BitVec 64} {t : RawTable K V}
    {st0 : MachineData} (hA : SlotAt F sa ctrl t st0) (hF : F.toNat % 16 = 8) {i0 : Nat}
    (hi0 : i0 ≤ t.mask) (hsmall : t.Full i0 → t.mask + 1 < 16) (st : MachineState) (hpc : st.pc = Host.addrOf (k + 174))
    (hs : SameOn slotKept st0 st.data) (hrdx : reg st.data .rdx = BitVec.ofNat 64 i0) :
    Eventually (step1 Host.exe) (fun st' ↦ SlotDone k t st0 (t.fixup i0) st') st := by
  have hA' := hA.of_same hs
  -- The byte at the slot.
  have hbyte : ∀ (st1 : MachineData) (i : Nat), i ≤ t.mask → SlotAt F sa ctrl t st1 →
      reg st1 .rdx = BitVec.ofNat 64 i →
      let env := oenv F sa st1 [(ctrl + BitVec.ofNat 64 i, 1)] [2]
      env.WFRo ∧ Match env byteS st1 ∧ env.load 2 0 1 = BitVec.ofNat 64 (t.ctrl i).toNat := by
    intro st1 i hi h1 hr
    have hoff := (h1.grpR i hi).prefix (k := 1) (by omega)
    refine ⟨oenv_wf h1.base (by simpa using hoff) (.inl (by simp)),
      match_body (rs := [(ctrl + BitVec.ofNat 64 i, 1)]) (ro := [2]) (sizes := [1])
        (al := [(mkAdd64 (.reg .rcx) (.reg .rdx), 2, 0)]) ⟨rfl, trivial⟩ h1.rsp h1.rdi
        hF ⟨?_, trivial⟩, ?_⟩
    · show (mkAdd64 (.reg .rcx) (.reg .rdx)).eval _ = Env.base _ 2 + BitVec.ofInt 64 0
      rw [eval_mkAdd64, oenv_base (r := 0) rfl]
      change reg st1 .rcx + reg st1 .rdx = _
      rw [h1.rcx, hr, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · refine load0_eval (r := 2) ?_
      rw [oenv_base (r := 0) rfl]
      exact wordAt_byte (h1.ctrlB i (by omega))
  obtain ⟨hwf, hm, hload⟩ := hbyte st.data i0 hi0 hA' hrdx
  have hlt := (t.ctrl i0).toNat_lt
  have hz := eval_zFull (env := oenv F sa st.data [(ctrl + BitVec.ofNat 64 i0, 1)] [2]) hlt hload
  obtain ⟨hb0, hmem0, hr80⟩ := wByte_S0
  have hsk : ∀ {S : SState} {ks : List Reg64} {st1 : MachineData} (hm' : Match (oenv F sa st.data [(ctrl + BitVec.ofNat 64 i0, 1)] [2]) S st1),
      slotBase S ks = true → S.mem = [] → SameOn ks st.data st1 := by
    intro S ks st1 hm' hb hmem
    simp only [slotBase, Bool.and_eq_true, beq_iff_eq] at hb
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
    exact leaf_sameK hwf hm' hA'.rsp hA'.rdi h1 h2 hmem h3 h4 h5
  refine walk_then hp wByte_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
    ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
  · -- A full byte: the fix-up, through the group at `ctrl`.
    simp only [CondsOk, AllOf, hz, decide_eq_true_eq, and_true] at hc
    have hs1 : SameOn (.rdx :: slotKept) st.data st1.data := hsk hm1 hb0 hmem0
    have hs1' : SameOn slotKept st0 st1.data := hs.trans (SameOn.sub hs1 (fun r hr ↦ by simp [hr]))
    have hA1 := hA.of_same hs1'
    have hfull : t.Full i0 := hc
    -- `wFix`: the group at `ctrl`, 16-aligned.
    have hg0 := hA1.grpR 0 (Nat.zero_le _)
    rw [BitVec.add_zero] at hg0
    let env2 := oenv F sa st1.data [(ctrl, 16)] [2]
    have hwf2 : env2.WFRo := oenv_wf hA1.base (by simpa using hg0) (.inl (by simp))
    have hb2 : env2.base 2 = ctrl := oenv_base (r := 0) rfl
    have hm2 : Match env2 fixS st1.data :=
      match_bodyB (rs := [(ctrl, 16)]) (ro := [2]) (sizes := [16]) (bd := [alignFact 2 16])
        (al := [(.reg .rcx, 2, 0)]) ⟨rfl, trivial⟩ hA1.rsp hA1.rdi hF ⟨by
          show ((Sym.bin .and .W64 (.ptr 2 0) (.lit 15)).eval env2).toNat < 1
          simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hb2]
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and,
            show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          have := hA1.align
          omega, trivial⟩ ⟨by
          show reg st1.data .rcx = env2.base 2 + BitVec.ofInt 64 0
          rw [hb2, hA1.rcx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
    -- Its special mask.
    have hbits : ∀ j, ((slotMask.eval env2).toNat).testBit j =
        (decide (j < 16) && decide (0x80 ≤ (t.ctrl (0 + j)).toNat)) := fun j ↦ by
      rw [slotMask_testBit]
      by_cases hj : j < 16
      · rw [byteV_grpL hj, hb2]
        simp only [show env2.mem0 = st1.data.dmem from rfl]
        rw [hA1.ctrlB j (by omega), Option.getD_some, Nat.zero_add]
      · simp [hj]
    have h16 := hsmall hfull
    obtain ⟨e, he, hne⟩ := hA1.notFull
    obtain ⟨j0, -, hj0⟩ := firstSpecial_isSome (t := t) (pos := 0) (j := e) (by omega)
      (by rw [Nat.zero_add]; exact hA1.shape.special he hne)
    obtain ⟨hj16, hsp⟩ := firstSpecial_some hj0
    rw [Nat.zero_add] at hsp
    have hj0m : j0 ≤ t.mask := by
      by_contra hgt
      have := hA1.shape.ctrl_pad h16
      -- Bytes `mask + 1` to `15` of a small table's first group are `EMPTY`, special too; the
      -- lowest special byte is a bucket's.
      obtain ⟨j', hj', hfs⟩ := firstSpecial_isSome (t := t) (pos := 0) (j := e) (by omega)
        (by rw [Nat.zero_add]; exact hA1.shape.special he hne)
      rw [hj0] at hfs
      cases hfs
      omega
    have hfix : t.fixup i0 = j0 := by simp [fixup, hfull, hj0]
    rw [hfix]
    set R := (slotMask.eval env2).toNat with hRdef
    have hR0 : R ≠ 0 := by
      intro h0
      have := hbits j0
      rw [h0, Nat.zero_testBit] at this
      simp [hj16, hsp] at this
    obtain ⟨hbit, hlow, hb16⟩ := ctz_spec (slotMask_lt (env := env2)) hR0
    have hctz : (BitVec.ofNat 32 R).ctz.toNat = j0 := by
      have := firstSpecial_of_bits hbits hbit hlow
      rw [hj0] at this
      exact (Option.some.inj this).symm
    obtain ⟨hbf, hmemf, hrdxf⟩ := wFix_S0
    refine walk_then hp wFix_eq hwf2 (by simp [AllOf, Stop.RetOk]) (by simpa [Stop.Ok] using hpc1)
      hm2 ⟨fun st2 ⟨hm2', _, hpc2⟩ ↦ ?_, trivial⟩
    simp only [Stop.Ok] at hpc2
    have hs2 : SameOn slotKept st1.data st2.data := by
      simp only [slotBase, Bool.and_eq_true, beq_iff_eq] at hbf
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hbf
      exact leaf_sameK hwf2 hm2' hA1.rsp hA1.rdi h1 h2 hmemf h3 h4 h5
    have hrdx2 : reg st2.data .rdx = BitVec.ofNat 64 j0 := by
      show st2.data.regs.get64 .rdx = _
      rw [hm2'.regs .rdx _ hrdxf]
      simp only [Sym.eval, UnOp.apply]
      apply BitVec.eq_of_toNat_eq
      have hlow32 : low .W32 (slotMask.eval env2) = BitVec.ofNat 32 R := by
        apply BitVec.eq_of_toNat_eq
        have := slotMask_lt (env := env2)
        rw [toNat_low, ← hRdef]
        simp only [BitVec.toNat_ofNat, Width.bits]
      rw [hlow32, toNat_ext, hctz, BitVec.toNat_ofNat]
      omega
    have hA2 := hA1.of_same hs2
    obtain ⟨hwf3, hm3, hload3⟩ := hbyte st2.data j0 hj0m hA2 hrdx2
    obtain ⟨hbb, hmemb, hr8b⟩ := wFixB_S0
    refine walk_then hp wFixB_eq hwf3 (by simp [AllOf, Stop.RetOk]) hpc2 hm3
      ⟨fun st3 ⟨hm3', _, hpc3⟩ ↦ ?_, trivial⟩
    simp only [Stop.Ok] at hpc3
    have hs3 : SameOn (.rdx :: slotKept) st2.data st3.data := by
      simp only [slotBase, Bool.and_eq_true, beq_iff_eq] at hbb
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hbb
      exact leaf_sameK hwf3 hm3' hA2.rsp hA2.rdi h1 h2 hmemb h3 h4 h5
    refine .done _ ⟨hpc3, ((hs1'.trans hs2).trans (SameOn.sub hs3 fun r hr ↦ by simp [hr])),
      (hs3.2.2.2.1 .rdx (by simp)).trans hrdx2, ?_⟩
    show st3.data.regs.get64 .r8 = _
    rw [hm3'.regs .r8 _ hr8b]
    show UnOp.apply (.zext .W8) .W32 (Env.load _ 2 0 1) = _
    rw [hload3]
    exact zext8_ofNat (t.ctrl j0).toNat_lt
  · -- A special byte: the slot.
    simp only [CondsOk, AllOf, hz, decide_eq_false_iff_not, and_true] at hc
    have hs1 : SameOn (.rdx :: slotKept) st.data st1.data := hsk hm1 hb0 hmem0
    have hnf : ¬ t.Full i0 := hc
    simp only [Stop.Ok] at hpc1
    refine .done _ ⟨by simpa [fixup, hnf] using hpc1, hs.trans (SameOn.sub hs1 fun r hr ↦ by simp [hr]),
      by simpa [fixup, hnf] using (hs1.2.2.2.1 .rdx (by simp)).trans hrdx, ?_⟩
    rw [show t.fixup i0 = i0 by simp [fixup, hnf]]
    show st1.data.regs.get64 .r8 = _
    rw [hm1.regs .r8 _ hr80]
    show UnOp.apply (.zext .W8) .W32 (Env.load _ 2 0 1) = _
    rw [hload]
    exact zext8_ofNat hlt
/-- The group's special mask's bits, the group at `ctrl + pos` in region 2, from the control bytes. -/
theorem slot_bits' {F sa ctrl : BitVec 64} {t : RawTable K V} {st : MachineData} {pos : Nat}
    (hA : ∀ j < t.mask + 16, st.dmem.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j))
    (hpos : pos ≤ t.mask) :
    ∀ j, ((slotMask.eval (oenv F sa st [(ctrl + BitVec.ofNat 64 pos, 16)] [2])).toNat).testBit j =
      (decide (j < 16) && decide (0x80 ≤ (t.ctrl (pos + j)).toNat)) := fun j ↦ by
  rw [slotMask_testBit]
  by_cases hj : j < 16
  · rw [byteV_grpL hj, oenv_base (r := 0) rfl, ProverAsm.Runtime.add_ofNat_ofNat _ rfl]
    rw [show (Env.ofMachine st [(F, 184), (sa, 272), (ctrl + BitVec.ofNat 64 pos, 16)]).mem0 =
      st.dmem from rfl, hA (pos + j) (by omega), Option.getD_some]
  · simp [hj]

/-- The group's special mask's bits, the group at `ctrl + pos` in region 2. -/
theorem slot_bits {F sa ctrl : BitVec 64} {t : RawTable K V} {st : MachineData} {pos : Nat}
    (hA : SlotAt F sa ctrl t st) (hpos : pos ≤ t.mask) :
    ∀ j, ((slotMask.eval (oenv F sa st [(ctrl + BitVec.ofNat 64 pos, 16)] [2])).toNat).testBit j =
      (decide (j < 16) && decide (0x80 ≤ (t.ctrl (pos + j)).toNat)) :=
  slot_bits' hA.ctrlB hpos

omit [Host] in
/-- A slot found in a table of 16 buckets or more is not full: the group's bytes are its buckets'. -/
theorem slot_small {t : RawTable K V} (hs : t.Shape) {pos b : Nat} (hpos : pos ≤ t.mask)
    (hfs : t.firstSpecial pos = some b) : t.Full ((pos + b) &&& t.mask) → t.mask + 1 < 16 := by
  intro hf
  by_contra h16
  obtain ⟨hb16, hsp⟩ := firstSpecial_some hfs
  rw [hs.ctrl_group (by omega) hpos hb16] at hsp
  unfold Full at hf
  omega

/-- **The search's groups** (`.LBB522_24`, directive `213`): R15 the last group searched, `pos`,
without a special byte, R8 `stride + 16`: the machine reaches `slotFrom`'s slot. -/
theorem slot_loop (hp : Placed code k) {F sa ctrl : BitVec 64} {t : RawTable K V}
    {st0 : MachineData} (hA : SlotAt F sa ctrl t st0) (hF : F.toNat % 16 = 8) {i : Nat} :
    ∀ fuel pos stride (st : MachineState), st.pc = Host.addrOf (k + 213) →
      SameOn slotKept st0 st.data → reg st.data .r15 = BitVec.ofNat 64 pos → pos ≤ t.mask →
      (reg st.data .r8).toNat = (stride + 16) % 2 ^ 64 →
      (t.slotFrom fuel ((pos + stride + 16) &&& t.mask) (stride + 16)).map t.fixup = some i →
      Eventually (step1 Host.exe) (fun st' ↦ SlotDone k t st0 i st') st
  | 0, _, _, _, _, _, _, _, _, h => by simp [slotFrom] at h
  | fuel + 1, pos, stride, st, hpc, hs, hr15, hpos, hr8, hslot => by
    have hA' := hA.of_same hs
    set nx := (pos + stride + 16) &&& t.mask with hnx
    have hnxm : nx ≤ t.mask := Nat.and_le_right
    have hgr := hA'.grpR nx hnxm
    let env := oenv F sa st.data [(ctrl + BitVec.ofNat 64 nx, 16)] [2]
    have hwf : env.WFRo := oenv_wf hA'.base (by simpa using hgr) (.inl (by simp))
    have hnxe : (Sym.bin .and .W64 (.bin .add .W64 (.reg .r8) (.reg .r15)) (.reg .rax)).eval env =
        BitVec.ofNat 64 nx := by
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      change (reg st.data .r8 + reg st.data .r15) &&& reg st.data .rax = _
      rw [hr15, hA'.rax]
      apply BitVec.eq_of_toNat_eq
      have hpl : pos < 2 ^ 64 := Nat.lt_of_le_of_lt hpos hA'.maskLt
      rw [BitVec.toNat_and, BitVec.toNat_add, hr8, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA'.maskLt, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hnxm hA'.maskLt),
        Nat.mod_eq_of_lt hpl, Nat.mod_add_mod, and_mask_mod hA'.maskLt, hnx]
      congr 1
      omega
    have hm : Match env slotGS st.data :=
      match_body (rs := [(ctrl + BitVec.ofNat 64 nx, 16)]) (ro := [2]) (sizes := [16])
        (al := [(mkAdd64 (.reg .rcx) (mkBin .and .W64 (mkAdd64 (.reg .r8) (.reg .r15)) (.reg .rax)), 2, 0)])
        ⟨rfl, trivial⟩ hA'.rsp hA'.rdi hF ⟨by
          show (mkAdd64 (.reg .rcx) (mkBin .and .W64 (mkAdd64 (.reg .r8) (.reg .r15)) (.reg .rax))).eval env =
            env.base 2 + BitVec.ofInt 64 0
          rw [eval_mkAdd64, eval_mkBin, eval_mkAdd64, oenv_base (r := 0) rfl,
            show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
          change reg st.data .rcx + _ = _
          rw [hA'.rcx, ← hnxe]
          rfl, trivial⟩
    have hbits := slot_bits hA' hnxm
    obtain ⟨hb0, hmem0, hrdx0⟩ := wSlotG_S0
    obtain ⟨hb1, hmem1, hr81, hr151⟩ := wSlotG_S1
    have hsk : ∀ {S : SState} {st1 : MachineData} (hm' : Match env S st1),
        slotBase S slotKept = true → S.mem = [] → SameOn slotKept st.data st1 := by
      intro S st1 hm' hb hmem
      simp only [slotBase, Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hb
      exact leaf_sameK hwf hm' hA'.rsp hA'.rdi h1 h2 hmem h3 h4 h5
    refine walk_then hp wSlotG_eq hwf (by simp [AllOf, Stop.RetOk]) hpc hm
      ⟨fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, fun st1 ⟨hm1, hc, hpc1⟩ ↦ ?_, trivial⟩
    · -- A special byte: its slot.
      simp only [CondsOk, AllOf, eval_not_zS, Bool.not_eq_true', decide_eq_false_iff_not,
        and_true] at hc
      simp only [Stop.Ok] at hpc1
      have hs1 := hsk hm1 hb0 hmem0
      obtain ⟨hbit, hlow, hb16⟩ := ctz_spec slotMask_lt hc
      have hfs := firstSpecial_of_bits hbits hbit hlow
      set b := (BitVec.ofNat 32 (slotMask.eval env).toNat).ctz.toNat with hb
      have hsl : t.slotFrom (fuel + 1) nx (stride + 16) = some ((nx + b) &&& t.mask) := by
        simp only [slotFrom, hfs]
      rw [hsl, Option.map_some, Option.some.injEq] at hslot
      have hrdx : reg st1.data .rdx = BitVec.ofNat 64 ((nx + b) &&& t.mask) := by
        show st1.data.regs.get64 .rdx = _
        rw [hm1.regs .rdx _ hrdx0]
        exact eval_slotIdx hnxe (by show reg st.data .rax = _; exact hA'.rax) hA'.maskLt rfl
      exact slot_tail hp hA hF Nat.and_le_right (slot_small hA'.shape hnxm hfs) st1 hpc1
        (hs.trans hs1) hrdx |>.mono fun _ h ↦ hslot ▸ h
    · -- No special byte: the next group.
      simp only [CondsOk, AllOf, eval_not_zS, Bool.not_eq_false', decide_eq_true_eq,
        and_true] at hc
      simp only [Stop.Ok] at hpc1
      have hs1 := hsk hm1 hb1 hmem1
      have hfs : t.firstSpecial nx = none := firstSpecial_of_zero (hc ▸ hbits)
      have hsl : t.slotFrom (fuel + 1) nx (stride + 16) =
          t.slotFrom fuel ((nx + (stride + 16) + 16) &&& t.mask) (stride + 16 + 16) := by
        simp only [slotFrom, hfs]
      rw [hsl] at hslot
      refine slot_loop hp hA hF fuel nx (stride + 16) st1 hpc1 (hs.trans hs1) ?_ hnxm ?_ hslot
      · show st1.data.regs.get64 .r15 = _
        rw [hm1.regs .r15 _ hr151]; exact hnxe
      · show (st1.data.regs.get64 .r8).toNat = _
        rw [hm1.regs .r8 _ hr81]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        change (BitVec.ofNat 64 16 + reg st.data .r8).toNat = _
        rw [BitVec.toNat_add, hr8, BitVec.toNat_ofNat]
        omega

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
