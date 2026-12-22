module

public import ProverX64V3Clmul.Execute.HeapBase
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Execute.GrowRun
public import ProverX64V3Clmul.Hints.Words

/-!
# `heap_base::<Mem>`'s run (x86-64): the entry

The entry's walk (`wEnt`) from `HeapPre`: past `used` and past the table contradict it, as does a
word outside `K`; the run reaches 38 with RBX the word's low limb and the pushes written (`Base`).
-/

namespace ProverX64V3Clmul.Execute.HeapBase

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverAsm.Model.Hints ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.ExecuteMem2 ProverX64V3Clmul.Execute.Word
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff scratch_iff)
open ProverX64V3Clmul.Execute.Grow (le_eval load_word lt_of_wordAt8)

/-! ## The code's arithmetic -/

public section

/-- A 32-bit truncation. -/
theorem trunc32_eval (x : BitVec 64) :
    UnOp.apply .trunc .W32 x = BitVec.ofNat 64 (x.toNat % 2 ^ 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

/-- `c >> 16` in 32 bits, of `c < 2 ^ 32`. -/
theorem shr32_16_eval {c : Nat} (hc : c < 2 ^ 32) :
    BinOp.apply .shr .W32 (BitVec.ofNat 64 c) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (c / 65536) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, shiftCount, shiftMask, low, ext, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

/-- Three words' bytes, end to end. -/
theorem mapped_words {d : DataMem} {a : BitVec 64} (h0 : Mapped d a 8) (h1 : Mapped d (a + 8#64) 8)
    (h2 : Mapped d (a + 16#64) 8) : Mapped d a 24 := fun i hi ↦ by
  by_cases i8 : i < 8
  · exact h0 i i8
  by_cases i16 : i < 16
  · have := h1 (i - 8) (by omega)
    rwa [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
      show 8 + (i - 8) = i by omega] at this
  · have := h2 (i - 16) (by omega)
    rwa [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add,
      show 16 + (i - 16) = i by omega] at this

end

/-! ## The entry -/

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {pp pg x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData}

/-- The entry's environment. -/
abbrev entEnv (pp pg : BitVec 64) (m0 : MachineData) : Env :=
  { frameEnv m0 m0 hbFrame [(reg m0 .rsi, 744), (reg m0 .rdi, 48), (entryAt pp m0, 8),
      (cellAt pg m0, 24), (addrOf constLabel, 24)] with roRegions := [1, 3, 4, 5] }

theorem HeapPre.T (H : HeapPre rt S σ0 pp pg x h t tb m0) : budget S ≤ (rspOf m0).toNat := H.rt.1.1
theorem HeapPre.top (H : HeapPre rt S σ0 pp pg x h t tb m0) : (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  H.rt.1.2.1

/-- The frame is in the stack window. -/
theorem HeapPre.T48 (H : HeapPre rt S σ0 pp pg x h t tb m0) : 48 ≤ (rspOf m0).toNat := by
  have := H.T
  simp only [budget, logMissFrame, hbFrame] at this
  omega

theorem HeapPre.stackOk (H : HeapPre rt S σ0 pp pg x h t tb m0) : StackOk m0 hbFrame :=
  ProverX64V3Clmul.Runtime.StackOk.mono H.rt.1 (by unfold budget; omega)

/-- A region away from the window is apart from the frame. -/
theorem HeapPre.frame_apart (H : HeapPre rt S σ0 pp pg x h t tb m0) {a : BitVec 64} {n : Nat}
    (ha : Away m0 S a n) : Apart (stackBelow m0 hbFrame) (hbFrame + 8) a n := by
  have hT := H.T
  have hT48 := H.T48
  have hs := ha.2.1
  unfold Apart at hs ⊢
  rw [toNat_sub_of_le hT] at hs
  rw [stackBelow_toNat (F := hbFrame) hT48]
  simp only [budget, logMissFrame, hbFrame] at *
  omega

/-- The frame and the result are apart. -/
theorem HeapPre.frame_out (H : HeapPre rt S σ0 pp pg x h t tb m0) :
    Apart (stackBelow m0 hbFrame) (hbFrame + 8) (reg m0 .rdi) 48 := by
  have hT := H.T
  have hT48 := H.T48
  have hs := H.outStack
  unfold Apart at hs ⊢
  rw [toNat_sub_of_le hT] at hs
  rw [stackBelow_toNat (F := hbFrame) hT48]
  simp only [budget, logMissFrame, hbFrame] at *
  omega

/-- The entry's environment is well formed. -/
theorem HeapPre.ent_wf (H : HeapPre rt S σ0 pp pg x h t tb m0) : (entEnv pp pg m0).WFRo := by
  have hfa : ∀ {a n}, Away m0 S a n → Apart (stackBelow m0 hbFrame) (hbFrame + 8) a n :=
    fun ha ↦ H.frame_apart ha
  have hout := H.frame_out
  refine Env.wf_of_ro ⟨⟨H.stackOk.2.2, frame_noWrap H.stackOk⟩, ⟨H.mem, H.memAway.1⟩,
    ⟨H.out, H.outNW⟩, ⟨H.entry.1, H.entryAway.1⟩, ⟨mapped_words H.cell.1 H.upper.1.1 H.upper.2.1, H.cellAway.1⟩,
    ⟨H.const, H.constAway.1⟩, trivial⟩ ?_
  intro r r' b b' n n' hr hne h1 h2
  have hr6 : r < 6 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'6 : r' < 6 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases r <;> simp at hr <;>
    simp only [frameEnv, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h1 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;>
    interval_cases r' <;> simp only [frameEnv, Env.ofMachine, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2 <;>
      obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne
    | exact hfa H.memAway | exact hout | exact hfa H.entryAway | exact hfa H.cellAway
    | exact hfa H.constAway
    | exact hout.symm | exact H.memAway.2.2.symm | exact H.entryAway.2.2.symm
    | exact H.cellAway.2.2.symm | exact H.constAway.2.2.symm

/-! ## The run's state from 38 -/

/-- The pushed registers: their offsets from the frame's base. -/
@[expose] def pushed : List (Nat × Reg64) := [(16, .rbx), (24, .r12), (32, .r14), (40, .r15)]

/-- **The pushes' memory** `d`: the entry's but the 40 bytes below the entry's RSP, with the
callee-saved registers the function pops. -/
structure Pushed (m0 : MachineData) (d : DataMem) : Prop where
  kept : Kept m0.dmem d
  same : SameOutside m0.dmem d (InRange (stackBelow m0 hbFrame + 8#64) 40)
  saves : ∀ y ∈ pushed, WordAt d (stackBelow m0 hbFrame + BitVec.ofNat 64 y.1) 8 (reg m0 y.2).toNat

/-- **The run from 38 to the miss**: RSP 40 below the entry's, the `Mem`, the result, the word's low
limb, RBP and R13 the entry's (the pops restore the other callee-saved registers), memory `d`. -/
structure Base (m0 : MachineData) (x : BitVec 64) (d : DataMem) (st : MachineState) : Prop where
  rsp : rspOf st.data = stackBelow m0 hbFrame + 8#64
  rsi : reg st.data .rsi = reg m0 .rsi
  rdi : reg st.data .rdi = reg m0 .rdi
  rbx : reg st.data .rbx = x
  rbp : reg st.data .rbp = reg m0 .rbp
  r13 : reg st.data .r13 = reg m0 .r13
  df : st.data.df = false
  mem : st.data.dmem = d

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- The `cmovne` takes the cell. -/
theorem nonNull_eval (hc : cellA.eval env ≠ 0) : nonNull.eval env = true := by
  simp only [nonNull, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
    BitVec.and_self]
  simpa using hc

omit [Host] in
theorem inV_eval (hc : cellA.eval env ≠ 0) (o : Nat) : (inV o).eval env = env.load 4 o 8 := by
  simp only [inV, Sym.eval, nonNull_eval hc, ↓reduceIte]

end

/-- The entry's `cellA` is the cell. -/
theorem HeapPre.cellA_eval (H : HeapPre rt S σ0 pp pg x h t tb m0) :
    cellA.eval (entEnv pp pg m0) = cellAt pg m0 := by
  have hpg : (entEnv pp pg m0).load 3 0 8 = pg := by
    rw [load_word (v := pg.toNat) (by rw [add_ofNat_zero']; exact H.entry), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hr : (entEnv pp pg m0).regs .rdx = reg m0 .rdx := rfl
  simp only [cellA, Sym.eval]
  rw [hpg, hr, trunc32_eval, slot_eval, add64_eval, BitVec.toNat_ofNat]
  unfold cellAt cellOf
  congr 3
  omega

/-- The entry's `entryA` is the page's entry. -/
theorem HeapPre.entryA_eval (H : HeapPre rt S σ0 pp pg x h t tb m0) :
    entryA.eval (entEnv pp pg m0) = entryAt pp m0 := by
  have hpp : (entEnv pp pg m0).load 1 8 8 = pp := by
    rw [load_word (v := pp.toNat) H.pages, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr : (entEnv pp pg m0).regs .rdx = reg m0 .rdx := rfl
  simp only [entryA, pageS, Sym.eval]
  rw [hpp, hr, trunc32_eval, shr32_16_eval (Nat.mod_lt _ (by decide)), mul8_eval, add64_eval]
  rfl

/-- The entry's state matches the machine. -/
theorem HeapPre.ent_match (H : HeapPre rt S σ0 pp pg x h t tb m0) :
    Match (entEnv pp pg m0) entS m0 := by
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
    ⟨rfl, trivial⟩ trivial ⟨?_, ?_, trivial⟩
  · exact ((frame_rsp (m0 := m0) (m := m0) hbFrame 0).trans (BitVec.add_zero _)).symm
  · exact (add_ofInt_zero' _).symm
  · exact (add_ofInt_zero' _).symm
  · show entryA.eval (entEnv pp pg m0) = (entEnv pp pg m0).base 3 + BitVec.ofInt 64 0
    rw [H.entryA_eval]; exact (add_ofInt_zero' _).symm
  · show cellA.eval (entEnv pp pg m0) = (entEnv pp pg m0).base 4 + BitVec.ofInt 64 0
    rw [H.cellA_eval]; exact (add_ofInt_zero' _).symm

/-- The `Mem`'s word at `o`. -/
theorem ent_load1 (o : Nat) :
    (entEnv pp pg m0).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rsi + BitVec.ofNat 64 o) 8) :=
  ProverX64V3Clmul.Pool.load_eq_wordOf _ 1 o

/-- The cell, as the code reads EDX. -/
theorem ent_trunc_rdx :
    (Sym.un .trunc .W32 (.reg .rdx)).eval (entEnv pp pg m0) = BitVec.ofNat 64 (cellOf m0) := by
  show UnOp.apply .trunc .W32 (reg m0 .rdx) = _
  rw [trunc32_eval]
  rfl

omit [Host] in
theorem wordOf8_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 :=
  ProverAsm.Runtime.LibcWitness.wordOf_lt d a

/-- **The entry**: the walk to 38, the word in `K`; the other leaves contradict `HeapPre`. -/
theorem entry_step (hp : Placed code k) (H : HeapPre rt S σ0 pp pg x h t tb m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 38) ∧
      ∃ d, Pushed m0 d ∧ Base m0 x d st) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hwf := H.ent_wf
  have hc0 : cellA.eval (entEnv pp pg m0) ≠ 0 := by rw [H.cellA_eval]; exact H.cellNe
  have hcl : cellOf m0 < 2 ^ 64 := by unfold cellOf; omega
  have hused := le_eval (env := entEnv pp pg m0) (a := .load 1 736 8)
    (b := .un .trunc .W32 (.reg .rdx)) (wordOf8_lt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 736)) hcl (ent_load1 736) ent_trunc_rdx
  have hpage : (SBool.cmp .ult .W64 pageS (.load 1 16 8)).eval (entEnv pp pg m0) =
      decide (cellOf m0 / 65536 < wordOf m0.dmem (reg m0 .rsi + 16#64) 8) := by
    have hp1 : (pageS.eval (entEnv pp pg m0)) = BitVec.ofNat 64 (cellOf m0 / 65536) := by
      change BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 (reg m0 .rdx)) (BitVec.ofNat 64 16) = _
      rw [trunc32_eval, shr32_16_eval (by omega)]
      rfl
    simp only [SBool.eval, CmpOp.apply, low_W64, hp1, BitVec.ult]
    show decide ((BitVec.ofNat 64 (cellOf m0 / 65536)).toNat <
      ((entEnv pp pg m0).load 1 16 8).toNat) = _
    rw [ent_load1 16, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf8_lt _ _),
      Nat.mod_eq_of_lt (by unfold cellOf; omega)]
  have hk : ∀ o, o + 8 ≤ 24 → (entEnv pp pg m0).load 4 o 8 =
      BitVec.ofNat 64 (wordOf m0.dmem (cellAt pg m0 + BitVec.ofNat 64 o) 8) := fun o _ ↦
    ProverX64V3Clmul.Pool.load_eq_wordOf _ 4 o
  refine walk_then hp wEnt hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl H.ent_match
    ⟨?_, ?_, ?_, ?_, trivial⟩
  · -- Past `used`.
    rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    have hc : decide (wordOf m0.dmem (reg m0 .rsi + 736#64) 8 ≤ cellOf m0) = true := hused ▸ hc
    have := H.used
    simp only [decide_eq_true_eq] at hc
    omega
  · -- Past the table.
    rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    have hc : (!decide (cellOf m0 / 65536 < wordOf m0.dmem (reg m0 .rsi + 16#64) 8)) = true := by
      rw [← hpage]; exact hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exact hc H.inTable
  · -- The word in `K`: on to 38.
    rintro st ⟨hm, -, hpc⟩
    obtain ⟨hrsp, hrsi, hrdi, hrbx, hkeep⟩ := ent_regs
    have hT48 := H.T48
    have hsb : (stackBelow m0 hbFrame).toNat = (rspOf m0).toNat - 48 := stackBelow_toNat (F := hbFrame) hT48
    have htop := H.top
    refine .done _ ⟨hpc, st.data.dmem, ⟨hm.kept_ro hwf, fun q hq ↦ hm.get?_mem0_ro hwf fun hw ↦ hq ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, hm.regs .rbp _ (hkeep .rbp (by simp)),
        hm.regs .r13 _ (hkeep .r13 (by simp)), hm.df.trans H.df, rfl⟩⟩
    · obtain ⟨w, hwm, b, sz, hb, h1, h2⟩ := hw
      rw [ent_mem] at hwm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
      have hsb8 : (stackBelow m0 hbFrame + 8#64).toNat = (rspOf m0).toNat - 40 := by
        rw [toNat_add_of_lt (i := 8) (by omega), hsb]; omega
      rw [inRange_iff (by rw [hsb8]; omega), hsb8]
      rcases hwm with rfl | rfl | rfl | rfl | rfl <;>
        simp only [frameEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2 <;> rw [hsb] at h1 h2 <;>
        omega
    · have hpush : ∀ (o : Nat) (r : Reg64), o + 8 ≤ hbFrame + 8 →
          (∀ i < 8, findWrite 0 (o + i) wEnt.S2.mem = some (.reg r, i)) →
          WordAt st.data.dmem (stackBelow m0 hbFrame + BitVec.ofNat 64 o) 8 (reg m0 r).toNat :=
        fun o r ho hf ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf
          (hm.bytesAt_write (r := 0) (o := o) (n := 8) (v := .reg r) rfl ho hf)
      intro y hy
      simp only [pushed, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        exact hpush _ _ (by decide) fun i hi ↦ by rw [ent_mem]; interval_cases i <;> rfl
    · exact (hm.regs .rsp _ hrsp).trans (by
        show stackBelow m0 hbFrame + BitVec.ofInt 64 8 = _
        rfl)
    · exact (hm.regs .rsi _ hrsi).trans (add_ofInt_zero' _)
    · exact (hm.regs .rdi _ hrdi).trans (add_ofInt_zero' _)
    · refine (hm.regs .rbx _ hrbx).trans ?_
      rw [inV_eval hc0, hk 0 (by decide), add_ofNat_zero', H.cell.2, BitVec.ofNat_toNat,
        BitVec.setWidth_eq]
  · -- A word outside `K`.
    rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    change (SBool.cmp .eq .W64 (.bin .or .W64 (inV 16) (inV 8)) (.lit 0)).eval
      (entEnv pp pg m0) = false at hc
    have h16 : (entEnv pp pg m0).load 4 16 8 = 0 := by
      rw [hk 16 (by decide), H.upper.2.2]; rfl
    have h8 : (entEnv pp pg m0).load 4 8 8 = 0 := by
      rw [hk 8 (by decide), H.upper.1.2]; rfl
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, inV_eval hc0, h16,
      h8] at hc
    revert hc
    decide

end

/-! ## Ranges and memory as the run keeps them -/

public section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {pp pg x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData}

omit [Host] in
/-- A range inside one apart from `b`, as numbers. -/
theorem apart_sub {a a' b : BitVec 64} {n n' m : Nat} (h : Apart a n b m) (h1 : a.toNat ≤ a'.toNat)
    (h2 : a'.toNat + n' ≤ a.toNat + n) : Apart a' n' b m := by
  unfold Apart at *; omega

/-- The frame, apart from what is apart from the budget's window. -/
theorem HeapPre.frame_win (H : HeapPre rt S σ0 pp pg x h t tb m0) {a : BitVec 64} {n : Nat}
    (ha : Apart (rspOf m0 - BitVec.ofNat 64 (budget S)) (budget S + 8) a n) :
    Apart (stackBelow m0 hbFrame) (hbFrame + 8) a n := by
  have hT := H.T
  have hT48 := H.T48
  unfold Apart at ha ⊢
  rw [toNat_sub_of_le hT] at ha
  rw [stackBelow_toNat (F := hbFrame) hT48]
  simp only [budget, logMissFrame, hbFrame] at *
  omega

/-- The `GPow` and its blocks, apart from the budget's window. -/
theorem HeapPre.heap_win (H : HeapPre rt S σ0 pp pg x h t tb m0) {b : Region}
    (hb : b ∈ (gpOf m0, gpowBytes) :: h.blocks t) :
    Apart (rspOf m0 - BitVec.ofNat 64 (budget S)) (budget S + 8) b.1 b.2 :=
  (List.pairwise_cons.1 H.heap.2.2.1.2).1 b hb

/-- The `GPow` does not wrap around: it is inside the `Mem`. -/
theorem HeapPre.gpNW (H : HeapPre rt S σ0 pp pg x h t tb m0) :
    (gpOf m0).toNat = (reg m0 .rsi).toNat + 48 ∧ NoWrap (gpOf m0) gpowBytes := by
  have hnw := H.memAway.1
  unfold NoWrap at hnw ⊢
  have e : (gpOf m0).toNat = (reg m0 .rsi).toNat + 48 :=
    toNat_add_of_lt (a := reg m0 .rsi) (i := 48) (by omega)
  exact ⟨e, by rw [e]; unfold gpowBytes; omega⟩

/-- The `GPow` and its blocks: data memory that does not wrap around. -/
theorem HeapPre.heap_nw (H : HeapPre rt S σ0 pp pg x h t tb m0) {b : Region}
    (hb : b ∈ (gpOf m0, gpowBytes) :: h.blocks t) : NoWrap b.1 b.2 := by
  exact H.heap.2.2.1.1 b (List.mem_cons_of_mem _ hb)

/-- **The pushes keep a range apart from the frame.** -/
theorem Pushed.agree (H : HeapPre rt S σ0 pp pg x h t tb m0) {d : DataMem} (P : Pushed m0 d)
    {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (hap : Apart (stackBelow m0 hbFrame) (hbFrame + 8) a n)
    {p : BitVec 64} (hp : InRange a n p) : d.get? p = m0.dmem.get? p := by
  refine P.same p fun hq ↦ ?_
  have hT48 := H.T48
  have htop := H.top
  have hsb := stackBelow_toNat (F := hbFrame) hT48
  have hsb8 : (stackBelow m0 hbFrame + 8#64).toNat = (rspOf m0).toNat - 40 := by
    rw [toNat_add_of_lt (i := 8) (by rw [hsb]; unfold hbFrame; omega), hsb]; unfold hbFrame; omega
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hp
  rw [inRange_iff (by rw [hsb8]; omega), hsb8] at hq
  unfold Apart at hap
  rw [hsb] at hap
  unfold hbFrame at hap
  omega

/-- **The `GPow` at 38**, where the pushes kept it. -/
theorem HeapPre.gpow_at (H : HeapPre rt S σ0 pp pg x h t tb m0) {d : DataMem} (P : Pushed m0 d) :
    GPowAt d (gpOf m0) h t :=
  GPowAt.of_agree H.gpow fun p hp ↦ by
    rcases hp with hp | ⟨b, hb, hp⟩
    · exact Pushed.agree H P H.gpNW.2 (H.frame_win (H.heap_win (List.mem_cons_self ..))) hp
    · exact Pushed.agree H P (H.heap_nw (List.mem_cons_of_mem _ hb))
        (H.frame_win (H.heap_win (List.mem_cons_of_mem _ hb))) hp

end

end ProverX64V3Clmul.Execute.HeapBase
