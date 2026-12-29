module

public import ProverX64V3Clmul.Execute.HeapBase
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Execute.GrowRun
public import ProverX64V3Clmul.Hints.Words

/-!
# `heap_base::<Mem>`'s run (x86-64): the entry

The entry's walk for a cell below `used` (`wEnt`, `HeapEnt`): past `used` and past the table
contradict it; a word outside `K` returns `NotInK` (`Ret`, `NotKOut`); else the run reaches 38 with
RBX the word's low limb and the pushes written (`Base`). For a cell past `used` (`wUn`, `un_step`)
the code reads `Cell::UNWRITTEN`'s zero word and reaches 38 with RBX zero.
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
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData} {y1 y2 : BitVec 64}

/-- **At the entry, the cell covered**, with the page buffer `pp`, the page `pg` and the word's limbs
`x`, `y1`, `y2`: the machine (`HeapCore`); the cell below `used`, its page in the table; the page's
entry and the cell data memory apart from the stack and the result, the cell not at zero. -/
structure HeapEnt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (pp pg x y1 y2 : BitVec 64)
    (h : GPowHdr) (t : GPow) (tb : Option GPowHdr) (m : MachineData) : Prop
    extends HeapCore rt S σ h t tb m where
  used : cellOf m < wordOf m.dmem (reg m .rsi + 736#64) 8
  pages : WordAt m.dmem (reg m .rsi + 8#64) 8 pp.toNat
  inTable : cellOf m / 65536 < wordOf m.dmem (reg m .rsi + 16#64) 8
  entry : WordAt m.dmem (entryAt pp m) 8 pg.toNat
  entryAway : Away m S (entryAt pp m) 8
  cell : WordAt m.dmem (cellAt pg m) 8 x.toNat
  upper : WordAt m.dmem (cellAt pg m + 8#64) 8 y1.toNat ∧ WordAt m.dmem (cellAt pg m + 16#64) 8 y2.toNat
  cellAway : Away m S (cellAt pg m) 24
  cellNe : cellAt pg m ≠ 0

/-- The entry's environment. -/
abbrev entEnv (pp pg : BitVec 64) (m0 : MachineData) : Env :=
  { frameEnv m0 m0 hbFrame [(reg m0 .rsi, 744), (reg m0 .rdi, 48), (entryAt pp m0, 8),
      (cellAt pg m0, 24), (addrOf constLabel, 24)] with roRegions := [1, 3, 4, 5] }

theorem HeapCore.T (H : HeapCore rt S σ0 h t tb m0) : budget S ≤ (rspOf m0).toNat := H.rt.1.1
theorem HeapCore.top (H : HeapCore rt S σ0 h t tb m0) : (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  H.rt.1.2.1

/-- The frame is in the stack window. -/
theorem HeapCore.T48 (H : HeapCore rt S σ0 h t tb m0) : 48 ≤ (rspOf m0).toNat := by
  have := H.T
  simp only [budget, logMissFrame, hbFrame] at this
  omega

theorem HeapCore.stackOk (H : HeapCore rt S σ0 h t tb m0) : StackOk m0 hbFrame :=
  ProverX64V3Clmul.Runtime.StackOk.mono H.rt.1 (by unfold budget; omega)

/-- A region away from the window is apart from the frame. -/
theorem HeapCore.frame_apart (H : HeapCore rt S σ0 h t tb m0) {a : BitVec 64} {n : Nat}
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
theorem HeapCore.frame_out (H : HeapCore rt S σ0 h t tb m0) :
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
theorem HeapEnt.ent_wf (H : HeapEnt rt S σ0 pp pg x y1 y2 h t tb m0) : (entEnv pp pg m0).WFRo := by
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
limb, RBP and R13 the entry's (the pops restore the other callee-saved registers), the message
`what` (RCX, R8) the entry's, memory `d`. -/
structure Base (m0 : MachineData) (x : BitVec 64) (d : DataMem) (st : MachineState) : Prop where
  rsp : rspOf st.data = stackBelow m0 hbFrame + 8#64
  rsi : reg st.data .rsi = reg m0 .rsi
  rdi : reg st.data .rdi = reg m0 .rdi
  rbx : reg st.data .rbx = x
  rbp : reg st.data .rbp = reg m0 .rbp
  r13 : reg st.data .r13 = reg m0 .r13
  rcx : reg st.data .rcx = reg m0 .rcx
  r8 : reg st.data .r8 = reg m0 .r8
  df : st.data.df = false
  mem : st.data.dmem = d

/-- **At the return**: back at the return address, the callee-saved registers the entry's, memory
the entry's but the frame's pushes and the result's 48 bytes. -/
structure Ret (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  saved : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m0.regs.get64 r
  df : st.data.df = false
  kept : Kept m0.dmem st.data.dmem
  same : SameOutside m0.dmem st.data.dmem
    (fun p ↦ InRange (stackBelow m0 hbFrame + 8#64) 40 p ∨ InRange (reg m0 .rdi) 48 p)

/-- **`NotInK` as the entry writes it**: the tag `2`, the word's limbs `x`, `y1`, `y2`, the message
`wp`, `wl`. -/
abbrev NotKOut (d : DataMem) (out x y1 y2 wp wl : BitVec 64) : Prop :=
  WordAt d out 4 2 ∧ WordAt d (out + 8#64) 8 x.toNat ∧ WordAt d (out + 16#64) 8 y1.toNat ∧
    WordAt d (out + 24#64) 8 y2.toNat ∧ WordAt d (out + 32#64) 8 wp.toNat ∧
    WordAt d (out + 40#64) 8 wl.toNat

/-- **`NotAGPower` as the code writes it**: the tag `3`, the word's low limb `x`, the message `wp`,
`wl`. -/
abbrev AGOut (d : DataMem) (out x wp wl : BitVec 64) : Prop :=
  WordAt d out 4 3 ∧ WordAt d (out + 8#64) 8 x.toNat ∧ WordAt d (out + 16#64) 8 wp.toNat ∧
    WordAt d (out + 24#64) 8 wl.toNat

/-- **The result as the code writes it**, the logarithm found or not: `Ok k`, or `NotAGPower`. -/
def ResOut (d : DataMem) (out x wp wl : BitVec 64) : Option Nat → Prop
  | some k => WordAt d out 4 (2 ^ 32 - 1) ∧ WordAt d (out + 4#64) 4 k
  | none => AGOut d out x wp wl

omit [Host] in
theorem ResOut_some {d : DataMem} {out x wp wl : BitVec 64} {k : Nat} :
    ResOut d out x wp wl (some k) ↔ WordAt d out 4 (2 ^ 32 - 1) ∧ WordAt d (out + 4#64) 4 k :=
  Iff.rfl

omit [Host] in
theorem ResOut_none {d : DataMem} {out x wp wl : BitVec 64} :
    ResOut d out x wp wl none ↔ AGOut d out x wp wl :=
  Iff.rfl

/-- A return's leaf: RSP past the return address, the pushed registers popped, RBP and R13 kept. -/
abbrev RetLeaf (Sy : SState) : Prop :=
  Sy.reg .rsp = some (.ptr 0 56) ∧ Sy.reg .rbx = some (.load 0 16 8) ∧
    Sy.reg .r12 = some (.load 0 24 8) ∧ Sy.reg .r14 = some (.load 0 32 8) ∧
    Sy.reg .r15 = some (.load 0 40 8) ∧ Sy.reg .rbp = some (.reg .rbp) ∧
    Sy.reg .r13 = some (.reg .r13)

omit [Host] in
/-- **The registers at a return**, from a leaf whose frame holds the pushes. -/
theorem ret_saved [Kraken.Labels] {m0 dm : MachineData} {env : Env} {Sy : SState}
    (hm : Match env Sy dm) (hbase : env.base 0 = stackBelow m0 hbFrame)
    (hsv : ∀ y ∈ pushed, env.load 0 y.1 8 = reg m0 y.2) (hrbp : env.regs .rbp = reg m0 .rbp)
    (hr13 : env.regs .r13 = reg m0 .r13) (hl : RetLeaf Sy) :
    rspOf dm = rspOf m0 + 8#64 ∧ ∀ r, calleeSaved r = true → dm.regs.get64 r = m0.regs.get64 r := by
  obtain ⟨hrsp, hrbx, hr12, hr14, hr15, hrbp', hr13'⟩ := hl
  refine ⟨(hm.regs .rsp _ hrsp).trans ?_, fun r hr ↦ ?_⟩
  · show env.base 0 + BitVec.ofInt 64 56 = _
    rw [hbase, show BitVec.ofInt 64 56 = BitVec.ofNat 64 (hbFrame + 8) from rfl, frame_add]
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm.regs .rbx _ hrbx).trans (hsv (16, .rbx) (by simp [pushed]))
    · exact (hm.regs .rbp _ hrbp').trans hrbp
    · exact (hm.regs .r12 _ hr12).trans (hsv (24, .r12) (by simp [pushed]))
    · exact (hm.regs .r13 _ hr13').trans hr13
    · exact (hm.regs .r14 _ hr14).trans (hsv (32, .r14) (by simp [pushed]))
    · exact (hm.regs .r15 _ hr15).trans (hsv (40, .r15) (by simp [pushed]))

omit [Host] in
/-- **A return after the pushes**: memory the pushes' `d` but the result's 48 bytes. -/
theorem Ret.of_pushed {m0 : MachineData} {d : DataMem} {st : MachineState} (P : Pushed m0 d)
    (hpc : st.pc = retOf m0) (hrsp : rspOf st.data = rspOf m0 + 8#64)
    (hsv : ∀ r, calleeSaved r = true → st.data.regs.get64 r = m0.regs.get64 r)
    (hdf : st.data.df = false) (hk : Kept d st.data.dmem)
    (hs : SameOutside d st.data.dmem (InRange (reg m0 .rdi) 48)) : Ret m0 st :=
  ⟨hpc, hrsp, hsv, hdf, fun p hp ↦ hk p (P.kept p hp),
    fun q hq ↦ (hs q fun h ↦ hq (.inr h)).trans (P.same q fun h ↦ hq (.inl h))⟩

omit [Host] in
/-- Four bytes written little-endian are the word, below `2 ^ 32`. -/
theorem wordAt4_of_byteOf {d : DataMem} {a x : BitVec 64} (hx : x.toNat < 2 ^ 32)
    (h : BytesAt d a ((List.range 4).map (byteOf x))) : WordAt d a 4 x.toNat :=
  wordAt_of_digits (by simpa using hx) fun i hi ↦ by
    have := h i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, ProverAsm.Runtime.LibcWitness.byteOf_eq]

omit [Host] in
/-- Two words whose `or` is zero are zero. -/
theorem or_eq_zero {a b : BitVec 64} (h : (a ||| b) = 0) : a = 0 ∧ b = 0 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i <;>
    have := congrArg (·.getLsbD i) h <;> simp_all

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
theorem HeapEnt.cellA_eval (H : HeapEnt rt S σ0 pp pg x y1 y2 h t tb m0) :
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
theorem HeapEnt.entryA_eval (H : HeapEnt rt S σ0 pp pg x y1 y2 h t tb m0) :
    entryA.eval (entEnv pp pg m0) = entryAt pp m0 := by
  have hpp : (entEnv pp pg m0).load 1 8 8 = pp := by
    rw [load_word (v := pp.toNat) H.pages, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hr : (entEnv pp pg m0).regs .rdx = reg m0 .rdx := rfl
  simp only [entryA, pageS, Sym.eval]
  rw [hpp, hr, trunc32_eval, shr32_16_eval (Nat.mod_lt _ (by decide)), mul8_eval, add64_eval]
  rfl

/-- The entry's state matches the machine. -/
theorem HeapEnt.ent_match (H : HeapEnt rt S σ0 pp pg x y1 y2 h t tb m0) :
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

/-- A walk's writes to the frame's pushes (region 0, from `8`) and the result (region 2) are in the
return's write set. -/
theorem written_ret (H : HeapCore rt S σ0 h t tb m0) {rest : List (BitVec 64 × Nat)} {dm : MachineData}
    {q : BitVec 64} {r : Nat} {b : BitVec 64} {sz o n : Nat}
    (hb : ((frameEnv m0 dm hbFrame ((reg m0 .rsi, 744) :: (reg m0 .rdi, 48) :: rest)).regions)[r]? =
      some (b, sz)) (hr : (r = 0 ∧ 8 ≤ o ∧ o + n ≤ 48) ∨ (r = 2 ∧ o + n ≤ 48))
    (h1 : b.toNat + o ≤ q.toNat) (h2 : q.toNat < b.toNat + o + n) :
    InRange (stackBelow m0 hbFrame + 8#64) 40 q ∨ InRange (reg m0 .rdi) 48 q := by
  have hT48 := H.T48
  have htop := H.top
  have hsb : (stackBelow m0 hbFrame).toNat = (rspOf m0).toNat - 48 :=
    stackBelow_toNat (F := hbFrame) hT48
  have hnw := H.outNW
  unfold NoWrap at hnw
  rcases hr with ⟨rfl, ho, hon⟩ | ⟨rfl, hon⟩
  · simp only [frameEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hsb8 : (stackBelow m0 hbFrame + 8#64).toNat = (rspOf m0).toNat - 40 := by
      rw [toNat_add_of_lt (i := 8) (by omega), hsb]; omega
    left
    rw [inRange_iff (by rw [hsb8]; omega), hsb8]
    rw [hsb] at h1 h2
    omega
  · simp only [frameEnv, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    right
    rw [inRange_iff (by omega)]
    omega

/-- **The entry, the cell covered**: the walk to 38, the word in `K`, or the return with `NotInK`;
past `used` and past the table contradict `HeapEnt`. -/
theorem entry_step (hp : Placed code k) (H : HeapEnt rt S σ0 pp pg x y1 y2 h t tb m0) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 38) ∧ y1 = 0 ∧ y2 = 0 ∧
      ∃ d, Pushed m0 d ∧ Base m0 x d st) ∨ (Ret m0 st ∧ ¬ (y1 = 0 ∧ y2 = 0) ∧
        NotKOut st.data.dmem (reg m0 .rdi) x y1 y2 (reg m0 .rcx) (reg m0 .r8)))
      ⟨m0, Host.addrOf (k + 0)⟩ := by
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
  have hv0 : (inV 0).eval (entEnv pp pg m0) = x := by
    rw [inV_eval hc0, hk 0 (by decide), add_ofNat_zero', H.cell.2, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hv8 : (inV 8).eval (entEnv pp pg m0) = y1 := by
    rw [inV_eval hc0, hk 8 (by decide), H.upper.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv16 : (inV 16).eval (entEnv pp pg m0) = y2 := by
    rw [inV_eval hc0, hk 16 (by decide), H.upper.2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- The `in_k` test: the word's upper limbs zero.
  have hK : (SBool.cmp .eq .W64 (.bin .or .W64 (inV 16) (inV 8)) (.lit 0)).eval (entEnv pp pg m0) =
      decide (y1 = 0 ∧ y2 = 0) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hv8, hv16]
    by_cases hy : y1 = 0 ∧ y2 = 0
    · obtain ⟨rfl, rfl⟩ := hy
      decide
    · rw [decide_eq_false hy]
      simp only [beq_eq_false_iff_ne]
      intro he
      exact hy (or_eq_zero he).symm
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
    rintro st ⟨hm, ⟨hc, -⟩, hpc⟩
    have hc : decide (y1 = 0 ∧ y2 = 0) = true := hK ▸ hc
    obtain ⟨hy1, hy2⟩ := of_decide_eq_true hc
    obtain ⟨hrsp, hrsi, hrdi, hrbx, hkeep⟩ := ent_regs
    refine .done _ (.inl ⟨hpc, hy1, hy2, st.data.dmem, ⟨hm.kept_ro hwf,
      fun q hq ↦ hm.get?_mem0_ro hwf fun hw ↦ hq ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, hm.regs .rbp _ (hkeep .rbp (by simp)),
        hm.regs .r13 _ (hkeep .r13 (by simp)), hm.regs .rcx _ (hkeep .rcx (by simp)),
        hm.regs .r8 _ (hkeep .r8 (by simp)), hm.df.trans H.df, rfl⟩⟩)
    · obtain ⟨w, hwm, b, sz, hb, h1, h2⟩ := hw
      rw [ent_mem] at hwm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
      have hT48 := H.T48
      have htop := H.top
      have hsb : (stackBelow m0 hbFrame).toNat = (rspOf m0).toNat - 48 :=
        stackBelow_toNat (F := hbFrame) hT48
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
    · exact (hm.regs .rbx _ hrbx).trans hv0
  · -- A word outside `K`: `NotInK` and the return.
    rintro st ⟨hm, ⟨hc, -⟩, hpc⟩
    have hc : decide (y1 = 0 ∧ y2 = 0) = false := hK ▸ hc
    obtain ⟨hmem, hrsp, hsv⟩ := ent_notK
    have hw8 : ∀ (o : Nat) (v : Sym), o + 8 ≤ 48 →
        (∀ j < 8, findWrite 2 (o + j) wEnt.S3.mem = some (v, j)) →
        WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8 (v.eval (entEnv pp pg m0)).toNat :=
      fun o v ho hf ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf
        (hm.bytesAt_write (r := 2) (o := o) (n := 8) (v := v) rfl ho hf)
    refine .done _ (.inr ⟨⟨hpc.trans (load_ret (m := m0) H.stackOk fun _ _ ↦ rfl), ?_, ?_,
      hm.df.trans H.df, hm.kept_ro hwf, fun q hq ↦ hm.get?_mem0_ro hwf fun hw ↦ hq ?_⟩,
      of_decide_eq_false hc, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · refine (hm.regs .rsp _ hrsp).trans ?_
      show stackBelow m0 hbFrame + BitVec.ofInt 64 56 = _
      rw [show BitVec.ofInt 64 56 = BitVec.ofNat 64 (hbFrame + 8) from rfl, frame_add]
    · intro r hr
      cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr <;>
        exact hm.regs _ _ (hsv _ (by simp))
    · obtain ⟨w, hwm, b, sz, hb, h1, h2⟩ := hw
      rw [hmem] at hwm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
      rcases hwm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact written_ret (dm := m0) H.toHeapCore hb (by decide) h1 h2
    · have hb := hm.bytesAt_write (r := 2) (o := 0) (n := 4) (v := .lit 2) rfl (by decide)
        fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl
      rw [add_ofNat_zero'] at hb
      exact wordAt4_of_byteOf (x := BitVec.ofNat 64 2) (by decide) hb
    · have := hw8 8 (inV 0) (by decide) fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl
      rwa [hv0] at this
    · have := hw8 16 (inV 8) (by decide) fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl
      rwa [hv8] at this
    · have := hw8 24 (inV 16) (by decide) fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl
      rwa [hv16] at this
    · exact hw8 32 (.reg .rcx) (by decide) fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl
    · exact hw8 40 (.reg .r8) (by decide) fun j hj ↦ by rw [hmem]; interval_cases j <;> rfl

/-- The entry's environment, the cell past `used`: the frame, the `Mem`, the result,
`Cell::UNWRITTEN`. -/
abbrev unEnv (m0 : MachineData) : Env :=
  { frameEnv m0 m0 hbFrame [(reg m0 .rsi, 744), (reg m0 .rdi, 48), (addrOf constLabel, 24)] with
    roRegions := [1, 3] }

theorem HeapCore.un_wf (H : HeapCore rt S σ0 h t tb m0) : (unEnv m0).WFRo := by
  have hout := H.frame_out
  refine Env.wf_of_ro ⟨⟨H.stackOk.2.2, frame_noWrap H.stackOk⟩, ⟨H.mem, H.memAway.1⟩,
    ⟨H.out, H.outNW⟩, ⟨H.const, H.constAway.1⟩, trivial⟩ ?_
  intro r r' b b' n n' hr hne h1 h2
  have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases r <;> simp at hr <;>
    simp only [frameEnv, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h1 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;>
    interval_cases r' <;> simp only [frameEnv, Env.ofMachine, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2 <;>
      obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne
    | exact H.frame_apart H.memAway | exact hout | exact H.frame_apart H.constAway
    | exact hout.symm | exact H.memAway.2.2.symm | exact H.constAway.2.2.symm

/-- **The entry, the cell past `used`**: the code reads `Cell::UNWRITTEN`'s word, zero, and goes on
to 38 with it; the other leaves contradict the cell past `used` and the word's zeros. -/
theorem un_step (hp : Placed code k) (H : HeapCore rt S σ0 h t tb m0)
    (hused : wordOf m0.dmem (reg m0 .rsi + 736#64) 8 ≤ cellOf m0)
    (hz : ∀ i < 3, WordAt m0.dmem (addrOf constLabel + BitVec.ofNat 64 (8 * i)) 8 0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 38) ∧
      ∃ d, Pushed m0 d ∧ Base m0 0 d st) ⟨m0, Host.addrOf (k + 0)⟩ := by
  have hwf := H.un_wf
  have hcl : cellOf m0 < 2 ^ 64 := by unfold cellOf; omega
  have hle := le_eval (env := unEnv m0) (a := .load 1 736 8) (b := .un .trunc .W32 (.reg .rdx))
    (wordOf8_lt m0.dmem (reg m0 .rsi + BitVec.ofNat 64 736)) hcl
    (ProverX64V3Clmul.Pool.load_eq_wordOf _ 1 736) (by
      show UnOp.apply .trunc .W32 (reg m0 .rdx) = _
      rw [trunc32_eval]
      rfl)
  have hz3 : ∀ o, o ∈ [0, 8, 16] → (unEnv m0).load 3 o 8 = 0 := by
    intro o ho
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl
    · exact congrArg (BitVec.ofNat 64) (hz 0 (by decide)).2
    · exact congrArg (BitVec.ofNat 64) (hz 1 (by decide)).2
    · exact congrArg (BitVec.ofNat 64) (hz 2 (by decide)).2
  have hm0 : Match (unEnv m0) unS m0 :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, (add_ofInt_zero' _).symm,
      (add_ofInt_zero' _).symm, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
  swap
  · exact ((frame_rsp (m0 := m0) (m := m0) hbFrame 0).trans (BitVec.add_zero _)).symm
  obtain ⟨hmem, hrsp, hrsi, hrdi, hrbx, hkeep⟩ := un_regs
  refine walk_then hp wUn hwf ⟨trivial, trivial, trivial, trivial⟩ rfl hm0 ⟨?_, ?_, ?_, trivial⟩
  · -- On to 38, RBX zero.
    rintro st ⟨hm, -, hpc⟩
    have hT48 := H.T48
    have htop := H.top
    have hsb : (stackBelow m0 hbFrame).toNat = (rspOf m0).toNat - 48 :=
      stackBelow_toNat (F := hbFrame) hT48
    refine .done _ ⟨hpc, st.data.dmem, ⟨hm.kept_ro hwf,
      fun q hq ↦ hm.get?_mem0_ro hwf fun hw ↦ hq ?_, ?_⟩,
      ⟨?_, (hm.regs .rsi _ hrsi).trans (add_ofInt_zero' _),
        (hm.regs .rdi _ hrdi).trans (add_ofInt_zero' _),
        (hm.regs .rbx _ hrbx).trans (hz3 0 (by simp)), hm.regs .rbp _ (hkeep .rbp (by simp)),
        hm.regs .r13 _ (hkeep .r13 (by simp)), hm.regs .rcx _ (hkeep .rcx (by simp)),
        hm.regs .r8 _ (hkeep .r8 (by simp)), hm.df.trans H.df, rfl⟩⟩
    · obtain ⟨w, hwm, b, sz, hb, h1, h2⟩ := hw
      rw [hmem] at hwm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
      have hsb8 : (stackBelow m0 hbFrame + 8#64).toNat = (rspOf m0).toNat - 40 := by
        rw [toNat_add_of_lt (i := 8) (by omega), hsb]; omega
      rw [inRange_iff (by rw [hsb8]; omega), hsb8]
      rcases hwm with rfl | rfl | rfl | rfl | rfl <;>
        simp only [frameEnv, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2 <;> rw [hsb] at h1 h2 <;>
        omega
    · have hpush : ∀ (o : Nat) (r : Reg64), o + 8 ≤ hbFrame + 8 →
          (∀ i < 8, findWrite 0 (o + i) wUn.S0.mem = some (.reg r, i)) →
          WordAt st.data.dmem (stackBelow m0 hbFrame + BitVec.ofNat 64 o) 8 (reg m0 r).toNat :=
        fun o r ho hf ↦ ProverAsm.Runtime.LibcWitness.wordAt_of_byteOf
          (hm.bytesAt_write (r := 0) (o := o) (n := 8) (v := .reg r) rfl ho hf)
      intro y hy
      simp only [pushed, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl <;>
        exact hpush _ _ (by decide) fun i hi ↦ by rw [hmem]; interval_cases i <;> rfl
    · exact (hm.regs .rsp _ hrsp).trans (by
        show stackBelow m0 hbFrame + BitVec.ofInt 64 8 = _
        rfl)
  · -- Outside `K`: the word is zero.
    rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    change (SBool.cmp .eq .W64 (.bin .or .W64 (.load 3 16 8) (.load 3 8 8)) (.lit 0)).eval
      (unEnv m0) = false at hc
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      hz3 16 (by simp), hz3 8 (by simp)] at hc
    revert hc
    decide
  · -- Below `used`: the cell is past it.
    rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    have hc : decide (wordOf m0.dmem (reg m0 .rsi + 736#64) 8 ≤ cellOf m0) = false := hle ▸ hc
    simp only [decide_eq_false_iff_not] at hc
    exact hc hused

end

/-! ## Ranges and memory as the run keeps them -/

public section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {pp pg x : BitVec 64}
  {h : GPowHdr} {t : GPow} {tb : Option GPowHdr} {m0 : MachineData} {y1 y2 : BitVec 64}

omit [Host] in
/-- A range inside one apart from `b`, as numbers. -/
theorem apart_sub {a a' b : BitVec 64} {n n' m : Nat} (h : Apart a n b m) (h1 : a.toNat ≤ a'.toNat)
    (h2 : a'.toNat + n' ≤ a.toNat + n) : Apart a' n' b m := by
  unfold Apart at *; omega

/-- The frame, apart from what is apart from the budget's window. -/
theorem HeapCore.frame_win (H : HeapCore rt S σ0 h t tb m0) {a : BitVec 64} {n : Nat}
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
theorem HeapCore.heap_win (H : HeapCore rt S σ0 h t tb m0) {b : Region}
    (hb : b ∈ (gpOf m0, gpowBytes) :: h.blocks t) :
    Apart (rspOf m0 - BitVec.ofNat 64 (budget S)) (budget S + 8) b.1 b.2 :=
  (List.pairwise_cons.1 H.heap.2.2.1.2).1 b hb

/-- The `GPow` does not wrap around: it is inside the `Mem`. -/
theorem HeapCore.gpNW (H : HeapCore rt S σ0 h t tb m0) :
    (gpOf m0).toNat = (reg m0 .rsi).toNat + 48 ∧ NoWrap (gpOf m0) gpowBytes := by
  have hnw := H.memAway.1
  unfold NoWrap at hnw ⊢
  have e : (gpOf m0).toNat = (reg m0 .rsi).toNat + 48 :=
    toNat_add_of_lt (a := reg m0 .rsi) (i := 48) (by omega)
  exact ⟨e, by rw [e]; unfold gpowBytes; omega⟩

/-- The `GPow` and its blocks: data memory that does not wrap around. -/
theorem HeapCore.heap_nw (H : HeapCore rt S σ0 h t tb m0) {b : Region}
    (hb : b ∈ (gpOf m0, gpowBytes) :: h.blocks t) : NoWrap b.1 b.2 := by
  exact H.heap.2.2.1.1 b (List.mem_cons_of_mem _ hb)

/-- **The pushes keep a range apart from the frame.** -/
theorem Pushed.agree (H : HeapCore rt S σ0 h t tb m0) {d : DataMem} (P : Pushed m0 d)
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
theorem HeapCore.gpow_at (H : HeapCore rt S σ0 h t tb m0) {d : DataMem} (P : Pushed m0 d) :
    GPowAt d (gpOf m0) h t :=
  GPowAt.of_agree H.gpow fun p hp ↦ by
    rcases hp with hp | ⟨b, hb, hp⟩
    · exact Pushed.agree H P H.gpNW.2 (H.frame_win (H.heap_win (List.mem_cons_self ..))) hp
    · exact Pushed.agree H P (H.heap_nw (List.mem_cons_of_mem _ hb))
        (H.frame_win (H.heap_win (List.mem_cons_of_mem _ hb))) hp

end

end ProverX64V3Clmul.Execute.HeapBase
