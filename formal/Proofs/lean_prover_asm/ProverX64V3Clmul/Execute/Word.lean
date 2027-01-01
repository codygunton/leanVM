module

public import ProverX64V3Clmul.Calib.Run
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.Pool.Basic
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord
public meta import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord
public meta import Elf.X64.Sym.WalkCmd

/-!
# `Memory::word` (x86-64)

`<cpu::execute::Memory>::word(&self, i)`, ingested as `ProverX64V3Clmul.Execute.MemoryWord`: the
word of cell `i` of the execution's memory image, 24 bytes returned through RDI. rustc passes the
memory's page table by value, its buffer in RSI and its length in RDX, and `i` in RCX. Page
`i >> 16` (`PAGE_LOG`), if the table has it, holds the cell `32 · (i & 0xffff)` bytes into it (a
`Cell` is 32 bytes, its word first); past the last page the cell is `Cell::UNWRITTEN`, a constant
of `.rodata` (`unwrittenConst`), whose word is zero.

`word_spec`: the function meets its contract (`WordPre`, `WordPost`). The proof is two walks from
the entry, one for each side of the page check (`wIn`, `wOut`): on each, the other side's leaf
contradicts the check. A page pointer is not null (a `Box`), so the `cmovne` takes the cell.
-/

namespace ProverX64V3Clmul.Execute.Word

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.Execute.MemoryWord

@[expose] public section

/-- `Cell::UNWRITTEN` in `.rodata`: 32 zero bytes, the word its first 24. -/
def unwrittenConst : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178"

/-- The cell's page, `i >> PAGE_LOG`. -/
def pageOf (m : MachineData) : Nat := (reg m .rcx).toNat / 65536

/-- The page's entry in the page table. -/
def entryOf (m : MachineData) : BitVec 64 := reg m .rsi + BitVec.ofNat 64 (8 * pageOf m)

/-- The cell in page `pg`: `i & (PAGE - 1)` cells of 32 bytes into it. -/
def cellOf (pg : BitVec 64) (m : MachineData) : BitVec 64 :=
  pg + BitVec.ofNat 64 (32 * ((reg m .rcx).toNat % 65536))

/-- What the cell's page, `pg`, gives when the table has it: the entry holds `pg`, not null, and
the cell's 24 bytes of word are data memory, apart from the result. -/
structure PageOk (pg : BitVec 64) (m : MachineData) : Prop where
  entry : WordAt m.dmem (entryOf m) 8 pg.toNat
  entryNoWrap : NoWrap (entryOf m) 8
  ne : pg ≠ 0
  cell : Mapped m.dmem (cellOf pg m) 24
  cellNoWrap : NoWrap (cellOf pg m) 24
  entryApart : Apart (entryOf m) 8 (reg m .rdi) 24
  cellApart : Apart (cellOf pg m) 24 (reg m .rdi) 24

/-- **`Memory::word`'s precondition**, with the page `pg` the cell is in if the table has it: the
return address on the stack, the result's 24 bytes at RDI data memory apart from it, the constant
`Cell::UNWRITTEN`'s word zero and apart from the result, and `PageOk` when `i >> 16` is below the
table's length. -/
structure WordPre [Kraken.Labels] (pg : BitVec 64) (m : MachineData) : Prop where
  stack : StackOk m 0
  dst : Mapped m.dmem (reg m .rdi) 24
  dstNoWrap : NoWrap (reg m .rdi) 24
  dstRet : Apart (reg m .rdi) 24 (rspOf m) 8
  zero : BytesAt m.dmem (addrOf unwrittenConst) (List.replicate 24 0)
  zeroNoWrap : NoWrap (addrOf unwrittenConst) 24
  zeroApart : Apart (addrOf unwrittenConst) 24 (reg m .rdi) 24
  page : pageOf m < (reg m .rdx).toNat → PageOk pg m

/-- The word `Memory::word` returns: the cell's 24 bytes, or zero past the last page. -/
def wordBytes (pg : BitVec 64) (m : MachineData) : List UInt8 :=
  if pageOf m < (reg m .rdx).toNat then NativeRustcX64.bytesOf m.dmem (cellOf pg m) 24
  else List.replicate 24 0

/-- **`Memory::word`'s postcondition**: the result's 24 bytes the word, memory otherwise the same,
the callee-saved registers kept. -/
def WordPost (pg : BitVec 64) (m m' : MachineData) : Prop :=
  BytesAt m'.dmem (reg m .rdi) (wordBytes pg m) ∧
    SameOutside m.dmem m'.dmem (InRange (reg m .rdi) 24) ∧ Saved m m'

/-- The page's entry, as the code computes it. -/
def entryA : Sym :=
  .bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.bin .shr .W64 (.reg .rcx) (.lit 16)) (.lit 8))

/-- The cell, as the code computes it. -/
def cellA : Sym :=
  .bin .add .W64 (.load 2 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 (.reg .rcx)) (.lit 5))

/-- The page in the table: region 0 the return address, 1 the result, 2 the page's entry, 3 the
cell, 4 `Cell::UNWRITTEN`; all but the result read-only. -/
def inS : SState :=
  initRo [0, 2, 3, 4] [8, 24, 8, 24, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]
    [(unwrittenConst, 4)] [] [(entryA, 2, 0), (cellA, 3, 0)]

/-- Past the last page: region 0 the return address, 1 the result, 2 `Cell::UNWRITTEN`. -/
def outS : SState :=
  initRo [0, 2] [8, 24, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)] [(unwrittenConst, 2)]

end

set_option Elab.async false

sym_walk wIn := run code (jumpTable code) [] 0 inS
sym_walk wOut := run code (jumpTable code) [] 0 outS

public section

/-! ## The walks' leaves -/

/-- The `cmovne`'s condition: the page pointer is not null. -/
def nonNull : SBool := (SBool.cmp .eq .W64 (.bin .and .W64 (.load 2 0 8) (.load 2 0 8)) (.lit 0)).not

/-- The result's 8 bytes at `o`, in the page: the cell's, unless the page pointer is null. -/
def inV (o : Nat) : Sym := .ite nonNull (.load 3 o 8) (.load 4 o 8)

theorem in_mem : wIn.S1.mem = [⟨1, 8, 8, inV 8⟩, ⟨1, 0, 8, inV 0⟩, ⟨1, 16, 8, inV 16⟩] := by
  decide +kernel
theorem in_rsp : wIn.S1.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem in_keeps : keeps inS wIn.S1 = true := by decide +kernel

theorem out_mem : wOut.S0.mem = [⟨1, 8, 8, .load 2 8 8⟩, ⟨1, 0, 8, .load 2 0 8⟩,
    ⟨1, 16, 8, .load 2 16 8⟩] := by decide +kernel
theorem out_rsp : wOut.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel
theorem out_keeps : keeps outS wOut.S0 = true := by decide +kernel

theorem entry_zero : entryOffset = 0 := by decide +kernel

/-! ## The code's arithmetic -/

/-- `i >> 16`. -/
theorem shr16_eval (x : BitVec 64) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 16) = BitVec.ofNat 64 (x.toNat / 65536) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, shiftCount, shiftMask, low, ext, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)).symm

/-- `(i & 0xffff) << 5`, in 32 bits. -/
theorem slot_eval (x : BitVec 64) :
    BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 x) (BitVec.ofNat 64 5) =
      BitVec.ofNat 64 (32 * (x.toNat % 65536)) := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, UnOp.apply, shiftCount, shiftMask, low, ext, BitVec.toNat_shiftLeft]
  have ha : x.toNat % 65536 < 65536 := Nat.mod_lt _ (by decide)
  generalize x.toNat % 65536 = a at ha ⊢
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show a < 4294967296 by omega),
    Nat.mod_eq_of_lt (show a * 2 ^ 5 < 4294967296 by omega),
    Nat.mod_eq_of_lt (show a * 2 ^ 5 < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show 32 * a < 18446744073709551616 by omega), Nat.mul_comm]
  rfl

/-- `ofNat p * 8`. -/
theorem mul8_eval (p : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * p) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mul_comm]

/-- A 64-bit add. -/
theorem add64_eval (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

/-- Two words below `2 ^ 64` are equal as bit vectors exactly when they are equal. -/
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl
    rfl

section
variable [Kraken.Labels]

/-- The page check's condition: past the table. -/
theorem past_eval {env : Env} :
    (SBool.cmp .ult .W64 (.bin .shr .W64 (.reg .rcx) (.lit 16)) (.reg .rdx)).not.eval env =
      !decide ((env.regs .rcx).toNat / 65536 < (env.regs .rdx).toNat) := by
  have hp : (env.regs .rcx).toNat / 65536 < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.div_le_self _ _) (env.regs .rcx).isLt
  simp only [SBool.eval, Sym.eval, shr16_eval, CmpOp.apply, low_W64, BitVec.ult,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp]

/-- What a function keeps from a state of its entry's environment, under `Env.WFRo`. -/
theorem saved_ro {env : Env} {S0 S : SState} {m m' : MachineData} (hm0 : Match env S0 m)
    (hm : Match env S m') (hwf : env.WFRo) (hd : m.dmem = env.mem0) (h : keeps S0 S = true) :
    Saved m m' := by
  simp only [keeps, List.all_eq_true] at h
  refine ⟨fun r hr => ?_, hd ▸ hm.kept_ro hwf⟩
  have := h r (mem_allRegs r)
  simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    Option.isSome_iff_exists] at this
  obtain ⟨⟨v, hv⟩, hS⟩ := this
  exact Match.reg_eq hm0 hm hv (hS.trans hv)

omit [Kraken.Labels] in
/-- The three writes cover only the result. -/
theorem written_dst {env : Env} {S : SState} {b : BitVec 64} (hb : env.regions[1]? = some (b, 24))
    (hnw : NoWrap b 24) {v : Nat → Sym}
    (hmem : S.mem = [⟨1, 8, 8, v 8⟩, ⟨1, 0, 8, v 0⟩, ⟨1, 16, 8, v 16⟩]) {p : BitVec 64}
    (h : Written env S p) : InRange b 24 p := by
  obtain ⟨w, hw, b', sz, hb', h1, h2⟩ := h
  rw [hmem] at hw
  unfold NoWrap at hnw
  rw [inRange_iff hnw]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> (rw [hb] at hb'; cases hb'; dsimp only at h1 h2; omega)

omit [Kraken.Labels] in
theorem mapped_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi ↦ by rw [h i hi]; rfl

omit [Kraken.Labels] in
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    NativeRustcX64.bytesOf d a bs.length = bs :=
  List.ext_getElem (by simp [NativeRustcX64.bytesOf]) fun i h1 h2 ↦ by
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, h i h2,
      Option.getD_some]

omit [Kraken.Labels] in
theorem add_ofNat_zero' (x : BitVec 64) : x + BitVec.ofNat 64 0 = x := BitVec.add_zero x

omit [Kraken.Labels] in
theorem add_ofInt_zero' (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-! ## The result's bytes -/

/-- **The result's bytes**: three 8-byte writes at `0`, `8` and `16` of region 1, each the 8 bytes
of `src` at its offset, leave there the 24 bytes of `src`. -/
theorem dst_bytes {env : Env} {S : SState} {m : MachineData} (hm : Match env S m)
    {b : BitVec 64} (hb : env.regions[1]? = some (b, 24)) {v : Nat → Sym}
    (hmem : S.mem = [⟨1, 8, 8, v 8⟩, ⟨1, 0, 8, v 0⟩, ⟨1, 16, 8, v 16⟩]) {src : BitVec 64}
    (hv : ∀ o t, t < 8 → byteOf ((v o).eval env) t =
      (env.mem0.get? (src + BitVec.ofNat 64 (o + t))).getD 0) :
    BytesAt m.dmem b (NativeRustcX64.bytesOf env.mem0 src 24) := by
  intro i hi
  simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range] at hi
  rw [hm.mem 1 b 24 hb i hi, memByte, hmem]
  have key : findWrite 1 i [⟨1, 8, 8, v 8⟩, ⟨1, 0, 8, v 0⟩, ⟨1, 16, 8, v 16⟩] =
      some (v (8 * (i / 8)), i % 8) := by
    simp only [findWrite, true_and]
    split_ifs with h1 h2 h3
    · rw [show 8 * (i / 8) = 8 by omega, show i % 8 = i - 8 by omega]
    · rw [show 8 * (i / 8) = 0 by omega, show i % 8 = i - 0 by omega]
    · rw [show 8 * (i / 8) = 16 by omega, show i % 8 = i - 16 by omega]
    · exfalso; omega
  rw [key]
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, Option.some.injEq]
  rw [hv _ _ (Nat.mod_lt _ (by decide)), show 8 * (i / 8) + i % 8 = i by omega]

end

/-! ## The contract -/

section
variable [Host] {k : Nat}

/-- **The return**, at a `ret` leaf of a walk in the environment of the entry's frame of `F`
bytes: back at the return address, RSP 8 above, while the return address is the entry's. -/
theorem ret_done {F : Nat} {rest : List (BitVec 64 × Nat)} {ro : List Nat} {m : MachineData}
    (hst : StackOk m F) {S : SState} {st : MachineState}
    (hm : Match { frameEnv m m F rest with roRegions := ro } S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 ((F + 8 : Nat) : Int)))
    (hpc : (Stop.ret (.load 0 F 8)).Ok { frameEnv m m F rest with roRegions := ro } k st) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 := by
  refine ⟨?_, ?_⟩
  · simp only [Stop.Ok] at hpc
    rw [hpc]
    exact load_ret hst fun _ _ ↦ rfl
  · show st.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hsp]
    exact frame_rsp (m0 := m) (m := m) (rest := rest) F 8

/-- **In the table**: the cell's word. -/
theorem word_in (hp : Placed code k) {pg : BitVec 64} {m : MachineData} (h : WordPre pg m)
    (hin : pageOf m < (reg m .rdx).toNat) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ WordPost pg m st.data)
      ⟨m, Host.addrOf (k + 0)⟩ := by
  have P := h.page hin
  let env : Env := { frameEnv m m 0 [(reg m .rdi, 24), (entryOf m, 8), (cellOf pg m, 24),
    (addrOf unwrittenConst, 24)] with roRegions := [0, 2, 3, 4] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨h.stack.2.2, frame_noWrap h.stack⟩, ⟨h.dst, h.dstNoWrap⟩,
      ⟨P.entry.1, P.entryNoWrap⟩, ⟨P.cell, P.cellNoWrap⟩,
      ⟨mapped_of_bytesAt h.zero, h.zeroNoWrap⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr5 : r < 5 := (List.getElem?_eq_some_iff.mp h1).1
    have hr'5 : r' < 5 := (List.getElem?_eq_some_iff.mp h2).1
    have hd : ∀ a n', Apart (reg m .rdi) 24 a n' → Apart a n' (reg m .rdi) 24 := fun _ _ h ↦ h.symm
    interval_cases r <;> simp [env] at hr
    simp only [env, frameEnv, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    interval_cases r' <;> simp only [env, frameEnv, Env.ofMachine, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2 <;>
      obtain ⟨rfl, rfl⟩ := h2
    · rw [show stackBelow m 0 = rspOf m from BitVec.sub_zero _]; exact h.dstRet
    · exact absurd rfl hne
    · exact P.entryApart.symm
    · exact P.cellApart.symm
    · exact h.zeroApart.symm
  have hpg : env.load 2 0 8 = pg := by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, show env.base 2 + BitVec.ofNat 64 0 = entryOf m from
      add_ofInt_zero' _]
    show BitVec.ofNat 64 (wordOf m.dmem (entryOf m) 8) = pg
    rw [P.entry.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm0 : Match env inS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩
      trivial ⟨?_, ?_, trivial⟩
    · exact ((frame_rsp (m0 := m) (m := m) 0 0).trans (BitVec.add_zero _)).symm
    · exact (add_ofInt_zero' _).symm
    · show _ = entryOf m + _
      simp only [entryA, Sym.eval]
      rw [shr16_eval, mul8_eval, add64_eval, add_ofInt_zero']
      rfl
    · show _ = cellOf pg m + _
      simp only [cellA, Sym.eval]
      rw [slot_eval, add64_eval, hpg, add_ofInt_zero']
      rfl
  refine walk_then hp wIn hwf ⟨trivial, trivial, trivial⟩ rfl hm0 ⟨?_, ?_, trivial⟩
  · -- Past the table: the check contradicts `hin`.
    rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    rw [past_eval] at hc
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hc
    exact hc hin
  · rintro st ⟨hm, -, hpc⟩
    obtain ⟨hret, hrsp⟩ := ret_done h.stack hm in_rsp hpc
    refine .done _ ⟨hret, hrsp, ?_, fun p hp ↦ hm.get?_mem0_ro hwf fun hw ↦
      hp (written_dst (b := reg m .rdi) rfl h.dstNoWrap in_mem hw), saved_ro hm0 hm hwf rfl in_keeps⟩
    simp only [wordBytes, hin, ↓reduceIte]
    refine dst_bytes hm rfl in_mem fun o t ht ↦ ?_
    have hnn : nonNull.eval env = true := by
      simp only [nonNull, SBool.eval, Sym.eval, hpg, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
        BitVec.and_self, Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne]
      exact P.ne
    simp only [inV, Sym.eval, hnn, ↓reduceIte]
    exact byteOf_load ht (le_refl 8)

/-- **Past the table**: zero. -/
theorem word_out (hp : Placed code k) {pg : BitVec 64} {m : MachineData} (h : WordPre pg m)
    (hout : ¬ pageOf m < (reg m .rdx).toNat) :
    Eventually (step1 Host.exe)
      (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ WordPost pg m st.data)
      ⟨m, Host.addrOf (k + 0)⟩ := by
  let env : Env := { frameEnv m m 0 [(reg m .rdi, 24), (addrOf unwrittenConst, 24)] with
    roRegions := [0, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨h.stack.2.2, frame_noWrap h.stack⟩, ⟨h.dst, h.dstNoWrap⟩,
      ⟨mapped_of_bytesAt h.zero, h.zeroNoWrap⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr'3 : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    interval_cases r <;> simp [env] at hr
    simp only [env, frameEnv, Env.ofMachine, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    interval_cases r' <;> simp only [env, frameEnv, Env.ofMachine, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2 <;>
      obtain ⟨rfl, rfl⟩ := h2
    · rw [show stackBelow m 0 = rspOf m from BitVec.sub_zero _]; exact h.dstRet
    · exact absurd rfl hne
    · exact h.zeroApart.symm
  have hm0 : Match env outS m := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩
      trivial trivial
    · exact ((frame_rsp (m0 := m) (m := m) 0 0).trans (BitVec.add_zero _)).symm
    · exact (add_ofInt_zero' _).symm
  refine walk_then hp wOut hwf ⟨trivial, trivial, trivial⟩ rfl hm0 ⟨?_, ?_, trivial⟩
  · rintro st ⟨hm, -, hpc⟩
    obtain ⟨hret, hrsp⟩ := ret_done h.stack hm out_rsp hpc
    refine .done _ ⟨hret, hrsp, ?_, fun p hp ↦ hm.get?_mem0_ro hwf fun hw ↦
      hp (written_dst (b := reg m .rdi) (v := fun o ↦ .load 2 o 8) rfl h.dstNoWrap out_mem hw),
      saved_ro hm0 hm hwf rfl out_keeps⟩
    simp only [wordBytes, hout, ↓reduceIte]
    rw [← bytesOf_of_bytesAt h.zero]
    exact dst_bytes (v := fun o ↦ .load 2 o 8) hm rfl out_mem fun o t ht ↦ byteOf_load ht (le_refl 8)
  · -- In the table: the check contradicts `hout`.
    rintro st ⟨-, ⟨hc, -⟩, -⟩
    exfalso
    rw [past_eval] at hc
    simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hc
    exact hout hc

/-- **`Memory::word` meets its contract.** -/
theorem word_spec (hp : Placed code k) (pg : BitVec 64) :
    Spec (Kraken.label! entryLabel) (WordPre pg) (WordPost pg) := by
  intro m h
  rw [hp.label entry_at, entry_zero]
  by_cases hin : pageOf m < (reg m .rdx).toNat
  · exact word_in hp h hin
  · exact word_out hp h hin

end

end

/-- info: 'ProverX64V3Clmul.Execute.Word.word_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms word_spec

end ProverX64V3Clmul.Execute.Word
