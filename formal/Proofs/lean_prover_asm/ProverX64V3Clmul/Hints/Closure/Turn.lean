module

public import ProverX64V3Clmul.Hints.Closure.Entry

/-!
# `TABLE`'s closure: a turn of the loop, its values and states

`GPow::note(j)` on the local `GPow`, which holds `tAt j` and covers `j` (`tAt_inv`). Memory does
not change before the insertion.

- The symbolic values of `b11`-`b14`, evaluated (`shr6_eval`, `kLow_eval`, `homeC_eval`,
  `tagC_eval`).
- `HAt`: a state of the head (`b11`-`b14`) with the head's memory, `j` in RDX; `QAt`: a state after
  the head, `j + 1` in R15 and `y = g^j` in RSI.
- `run_fr`: a block of the frame without writes.
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.HintsGPowClosure02
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim apart_of_pred run_blk load_word
  alignAt_eval align_eval)
open ProverX64V3Clmul.Hints (wordAt_of_kword apart_symm)

/-! ## The turn's values -/

public section

variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
theorem ult_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x < y) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy]

omit [Kraken.Labels] in
theorem eq_ofNat {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  exact ExtendProof.ofNat_lt_inj hx hy

/-- `j / 64` from RDX. -/
theorem shr6_eval {j : Nat} (hj : j < 2 ^ 64) (h : env.regs .rdx = BitVec.ofNat 64 j) :
    (Sym.bin .shr .W64 (.reg .rdx) (.lit 6)).eval env = BitVec.ofNat 64 (j / 64) := by
  have h6 : shiftCount .W64 (BitVec.ofNat 64 6) = 6 := rfl
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, h6, h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  simp only [Width.bits]
  omega

/-- `j mod 64` from EDX. -/
theorem kLow_eval {j : Nat} (hj : j < 2 ^ 32) (h : env.regs .rdx = BitVec.ofNat 64 j) :
    kLow.eval env = BitVec.ofNat 64 (j % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [kLow, Sym.eval, BinOp.apply, UnOp.apply, low, ext, Width.bits, h,
    BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `n - 1`, `n = 2 ^ e` the slot count at `72` in region 0. -/
theorem maskC_eval {e : Nat} (hn : env.load 0 72 8 = BitVec.ofNat 64 (2 ^ e)) :
    (Sym.bin .add .W64 (.load 0 72 8) (.lit 18446744073709551615)).eval env =
      BitVec.ofNat 64 (2 ^ e - 1) := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hn]
  have h2 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have e1 : 2 ^ e + 18446744073709551615 = (2 ^ e - 1) + 2 ^ 64 := by
    generalize 2 ^ e = N at *
    omega
  rw [← BitVec.ofNat_add, e1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_right]

theorem mixC_eval (hbp : env.regs .rbp = FindProof.mixMul) :
    mixC.eval env = FindProof.mixB (xS.eval env) := by
  simp only [mixC, FindProof.mixB, Sym.eval, BinOp.apply, low_W64, ext_W64, hbp]
  rfl

/-- **The home slot** of `xS` in an index of `2 ^ e` slots. -/
theorem homeC_eval {e : Nat} (he : e < 64) (hn : env.load 0 72 8 = BitVec.ofNat 64 (2 ^ e))
    (hbp : env.regs .rbp = FindProof.mixMul) :
    (homeC.eval env).toNat = (FindProof.mixB (xS.eval env)).toNat &&& (2 ^ e - 1) := by
  rw [← FindProof.idx_eq _ e he]
  rw [show homeC.eval env = BinOp.apply .and .W32 (UnOp.apply .trunc .W32
    ((Sym.bin .add .W64 (.load 0 72 8) (.lit 18446744073709551615)).eval env)) (mixC.eval env)
    from rfl, maskC_eval hn, mixC_eval hbp]
  generalize FindProof.mixB (xS.eval env) = M
  simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [BitVec.and_comm, BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide),
    BitVec.setWidth_eq]

/-- The registers with R8 in R9's place and RDI in R8's. -/
@[expose] def tagRegs (f : Reg64 → BitVec 64) : Reg64 → BitVec 64
  | .r9 => f .r8
  | .r8 => f .rdi
  | r => f r

/-- **The tag test**: bit `(mix >> e) & 7` of the tag byte, the mix in R8 and `2 ^ e` in RDI. It
is `GPow::log_miss`'s with R8 for R9 and RDI for R8. -/
theorem tagC_eval {e : Nat} (he : e < 64) (hdi : env.regs .rdi = BitVec.ofNat 64 (2 ^ e))
    (b : UInt8) (hb : env.load 1 0 1 = BitVec.ofNat 64 b.toNat) :
    tagC.eval env = (b.toBitVec.setWidth 32).getLsbD
      ((((env.regs .r8) >>> e) &&& 7#64).toNat % 32) :=
  LogMissProof.tagL_eval (env := { env with regs := tagRegs env.regs }) he hdi b hb

end

/-! ## The frame's blocks -/

public section

variable [Kraken.Labels] {c : CCall}

local instance instLawfulBEqReg64 : LawfulBEq Reg64 where
  eq_of_beq := Reg64.eq_of_beq
  rfl := by intro a; cases a <;> rfl

omit [Kraken.Labels] in
theorem mem_allRegs (r : Reg64) : r ∈ allRegs := by cases r <;> decide

omit [Kraken.Labels] in
theorem frS_reg {r : Reg64} (hr : r ≠ .rsp) : frS.reg r = some (.reg r) := by
  cases r <;> first | rfl | exact absurd rfl hr

omit [Kraken.Labels] in
theorem frS_rsp : frS.reg .rsp = some (.ptr 0 8) := rfl

/-- A register a block keeps as `frS` states it: RSP at the frame's `8`, the others. -/
theorem keep_frS {S' : SState} {l : List Reg64} (hS : ∀ r ∈ l, S'.reg r = frS.reg r)
    {d d' : MachineData} {ret : BitVec 64} (hr : rspOf d = c.base + 8#64)
    (hm : ∀ r v, S'.reg r = some v → reg d' r = v.eval (frEnv c d ret)) {r : Reg64} (hl : r ∈ l) :
    reg d' r = reg d r := by
  by_cases h : r = .rsp
  · subst h
    rw [hm _ _ ((hS _ hl).trans frS_rsp)]
    exact (ptr_eval (rs := []) 8).trans hr.symm
  · exact hm _ _ ((hS r hl).trans (frS_reg h))

omit [Kraken.Labels] in
theorem mem_erase_all {r x : Reg64} (h : r ≠ x) : r ∈ allRegs.erase x :=
  (List.mem_erase_of_ne h).mpr (mem_allRegs r)

theorem LRegs.keep {d d' : MachineData} (h : LRegs c d)
    (hk : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r14], reg d' r = reg d r) : LRegs c d' :=
  ⟨(hk .rbx (by simp)).trans h.rbx, (hk .rbp (by simp)).trans h.rbp,
    (hk .r12 (by simp)).trans h.r12, (hk .r14 (by simp)).trans h.r14⟩

/-- A word at the frame's offset `o`, loaded from region 0 at the frame's base. -/
theorem ld0 {d : MachineData} {rs : List (BitVec 64 × Nat)} {n : Nat} {vs : Nat → BitVec 64}
    {ret : BitVec 64} {o v : Nat} (h : WordAt d.dmem (c.base + BitVec.ofNat 64 o) 8 v) :
    (Env.ofMachine d ((c.base, n) :: rs) vs ret).load 0 o 8 = BitVec.ofNat 64 v :=
  load_word h

omit [Kraken.Labels] in
/-- The words of the local `GPow`'s header the loop reads, at the frame's offsets. -/
theorem gp_words {d : DataMem} {h : GPowHdr} {t : GPow} (hg : GPowAt d c.loc h t) :
    WordAt d (c.base + BitVec.ofNat 64 40) 8 h.strides.toNat ∧
    WordAt d (c.base + BitVec.ofNat 64 48) 8 t.strides.size ∧
    WordAt d (c.base + BitVec.ofNat 64 64) 8 h.index.slots.toNat ∧
    WordAt d (c.base + BitVec.ofNat 64 72) 8 t.index.slots.size ∧
    WordAt d (c.base + BitVec.ofNat 64 88) 8 h.index.tags.toNat ∧
    WordAt d (c.base + BitVec.ofNat 64 96) 8 t.index.slots.size := by
  obtain ⟨⟨-, v8, v16, -⟩, -, -, ⟨⟨-, s8, s16, -⟩, ⟨-, t8, t16, -⟩, -⟩, -⟩ := hg
  simp only [CCall.loc, add_off] at v8 v16 s8 s16 t8 t16
  exact ⟨v8, v16, s8, s16, t8, t16⟩

/-- `index` of the local `GPow`, as the probe reads it. -/
theorem co_at {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}
    (cr : CCarry c σ (h.blocks t) d) (hg : GPowAt d.dmem c.loc h t) (hinv : t.Inv) :
    (LogMissProof.idxOf h t).At d.dmem := by
  have hsl : NoWrap h.index.slots (16 * t.index.slots.size) :=
    cr.disj.1 (h.index.slots, 16 * t.index.slots.size) (by simp [GPowHdr.blocks, IndexHdr.blocks])
  have htg : NoWrap h.index.tags t.index.slots.size :=
    cr.disj.1 (h.index.tags, t.index.slots.size) (by simp [GPowHdr.blocks, IndexHdr.blocks])
  exact FindProof.Co.At.of_indexAt hg.2.2.2.1 hinv.index_wf hsl htg

end

/-! ## The turn -/

public section

variable [Host] {k : Nat} {c : CCall}

/-- **In the head of the turn** at the block at offset `o`, the head's memory `d0`, `j` in RDX. -/
structure HAt (k : Nat) (c : CCall) (j o : Nat) (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + o)
  rsp : rspOf st.data = c.base + 8#64
  df : st.data.df = false
  regs : LRegs c st.data
  mem : st.data.dmem = d0.dmem
  rdx : reg st.data .rdx = BitVec.ofNat 64 j

/-- **In the turn** at the block at offset `o`, the head's memory `d0`: `j` in RDX, `j + 1` in R15,
`y` in RSI. -/
structure QAt (k : Nat) (c : CCall) (j o : Nat) (d0 : MachineData) (y : BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + o)
  rsp : rspOf st.data = c.base + 8#64
  df : st.data.df = false
  regs : LRegs c st.data
  mem : st.data.dmem = d0.dmem
  rsi : reg st.data .rsi = y
  rdx : reg st.data .rdx = BitVec.ofNat 64 j
  r15 : reg st.data .r15 = BitVec.ofNat 64 (j + 1)

/-- A frame block (`frS`) without writes. -/
theorem run_fr (hdk : DfKept) (C : CCtx c) {σ : RtState} {B : List Region} {ds : List Directive}
    {o : Nat} {S' : SState} {ex : Exit} {st : MachineState} {R : MachineState → Prop}
    (cr : CCarry c σ B st.data) (hk : ds.IsInfixAt Host.prog (k + o))
    (hx : exec ds frS = some (S', ex)) (hex : ∀ l, ex ≠ .call l)
    (hpc : st.pc = Host.addrOf (k + o)) (hr : rspOf st.data = c.base + 8#64) (hmem : S'.mem = [])
    (cont : ∀ st', PcOk (frEnv c st.data 0) ex (Host.addrOf (k + o + ds.length)) st' →
      (∀ r v, S'.reg r = some v → reg st'.data r = v.eval (frEnv c st.data 0)) →
      st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  run_blk hdk hk hx (frEnv_wf C cr 0) (fun l h ↦ absurd h (hex l)) hpc (frEnv_match hr 0)
    fun st' hm hpc' hdf ↦ cont st' hpc' (fun r v hv ↦ hm.regs r v hv)
      (hm.dmem_eq (frEnv_wf C cr 0) hmem) hdf

omit [Host] in
theorem covers_of {t : GPow} (h : t.covers upto = true) {j : Nat} (hj : j ≤ upto) :
    t.covers j = true := by
  rw [GPow.covers_iff] at h ⊢
  exact Nat.lt_of_le_of_lt (Nat.div_le_div_right hj) h

end

end ProverX64V3Clmul.Hints.ClosureProof
