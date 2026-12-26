module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Model
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Entry

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the entry

From the handler's entry (`.LBB484_548`, 3290) in `OpPre` for `Op::Xor { a, b, c }` or
`Op::Mul { a, b, c }`, the walk `wEnt` loads the program (RSI) and the pc (EDX) and computes the
three cells, each checked against `MAX_CELLS` before the next: `aa = fp + a` (R9 the op's `a`) in
R14, `ab = fp + b` (EBX the op's `b`) in R13, `ac = fp + c` (R8 the op's `c`) in R8. It writes
nothing. `xor_entry`: the machine reaches the error's call for the first cell out of range (3297,
3316, 3333) or, the three in range, 3342 (`EntSt`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverAsm.Model.Execute (Op maxCells)

@[expose] public section

/-! ## The cells' arithmetic -/

section
variable [Kraken.Labels] {env : Env} {fp : Nat}

omit [Kraken.Labels] in
/-- Two `u32` fields side by side: the 8 bytes from `a` hold `y + 2^32 z`. -/
theorem word8_of_halves {d : DataMem} {a : BitVec 64} {v y z : Nat} (hv : WordAt d a 8 v)
    (hy : WordAt d a 4 y) (hz : WordAt d (a + 4#64) 4 z) : v = y + 2 ^ 32 * z := by
  have e : wordOf d a (4 + 4) = wordOf d a 4 + 256 ^ 4 * wordOf d (a + BitVec.ofNat 64 4) 4 := by
    unfold wordOf
    rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
    ring
  rw [← hv.2, ← hy.2, ← hz.2]
  exact e

/-- **A cell's sum** `fp + x`, both below `2^32`, as `t`'s value. -/
theorem sum_eval {t u : Sym} {x : Nat} (ht : t.eval env = BitVec.ofNat 64 fp)
    (hu : u.eval env = BitVec.ofNat 64 x) (hfp : fp < 2 ^ 32) (hx : x < 2 ^ 32) :
    (Sym.bin .add .W64 t u).eval env = BitVec.ofNat 64 (fp + x) := by
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add, ht,
    hu]
  rw [E1.toNat_ofNat_lt (by omega), E1.toNat_ofNat_lt (by omega), E1.toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **The check `x < MAX_CELLS`** of a value below `2^64`. -/
theorem lt_eval {t : Sym} {n : Nat} (ht : t.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 t (.lit 268435456)).eval env = decide (n < maxCells) := by
  show CmpOp.apply .ult .W64 (t.eval env) (BitVec.ofNat 64 268435456) = _
  rw [ht]
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
    E1.toNat_ofNat_lt hn, E1.toNat_ofNat_lt (show 268435456 < 2 ^ 64 by decide)]
  rfl

/-- `b`: EBX's low 32 bits, RBX the 8 bytes `b + 2^32 c`. -/
theorem truncB_eval {y z : Nat} (h : (env.regs .rbx).toNat = y + 2 ^ 32 * z) (hy : y < 2 ^ 32) :
    (Sym.un .trunc .W32 (.reg .rbx)).eval env = BitVec.ofNat 64 y := by
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (env.regs .rbx)).toNat = _
  simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, h]
  rw [E1.toNat_ofNat_lt (by omega)]
  omega

end

/-! ## The entry -/

variable [Host] {k : Nat} {c : Ctx} {s : LS} {L : Nat} {m : MachineData}

/-- **At the handler's leaves past the entry**: the loop still at `s` with memory as at the entry,
RSI the program, R15 the op's tag. -/
structure EntSt (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (m : MachineData) : Prop where
  on : On c s L m
  dmem : m.dmem = m0.dmem
  rsp : rspOf m = rspOf m0
  df : m.df = m0.df
  rsi : reg m .rsi = c.ph.program
  r15 : reg m .r15 = reg m0 .r15
  rdx : c.PcIs (SegWalk.u32Arg m .rdx)

/-- **The handler's entry**, for an op whose `u32` operands at `4`, `8`, `12` are `a`, `b`, `cc`
(`Xor`'s, `Mul`'s): from `OpPre`, the machine reaches the error's call for the first cell out of
range (3297 `fp + a`, 3316 `fp + b`, 3333 `fp + cc`), or 3342 with the three in range, R14, R13,
R8 the cells; each `EntSt`. -/
theorem xor_entry (hpl : Placed ExecuteMem.code k) {op : Op} (h : OpPre c s L op m)
    {a b cc : Nat} (hf : opsFields m.dmem (c.ph.ops + BitVec.ofNat 64 (48 * s.r.pc)) a b cc)
    {R : MachineState → Prop}
    (hA : ∀ st : MachineState, st.pc = Host.addrOf (k + 3297) → EntSt c s L m st.data →
      maxCells ≤ s.r.fp + a → Eventually (step1 Host.exe) R st)
    (hB : ∀ st : MachineState, st.pc = Host.addrOf (k + 3316) → EntSt c s L m st.data →
      s.r.fp + a < maxCells → maxCells ≤ s.r.fp + b → Eventually (step1 Host.exe) R st)
    (hC : ∀ st : MachineState, st.pc = Host.addrOf (k + 3333) → EntSt c s L m st.data →
      s.r.fp + a < maxCells → s.r.fp + b < maxCells → maxCells ≤ s.r.fp + cc →
      Eventually (step1 Host.exe) R st)
    (hgo : ∀ st : MachineState, st.pc = Host.addrOf (k + 3342) → EntSt c s L m st.data →
      s.r.fp + a < maxCells → s.r.fp + b < maxCells → s.r.fp + cc < maxCells →
      reg st.data .r14 = BitVec.ofNat 64 (s.r.fp + a) →
      reg st.data .r13 = BitVec.ofNat 64 (s.r.fp + b) →
      reg st.data .r8 = BitVec.ofNat 64 (s.r.fp + cc) → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + 3290)⟩ := by
  -- The op's fields and the dispatch's registers.
  obtain ⟨-, -, -, -, -, -, h9, hbx, h8, -, -⟩ := h.regs
  have hr9 : reg m .r9 = BitVec.ofNat 64 a := reg_of_word h9 hf.1
  have ha : a < 2 ^ 32 := E1.wordAt_lt hf.1
  have hb : b < 2 ^ 32 := E1.wordAt_lt hf.2.1
  have hc32 : cc < 2 ^ 32 := E1.wordAt_lt hf.2.2
  have hfp : s.r.fp < 2 ^ 32 := E1.wordAt_lt h.on.held.fp
  have hrbx : (reg m .rbx).toNat = b + 2 ^ 32 * cc := by
    refine word8_of_halves hbx hf.2.1 ?_
    rw [BitVec.add_assoc]
    exact hf.2.2
  have hr8 : reg m .r8 = BitVec.ofNat 64 cc := by
    rw [h8]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, hrbx, E1.toNat_ofNat_lt (by omega), Nat.shiftRight_eq_div_pow]
    omega
  -- The walk's environment.
  have hwf : (c.env m [] [] 0).WFRo := h.on.env_wf (by simp) (by simp) (by simp)
  have hm : Match (c.env m [] [] 0) sNone m :=
    h.on.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have h0e : (c.env m [] [] 0).load 0 56 8 = BitVec.ofNat 64 s.r.fp :=
    slot_load (o := 48) h.iter.2.2.2.2.1
  have hprog : (c.env m [] [] 0).load 0 80 8 = c.ph.program := by
    rw [slot_load (o := 72) h.iter.2.2.2.2.2.1]
    simp
  have haE : Set.aSym.eval (c.env m [] [] 0) = BitVec.ofNat 64 (s.r.fp + a) :=
    Set.aSym_eval hr9 h0e hfp ha
  have hbE : bSym.eval (c.env m [] [] 0) = BitVec.ofNat 64 (s.r.fp + b) :=
    sum_eval h0e (truncB_eval hrbx hb) hfp hb
  have hcE : cSym.eval (c.env m [] [] 0) = BitVec.ofNat 64 (s.r.fp + cc) :=
    sum_eval h0e hr8 hfp hc32
  have hltA := lt_eval (env := c.env m [] [] 0) haE (by omega)
  have hltB := lt_eval (env := c.env m [] [] 0) hbE (by omega)
  have hltC := lt_eval (env := c.env m [] [] 0) hcE (by omega)
  -- Every leaf: no store, RSP and R15 kept, RSI the program.
  have leaf : ∀ S ∈ [wEnt.S0, wEnt.S1, wEnt.S2], ∀ st' : MachineState,
      Match (c.env m [] [] 0) S st'.data → EntSt c s L m st'.data := by
    intro S hS st' hm'
    obtain ⟨hmem, hrsp, hrsi, h15, -⟩ := ent_leaves S hS
    have hd : st'.data.dmem = m.dmem := hm'.dmem_eq_ro hwf hmem
    have hr : rspOf st'.data = rspOf m := (hm'.regs .rsp _ hrsp).trans (hm.regs .rsp _ rfl).symm
    have hdf : st'.data.df = m.df := hm'.df.trans hm.df.symm
    exact ⟨h.on.congr hd hr hdf, hd, hr, hdf, (hm'.regs .rsi _ hrsi).trans hprog,
      hm'.regs .r15 _ h15, h.on.pcIs_dx hm' (ent_dx S hS)⟩
  obtain ⟨h14, h13, h8'⟩ := ent_go
  refine walk_then hpl wEnt hwf ⟨trivial, trivial, trivial, trivial, trivial⟩ rfl hm
    ⟨fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, fun st' ⟨hm', hc, hpc'⟩ ↦ ?_,
      fun st' ⟨hm', hc, hpc'⟩ ↦ ?_, trivial⟩
  · -- 3342: the three in range.
    have hcC : s.r.fp + cc < maxCells := by simpa using hltC.symm.trans hc.1
    have hcB : s.r.fp + b < maxCells := by simpa using hltB.symm.trans hc.2.1
    have hcA : s.r.fp + a < maxCells := by simpa using hltA.symm.trans hc.2.2.1
    exact hgo st' hpc' (leaf _ (by simp) st' hm') hcA hcB hcC
      ((hm'.regs .r14 _ h14).trans haE) ((hm'.regs .r13 _ h13).trans hbE)
      ((hm'.regs .r8 _ h8').trans hcE)
  · -- 3333: `fp + cc` out of range.
    have hcC : ¬ s.r.fp + cc < maxCells := by simpa using hltC.symm.trans hc.1
    have hcB : s.r.fp + b < maxCells := by simpa using hltB.symm.trans hc.2.1
    have hcA : s.r.fp + a < maxCells := by simpa using hltA.symm.trans hc.2.2.1
    exact hC st' hpc' (leaf _ (by simp) st' hm') hcA hcB (by omega)
  · -- 3316: `fp + b` out of range.
    have hcB : ¬ s.r.fp + b < maxCells := by simpa using hltB.symm.trans hc.1
    have hcA : s.r.fp + a < maxCells := by simpa using hltA.symm.trans hc.2.1
    exact hB st' hpc' (leaf _ (by simp) st' hm') hcA (by omega)
  · -- 3297: `fp + a` out of range.
    have hcA : ¬ s.r.fp + a < maxCells := by simpa using hltA.symm.trans hc.1
    exact hA st' hpc' (leaf _ (by simp) st' hm') (by omega)

end

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
