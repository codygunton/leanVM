module

public import ProverX64V3Clmul.Hints.Extend.Insert

/-!
# `GPow::extend`: the loop's states, and `insert`'s call

- `ext_inv`: the model's table after `i` strides, sound, of `L + i` strides.
- `Head`: at the loop's head (`b7`), `i` strides pushed.
- `AtIns`: at `insert`'s call, the stride `g^(64 (L + i))` stored, to be indexed.
- `insert_step`: from `insert`'s call, `insert` and `b6`: the next head, or the return.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowExtend

public section

/-- **The model's table after `i` strides** is sound, of `L + i` strides. -/
theorem ext_inv {t : GPow} (ht : t.Inv) : ∀ i, t.strides.size + i ≤ 2 ^ 24 →
    (GPow.extendLoop (g ^ 64) i t).Inv ∧
      (GPow.extendLoop (g ^ 64) i t).strides.size = t.strides.size + i
  | 0, _ => by rw [extendLoop_zero]; exact ⟨ht, rfl⟩
  | i + 1, h => by
    obtain ⟨h1, h2⟩ := ext_inv ht i (by omega)
    rw [extendLoop_succ]
    refine ⟨inv_index h1 (by omega), ?_⟩
    simp only [pushStride, Array.size_push, h2]
    omega

variable [Host] {c : Call}

/-- **The frame above the base, across a call** from it: kept. -/
theorem Carry.keep_above (C : Ctx c) {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}
    (cr : Carry c σ h t d) (hr : rspOf d = stackBelow c.m0 extendFrame) {σ' : RtState}
    {d' : MachineData} {G Gr : BitVec 64 → Prop} (hpost : RtPostRel c.rt c.S σ σ' G Gr d d')
    (hG : ∀ q, G q → Gg c q) {q : BitVec 64} (hq : scratchRet c.m0 c.N q)
    (hq' : (stackBelow c.m0 extendFrame).toNat ≤ q.toNat) : d'.dmem.get? q = d.dmem.get? q := by
  have hT := C.T
  have hN := C.N_ge
  have hb := C.base_toNat
  have hS : c.N = c.S + 112 := rfl
  exact hpost.2.2.2.1 q fun h' ↦ by
    rcases h' with h' | h' | h' | h'
    · exact cr.stk_not_own C hq h'
    · rw [scratch_iff (by rw [hr, hb]; omega), hr] at h'
      omega
    · exact C.stk_not_gg hq (hG q h')
    · exact not_isNone_of_isSome (cr.stk_mapped C hq) h'

/-- A frame word above the base, as numbers. -/
theorem frame_word (C : Ctx c) {o i : Nat} (ho : o + i < 120) :
    scratchRet c.m0 c.N (stackBelow c.m0 extendFrame + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      (stackBelow c.m0 extendFrame).toNat ≤
        (stackBelow c.m0 extendFrame + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat := by
  have hT := C.T
  have hN := C.N_ge
  have htop := C.top
  have hb := C.base_toNat
  rw [add_off, C.stk_iff, toNat_add_of_lt (by omega)]
  omega

end

/-! ## The loop's states -/

@[expose] public section

variable [Host]

/-- The frame's words the loop reads: the step at `24` and `27` at `40`. -/
def Consts (c : Call) (d : DataMem) : Prop :=
  WordAt d (stackBelow c.m0 extendFrame + BitVec.ofNat 64 24) 8 stepV.toNat ∧
    WordAt d (stackBelow c.m0 extendFrame + BitVec.ofNat 64 40) 8 27

/-- The registers the loop keeps, `i` strides pushed. -/
structure LoopRegs (c : Call) (i : Nat) (d : MachineData) : Prop where
  rbx : reg d .rbx = BitVec.ofNat 64 c.U
  r12 : reg d .r12 = BitVec.ofNat 64 (c.len0 - 1 + i)
  r13 : reg d .r13 = c.a + BitVec.ofNat 64 coarseOff
  r14 : reg d .r14 = c.a
  r15 : reg d .r15 = BitVec.ofNat 64 (64 * (c.len0 + i))


/-- **At the loop's head**, `i` strides pushed, another to come. -/
structure Head (k : Nat) (c : Call) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + b7Offset)
  rsp : rspOf st.data = stackBelow c.m0 extendFrame + 8#64
  regs : LoopRegs c i st.data
  df : st.data.df = false
  more : c.len0 + i ≤ c.U
  consts : Consts c st.data.dmem
  carry : ∃ σ h, Carry c σ h (c.ext i) st.data

/-- The stride `g^(64 j)`. -/
abbrev strideK (j : Nat) : K := g ^ (64 * j)

/-- **At `insert`'s call**, the stride `g^(64 (L + i))` stored. -/
structure AtIns (c : Call) (i : Nat) (σ : RtState) (h : GPowHdr) (d : MachineData) : Prop where
  rsp : rspOf d = stackBelow c.m0 extendFrame
  rdi : reg d .rdi = c.a + BitVec.ofNat 64 coarseOff
  key : keyOf d = strideK (c.len0 + i)
  exp : expOf d = (c.len0 + i) * stride
  regs : LoopRegs c i d
  df : d.df = false
  more : c.len0 + i ≤ c.U
  consts : Consts c d.dmem
  carry : Carry c σ h (withStride (c.ext i) (strideK (c.len0 + i))) d

end

/-! ## The callees, their stops in `Stp` -/

@[expose] public section

variable [Host]

/-- `Index::insert` in a table of fewer than `2 ^ 58` slots under the run `R`, its stops in `Stp`. -/
def InsertIn (R : RunCfg) (Stp : MachineState → Prop) (S : Nat) : Prop :=
  ∀ σ h t, t.slots.size < 2 ^ 58 → R.FnS Stp (S + insertFrame) (Kraken.label! indexInsertLabel)
    (fun m ↦ InsertPre R.rt S σ h t m ∧ ∀ q, InRange (reg m .rdi) indexBytes q → R.Mine q) (InsertPost R.rt S σ h t)

/-- `RawVec<F64>::grow_one` below `2 ^ 58` elements under the run `R`, its stops in `Stp`. -/
def GrowIn (R : RunCfg) (Stp : MachineState → Prop) (S : Nat) : Prop :=
  ∀ σ h, R.FnS Stp S (Kraken.label! growOneLabel)
    (fun m ↦ (ProverAsm.Statement.RawVec.GrowOnePreFor 8 R.rt S σ h m ∧ h.cap.toNat < 2 ^ 58) ∧
      ∀ q, InRange (reg m .rdi) 16 q → R.Mine q)
    (ProverAsm.Statement.RawVec.GrowOnePostFor 8 8 R.rt S σ h)

end

/-! ## Helpers -/

public section

variable [Host]

omit [Host] in
theorem ofNat_lt_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 y) = decide (x = y) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  · rintro rfl; rfl

omit [Host] in
theorem add32_eval [Host] {env : Env} {r : Reg64} {v : Nat} (hr : env.regs r = BitVec.ofNat 64 v)
    (hv : v + 64 < 2 ^ 32) :
    (Sym.bin .add .W32 (.lit 64) (.reg r)).eval env = BitVec.ofNat 64 (v + 64) := by
  simp only [Sym.eval, BinOp.apply, hr, ext, low]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

omit [Host] in
theorem add1_eval [Host] {env : Env} {r : Reg64} :
    (Sym.bin .add .W64 (.reg r) (.lit 1)).eval env = env.regs r + 1#64 := by
  simp [Sym.eval, BinOp.apply]

end

end ProverX64V3Clmul.Hints.ExtendProof
