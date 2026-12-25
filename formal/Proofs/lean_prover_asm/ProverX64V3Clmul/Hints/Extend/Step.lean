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

variable [Kraken.Labels] {c : Call}

/-- **The frame above the base, across a call** from it: kept. -/
theorem Carry.keep_above (C : Ctx c) {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}
    (cr : Carry c σ h t d) (hr : rspOf d = stackBelow c.m0 extendFrame) {σ' : RtState}
    {d' : MachineData} {G : BitVec 64 → Prop} (hpost : RtPost c.rt c.S σ σ' G d d')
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

variable [Kraken.Labels]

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

variable [Host]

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

/-- `Index::insert` in a table of fewer than `2 ^ 58` slots, its stops in `Stp`. -/
def InsertIn (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h t, t.slots.size < 2 ^ 58 →
    SpecOrStopIn Stp (Kraken.label! indexInsertLabel) (InsertPre rt S σ h t) (InsertPost rt S σ h t)

/-- `RawVec<F64>::grow_one` below `2 ^ 58` elements, its stops in `Stp`. -/
def GrowIn (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrStopIn Stp (Kraken.label! growOneLabel)
    (fun m ↦ ProverAsm.Statement.RawVec.GrowOnePreFor 8 rt S σ h m ∧ h.cap.toNat < 2 ^ 58)
    (ProverAsm.Statement.RawVec.GrowOnePostFor 8 8 rt S σ h)

end

/-! ## Helpers -/

public section

variable [Host]

/-- **A call whose callee may stop**, from a block's call exit. -/
theorem callS_then {env : Env} {l : Label} {next : Int64} {st : MachineState}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (hpc : PcOk env (.call l) next st) (hspec : SpecOrStop (Kraken.label! l) P Q) (hP : P st.data)
    (cont : ∀ st', st'.pc = next → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', AtStop st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨h1, h2⟩ := hpc
  simp only at h1
  subst h1
  exact Eventually.bind (hspec m hP) fun st' h ↦
    h.elim (fun h ↦ cont st' (h.1.trans h2) h.2.1 h.2.2) (hstop st')

/-- **A call whose callee may stop in `Stp`**, from a block's call exit. -/
theorem callIn_then {env : Env} {l : Label} {next : Int64} {st : MachineState} {Stp : MachineState → Prop}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (hpc : PcOk env (.call l) next st) (hspec : SpecOrStopIn Stp (Kraken.label! l) P Q) (hP : P st.data)
    (cont : ∀ st', st'.pc = next → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', Stp st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨h1, h2⟩ := hpc
  simp only at h1
  subst h1
  exact Eventually.bind (hspec m hP) fun st' h ↦
    h.elim (fun h ↦ cont st' (h.1.trans h2) h.2.1 h.2.2) fun h ↦ hstop st' h.2

/-- **A call whose callee may fail an allocation**, from a block's call exit. -/
theorem callA_then {env : Env} {l : Label} {next : Int64} {st : MachineState}
    {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} {R : MachineState → Prop}
    (hpc : PcOk env (.call l) next st) (hspec : ProverX64V3Clmul.Shim.SpecOrAlloc (Kraken.label! l) P Q)
    (hP : P st.data)
    (cont : ∀ st', st'.pc = next → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually (step1 Host.exe) R st')
    (hstop : ∀ st', ProverAsm.Statement.AtAllocFailure st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  obtain ⟨h1, h2⟩ := hpc
  simp only at h1
  subst h1
  exact Eventually.bind (hspec m hP) fun st' h ↦
    h.elim (fun h ↦ cont st' (h.1.trans h2) h.2.1 h.2.2) (hstop st')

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
theorem add32_eval [Kraken.Labels] {env : Env} {r : Reg64} {v : Nat} (hr : env.regs r = BitVec.ofNat 64 v)
    (hv : v + 64 < 2 ^ 32) :
    (Sym.bin .add .W32 (.lit 64) (.reg r)).eval env = BitVec.ofNat 64 (v + 64) := by
  simp only [Sym.eval, BinOp.apply, hr, ext, low]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
  omega

omit [Host] in
theorem add1_eval [Kraken.Labels] {env : Env} {r : Reg64} :
    (Sym.bin .add .W64 (.reg r) (.lit 1)).eval env = env.regs r + 1#64 := by
  simp [Sym.eval, BinOp.apply]

end

end ProverX64V3Clmul.Hints.ExtendProof
