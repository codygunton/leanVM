module

public import ProverAsm.Layout.FillJob.Keccak.Cuts
public import ProverAsm.Layout.FillJob.Keccak
public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Layout.FillJob.Keccak.Windows
public import ProverAsm.Layout.FillJob.Tramp.Call
public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import ProverAsm.Witness.X64.Tramp.Run.Kit

/-!
# `KECCAK`'s fill's trampoline: a claim and what each cut carries

A claim of the trampoline (`Ctx`): the machine at its entry `m0`, the claim's stack `S` and the stack `Sb` the block's
piece and `memcpy` get, the claim, the fill's environment `y`, arguments `a` and `TABLES`' buffers `tb`. `Ok` is what
the trampoline's precondition and the job's invariant give at the entry. A step of the claim is the fills' trampolines'
(`FillTramp.Ctx.tr`): it reads what the claims read, the claim's rows and its stack, and writes only the last two.

The cut proof's outer memory (`Ctx.Out`): the claim's stack below the frame's region and the claim's rows of the windows
(`fillW`). Every region of the cuts is off it: the stack's by arithmetic, the others are the job's bytes, which are off
the stack and the windows (`FillInv32`), or `memcpy`'s GOT slot (`GotSeen`).
-/

namespace ProverAsm.Contract.Layout.FillJobKeccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind runRows)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne inRange_one toNat_and_m32 byteOf_eq)

@[expose] public section

/-- **A claim of `KECCAK`'s trampoline.** -/
structure Ctx where
  /-- The machine at the trampoline's entry. -/
  m0 : MachineData
  rt : Runtime
  /-- The claim's stack, and the stack the block's piece and `memcpy` get. -/
  S : Nat
  Sb : Nat
  cl : Claim
  y : FillEnv
  a : FillArgs
  tb : List (BitVec 64 × Nat)
  /-- The stops the claim may end at. -/
  Stp : MachineState → Prop

namespace Ctx

variable (x : Ctx)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf x.m0

/-- The frame: the pushes' end aligned down to `32`, less `51488`. -/
def fr : BitVec 64 := ((x.rsp0 - 48#64) &&& 18446744073709551584#64) - 51488#64

/-- The claim's stack's lowest byte. -/
def lo : BitVec 64 := x.rsp0 - BitVec.ofNat 64 x.S

/-- The job's bytes. -/
def J [Kraken.Labels] (p : BitVec 64) : Prop := FillBytes .keccak x.y x.a x.tb p

/-- **The outer memory**: the claim's stack below the frame's region and the claim's rows of the windows. -/
def Out (p : BitVec 64) : Prop :=
  InRange x.lo (x.fr - 8#64 - x.lo).toNat p ∨ fillW .keccak x.a x.cl p

/-- The bytes the trampoline itself writes: the claim's stack and the windows of the height. -/
def Own (p : BitVec 64) : Prop :=
  scratchRet x.m0 x.S p ∨ InRegions (fillColRegions .keccak x.a) p

/-- The claim as the fills' trampolines state it. -/
def toT : FillTramp.Ctx := ⟨x.m0, x.rt, x.S, x.Sb, x.Sb, x.cl, .keccak, x.y, x.a, x.tb, x.Stp⟩

/-- What the claim may write: its rows and its stack. -/
abbrev Wr (p : BitVec 64) : Prop := x.toT.Wr p

/-- What the claim may read: what the fill's claims read, its rows and its stack. -/
abbrev Rd [Kraken.Labels] (p : BitVec 64) : Prop := x.toT.Rd p

/-- **A step of the claim.** -/
abbrev tr [Host] : MachineState → (MachineState → Prop) → Prop := x.toT.tr

/-- An instruction that accesses only what a step of the claim may is a step of the claim. -/
theorem lift [Host] (s : MachineState) (P : MachineState → Prop) (h : step1Acc x.Rd x.Wr Host.exe s P) : x.tr s P :=
  x.toT.lift s P h

end Ctx

section
variable [Kraken.Labels]

/-- **What the entry gives**, and the stack the callees get. -/
structure Ok (x : Ctx) : Prop where
  rdi : reg x.m0 .rdi = x.y.data
  rsi : (reg x.m0 .rsi).toNat = x.cl.start
  rdx : (reg x.m0 .rdx).toNat = x.cl.stop
  claim : x.cl.start < x.cl.stop
  stopLe : x.cl.stop ≤ (x.a.height + runRows - 1) / runRows
  stack : StackOk x.m0 x.S
  align : x.rsp0.toNat % 16 = 8
  big : x.Sb + 51600 ≤ x.S
  noJ : ∀ p, scratchRet x.m0 x.S p → ¬ x.J p
  inv : FillInv32 .keccak x.y x.a x.tb x.m0.dmem
  got : GotSeen x.m0 x.S
  df : x.m0.df = false
  stops : FillStop x.a.trace x.a.prog x.Stp

end

/-! ## The frame -/

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.lo_toNat (hx : Ok x) : x.lo.toNat = x.rsp0.toNat - x.S := by
  have := hx.stack.1
  simp only [Ctx.lo, Ctx.rsp0] at *
  bv_omega

/-- **The frame's place**: `32`-aligned, `51544` to `51560` bytes below the entry's RSP, with the
callees' stack and more below it in the claim's stack. -/
theorem Ok.fr_toNat (hx : Ok x) :
    x.fr.toNat % 32 = 0 ∧ x.fr.toNat + 51544 ≤ x.rsp0.toNat ∧ x.rsp0.toNat ≤ x.fr.toNat + 51560 ∧
      x.lo.toNat + x.Sb + 16 ≤ x.fr.toNat := by
  have hs := hx.stack
  have hb := hx.big
  have ha := hx.align
  have hlo := hx.lo_toNat
  unfold StackOk at hs
  simp only [Ctx.rsp0] at *
  have h48 : (rspOf x.m0 - 48#64).toNat = (rspOf x.m0).toNat - 48 := by bv_omega
  have hm := toNat_and_m32 (rspOf x.m0 - 48#64)
  rw [h48] at hm
  have hf : x.fr.toNat = (rspOf x.m0).toNat - 48 - ((rspOf x.m0).toNat - 48) % 32 - 51488 := by
    simp only [Ctx.fr, Ctx.rsp0]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm]; simp; omega), hm]
    simp
  omega

/-- A byte between the claim's stack's bottom and its return address is on it. -/
theorem Ok.stackOf (hx : Ok x) {p : BitVec 64} (h1 : x.lo.toNat ≤ p.toNat)
    (h2 : p.toNat < x.rsp0.toNat + 8) : scratchRet x.m0 x.S p := by
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [scratchRet, InRange, Ctx.rsp0, Ctx.lo] at *
  rw [BitVec.toNat_sub]
  omega

/-- A byte of the claim's stack was data memory at the entry and is no byte of the job's. -/
theorem Ok.stackOff (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : ¬ Unm x.m0 p ∧ ¬ x.J p := by
  have hst := hx.stack
  unfold StackOk at hst
  refine ⟨fun hu ↦ ?_, hx.noJ p hp⟩
  have hlt : (p - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat < x.S + 8 := hp
  have e : p = rspOf x.m0 - BitVec.ofNat 64 x.S +
      BitVec.ofNat 64 (p - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hst.2.2 _ hlt
  rw [← e] at this
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at this
  cases this

/-- **Byte `i` of the frame's region** (the frame and the 8 bytes below it): on the claim's stack,
above the outer stack. -/
theorem Ok.frameByte (hx : Ok x) {i : Nat} (hi : i < 51496) :
    (x.fr - 8#64 + BitVec.ofNat 64 i).toNat = x.fr.toNat - 8 + i ∧
      scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) ∧
      ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat (x.fr - 8#64 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [Ctx.rsp0] at *
  have e : (x.fr - 8#64 + BitVec.ofNat 64 i).toNat = x.fr.toNat - 8 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨e, ?_, ?_⟩
  · simp only [scratchRet, InRange]
    rw [BitVec.toNat_sub, e, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · simp only [InRange]
    rw [BitVec.toNat_sub, e, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- A byte between the frame region's bounds. -/
theorem Ok.frameIn (hx : Ok x) {p b : BitVec 64} (hb : b = x.fr - 8#64) {lo hi : Nat}
    (hhi : hi ≤ 51496) (h1 : b.toNat + lo ≤ p.toNat) (h2 : p.toNat < b.toNat + hi) :
    scratchRet x.m0 x.S p := by
  subst hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 51496) (Nat.le_trans (Nat.le_add_right _ _) h1)
    (by omega)
  exact (hx.frameByte hi).2.1

/-- Byte `i` of the pushes' 48 bytes and the return address. -/
theorem Ok.pushByte (hx : Ok x) {i : Nat} (hi : i < 56) :
    (x.rsp0 - 48#64 + BitVec.ofNat 64 i).toNat = x.rsp0.toNat - 48 + i ∧
      scratchRet x.m0 x.S (x.rsp0 - 48#64 + BitVec.ofNat 64 i) ∧
      ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat (x.rsp0 - 48#64 + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  have hb := hx.big
  unfold StackOk at hst
  simp only [Ctx.rsp0] at *
  have e : (rspOf x.m0 - 48#64 + BitVec.ofNat 64 i).toNat = (rspOf x.m0).toNat - 48 + i := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨e, hx.stackOf (by rw [e]; omega) (by rw [e]; simp only [Ctx.rsp0]; omega), ?_⟩
  simp only [InRange]
  rw [BitVec.toNat_sub, e, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte between the pushes' bounds. -/
theorem Ok.pushIn (hx : Ok x) {p : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 56)
    (h1 : (x.rsp0 - 48#64).toNat + lo ≤ p.toNat) (h2 : p.toNat < (x.rsp0 - 48#64).toNat + hi) :
    scratchRet x.m0 x.S p ∧ ¬ InRange x.lo (x.fr - 8#64 - x.lo).toNat p := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 56) (Nat.le_trans (Nat.le_add_right _ _) h1)
    (by omega)
  exact (hx.pushByte hi).2

theorem Ok.frameNoWrap (hx : Ok x) : NoWrap (x.fr - 8#64) 51496 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hst := hx.stack
  unfold StackOk at hst
  unfold NoWrap
  simp only [Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem Ok.frameApartPush (hx : Ok x) : Apart (x.fr - 8#64) 51496 (x.rsp0 - 48#64) 56 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hst := hx.stack
  have hb := hx.big
  have hlo := hx.lo_toNat
  unfold StackOk at hst
  unfold Apart
  simp only [Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A byte of the outer stack is on the claim's stack. -/
theorem Ok.outLow (hx : Ok x) {p : BitVec 64} (h : InRange x.lo (x.fr - 8#64 - x.lo).toNat p) :
    scratchRet x.m0 x.S p := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  simp only [scratchRet, InRange, Ctx.rsp0, Ctx.lo] at *
  omega

/-! ## The job's bytes -/

theorem Ok.layout (hx : Ok x) : FillLayout .keccak x.a :=
  FillLayout.of_columnsOut hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- A window of the height's byte is the job's. -/
theorem Ok.col_J (hx : Ok x) {p : BitVec 64} (h : InRegions (fillColRegions .keccak x.a) p) : x.J p :=
  .inl (.inl (FillTramp.fillColRegions_regions hx.layout hx.inv.2.2.2.2.1 h))

/-- A window of the height's byte was data memory at the entry. -/
theorem Ok.colMapped (hx : Ok x) {p : BitVec 64} (h : InRegions (fillColRegions .keccak x.a) p) :
    (x.m0.dmem.get? p).isSome := hx.inv.windows_mapped h

/-- **What the claims read is off the outer memory and the bytes the trampoline writes**, and data memory at the entry. -/
theorem Ok.readsOut (hx : Ok x) {p : BitVec 64} (hp : FillReads .keccak x.y x.a p) :
    ¬ x.Out p ∧ ¬ scratchRet x.m0 x.S p ∧ ¬ Unm x.m0 p := by
  have hJ : x.J p := .inl (.inr hp)
  have hmap := hx.inv.2.2.2.2.2.2.2.2.2.2.1 p hp
  refine ⟨fun ho ↦ ?_, fun hs ↦ hx.noJ p hs hJ, fun hu ↦ by
    unfold Unm at hu; rw [Option.isNone_iff_eq_none.mp hu] at hmap; cases hmap⟩
  rcases ho with ho | ho
  · exact hx.noJ p (hx.outLow ho) hJ
  · exact hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p (fillW_windows ho) hp

/-- `TABLES`' buffers' bytes are off the bytes the trampoline writes. -/
theorem Ok.tbOff (hx : Ok x) {p : BitVec 64} (hp : InRegions x.tb p) : ¬ x.Own p := fun h ↦
  h.elim (fun hs ↦ hx.noJ p hs (.inr hp)) (hx.inv.2.2.2.2.2.2.2.2.1.not_blocks hp).2

/-- What the claims read is off the bytes the trampoline writes. -/
theorem Ok.readsOwn (hx : Ok x) {p : BitVec 64} (hp : FillReads .keccak x.y x.a p) : ¬ x.Own p := fun h ↦
  h.elim (fun hs ↦ hx.noJ p hs (.inl (.inr hp))) fun hw ↦ hx.inv.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hw hp

omit [Kraken.Labels] in
/-- A byte of a region is its base plus its offset. -/
theorem eq_add_off {b p : BitVec 64} {n : Nat} (h : InRange b n p) :
    ∃ i < n, p = b + BitVec.ofNat 64 i :=
  ⟨(p - b).toNat, h, eq_add_sub b p⟩

/-- **The memory along a claim**: as at the entry but on the claim's stack and in the windows of the height. -/
def MemC (x : Ctx) (d : DataMem) : Prop := SameOutside x.m0.dmem d x.Own

omit [Kraken.Labels] in
/-- **The memory survives the trampoline's writes.** -/
theorem MemC.frame {d d' : DataMem} (hc : MemC x d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → x.Own p) : MemC x d' :=
  fun p hp ↦ (hs p fun h ↦ hp (hW p h)).trans (hc p hp)

end

end

end ProverAsm.Contract.Layout.FillJobKeccak
