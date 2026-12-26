module

public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Witness.X64.Tramp.RtTrack
public import ProverAsm.Witness.X64.Tramp.Run.Facts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt

/-!
# `block_lanes_into`'s body: what its cuts carry

A call of `block_lanes_into(depth, &[], None)` (`Ctx`): the machine at its entry `m0`, the runtime
at `σ0`, the stack `S` it has and the stack `S'` it gives each callee (the allocator, `free`,
`positions::linear` and the `lanes` closure), and `depth`. `Ok` is `BlockLanesIntoPre`'s facts, by
name, with the budget.

The function's frame: six pushes (`48` bytes), RSP aligned down to `32`, less `1248`: `fr`. The cuts
from the prologue on have the frame's region: the `1256` bytes from `fr - 8` (the `8` below `fr`
take a call's return address). The outer memory (`Out`) is the stack below that region, which the
callees use, and the memory the runtime owned at the entry, from which it hands out the buffer, the
state and `u`.

The runtime now (`RtNow`): `Tramp.RtNow` with no workers' scratches, the function's live blocks on
top of the entry's, and the hole kept since the entry (`HoleNow`, which the post's `HoleKept` reads);
a walk keeps both (`RtNow.keep`, `RtNow.keepBs`), and so do `malloc`, `calloc` and `free`, whose
posts leave the hole alone (`HoleNow.call`).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (TablesAt TableAt BufAt tableRegions stackOf)
open ProverAsm.Contract.Layout (BlockLanesIntoPre)
open ProverAsm.Statement.Commit (UsizeAt off)

@[expose] public section

/-- The read-only data the function and its callees read: its own and the `lanes` closure's
constants, `linear`'s and the round constants. -/
def tabs : List (Label × List UInt8) :=
  ProverAsm.Statement.Build.X64.blockLanesTables ++ ProverAsm.Statement.Keccak.linearTables ++
    ProverAsm.Statement.Keccak.keccakFTables

/-- **A call of `block_lanes_into`.** -/
structure Ctx where
  m0 : MachineData
  rt : Runtime
  /-- The function's stack, and each callee's. -/
  S : Nat
  S' : Nat
  σ0 : RtState
  depth : Nat

namespace Ctx

variable (x : Ctx)

/-- RSP at the entry. -/
def rsp0 : BitVec 64 := rspOf x.m0

/-- The result's address (RDI). -/
def res : BitVec 64 := reg x.m0 .rdi

/-- The slot's address (RDX). -/
def slot : BitVec 64 := reg x.m0 .rdx

/-- The frame: RSP after the pushes, aligned down to `32`, less `1248`. -/
def fr : BitVec 64 := ((x.rsp0 - 48#64) &&& 18446744073709551584#64) - 1248#64

/-- The stack's lowest byte. -/
def lo : BitVec 64 := x.rsp0 - BitVec.ofNat 64 x.S

/-- **The outer memory**: the stack below the frame's region (a callee's stack), and the memory
the runtime owned at the entry. -/
def Out (p : BitVec 64) : Prop :=
  InRange x.lo (x.fr - 8#64 - x.lo).toNat p ∨ x.σ0.own p

/-- The quotient `24 / depth`: the segments. -/
def q : Nat := 24 / x.depth

/-- The buffer's words: `25` slots of `512` per segment. -/
def len : Nat := 12800 * x.q

end Ctx

section
variable [Kraken.Labels]

/-- **What the entry gives**: `BlockLanesIntoPre`'s facts and the budget. -/
structure Ok (x : Ctx) : Prop where
  rsi : (reg x.m0 .rsi).toNat = x.depth
  depthPos : 0 < x.depth
  depthDvd : x.depth ∣ 24
  stack : StackOk x.m0 x.S
  align : x.rsp0.toNat % 16 = 8
  big : x.S' + 1400 ≤ x.S
  rtAt : RtAt x.rt x.σ0 x.m0.dmem
  /-- The stack and its return address are not the runtime's. -/
  offStack : ∀ p, scratchRet x.m0 x.S p → ¬ x.σ0.own p
  gotOff : GotOffStack x.m0 x.S
  df : x.m0.df = false
  /-- The slot: `None`, its tag word `0`. -/
  slot0 : UsizeAt x.m0.dmem x.slot 0
  slotMapped : Mapped x.m0.dmem x.slot 24
  resMapped : Mapped x.m0.dmem x.res 24
  /-- The result and the slot: apart, off the stack, not the runtime's, apart from the GOT. -/
  regions : ProverAsm.Statement.Commit.X64.Regions x.σ0 x.m0 x.S [(x.res, 24), (x.slot, 24)]
  tables : TablesAt x.m0 x.S tabs
  tabOwn : ∀ t ∈ tabs, ∀ i < t.2.length, ¬ x.σ0.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)
  /-- The callees' stacks: `linear`'s and the `lanes` closure's. -/
  linStack : ProverAsm.Statement.Keccak.linearStack ≤ x.S'
  lanesStack : 744 ≤ x.S'

end

/-! ## Addresses -/

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.lo_toNat (hx : Ok x) : x.lo.toNat = x.rsp0.toNat - x.S := by
  have := hx.stack.1
  simp only [Ctx.lo, Ctx.rsp0] at *
  bv_omega

theorem Ok.depth_le (hx : Ok x) : x.depth ≤ 24 := Nat.le_of_dvd (by decide) hx.depthDvd

/-- `24 / depth` segments of `depth` rounds. -/
theorem Ok.q_mul (hx : Ok x) : x.depth * x.q = 24 := Nat.mul_div_cancel' hx.depthDvd

theorem Ok.q_pos (hx : Ok x) : 0 < x.q := by
  have := hx.q_mul
  rcases Nat.eq_zero_or_pos x.q with h | h
  · rw [h, Nat.mul_zero] at this; omega
  · exact h

omit [Kraken.Labels] in
theorem q_le (x : Ctx) : x.q ≤ 24 := Nat.div_le_self _ _

/-- **The frame's place**: `32`-aligned, `1304` to `1320` bytes below the entry's RSP, with the
callee's stack and more below its region in the function's stack. -/
theorem Ok.fr_toNat (hx : Ok x) :
    x.fr.toNat % 32 = 0 ∧ x.fr.toNat + 1304 ≤ x.rsp0.toNat ∧ x.rsp0.toNat ≤ x.fr.toNat + 1320 ∧
      x.lo.toNat + x.S' + 8 ≤ x.fr.toNat - 8 := by
  have hs := hx.stack
  have hb := hx.big
  have ha := hx.align
  have hlo := hx.lo_toNat
  unfold StackOk at hs
  simp only [Ctx.rsp0] at *
  have h48 : (rspOf x.m0 - 48#64).toNat = (rspOf x.m0).toNat - 48 := by bv_omega
  have hm := ProverAsm.Witness.X64.Tramp.Run.toNat_and_m32 (rspOf x.m0 - 48#64)
  rw [h48] at hm
  have hf : x.fr.toNat = (rspOf x.m0).toNat - 48 - ((rspOf x.m0).toNat - 48) % 32 - 1248 := by
    simp only [Ctx.fr, Ctx.rsp0]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hm]; simp; omega), hm]
    simp
  omega

/-- A byte between the stack's bottom and the return address is on the stack. -/
theorem Ok.stackOf (hx : Ok x) {a : BitVec 64} (h1 : x.lo.toNat ≤ a.toNat)
    (h2 : a.toNat < x.rsp0.toNat + 8) : scratchRet x.m0 x.S a := by
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [scratchRet, InRange, Ctx.rsp0, Ctx.lo] at *
  rw [BitVec.toNat_sub]
  omega

/-- A byte between the stack's bottom and the entry's RSP is on the scratch stack. -/
theorem Ok.scratchOf (hx : Ok x) {a : BitVec 64} (h1 : x.lo.toNat ≤ a.toNat)
    (h2 : a.toNat < x.rsp0.toNat) : scratch x.m0 x.S a := by
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  simp only [scratch, InRange, Ctx.rsp0, Ctx.lo] at *
  rw [BitVec.toNat_sub]
  omega

/-- A byte of the stack: not the runtime's, data memory at the entry, apart from the GOT. -/
theorem Ok.stackOff (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.S p) :
    ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧
      ProverAsm.Runtime.OffRt x.σ0 0 (fun _ ↦ 0) 0 (fun _ ↦ (0, 0)) p := by
  have hst := hx.stack
  unfold StackOk at hst
  have hmap : (x.m0.dmem.get? p).isSome := by
    have hlt : (p - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat < x.S + 8 := hp
    have e : p = rspOf x.m0 - BitVec.ofNat 64 x.S +
        BitVec.ofNat 64 (p - (rspOf x.m0 - BitVec.ofNat 64 x.S)).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [e]
    exact hst.2.2 _ hlt
  refine ⟨hx.offStack p hp, fun hu ↦ ?_, hx.offStack p hp, fun l hl i hi hin ↦ ?_,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  · unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at hmap
    cases hmap
  · rw [ProverAsm.Witness.X64.Tramp.inRange_one] at hin
    exact hx.gotOff l hl i hi (by rw [hin]; exact hp)

/-- The stack is data memory at the entry. -/
theorem Ok.stackMapped (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.S p) :
    (x.m0.dmem.get? p).isSome := by
  have := (hx.stackOff hp).2.1
  unfold Unm at this
  cases h : x.m0.dmem.get? p
  · rw [h] at this; exact absurd rfl this
  · rfl

/-- Byte `i` of the pushes' 48 bytes and the return address, a byte of the stack. -/
theorem Ok.pushByte (hx : Ok x) {i : Nat} (hi : i < 56) :
    scratchRet x.m0 x.S (x.rsp0 - 48#64 + BitVec.ofNat 64 i) := by
  have hs := hx.stack
  have hb := hx.big
  have hlo := hx.lo_toNat
  unfold StackOk at hs
  apply hx.stackOf <;> simp only [Ctx.rsp0, Ctx.lo] at * <;> bv_omega

/-- A byte of the pushes' region, as a cut's range gives it. -/
theorem Ok.pushIn (hx : Ok x) {a : BitVec 64} {lo hi : Nat} (hhi : hi ≤ 56)
    (h1 : (x.rsp0 - 48#64).toNat + lo ≤ a.toNat) (h2 : a.toNat < (x.rsp0 - 48#64).toNat + hi) :
    scratchRet x.m0 x.S a := by
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 56) (Nat.le_trans (Nat.le_add_right _ _) h1)
    (by omega)
  exact hx.pushByte hi

/-- **Byte `i` of the frame's region**: on the stack, above the outer stack. -/
theorem Ok.frameByte (hx : Ok x) {i : Nat} (hi : i < 1256) :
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

/-- A byte of the frame's region, as a cut's range gives it, is on the stack. -/
theorem Ok.frameIn (hx : Ok x) {a b : BitVec 64} (hb : b = x.fr - 8#64) {lo hi : Nat}
    (hhi : hi ≤ 1256) (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) :
    scratchRet x.m0 x.S a := by
  subst hb
  obtain ⟨i, hi, rfl⟩ := addr_of_range (n := 1256) (Nat.le_trans (Nat.le_add_right _ _) h1)
    (by omega)
  exact (hx.frameByte hi).2.1

/-- The frame's region does not wrap. -/
theorem Ok.frameNoWrap (hx : Ok x) : NoWrap (x.fr - 8#64) 1256 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hst := hx.stack
  unfold StackOk at hst
  unfold NoWrap
  simp only [Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame's region is apart from the pushes' and the return address. -/
theorem Ok.frameApartPush (hx : Ok x) : Apart (x.fr - 8#64) 1256 (x.rsp0 - 48#64) 56 := by
  obtain ⟨h1, h2, h3, h4⟩ := hx.fr_toNat
  have hst := hx.stack
  unfold StackOk at hst
  unfold Apart
  simp only [Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The outer stack lies in the function's stack. -/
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

/-- The callee's stack: the `S'` bytes below RSP at a call, the frame less `8`, are the outer
memory's. -/
theorem Ok.calleeStack (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64) {a : BitVec 64}
    (h : scratch m1 x.S' a) : InRange x.lo (x.fr - 8#64 - x.lo).toNat a := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  have e : (x.fr - 8#64 - x.lo).toNat = x.fr.toNat - 8 - x.lo.toNat := by
    simp only [Ctx.lo, Ctx.rsp0] at *; bv_omega
  have e2 : (x.fr - 8#64 - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - 8 - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega
  simp only [scratch, InRange, hr] at h ⊢
  rw [e, BitVec.toNat_sub]
  rw [BitVec.toNat_sub, e2] at h
  have := a.isLt
  simp only [Ctx.rsp0] at *
  omega

/-- A byte of the callee's stack, or its return address, is on the function's stack. -/
theorem Ok.calleeRet (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64) {a : BitVec 64}
    (h : scratchRet m1 x.S' a) : scratchRet x.m0 x.S a := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have e2 : (x.fr - 8#64 - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - 8 - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    simp only [Ctx.rsp0] at *
    omega
  simp only [scratchRet, InRange, hr] at h
  rw [BitVec.toNat_sub, e2] at h
  have := a.isLt
  refine hx.stackOf ?_ ?_ <;> simp only [Ctx.rsp0] at * <;> omega

/-- A GOT slot's byte is no byte of the stack. -/
theorem Ok.gotOffStack (hx : Ok x) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8)
    {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : p ≠ gotAddr l + BitVec.ofNat 64 i :=
  fun h ↦ hx.gotOff l hl i hi (h ▸ hp)

/-! ## The runtime -/

omit [Kraken.Labels] in
/-- **The hole kept since `m0`**: no byte of the hole `[2^62, 2^63)` that was not data memory at
`m0` is data memory in `d` (at a machine `m`, `HoleKept m0 m`). -/
def HoleNow (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ p, InHole p → (m0.dmem.get? p).isNone → (d.get? p).isNone

omit [Kraken.Labels] in
theorem holeNow_refl (m0 : MachineData) : HoleNow m0 m0.dmem := fun _ _ h ↦ h

omit [Kraken.Labels] in
/-- **A call that leaves the hole alone keeps it.** -/
theorem HoleNow.call {m0 m1 m2 : MachineData} (h : HoleNow m0 m1.dmem) (hk : HoleKept m1 m2) :
    HoleNow m0 m2.dmem :=
  fun p hp h0 ↦ hk p hp (h p hp h0)

omit [Kraken.Labels] in
/-- **A write to bytes that were data memory at `m0` or are now keeps it.** -/
theorem HoleNow.frame {m0 : MachineData} {d d' : DataMem} (h : HoleNow m0 d) {W : BitVec 64 → Prop}
    (hs : SameOutside d d' W) (hW : ∀ p, W p → ¬ Unm m0 p ∨ (d.get? p).isSome) :
    HoleNow m0 d' := fun p hp h0 ↦ by
  have hd := h p hp h0
  by_cases hw : W p
  · rcases hW p hw with hu | hm
    · exact absurd h0 hu
    · rw [Option.isNone_iff_eq_none.mp hd] at hm; cases hm
  · rw [hs p hw]; exact hd

omit [Kraken.Labels] in
/-- At a machine, `HoleNow` is `HoleKept` from `m0`. -/
theorem HoleNow.holeKept {m0 m : MachineData} (h : HoleNow m0 m.dmem) : HoleKept m0 m := h

/-- `calloc` leaves the hole alone. -/
theorem calloc_holeKept {rt : Runtime} {S : Nat} {σ : RtState} {m1 m2 : MachineData}
    (h : CallocPost rt S σ m1 m2) : HoleKept m1 m2 := by
  obtain ⟨-, ⟨-, -, hk⟩, -⟩ := h
  exact hk

/-- `free` leaves the hole alone. -/
theorem free_holeKept {rt : Runtime} {S : Nat} {σ : RtState} {n : Nat} {m1 m2 : MachineData}
    (h : FreePost rt S σ n m1 m2) : HoleKept m1 m2 := by
  obtain ⟨-, -, hk⟩ := h
  exact hk

/-- **The runtime now**: `Tramp.RtNow` with no workers' scratches, and the hole kept since the
entry (`HoleNow`, also a clause of `Tramp.RtNow`, kept apart for the post). -/
abbrev RtNow (x : Ctx) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ProverAsm.Witness.X64.Tramp.RtNow x.rt 0 (fun _ ↦ 0) 0 (fun _ ↦ (0, 0)) x.σ0 x.m0 bs d ∧
    HoleNow x.m0 d

/-- No workers' scratches. -/
theorem tls0 (σ : RtState) (d : DataMem) : TlsScratch σ 0 (fun _ ↦ 0) 0 (fun _ ↦ (0, 0)) d :=
  fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- The runtime at the entry. -/
theorem Ok.rtNow0 (hx : Ok x) : RtNow x [] x.m0.dmem :=
  ⟨⟨x.σ0, hx.rtAt, tls0 _ _, by simp, fun p h ↦ .inl h, fun _ hb ↦ (nomatch hb), fun _ _ h ↦ h, rfl, rfl⟩,
    holeNow_refl _⟩

/-- **The runtime survives a write off it** (`Tramp.RtNow.frame`), and so does the hole: the
written bytes were data memory at the entry. -/
theorem RtNow.keep {bs : List (BitVec 64 × Nat)} {d d' : DataMem} (h : RtNow x bs d)
    (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧ OffRt x.σ0 0 (fun _ ↦ 0) 0 (fun _ ↦ (0, 0)) p) :
    RtNow x bs d' :=
  ⟨h.1.frame hk hs hW, h.2.frame hs fun p hp ↦ .inl (hW p hp).2.1⟩

/-- **The runtime survives a write to the function's blocks** and off it (`Tramp.RtNow.frameBs`),
and so does the hole: a written byte was data memory at the entry, or is in a live block. -/
theorem RtNow.keepBs {bs : List (BitVec 64 × Nat)} {d d' : DataMem} (h : RtNow x bs d)
    (hk : Kept d d') {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hW : ∀ p, W p → (¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧
      OffRt x.σ0 0 (fun _ ↦ 0) 0 (fun _ ↦ (0, 0)) p) ∨ ∃ b ∈ bs, InRange b.1 b.2 p) :
    RtNow x bs d' :=
  ⟨h.1.frameBs (tls0 _ _) hk hs hW, h.2.frame hs fun p hp ↦ by
    rcases hW p hp with hw | ⟨b, hb, hin⟩
    · exact .inl hw.2.1
    · obtain ⟨σ, hrt, -, hlive, -, -, -⟩ := h.1
      obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hin
      exact .inr ((hrt.2.1.2.2 b (by rw [hlive]; exact List.mem_append_left _ hb)).1 j hj)⟩

/-- **The runtime's precondition at a call**: from the runtime at `σ` in memory, owning only what
it owned at the entry or what was not data memory then, with RSP the frame less `8`. -/
theorem Ok.rtPre (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr - 8#64)
    (hk : Kept x.m0.dmem m1.dmem) {σ : RtState} (hrt : RtAt x.rt σ m1.dmem)
    (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) : RtPre x.rt x.S' σ m1 := by
  have hfr := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hst := hx.stack
  unfold StackOk at hst
  refine ⟨⟨by rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega,
      by rw [hr, BitVec.toNat_sub, BitVec.toNat_ofNat]; simp only [Ctx.rsp0] at *; omega,
      fun i hi ↦ hk _ (hx.stackMapped (hx.calleeRet hr (by
        simp only [scratchRet, InRange]
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi)))⟩,
    hrt.1, hrt.2.1, fun p hp ho ↦ ?_, hrt.2.2, fun l hl i hi h ↦
      hx.gotOffStack hl hi (hx.calleeRet hr h) rfl⟩
  have hs := hx.calleeRet hr hp
  rcases hown p ho with h | h
  · exact (hx.stackOff hs).1 h
  · exact (hx.stackOff hs).2.1 h

/-- **`malloc` keeps the runtime**: from the runtime now at `σ` with the function's blocks `bs`,
`malloc(n)`'s postcondition gives `RtPost` to some `σ'` and either a failure (RAX `0`, the blocks
unchanged) or a block of `n` bytes handed out, now the function's newest. -/
theorem RtNow.malloc {S : Nat} {σ : RtState} {m1 m2 : MachineData} {bs : List (BitVec 64 × Nat)}
    (hlive : σ.live = bs ++ x.σ0.live) (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p)
    (hthr : SameThreads x.σ0 σ)
    (hborn : ∀ b ∈ bs, ∀ i < b.2,
      x.σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm x.m0 (b.1 + BitVec.ofNat 64 i))
    (hk0 : Kept x.m0.dmem m1.dmem) (hhn : HoleNow x.m0 m1.dmem)
    (h : ∃ σ', Allocated x.rt S σ σ' m1 m2 (reg m2 .rax) (reg m1 .rdi).toNat
      (MallocAligned (reg m1 .rdi).toNat)) :
    let n := (reg m1 .rdi).toNat; let p := reg m2 .rax
    ∃ σ', RtPost x.rt S σ σ' (fun _ ↦ False) m1 m2 ∧
      ((p = 0 ∧ RtNow x bs m2.dmem) ∨
        (p ≠ 0 ∧ Handed S σ σ' (fun _ ↦ False) m1 m2 p n ∧ MallocAligned n p ∧
          RtNow x ((p, n) :: bs) m2.dmem)) := by
  intro n p
  obtain ⟨σ', hpost, hres, hkh⟩ := h
  have hh2 := hhn.call hkh
  have hG : ∀ q, (fun _ ↦ False : BitVec 64 → Prop) q → x.σ0.own q ∨ Unm x.m0 q := fun _ h ↦ h.elim
  have hcell : ∀ i < 0, ∀ q, InRange (scratchCell ((fun _ ↦ (0 : BitVec 64)) i) 0) scratchCellBytes q →
      ¬ scratch m1 S q := fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  refine ⟨σ', hpost, ?_⟩
  rcases hres with ⟨h0, hl⟩ | ⟨hne, hh, hal, hl⟩
  · exact .inl ⟨h0, ProverAsm.Witness.X64.Tramp.RtNow.of_rtPost (tls0 _ _) (tls0 _ _) hown hthr hk0
      hhn hkh hpost hG hcell (by rw [hl, hlive]) hborn, hh2⟩
  · refine .inr ⟨hne, hh, hal, ProverAsm.Witness.X64.Tramp.RtNow.of_rtPost (tls0 _ _) (tls0 _ _)
      hown hthr hk0 hhn hkh hpost hG hcell (by rw [hl, hlive]; rfl) fun b hb i hi ↦ ?_, hh2⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · rcases (hh.2.2 i hi).1 with h | h | h
      · exact hown _ h
      · refine .inr ?_
        unfold Unm
        cases h0 : x.m0.dmem.get? (p + BitVec.ofNat 64 i)
        · rfl
        · have := hk0 _ (by rw [h0]; rfl)
          rw [Option.isNone_iff_eq_none.mp h] at this; cases this
      · exact h.elim
    · exact hborn b hb i hi

/-- A byte of one of the function's live blocks: the runtime's at the entry or not data memory
then; not on the stack. -/
theorem Ok.blockByte (hx : Ok x) {bs : List (BitVec 64 × Nat)} {d : DataMem} (hrt : RtNow x bs d)
    {b : BitVec 64 × Nat} (hb : b ∈ bs) {p : BitVec 64} (hp : InRange b.1 b.2 p) :
    (x.σ0.own p ∨ Unm x.m0 p) ∧ ¬ scratchRet x.m0 x.S p := by
  obtain ⟨⟨σ, -, -, -, -, hborn, -⟩, -⟩ := hrt
  obtain ⟨j, hj, rfl⟩ := ProverAsm.Witness.X64.Tramp.eq_add_of_inRange hp
  have h := hborn b hb j hj
  refine ⟨h, fun hs ↦ ?_⟩
  rcases h with h | h
  · exact (hx.stackOff hs).1 h
  · exact (hx.stackOff hs).2.1 h

end

/-! ## From the precondition -/

section
variable [Kraken.Labels]

/-- **The entry's facts** from `BlockLanesIntoPre` (with the round constants among the tables), for
a callee's stack `S'` of at least `linear`'s and the `lanes` closure's. -/
theorem ok_of_pre {rt : Runtime} {S S' : Nat} {σ : RtState} {depth : Nat} {m : MachineData}
    (h : BlockLanesIntoPre rt S σ depth m) (hS : S' + 1400 ≤ S)
    (hl : ProverAsm.Statement.Keccak.linearStack ≤ S') (hc : 744 ≤ S') :
    Ok ⟨m, rt, S, S', σ, depth⟩ := by
  obtain ⟨hpre, hal, hdf, hrsi, hd0, hdv, hslot, hslotM, hresM, hreg, htab, -, hown⟩ := h
  obtain ⟨hst, hinv, hla, hoff, hgs, hgo⟩ := hpre
  refine ⟨hrsi, hd0, hdv, hst, hal, hS, ⟨hinv, hla, hgs⟩, hoff, hgo, hdf, hslot, hslotM, hresM,
    hreg, htab, fun t ht i hi ↦ ?_, hl, hc⟩
  simp only [tabs, List.mem_append] at ht
  rcases ht with ht | ht
  · exact hown _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, List.mem_append.mpr ht, rfl⟩)) i hi
  · simp only [ProverAsm.Statement.Keccak.keccakFTables, List.mem_singleton] at ht
    subst ht
    have hl : ProverAsm.Statement.Keccak.rcBytes.length = 192 := by decide +kernel
    exact hown _ (List.mem_append_right _ (List.mem_singleton_self _)) i (by rw [hl] at hi; exact hi)

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
