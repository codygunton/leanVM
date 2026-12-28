module

public import ProverAsm.Witness.X64.BlockLanes.Steps
public import ProverAsm.Witness.X64.FromCommitted.Tail.Cuts

/-!
# `from_committed` after the tasks: what its cuts carry

`Ctx` is the state at directive `331`: `m0` has the registers of the function's entry (the cuts restore them
and name the result by RDI) and the memory of directive `331`; the runtime there is `σ0`. `Ok` is what the part
before gives: the stack, the result, `IN_TASK`, the read-only data, the shape, and the slots' `Vec` live.

The slots' `Vec` is freed at the end, so its bytes count with the runtime's (`Ctx.own`): the frame's outer
memory (`Ctx.Out`) is the stack below the frame and `own`. The runtime now (`RtNow`) has the part's own live
blocks on top of `σ0`'s; `RtFin` is the runtime after the last `free`.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (TablesAt)
open ProverAsm.Witness.X64.BlockLanes.Into (tabs tls0 ne_of_apart malloc_mem free_mem)
open ProverAsm.Witness.X64.Tramp (eq_add_of_inRange own_or_unm)
open ProverAsm.Witness.X64.Tramp.Run (inRange_add apart_of_ne)

@[expose] public section

/-- **`from_committed` at directive `331`.** -/
structure Ctx where
  m0 : MachineData
  rt : Runtime
  /-- The function's stack, and each callee's. -/
  S : Nat
  S' : Nat
  σ0 : RtState
  nLog : Nat
  depth : Nat
  /-- The blocks holding an input. -/
  written : Nat
  /-- The extent's buffer, `IN_TASK`, the slots' `Vec`'s buffer. -/
  ext : BitVec 64
  it : BitVec 64
  sv : BitVec 64

namespace Ctx

variable (x : Ctx)

def rsp0 : BitVec 64 := rspOf x.m0

/-- The result's address. -/
def res : BitVec 64 := reg x.m0 .rdi

/-- The frame's region: `8` bytes below RSP. -/
def fr : BitVec 64 := x.rsp0 - 224#64

/-- The stack's lowest byte. -/
def lo : BitVec 64 := x.rsp0 - BitVec.ofNat 64 x.S

/-- The shape's blocks. -/
def nB : Nat := 2 ^ x.nLog / 512

/-- The runtime's memory and the slots' `Vec`'s, which the function gives back. -/
def own (p : BitVec 64) : Prop := x.σ0.own p ∨ InRange x.sv (16 * x.written) p

/-- **The outer memory**: the stack below the frame's region, `own`. -/
def Out (p : BitVec 64) : Prop := InRange x.lo (x.S - 224) p ∨ x.own p

end Ctx

section
variable [Kraken.Labels]

/-- The `n` bytes from `a`: data memory that does not wrap, off the stack, none of the runtime's or the slots'
`Vec`'s, apart from the GOT slots. -/
def Area (x : Ctx) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped x.m0.dmem a n ∧ NoWrap a n ∧ GotApart a n ∧
    ∀ i < n, ¬ scratchRet x.m0 x.S (a + BitVec.ofNat 64 i) ∧ ¬ x.own (a + BitVec.ofNat 64 i)

/-- **What the part before gives.** -/
structure Ok (x : Ctx) : Prop where
  stack : StackOk x.m0 x.S
  align : x.rsp0.toNat % 16 = 8
  big : x.S' + 224 ≤ x.S
  rtAt : RtAt x.rt x.σ0 x.m0.dmem
  offStack : ∀ p, scratchRet x.m0 x.S p → ¬ x.own p
  gotOff : GotOffStack x.m0 x.S
  /-- The slots' `Vec`, a live block if there is one. -/
  svLive : 0 < x.written → (x.sv, 16 * x.written) ∈ x.σ0.live
  resArea : Area x x.res 88
  itArea : Area x x.it 1
  resIt : Apart x.res 88 x.it 1
  tables : TablesAt x.m0 x.S tabs
  tabOff : ∀ t ∈ tabs, ∀ i < t.2.length, ¬ x.own ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) ∧
    ¬ InRange x.res 88 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) ∧
    ¬ InRange x.it 1 ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i)
  nLog9 : 9 ≤ x.nLog
  nLog60 : x.nLog < 60
  depthPos : 0 < x.depth
  depthDvd : x.depth ∣ 24
  writtenLe : x.written ≤ x.nB
  extLt : 320000 * x.written < 2 ^ 64

end

/-! ## Addresses -/

section
variable [Kraken.Labels] {x : Ctx}

theorem Ok.lo_toNat (hx : Ok x) : x.lo.toNat = x.rsp0.toNat - x.S := by
  have := hx.stack
  unfold StackOk at this
  simp only [Ctx.lo, Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The frame's place. -/
theorem Ok.fr_toNat (hx : Ok x) :
    x.fr.toNat + 224 = x.rsp0.toNat ∧ x.lo.toNat + x.S' ≤ x.fr.toNat ∧ x.fr.toNat + 232 ≤ 2 ^ 64 := by
  have hst := hx.stack
  have hb := hx.big
  have hlo := hx.lo_toNat
  unfold StackOk at hst
  simp only [Ctx.fr, Ctx.rsp0] at *
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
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

/-- **A byte off what the function's runtime calls touch**: none of the runtime's or the slots' `Vec`'s, data
memory at the entry, in no GOT slot. -/
def Clean (x : Ctx) (p : BitVec 64) : Prop :=
  ¬ x.own p ∧ (x.m0.dmem.get? p).isSome ∧ GotApart p 1

omit [Kraken.Labels] in
theorem not_unm {m : MachineData} {p : BitVec 64} (h : (m.dmem.get? p).isSome) : ¬ Unm m p := fun hu ↦ by
  unfold Unm at hu
  rw [Option.isNone_iff_eq_none.mp hu] at h; cases h

theorem Clean.offRt {p : BitVec 64} (h : Clean x p) : ¬ x.σ0.own p ∧ ¬ Unm x.m0 p ∧
    OffRt x.σ0 0 (fun _ ↦ 0) 0 (fun _ ↦ (0, 0)) p :=
  ⟨fun ho ↦ h.1 (.inl ho), not_unm h.2.1, fun ho ↦ h.1 (.inl ho), h.2.2,
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩

/-- No byte that a call of the runtime may own is clean. -/
theorem Clean.notNew {p : BitVec 64} (h : Clean x p) : ¬ (x.own p ∨ Unm x.m0 p) :=
  fun h' ↦ h'.elim h.1 (not_unm h.2.1)

/-- A byte of the stack is clean. -/
theorem Ok.stackClean (hx : Ok x) {p : BitVec 64} (hp : scratchRet x.m0 x.S p) : Clean x p := by
  have hst := hx.stack
  unfold StackOk at hst
  refine ⟨hx.offStack p hp, ?_, fun l hl i hi hin ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    exact hst.2.2 j hj
  · rw [Tramp.inRange_one] at hin
    exact hx.gotOff l hl i hi (by rw [hin]; exact hp)

/-- A byte of an `Area` is clean. -/
theorem Area.clean {a : BitVec 64} {n : Nat} (h : Area x a n) {p : BitVec 64} (hp : InRange a n p) :
    Clean x p := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact ⟨(h.2.2.2 j hj).2, h.1 j hj, fun l hl i hi hin ↦ h.2.2.1 l hl i hi (by
    rw [Tramp.inRange_one.mp hin]; exact inRange_add hj)⟩

/-- **Byte `i` of the frame's region**: on the stack, above the outer stack. -/
theorem Ok.frameByte (hx : Ok x) {i : Nat} (hi : i < 232) :
    (x.fr + BitVec.ofNat 64 i).toNat = x.fr.toNat + i ∧ scratchRet x.m0 x.S (x.fr + BitVec.ofNat 64 i) ∧
      ¬ InRange x.lo (x.S - 224) (x.fr + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hb := hx.big
  have hst := hx.stack
  unfold StackOk at hst
  simp only [Ctx.rsp0] at *
  have e : (x.fr + BitVec.ofNat 64 i).toNat = x.fr.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨e, hx.stackOf (by omega) (by simp only [Ctx.rsp0]; omega), ?_⟩
  simp only [InRange]
  rw [BitVec.toNat_sub, e]
  omega

omit [Kraken.Labels] in
/-- The outer stack lies in the function's stack. -/
theorem outLow {p : BitVec 64} (h : InRange x.lo (x.S - 224) p) :
    scratch x.m0 x.S p ∧ scratchRet x.m0 x.S p := by
  simp only [scratch, scratchRet, InRange, Ctx.lo, Ctx.rsp0] at *
  omega

/-- The callee's stack at a call (RSP the frame's region) is the outer memory's. -/
theorem Ok.calleeStack (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr) {a : BitVec 64}
    (h : scratch m1 x.S' a) : InRange x.lo (x.S - 224) a := by
  obtain ⟨h1, h2, h3⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  have hb := hx.big
  have hst := hx.stack
  unfold StackOk at hst
  simp only [Ctx.rsp0] at *
  have e2 : (x.fr - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [scratch, InRange, hr] at h ⊢
  rw [BitVec.toNat_sub] at h ⊢
  rw [e2] at h
  have := a.isLt
  omega

/-- A byte of the callee's stack, or its return address, is on the function's stack. -/
theorem Ok.calleeRet (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr) {a : BitVec 64}
    (h : scratchRet m1 x.S' a) : scratchRet x.m0 x.S a := by
  obtain ⟨h1, h2, h3⟩ := hx.fr_toNat
  have e2 : (x.fr - BitVec.ofNat 64 x.S').toNat = x.fr.toNat - x.S' := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  simp only [scratchRet, InRange, hr] at h
  rw [BitVec.toNat_sub, e2] at h
  have := a.isLt
  exact hx.stackOf (by omega) (by omega)

/-- A GOT slot's byte is clean. -/
theorem Ok.gotClean (hx : Ok x) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    ¬ x.own (gotAddr l + BitVec.ofNat 64 i) ∧ (x.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome ∧
      ¬ scratchRet x.m0 x.S (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨hw, -, ho⟩ := hx.rtAt.2.2.1 l hl
  refine ⟨fun h ↦ h.elim (ho i hi) fun h ↦ ?_, hw.1 i hi, hx.gotOff l hl i hi⟩
  rcases Nat.eq_zero_or_pos x.written with h0 | h0
  · rw [h0] at h; exact absurd h (Nat.not_lt_zero _)
  · exact hx.rtAt.2.2.2.1 _ (hx.svLive h0) l hl i hi h

/-! ## The runtime -/

/-- **The runtime now**, the function's live blocks `bs` on top of `σ0`'s. -/
abbrev RtNow (x : Ctx) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  Tramp.RtNow x.rt 0 (fun _ ↦ 0) 0 (fun _ ↦ (0, 0)) x.σ0 x.m0 bs d

theorem Ok.rtNow0 (hx : Ok x) : RtNow x [] x.m0.dmem :=
  ⟨x.σ0, hx.rtAt, tls0 _ _, by simp, fun p h ↦ .inl h, fun _ hb ↦ (nomatch hb), fun _ _ h ↦ h, rfl, rfl⟩

/-- **The runtime after the slots' `Vec` is freed**, the function's blocks `bs` left. -/
def RtFin (x : Ctx) (bs : List (BitVec 64 × Nat)) (d : DataMem) : Prop :=
  ∃ σ', RtAt x.rt σ' d ∧
    σ'.live = (if 0 < x.written then (bs ++ x.σ0.live).erase (x.sv, 16 * x.written) else bs ++ x.σ0.live) ∧
    (∀ p, σ'.own p → x.own p ∨ Unm x.m0 p) ∧
    (∀ b ∈ bs, ∀ i < b.2, x.σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm x.m0 (b.1 + BitVec.ofNat 64 i)) ∧
    (∀ q, InHole q → Unm x.m0 q → (d.get? q).isNone) ∧ SameThreads x.σ0 σ'

/-- **The runtime's precondition at a call** from the frame. -/
theorem Ok.rtPre (hx : Ok x) {m1 : MachineData} (hr : rspOf m1 = x.fr) (hk : KeptOff x.own x.m0.dmem m1.dmem)
    {σ : RtState} (hrt : RtAt x.rt σ m1.dmem) (hown : ∀ p, σ.own p → x.σ0.own p ∨ Unm x.m0 p) :
    RtPre x.rt x.S' σ m1 := by
  obtain ⟨h1, h2, h3⟩ := hx.fr_toNat
  have hlo := hx.lo_toNat
  refine ⟨⟨by rw [hr]; omega, by rw [hr]; omega, fun i hi ↦
      have hs := hx.stackClean (hx.calleeRet hr (show scratchRet m1 x.S' _ from inRange_add hi))
      hk _ hs.1 hs.2.1⟩, hrt.1, hrt.2.1, fun p hp ho ↦ ?_, hrt.2.2, fun l hl i hi h ↦
        hx.gotOff l hl i hi (hx.calleeRet hr h)⟩
  exact (hx.stackClean (hx.calleeRet hr hp)).notNew ((hown p ho).imp_left .inl)

/-- A byte of one of the function's live blocks: the runtime's or not data memory at the entry. -/
theorem RtNow.block {bs : List (BitVec 64 × Nat)} {d : DataMem} (h : RtNow x bs d) {b : BitVec 64 × Nat}
    (hb : b ∈ bs) {p : BitVec 64} (hp : InRange b.1 b.2 p) : x.σ0.own p ∨ Unm x.m0 p := by
  obtain ⟨σ, -, -, -, -, hborn, -⟩ := h
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  exact hborn b hb j hj

/-- Two of the function's blocks are apart, and each is data memory that does not wrap, apart from the GOT. -/
theorem RtNow.blockAt {bs : List (BitVec 64 × Nat)} {d : DataMem} (h : RtNow x bs d) {b : BitVec 64 × Nat}
    (hb : b ∈ bs) : Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ GotApart b.1 b.2 := by
  obtain ⟨σ, hrt, -, hl, -⟩ := h
  have hm : b ∈ σ.live := by rw [hl]; exact List.mem_append_left _ hb
  exact ⟨(hrt.2.1.2.2 _ hm).1, (hrt.2.1.2.2 _ hm).2.1, hrt.2.2.2.1 _ hm⟩

theorem RtNow.apart2 {b1 b2 : BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem}
    (h : RtNow x (b1 :: bs) d) (h2 : b2 ∈ bs) : Apart b1.1 b1.2 b2.1 b2.2 := by
  obtain ⟨σ, hrt, -, hl, -⟩ := h
  have hp := hrt.2.1.2.1
  unfold LiveDisjoint at hp
  rw [hl, List.cons_append] at hp
  exact (List.pairwise_cons.mp hp).1 _ (List.mem_append_left _ h2)

end

/-! ## The regions -/

/-- The cuts' regions. -/
theorem regions_rs {c : Cut2} (hc : c.rs = rs ∨ c.rs = rs ++ [(36, 40)]) {g : Nat → BitVec 64} {r : Nat}
    {b : BitVec 64} {n : Nat} (h : (c.regions g)[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 232) ∨ (r = 1 ∧ b = g 5 ∧ n = 88) ∨ (r = 2 ∧ b = g 22 ∧ n = 1) ∨
      (r = 3 ∧ b = g 18 ∧ n = 8) ∨ (r = 4 ∧ b = g 19 ∧ n = 8) ∨
      (r = 5 ∧ b = g 36 ∧ n = 40 ∧ c.rs = rs ++ [(36, 40)]) := by
  rw [Cut.regions_get] at h
  rcases hc with hc | hc <;> rw [hc] at h
  · match r, h with
    | 0, h => simp [rs] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    | 1, h => simp [rs] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    | 2, h => simp [rs] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
    | 3, h => simp [rs] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
    | 4, h => simp [rs] at h; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))
    | r + 5, h => simp [rs] at h
  · match r, h with
    | 0, h => simp [rs] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    | 1, h => simp [rs] at h; exact .inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)
    | 2, h => simp [rs] at h; exact .inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))
    | 3, h => simp [rs] at h; exact .inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩)))
    | 4, h => simp [rs] at h; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h.1.symm, h.2.symm⟩))))
    | 5, h => simp [rs] at h
              exact .inr (.inr (.inr (.inr (.inr ⟨rfl, h.1.symm, h.2.symm, hc⟩))))
    | r + 6, h => simp [rs] at h

section
variable [Host] {k : Nat} {x : Ctx}

/-- **The ghosts' meanings**: the frame's region, the result, `IN_TASK`, the GOT slots, the extent, the shape, the
slots' `Vec`, `written`. -/
def BaseG (x : Ctx) (g : Nat → BitVec 64) : Prop :=
  (g 17 = x.fr ∧ g 5 = x.res ∧ g 22 = x.it ∧ g 18 = gotAddr "malloc" ∧ g 19 = gotAddr "free") ∧
    g 23 = BitVec.ofNat 64 (320000 * x.written) ∧ g 24 = x.ext ∧ g 25 = BitVec.ofNat 64 x.nLog ∧
    g 26 = BitVec.ofNat 64 x.depth ∧ g 27 = BitVec.ofNat 64 x.written ∧ g 28 = x.sv ∧
    g 29 = BitVec.ofNat 64 x.written

theorem BaseG.congr {g g' : Nat → BitVec 64} (h : BaseG x g)
    (hv : ∀ j ∈ [17, 5, 22, 18, 19, 23, 24, 25, 26, 27, 28, 29], g' j = g j) : BaseG x g' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv
  obtain ⟨e17, e5, e22, e18, e19, e23, e24, e25, e26, e27, e28, e29⟩ := hv
  obtain ⟨⟨h17, h5, h22, h18, h19⟩, h23, h24, h25, h26, h27, h28, h29⟩ := h
  exact ⟨⟨e17.trans h17, e5.trans h5, e22.trans h22, e18.trans h18, e19.trans h19⟩, e23.trans h23, e24.trans h24,
    e25.trans h25, e26.trans h26, e27.trans h27, e28.trans h28, e29.trans h29⟩

/-- **A byte of one of the first five regions** is clean and not on the outer stack. -/
theorem Ok.regionClean (hx : Ok x) {c : Cut2} (hc : c.rs = rs ∨ c.rs = rs ++ [(36, 40)]) {g : Nat → BitVec 64}
    (hB : BaseG x g) {r : Nat} (hr5 : r < 5) {b : BitVec 64} {n : Nat} (hb : (c.regions g)[r]? = some (b, n))
    {i : Nat} (hi : i < n) : ¬ x.own (b + BitVec.ofNat 64 i) ∧ (x.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧
      ¬ InRange x.lo (x.S - 224) (b + BitVec.ofNat 64 i) := by
  obtain ⟨⟨h17, h5, h22, h18, h19⟩, -⟩ := hB
  have area : ∀ {a : BitVec 64} {m : Nat}, Area x a m → i < m → ¬ x.own (a + BitVec.ofNat 64 i) ∧
      (x.m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬ InRange x.lo (x.S - 224) (a + BitVec.ofNat 64 i) :=
    fun h hi ↦ ⟨(h.2.2.2 i hi).2, h.1 i hi, fun h' ↦ (h.2.2.2 i hi).1 (outLow h').2⟩
  have got : ∀ {l : Label}, l ∈ runtimeSyms → i < 8 → ¬ x.own (gotAddr l + BitVec.ofNat 64 i) ∧
      (x.m0.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome ∧
      ¬ InRange x.lo (x.S - 224) (gotAddr l + BitVec.ofNat 64 i) := fun hl hi ↦
    have h := hx.gotClean hl hi
    ⟨h.1, h.2.1, fun h' ↦ h.2.2 (outLow h').2⟩
  rcases regions_rs hc hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨rfl, -⟩
  · rw [h17]
    have h := hx.frameByte hi
    exact ⟨hx.offStack _ h.2.1, (hx.stackClean h.2.1).2.1, h.2.2⟩
  · rw [h5]; exact area hx.resArea hi
  · rw [h22]; exact area hx.itArea hi
  · rw [h18]; exact got malloc_mem hi
  · rw [h19]; exact got free_mem hi
  · exact absurd hr5 (by decide)

/-- A byte of the ranges the cuts let the function write: its frame, the result, `IN_TASK`, the `Vec`'s buffer. -/
theorem Ok.limCases (hx : Ok x) {c : Cut2} (hc : c.rs = rs ∨ c.rs = rs ++ [(36, 40)]) {g : Nat → BitVec 64}
    (hB : BaseG x g) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q ∈ [(0, 0, 224), (1, 0, 88), (2, 0, 1), (5, 0, 40)]) {a : BitVec 64}
    (h : InLim (c.envAt k g d) lim a) : scratch x.m0 x.S a ∨ InRange x.res 88 a ∨ InRange x.it 1 a ∨
      (c.rs = rs ++ [(36, 40)] ∧ InRange (g 36) 40 a) := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, sz) := hb
  obtain ⟨⟨h17, h5, h22, -, -⟩, -⟩ := hB
  have rng : ∀ {n : Nat}, b.toNat ≤ a.toNat → a.toNat < b.toNat + n → InRange b n a := fun h1 h2 ↦ by
    unfold InRange
    rw [BitVec.toNat_sub]
    have := a.isLt
    omega
  have := hl q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl
  · rcases regions_rs hc hb' with h | h | h | h | h | h <;> try exact absurd h.1 (by decide)
    obtain ⟨-, rfl, -⟩ := h
    rw [h17] at h1 h2
    have hf := hx.fr_toNat
    exact .inl (hx.scratchOf (by simp only at h1; omega) (by simp only at h2; omega))
  · rcases regions_rs hc hb' with h | h | h | h | h | h <;> try exact absurd h.1 (by decide)
    obtain ⟨-, rfl, -⟩ := h
    exact .inr (.inl (h5 ▸ rng (by simp only at h1; omega) h2))
  · rcases regions_rs hc hb' with h | h | h | h | h | h <;> try exact absurd h.1 (by decide)
    obtain ⟨-, rfl, -⟩ := h
    exact .inr (.inr (.inl (h22 ▸ rng (by simp only at h1; omega) h2)))
  · rcases regions_rs hc hb' with h | h | h | h | h | h <;> try exact absurd h.1 (by decide)
    obtain ⟨-, rfl, -, hc'⟩ := h
    exact .inr (.inr (.inr ⟨hc', rng (by simp only at h1; omega) h2⟩))

/-- Those bytes are clean, but for the `Vec`'s buffer. -/
theorem Ok.limClean (hx : Ok x) {g : Nat → BitVec 64} {a : BitVec 64} {q : Prop}
    (h : scratch x.m0 x.S a ∨ InRange x.res 88 a ∨ InRange x.it 1 a ∨ (q ∧ InRange (g 36) 40 a)) :
    Clean x a ∨ (q ∧ InRange (g 36) 40 a) := by
  rcases h with h | h | h | h
  · exact .inl (hx.stackClean (by unfold scratch scratchRet InRange at *; omega))
  · exact .inl (hx.resArea.clean h)
  · exact .inl (hx.itArea.clean h)
  · exact .inr h

/-- RSP plus `64` is a multiple of `16`. -/
theorem frameAlign_ok (hx : Ok x) {c : Cut2} (hc : c.rs = rs ∨ c.rs = rs ++ [(36, 40)])
    (hb : c.bounds = [frameAlign]) {g : Nat → BitVec 64} (hB : BaseG x g) {d : MachineData} :
    ∀ q ∈ c.bounds, (q.1.eval (c.envAt k g d)).toNat < q.2 := by
  intro q hq
  rw [hb, List.mem_singleton] at hq
  subst hq
  have e : (c.envAt k g d).base 0 = x.fr := by
    show (((c.regions g)[0]?).map (·.1)).getD 0 = _
    rw [Cut.regions_get]
    rcases hc with h | h <;> rw [h] <;> exact hB.1.1
  show (BinOp.apply .and .W64 ((c.envAt k g d).base 0 + BitVec.ofInt 64 72) (BitVec.ofNat 64 15)).toNat < 1
  rw [e]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨h1, h2, h3⟩ := hx.fr_toNat
  have ha := hx.align
  rw [BitVec.toNat_add, show (BitVec.ofInt 64 72).toNat = 72 from rfl]
  omega

end

end

end ProverAsm.Witness.X64.FromCommitted.Tail
