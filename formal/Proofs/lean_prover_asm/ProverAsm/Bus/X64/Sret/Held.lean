module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Contract.Prove.Hold
import ProverAsm.Contract.Prove.LayoutImage
import ProverAsm.Runtime.Hole
import ProverAsm.Heavy

/-!
# Functions that allocate their result: the runtime between their calls

A function here has a frame of `fsz` bytes below its return address, writes a result of `rsz` bytes at RDI, reads the
regions `ro` (which may overlap each other), and gets the blocks of its result from `malloc`. `Ctx` is its entry.

`Held bl σ d`: what it keeps of the runtime from its entry `m0` to the state `d`, its blocks `bl` the live ones that
were not live at the entry. `Held.leaf`: across its own writes; `Held.call`: across a call (`Eff`); `Held.rtPre`: the
runtime's precondition at a call; `Held.fresh`: a block of its result.
-/

namespace ProverAsm.Bus.X64.Sret

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (inRange_iff)
open ProverAsm.Runtime (range_offset)
open ProverX64V3Clmul.KeccakGkr (Frame scratch_iff scratchRet_iff inRange_num toNat_sub_of_le stackOk_mapped
  not_isNone_of_isSome)

set_option linter.unusedSectionVars false

@[expose] public section

/-- A heap block: its address and its bytes. -/
abbrev Blk := BitVec 64 × Nat

/-- The frame's base. -/
def base (fsz : Nat) (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 fsz

/-- A byte that the runtime may hand out in the call: its own at the entry, or no data memory then. -/
def Src (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop := σ0.own a ∨ (m0.dmem.get? a).isNone

/-- A byte of the frame or of the result. -/
def Mine (fsz rsz : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (base fsz m0) fsz a ∨ InRange (reg m0 .rdi) rsz a

/-- What the function may write of its caller's memory. -/
def Wr (S rsz : Nat) (m0 : MachineData) (a : BitVec 64) : Prop := scratch m0 S a ∨ InRange (reg m0 .rdi) rsz a

/-- **A byte that nobody writes** during the call: data memory at the entry, not the runtime's, not of the stack, not
of the result. -/
def Rd (S rsz : Nat) (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬ σ0.own a ∧ ¬ scratchRet m0 S a ∧ ¬ InRange (reg m0 .rdi) rsz a

section
variable [Kraken.Labels]

/-- **The entry**: the runtime at `σ0`, a stack that holds the frame, the result's `rsz` bytes at RDI, the read-only
regions `ro`. -/
structure Ctx (rt : Runtime) (S fsz rsz : Nat) (σ0 : RtState) (ro : List Blk) (m0 : MachineData) : Prop where
  rtPre : RtPre rt S σ0 m0
  df : m0.df = false
  al : (base fsz m0).toNat % 16 = 8
  hS : fsz ≤ S
  rpos : 0 < rsz
  map : Mapped m0.dmem (reg m0 .rdi) rsz
  regs : RegionsRo σ0 m0 S [(reg m0 .rdi, rsz)] ro
  romap : ∀ r ∈ ro, Mapped m0.dmem r.1 r.2

/-- **The state between the calls**, in `d`, the runtime at `σ`, the function's blocks `bl`. -/
structure Held (rt : Runtime) (S rsz : Nat) (σ0 : RtState) (m0 : MachineData) (bl : List Blk) (σ : RtState)
    (d : MachineData) : Prop where
  df : d.df = false
  hole : HoleKept m0 d
  frame : Frame rt σ0 σ (Wr S rsz m0) (fun _ ↦ False) m0 d
  live : σ.live = bl ++ σ0.live
  new : ∀ b ∈ bl, ∀ a, InRange b.1 b.2 a → Src σ0 m0 a

/-- **What a callee did** from `m1` to `d2`, `Sc` its stack: the runtime from `σ` to `σ2`, the blocks `came` new. -/
structure Eff (rt : Runtime) (Sc : Nat) (σ σ2 : RtState) (came : List Blk) (m1 d2 : MachineData) : Prop where
  frame : Frame rt σ σ2 (scratch m1 Sc) (fun _ ↦ False) m1 d2
  saved : ∀ r, calleeSaved r = true → d2.regs.get64 r = m1.regs.get64 r
  df : d2.df = false
  hole : HoleKept m1 d2
  live : σ2.live = came ++ σ.live
  new : ∀ b ∈ came, ∀ a, InRange b.1 b.2 a → σ.own a ∨ (m1.dmem.get? a).isNone

end

end

public section

/-! ## Ranges -/

theorem inRange_base {a : BitVec 64} {i n : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) :=
  ProverAsm.Contract.Prove.EntryImage.inRange_base hi

theorem exists_of_inRange {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i :=
  range_offset h

theorem apart_no_byte {a b p : BitVec 64} {n l : Nat} (hw : NoWrap a n) (hw' : NoWrap b l) (h : Apart a n b l)
    (ha : InRange a n p) : ¬ InRange b l p := fun ha' ↦ by
  unfold NoWrap at hw hw'
  rw [inRange_iff hw] at ha
  rw [inRange_iff hw'] at ha'
  unfold Apart at h
  omega

theorem some_of_not_none {o : Option UInt8} (h : ¬ o.isNone = true) : o.isSome = true := by cases o <;> simp_all

theorem scratchRet_of_scratch {m : MachineData} {n : Nat} {a : BitVec 64} (h : scratch m n a) : scratchRet m n a := by
  unfold scratch InRange at h
  unfold scratchRet InRange
  omega

variable [Kraken.Labels] {rt : Runtime} {S Sc fsz rsz : Nat} {σ0 σ σ2 : RtState} {ro : List Blk}
  {m0 d d' d2 : MachineData} {bl came : List Blk} {W : BitVec 64 → Prop}

/-! ## The entry's memory -/

theorem Ctx.stack (C : Ctx rt S fsz rsz σ0 ro m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 ∧ fsz ≤ S ∧
      (base fsz m0).toNat = (rspOf m0).toNat - fsz :=
  have h := C.hS
  ⟨C.rtPre.1.1, C.rtPre.1.2.1, h, toNat_sub_of_le (h.trans C.rtPre.1.1)⟩

/-- A byte of the call's stack: data memory, none that the runtime may hand out, none of its GOT slots. -/
theorem Ctx.stack_byte (C : Ctx rt S fsz rsz σ0 ro m0) {a : BitVec 64} (ha : scratchRet m0 S a) :
    (m0.dmem.get? a).isSome ∧ ¬ Src σ0 m0 a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := by
  have hm := stackOk_mapped C.rtPre.1 ha
  exact ⟨hm, fun h ↦ h.elim (C.rtPre.2.2.2.1 a ha) fun h ↦ not_isNone_of_isSome hm h, fun l hl i hi he ↦
    C.rtPre.2.2.2.2.2 l hl i hi (he ▸ ha)⟩

theorem Ctx.frame_scratch (C : Ctx rt S fsz rsz σ0 ro m0) {a : BitVec 64} (ha : InRange (base fsz m0) fsz a) :
    scratch m0 S a := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  rw [inRange_num h4 (by omega)] at ha
  rw [scratch_iff h1]
  omega

theorem Ctx.res (C : Ctx rt S fsz rsz σ0 ro m0) :
    OffStack m0 S (reg m0 .rdi) rsz ∧ (∀ i < rsz, ¬ σ0.own (reg m0 .rdi + BitVec.ofNat 64 i)) ∧
      GotApart (reg m0 .rdi) rsz := C.regs.1.1 (reg m0 .rdi, rsz) (List.mem_singleton_self _)

/-- A range off the stack has no byte of it. -/
theorem Ctx.off_stack (C : Ctx rt S fsz rsz σ0 ro m0) {a : BitVec 64} {n : Nat} (h : OffStack m0 S a n)
    {p : BitVec 64} (hp : InRange a n p) : ¬ scratchRet m0 S p := fun hs ↦ by
  obtain ⟨h1, h2, -⟩ := C.stack
  have h3 := (inRange_iff h.1).mp hp
  rw [scratchRet_iff h1 h2] at hs
  have h4 := h.2
  unfold Apart at h4
  rw [toNat_sub_of_le h1] at h4
  omega

/-- A byte of the result. -/
theorem Ctx.res_byte (C : Ctx rt S fsz rsz σ0 ro m0) {a : BitVec 64} (ha : InRange (reg m0 .rdi) rsz a) :
    (m0.dmem.get? a).isSome ∧ ¬ Src σ0 m0 a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a := by
  obtain ⟨-, ho, hg⟩ := C.res
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange ha
  have hm := C.map i hi
  exact ⟨hm, fun h ↦ h.elim (ho i hi) fun h ↦ not_isNone_of_isSome hm h, fun l hl j hj he ↦ hg l hl j hj (he ▸ ha)⟩

theorem Ctx.mine (C : Ctx rt S fsz rsz σ0 ro m0) {a : BitVec 64} (ha : Mine fsz rsz m0 a) :
    (m0.dmem.get? a).isSome ∧ ¬ Src σ0 m0 a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧
      Wr S rsz m0 a := by
  rcases ha with ha | ha
  · have hs := C.frame_scratch ha
    obtain ⟨h1, h2, h3⟩ := C.stack_byte (scratchRet_of_scratch hs)
    exact ⟨h1, h2, h3, .inl hs⟩
  · obtain ⟨h1, h2, h3⟩ := C.res_byte ha
    exact ⟨h1, h2, h3, .inr ha⟩

/-- **The read-only regions' bytes.** -/
theorem Ctx.rd (C : Ctx rt S fsz rsz σ0 ro m0) {r : Blk} (hr : r ∈ ro) {a : BitVec 64} (ha : InRange r.1 r.2 a) :
    Rd S rsz σ0 m0 a := by
  obtain ⟨h1, h2, -⟩ := C.regs.2.1 r hr
  have h3 := C.regs.2.2 r hr (reg m0 .rdi, rsz) (List.mem_singleton_self _)
  have h4 := C.off_stack h1 ha
  have h5 := apart_no_byte h1.1 C.res.1.1 h3 ha
  obtain ⟨i, hi, rfl⟩ := exists_of_inRange ha
  exact ⟨C.romap r hr i hi, h2 i hi, h4, h5⟩

theorem Ctx.nw (C : Ctx rt S fsz rsz σ0 ro m0) {r : Blk} (hr : r ∈ ro) : NoWrap r.1 r.2 := (C.regs.2.1 r hr).1.1

/-- **A GOT slot's bytes.** -/
theorem Ctx.rd_got (C : Ctx rt S fsz rsz σ0 ro m0) {l : Label} (hl : l ∈ runtimeSyms) :
    NoWrap (gotAddr l) 8 ∧ ∀ i < 8, Rd S rsz σ0 m0 (gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, -, -, ⟨hg, -⟩, hgo⟩ := C.rtPre
  obtain ⟨⟨hm, -⟩, hnw, ho⟩ := hg l hl
  exact ⟨hnw, fun i hi ↦ ⟨hm i hi, ho i hi, hgo l hl i hi, C.res.2.2 l hl i hi⟩⟩

theorem Rd.not_src {a : BitVec 64} (h : Rd S rsz σ0 m0 a) : ¬ Src σ0 m0 a :=
  fun h' ↦ h'.elim h.2.1 (not_isNone_of_isSome h.1)

/-! ## The state -/

/-- A byte that the runtime owns now is one that it may hand out. -/
theorem Held.own (H : Held rt S rsz σ0 m0 bl σ d) {a : BitVec 64} (h : σ.own a) : Src σ0 m0 a := by
  rcases H.frame.2.2.2.2.1 a h with h | h | h
  · exact .inl h
  · exact .inr h
  · exact h.elim

theorem Held.none_now (H : Held rt S rsz σ0 m0 bl σ d) {a : BitVec 64} (h : (d.dmem.get? a).isNone = true) :
    Src σ0 m0 a := (H.frame.none_at h).imp_left fun h ↦ h.elim id False.elim

/-- A byte that the runtime may not hand out stays data memory. -/
theorem Held.kept (H : Held rt S rsz σ0 m0 bl σ d) {a : BitVec 64} (h : ¬ Src σ0 m0 a) :
    (d.dmem.get? a).isSome = true := some_of_not_none fun hn ↦ h (H.none_now hn)

/-- **A read-only byte keeps the entry's value.** -/
theorem Held.same (H : Held rt S rsz σ0 m0 bl σ d) {a : BitVec 64} (h : Rd S rsz σ0 m0 a) :
    d.dmem.get? a = m0.dmem.get? a :=
  H.frame.get_eq h.2.1 (fun h' ↦ h'.elim (fun h' ↦ h.2.2.1 (scratchRet_of_scratch h')) h.2.2.2) id h.1

theorem Held.apart (H : Held rt S rsz σ0 m0 bl σ d) : LiveApart σ d.dmem := H.frame.2.2.1

theorem Held.got (H : Held rt S rsz σ0 m0 bl σ d) : GotSlots σ d.dmem := H.frame.2.2.2.2.2.1

theorem Held.block (H : Held rt S rsz σ0 m0 bl σ d) {b : Blk} (hb : b ∈ bl) : b ∈ σ.live :=
  H.live ▸ List.mem_append_left _ hb

/-- A block is data memory, and does not wrap. -/
theorem Held.block_map (H : Held rt S rsz σ0 m0 bl σ d) {b : Blk} (hb : b ∈ bl) :
    Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 :=
  ⟨(H.apart.2.2 b (H.block hb)).1, (H.apart.2.2 b (H.block hb)).2.1⟩

/-- A byte of the function's blocks: data memory, not the runtime's, none of its GOT slots. -/
theorem Held.block_byte (H : Held rt S rsz σ0 m0 bl σ d) {a : BitVec 64} (ha : InRegions bl a) :
    (d.dmem.get? a).isSome ∧ ¬ σ.own a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧
      Src σ0 m0 a := by
  obtain ⟨b, hb, hba⟩ := ha
  have hl := H.block hb
  refine ⟨?_, ?_, fun l hl' i hi he ↦ H.got.2.1 b hl l hl' i hi (he ▸ hba), H.new b hb a hba⟩
  · obtain ⟨i, hi, rfl⟩ := exists_of_inRange hba
    exact (H.apart.2.2 b hl).1 i hi
  · obtain ⟨i, hi, rfl⟩ := exists_of_inRange hba
    exact H.apart.1 b hl i hi

/-- **Two blocks share no byte.** -/
theorem Held.blocks_apart {b b' : Blk} {l1 l2 : List Blk} (H : Held rt S rsz σ0 m0 (b :: (l1 ++ b' :: l2)) σ d) :
    Apart b.1 b.2 b'.1 b'.2 := by
  have h := H.apart.2.1
  unfold LiveDisjoint at h
  rw [H.live, List.cons_append, List.pairwise_cons] at h
  exact h.1 b' (by simp)

/-- **The entry**: no block. -/
theorem Ctx.held (C : Ctx rt S fsz rsz σ0 ro m0) : Held rt S rsz σ0 m0 [] σ0 m0 :=
  ⟨C.df, fun _ _ h ↦ h, .refl C.rtPre, rfl, fun _ h ↦ nomatch h⟩

/-- **Across the function's own writes `W`**, in the frame, the result and its blocks. -/
theorem Held.leaf (H : Held rt S rsz σ0 m0 bl σ d) (C : Ctx rt S fsz rsz σ0 ro m0)
    (hk : Kept d.dmem d'.dmem) (hw : SameOutside d.dmem d'.dmem W) (hdf : d'.df = d.df)
    (hW : ∀ a, W a → Mine fsz rsz m0 a ∨ InRegions bl a) : Held rt S rsz σ0 m0 bl σ d' := by
  have hb : ∀ a, W a → (d.dmem.get? a).isSome ∧ ¬ σ.own a ∧
      (∀ l ∈ runtimeSyms, ∀ i < 8, gotAddr l + BitVec.ofNat 64 i ≠ a) ∧ (Wr S rsz m0 a ∨ Src σ0 m0 a) :=
    fun a ha ↦ by
    rcases hW a ha with h | h
    · obtain ⟨-, h2, h3, h4⟩ := C.mine h
      exact ⟨H.kept h2, fun ho ↦ h2 (H.own ho), h3, .inl h4⟩
    · obtain ⟨h1, h2, h3, h4⟩ := H.block_byte h
      exact ⟨h1, h2, h3, .inr h4⟩
  have hf := H.frame.ext hk hw (fun p hp ↦ (hb p hp).2.1) fun l hl i hi h ↦ (hb _ h).2.2.1 l hl i hi rfl
  refine ⟨hdf.trans H.df, H.hole.trans (HoleKept.of_sameOutside hw fun a ha ↦ (hb a ha).1),
    ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1.mono fun a h ↦ ?_, hf.2.2.2.2⟩, H.live, H.new⟩
  rcases h with h | (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact (hb a h).2.2.2.elim (fun h ↦ .inr (.inl h)) fun h ↦ h.elim .inl fun h ↦ .inr (.inr (.inr h))
  · exact h.elim
  · exact .inr (.inr (.inr h))

/-! ## Calls -/

/-- A byte of the stack that a callee entered at the frame's base may use is one of the call's stack. -/
theorem Ctx.callee_stack (C : Ctx rt S fsz rsz σ0 ro m0) (hr : rspOf d = base fsz m0) (hSc : Sc + fsz ≤ S)
    (hf : 8 ≤ fsz) {a : BitVec 64} (ha : scratchRet d Sc a) : scratchRet m0 S a := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  rw [scratchRet_iff (by rw [hr, h4]; omega) (by rw [hr, h4]; omega), hr, h4] at ha
  rw [scratchRet_iff h1 h2]
  omega

theorem Ctx.callee_out (C : Ctx rt S fsz rsz σ0 ro m0) (hr : rspOf d = base fsz m0) (hSc : Sc + fsz ≤ S)
    {a : BitVec 64} (ha : scratch d Sc a) : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - fsz) a := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  rw [scratch_iff (by rw [hr, h4]; omega), hr, h4] at ha
  rw [inRange_num (toNat_sub_of_le h1) (by omega)]
  omega

/-- **The runtime's precondition at a call**, RSP at the frame's base. -/
theorem Held.rtPre (H : Held rt S rsz σ0 m0 bl σ d) (C : Ctx rt S fsz rsz σ0 ro m0) (hr : rspOf d = base fsz m0)
    (hSc : Sc + fsz ≤ S) (hf : 8 ≤ fsz) : RtPre rt Sc σ d := by
  obtain ⟨h1, h2, h3, h4⟩ := C.stack
  have hin : ∀ {a}, scratchRet d Sc a → ¬ Src σ0 m0 a := fun ha ↦
    (C.stack_byte (C.callee_stack hr hSc hf ha)).2.1
  have hle : Sc ≤ (rspOf d).toNat := by rw [hr, h4]; omega
  refine ⟨⟨hle, by rw [hr, h4]; omega, fun i hi ↦ H.kept (hin ?_)⟩, H.frame.2.1, H.apart,
    fun p hp ho ↦ hin hp (H.own ho), H.got, fun l hl i hi hp ↦
      C.rtPre.2.2.2.2.2 l hl i hi (C.callee_stack hr hSc hf hp)⟩
  exact inRange_base hi

/-- **Across a call.** -/
theorem Held.call {m1 : MachineData} (H : Held rt S rsz σ0 m0 bl σ m1) (C : Ctx rt S fsz rsz σ0 ro m0)
    (hr : rspOf m1 = base fsz m0) (hSc : Sc + fsz ≤ S) (hf : 8 ≤ fsz) (E : Eff rt Sc σ σ2 came m1 d2) :
    Held rt S rsz σ0 m0 (came ++ bl) σ2 d2 ∧ ∀ a, InRegions bl a → d2.dmem.get? a = m1.dmem.get? a := by
  have hfr := H.frame.trans E.frame
  refine ⟨⟨E.df, H.hole.trans E.hole, hfr.mono (fun a h ↦ h.elim id fun h ↦ .inl ?_) fun a h ↦ h.elim id id,
    by rw [E.live, H.live, List.append_assoc], fun b hb a ha ↦ ?_⟩, fun a ha ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := C.stack
    rw [scratch_iff (by rw [hr, h4]; omega), hr, h4] at h
    rw [scratch_iff h1]
    omega
  · rcases List.mem_append.mp hb with hb | hb
    · exact (E.new b hb a ha).elim H.own H.none_now
    · exact H.new b hb a ha
  · obtain ⟨h1, h2, -, h4⟩ := H.block_byte ha
    exact E.frame.get_eq h2 (fun h ↦
      (C.stack_byte (C.callee_stack hr hSc hf (scratchRet_of_scratch h))).2.1 h4) id h1

/-- **`malloc`'s run as an `Eff`**: its block is null or new. -/
theorem eff_malloc {m1 : MachineData} {sz : Nat}
    (h : Allocated rt Sc σ σ2 m1 d2 (reg d2 .rax) sz (MallocAligned sz) Host.refuses) (hdf : d2.df = false) :
    Eff rt Sc σ σ2 (if reg d2 .rax = 0 then [] else [(reg d2 .rax, sz)]) m1 d2 := by
  obtain ⟨hpost, hres, hhole⟩ := h
  refine ⟨Frame.of_post hpost, hpost.1.1, hdf, hhole, ?_, fun b hb a ha ↦ ?_⟩
  · rcases hres with ⟨h0, hl⟩ | ⟨h0, -, -, hl⟩
    · rw [ite_eq_left h0, hl]; rfl
    · rw [ite_eq_right h0, hl]; rfl
  · rcases hres with ⟨h0, -⟩ | ⟨h0, hh, -⟩
    · rw [ite_eq_left h0] at hb; cases hb
    · rw [ite_eq_right h0, List.mem_singleton] at hb
      subst hb
      obtain ⟨i, hi, rfl⟩ := exists_of_inRange ha
      exact (hh.2.2 i hi).1.imp_right fun h ↦ h.resolve_right id

/-! ## The return -/

/-- **The runtime at the return**: the function's `RtPost`, the result what it wrote. -/
theorem Held.post (H : Held rt S rsz σ0 m0 bl σ d) (hs : ∀ r, calleeSaved r = true → d.regs.get64 r = m0.regs.get64 r) :
    RtPost rt S σ0 σ (InRange (reg m0 .rdi) rsz) m0 d ∧ NoGift σ0 σ m0 := by
  obtain ⟨hk, hinv, hla, hso, ho, hg, ht⟩ := H.frame
  refine ⟨⟨⟨hs, hk⟩, hinv, hla, hso.mono fun a h ↦ ?_, fun a h ↦ (ho a h).imp_right fun h ↦ .inl (h.resolve_right id),
    hg, ht⟩, fun a h ↦ (ho a h).imp_right fun h ↦ h.resolve_right id⟩
  rcases h with h | (h | h) | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact h.elim
  · exact .inr (.inr (.inr h))

/-- **A block of the result is fresh.** -/
theorem Held.fresh (H : Held rt S rsz σ0 m0 bl σ d) (C : Ctx rt S fsz rsz σ0 ro m0) {p : BitVec 64} {n : Nat}
    (hb : (p, n) ∈ bl) (hn : 0 < n) : Fresh S σ0 σ m0 d p n := by
  have hm := H.block hb
  refine ⟨⟨(H.apart.2.2 _ hm).1, (H.apart.2.2 _ hm).2.1, fun i hi ↦ ?_⟩, hm, fun h ↦ ?_⟩
  · have hs := H.new _ hb _ (inRange_base hi)
    exact ⟨hs.imp_right .inl, H.apart.1 _ hm i hi, fun h ↦ (C.stack_byte h).2.1 hs⟩
  · have hd := H.apart.2.1
    unfold LiveDisjoint at hd
    rw [H.live, List.pairwise_append] at hd
    have := hd.2.2 _ hb _ h
    unfold Apart at this
    omega

end

#guard_axioms Held.leaf
#guard_axioms Held.call
#guard_axioms Held.post
#guard_axioms Held.fresh

end ProverAsm.Bus.X64.Sret
