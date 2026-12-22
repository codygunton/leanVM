module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Cuts
public import ProverAsm.Bus.X64.LayoutTables.DropForm.Tree
public import ProverAsm.Bus.X64.LayoutTables.ContractFlushes
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Entry

/-!
# `drop_glue::<Form>`: the memory its cuts share

The frame is 128 bytes below the return address (three pushes, 96 bytes of locals, a callee's
return slot), from `base m0`: the iterator at `itA m0` (8 up), the result at `outA m0` (80 up). The
function's outer memory `Out` is the runtime's memory at the entry, the stack below the frame and
the tree's blocks `bs` (`formBlocks t`): `dying_next` and `free` take them back. Along the function
the runtime is at some `σ` after the blocks `F` were freed and the blocks not freed are as at the
entry (`DyingNext.Mem`, shared with `dying_next`'s proof).

- `Ctx`: the precondition's facts, `Ctx.of_pre`.
- `frame_facts`: a byte of the frame is the function's own.
- `callee_out`, `callee_rtPre`: a callee entered at the frame's base.
- `mem_leaf`: a leaf's writes in the frame keep `Mem`.
- `free_pre`, `mem_free`: `free` of a block of `bs` not yet freed.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Layout.Verifier (FormRs)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (InBlocks RtI Keep Mem Front count mem_foldl_erase
  apart_of_mem inRange_off inRange_nat)

set_option Elab.async false

/-! ## The tree's state -/

/-- The tree's entry count (`0` for an empty map). -/
def cnt : Option Node → Nat
  | none => 0
  | some n => count n

/-- The iterator after `k` entries: the lazy root first, a taken front for an empty map. -/
def frAt (t : Option Node) (h k : Nat) : Front :=
  match t with
  | none => .taken
  | some n => if k = 0 then .root n h else .edge n h k

/-- The blocks of the keys from entry `k` on. -/
def keysOf : Option Node → Nat → List (BitVec 64 × Nat)
  | none, _ => []
  | some n, k => keysFrom n k

/-! ## Memory -/

/-- The frame's base, 128 bytes below the entry's RSP. -/
abbrev base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 128

/-- The iterator, 8 bytes above the frame's base. -/
abbrev itA (m0 : MachineData) : BitVec 64 := base m0 + BitVec.ofNat 64 8

/-- The result, 80 bytes above the frame's base. -/
abbrev outA (m0 : MachineData) : BitVec 64 := base m0 + BitVec.ofNat 64 80

/-- The function's outer memory: the runtime's at the entry, the stack below the frame, the tree's
blocks. -/
def Out (σ0 : RtState) (S : Nat) (m0 : MachineData) (bs : List (BitVec 64 × Nat))
    (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 128) a ∨ InBlocks bs a

/-- **The precondition's facts**: the runtime with `S ≥ 128` bytes of stack, the direction flag
clear; each tree block live, data memory, not wrapping, not at `0`, of some bytes, none of them the
runtime's, apart from the GOT slots and the stack; the blocks pairwise apart; the form not wrapping,
apart from the stack and the blocks, none of it the runtime's. -/
structure Ctx [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (bs : List (BitVec 64 × Nat))
    (m0 : MachineData) : Prop where
  pre : RtPre rt S σ0 m0
  df : m0.df = false
  S128 : 128 ≤ S
  blk : ∀ b ∈ bs, b ∈ σ0.live ∧ Mapped m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ 0 < b.2 ∧
    (∀ i < b.2, ¬σ0.own (b.1 + BitVec.ofNat 64 i)) ∧ GotApart b.1 b.2 ∧
    Apart b.1 b.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8)
  pw : bs.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2
  form : NoWrap (reg m0 .rdi) 24 ∧ Apart (reg m0 .rdi) 24 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ b ∈ bs, Apart (reg m0 .rdi) 24 b.1 b.2) ∧ ∀ i < 24, ¬σ0.own (reg m0 .rdi + BitVec.ofNat 64 i)

/-- A tree's blocks are of some bytes. -/
theorem formBlocks_pos : ∀ (t : Option Node), ∀ b ∈ formBlocks t, 0 < b.2
  | none, b, hb => by cases hb
  | some n, b, hb => by
    rcases List.mem_append.mp ((blocks_perm n).subset hb) with h | h
    · have := LayoutOf.DyingNext.nodeBlocks_pos n b h; omega
    · unfold keysFrom at h
      obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp h
      unfold Buf.block at hx
      split at hx
      · cases hx
      · rw [List.mem_singleton] at hx; subst hx; dsimp only; omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {bs : List (BitVec 64 × Nat)}
  {m0 : MachineData}

/-- **The precondition's facts.** -/
theorem Ctx.of_pre {f : FormRs} {t : Option Node} (hpre : DropFormPre rt S σ0 f t m0) (hS : 128 ≤ S) :
    Ctx rt S σ0 (formBlocks t) m0 := by
  obtain ⟨hrt, hdf, -, hlive, ⟨hnw, hpw⟩, hno⟩ := hpre
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hpw hnw
  obtain ⟨⟨hfS, hfb⟩, hSb, hpw⟩ := hpw
  simp only [Statement.TranscriptTier.stackRegion] at hfS hSb
  refine ⟨hrt, hdf, hS, fun b hb => ?_, hpw, ⟨hnw.1, hfS, hfb, fun i hi => hno _ ⟨(reg m0 .rdi, 24), List.mem_singleton_self _, ?_⟩⟩⟩
  · obtain ⟨hl, hm, hn⟩ := hlive b hb
    obtain ⟨-, -, hm'⟩ := hrt.2.2.1.2.2 b hl
    have hap := hSb b hb
    refine ⟨hl, hm, hn, hm', formBlocks_pos t b hb, hrt.2.2.1.1 b hl, hrt.2.2.2.2.1.2 b hl, ?_⟩
    unfold Apart at hap ⊢; omega
  · exact inRange_off hi (by show 24 < 2 ^ 64; decide)

variable (C : Ctx rt S σ0 bs m0)
include C

theorem Ctx.T : S ≤ (rspOf m0).toNat := C.pre.1.1
theorem Ctx.top : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := C.pre.1.2.1
theorem Ctx.stk : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := rsp_sub C.T
theorem Ctx.base_toNat : (base m0).toNat = (rspOf m0).toNat - 128 := rsp_sub (by have := C.T; have := C.S128; omega)

theorem Ctx.it_toNat : (itA m0).toNat = (rspOf m0).toNat - 120 := by
  have := C.T; have := C.S128; rw [toNat_add_ofNat _ _ (by rw [C.base_toNat]; have := C.top; omega), C.base_toNat]
  omega

theorem Ctx.out_toNat : (outA m0).toNat = (rspOf m0).toNat - 48 := by
  have := C.T; have := C.S128; rw [toNat_add_ofNat _ _ (by rw [C.base_toNat]; have := C.top; omega), C.base_toNat]
  omega

/-- A tree block's facts. -/
theorem Ctx.blk_lt {b : BitVec 64 × Nat} (hb : b ∈ bs) : b.2 < 2 ^ 64 := by
  obtain ⟨-, -, hnw, h0, -⟩ := C.blk b hb
  unfold NoWrap at hnw
  have : b.1.toNat ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by simpa using h))
  omega

/-- **A byte of the frame**: data memory at the entry, not the runtime's, in no tree block and no
GOT slot, not outer memory. -/
theorem frame_facts {a : BitVec 64} (h1 : (rspOf m0).toNat - 128 ≤ a.toNat)
    (h2 : a.toNat < (rspOf m0).toNat + 8) :
    (m0.dmem.get? a).isSome ∧ ¬σ0.own a ∧ ¬InBlocks bs a ∧
      (∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) ∧ ¬Out σ0 S m0 bs a := by
  have hT := C.T; have hS := C.S128; have htop := C.top
  have hsub := C.stk
  have hS' : (rspOf m0 - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64 := by rw [hsub]; omega
  have hsr : scratchRet m0 S a := by
    unfold scratchRet; rw [inRange_iff hS', hsub]; omega
  have hblk : ¬InBlocks bs a := fun ⟨b, hb, hin⟩ => by
    obtain ⟨-, -, hnw, -, -, -, -, hap⟩ := C.blk b hb
    have := inRange_nat hnw hin
    unfold Apart at hap; rw [hsub] at hap; omega
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
    (by rw [hsub]; omega) (by rw [hsub]; omega)
  refine ⟨C.pre.1.2.2 i hi, C.pre.2.2.2.1 _ hsr, hblk,
    fun l hl j hj he => C.pre.2.2.2.2.2 l hl j hj (he ▸ hsr), fun ho => ?_⟩
  rcases ho with ho | ho | ho
  · exact C.pre.2.2.2.1 _ hsr ho
  · have hx : (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - S + i := by
      rw [toNat_add_ofNat _ _ (by rw [hsub]; omega), hsub]
    rw [inRange_iff (by rw [hsub]; omega), hsub, hx] at ho
    omega
  · exact hblk ho

/-- The runtime at `σ` after `F` was freed owns no byte of the frame. -/
theorem frame_not_own {F : List (BitVec 64 × Nat)} (hF : ∀ f ∈ F, f ∈ bs) {σ : RtState}
    {d : MachineData} (hrt : RtI rt σ0 m0 F σ d) {a : BitVec 64} (h1 : (rspOf m0).toNat - 128 ≤ a.toNat)
    (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a := fun ho => by
  obtain ⟨hm, hn, hb, -, -⟩ := frame_facts C h1 h2
  rcases hrt.2.1 a ho with h | h | ⟨f, hf, hin⟩
  · exact hn h
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact hb ⟨f, hF f hf, hin⟩

/-- A block of `bs` not freed: none of its bytes the runtime's at `σ`, in no freed block. -/
theorem blk_not_own {F : List (BitVec 64 × Nat)} (hF : ∀ f ∈ F, f ∈ bs) {σ : RtState}
    {d : MachineData} (hrt : RtI rt σ0 m0 F σ d) {b : BitVec 64 × Nat} (hb : b ∈ bs) (hbF : b ∉ F)
    {i : Nat} (hi : i < b.2) : ¬σ.own (b.1 + BitVec.ofNat 64 i) ∧ ¬InBlocks F (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨-, hmap, hnw, -, -, hown, -⟩ := C.blk b hb
  have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_off hi (C.blk_lt hb)
  have hyn := inRange_nat hnw hin
  have hF' : ¬InBlocks F (b.1 + BitVec.ofNat 64 i) := fun ⟨f, hf, hinf⟩ => by
    have hfb : f ≠ b := fun he => hbF (he ▸ hf)
    have hap := apart_of_mem C.pw (hF f hf) hb hfb
    obtain ⟨-, -, hnwf, -⟩ := C.blk f (hF f hf)
    have := inRange_nat hnwf hinf
    unfold Apart at hap; omega
  refine ⟨fun ho => ?_, hF'⟩
  rcases hrt.2.1 _ ho with h | h | h
  · exact hown i hi h
  · have := hmap i hi; unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact hF' h

/-! ## A callee's stack -/

variable {Sr : Nat} (hSr : Sr + 128 ≤ S) {d : MachineData} (hd : rspOf d = base m0)
include hSr hd

/-- A callee's stack, entered at the frame's base with `Sr` bytes, is the function's, below the
frame's locals. -/
theorem callee_stack {a : BitVec 64} (ha : scratchRet d Sr a) :
    scratchRet m0 S a ∧ a.toNat < (rspOf m0).toNat - 120 := by
  have hT := C.T; have htop := C.top
  have h128 := C.base_toNat
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  have h3 : (base m0 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 128 - Sr :=
    by rw [rsp_sub (by rw [h128]; omega), h128]
  rw [inRange_iff (by omega), h3] at ha
  rw [inRange_iff (by rw [C.stk]; omega), C.stk]
  omega

/-- A callee's scratch stack: the function's outer memory, below the frame. -/
theorem callee_out {a : BitVec 64} (ha : scratch d Sr a) :
    Out σ0 S m0 bs a ∧ a.toNat < (rspOf m0).toNat - 128 ∧ scratchRet m0 S a := by
  have hT := C.T; have htop := C.top
  have h128 := C.base_toNat
  unfold scratch at ha
  rw [hd] at ha
  have h3 : (base m0 - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 128 - Sr :=
    by rw [rsp_sub (by rw [h128]; omega), h128]
  rw [inRange_iff (by omega), h3] at ha
  refine ⟨.inr (.inl ?_), by omega, ?_⟩
  · rw [inRange_iff (by rw [C.stk]; omega), C.stk]
    omega
  · unfold scratchRet
    rw [inRange_iff (by rw [C.stk]; omega), C.stk]
    omega

/-- **A callee's stack is there.** -/
theorem callee_stackOk (hk : Kept m0.dmem d.dmem) : StackOk d Sr := by
  have hT := C.T; have htop := C.top
  have h128 := C.base_toNat
  refine ⟨by rw [hd, h128]; omega, by rw [hd, h128]; omega, fun i hi => ?_⟩
  have := hk _ (C.pre.1.2.2 (S - 128 - Sr + i) (by omega))
  have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 128 - Sr + i) =
      rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    rw [hd, toNat_add_ofNat _ _ (by rw [C.stk]; omega), C.stk,
      toNat_add_ofNat _ _ (by rw [rsp_sub (by rw [h128]; omega), h128]; omega), rsp_sub (by rw [h128]; omega), h128]
    omega
  rwa [he] at this

/-- **A callee's runtime precondition**, at the frame's base, after the blocks `F` were freed. -/
theorem callee_rtPre {σ : RtState} {F : List (BitVec 64 × Nat)} (hk : Kept m0.dmem d.dmem)
    (hF : ∀ f ∈ F, f ∈ bs) (hrt : RtI rt σ0 m0 F σ d) : RtPre rt Sr σ d := by
  refine ⟨callee_stackOk C hSr hd hk, hrt.1.1, hrt.1.2.1, fun a ha ho => ?_, hrt.1.2.2,
    fun l hl i hi h => C.pre.2.2.2.2.2 l hl i hi (callee_stack C hSr hd h).1⟩
  obtain ⟨hs, -⟩ := callee_stack C hSr hd ha
  have hsr := hs
  have hT := C.T; have htop := C.top
  unfold scratchRet at hs
  rw [inRange_iff (by rw [C.stk]; omega), C.stk] at hs
  rcases hrt.2.1 _ ho with h | h | ⟨b, hb, hin⟩
  · exact C.pre.2.2.2.1 _ hsr h
  · obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
      (by rw [C.stk]; omega) (by rw [C.stk]; omega)
    have hm := C.pre.1.2.2 i hi
    unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · obtain ⟨-, -, hnw, -, -, -, -, hap⟩ := C.blk b (hF b hb)
    have := inRange_nat hnw hin
    unfold Apart at hap
    rw [C.stk] at hap
    omega

/-! ## `free` of a tree block -/

/-- **`free`'s precondition** for a block of `bs` not yet freed. -/
theorem free_pre {σ : RtState} {F : List (BitVec 64 × Nat)} (hk : Kept m0.dmem d.dmem)
    (hF : ∀ f ∈ F, f ∈ bs) (hrt : RtI rt σ0 m0 F σ d) (hkeep : Keep m0 bs F d)
    {x : BitVec 64 × Nat} (hx : x ∈ bs) (hxF : x ∉ F) (hrdi : reg d .rdi = x.1) (hdf : d.df = false) :
    FreePre rt Sr σ x.2 d ∧ d.df = false := by
  obtain ⟨hl, hmap, hnw, -⟩ := C.blk x hx
  refine ⟨⟨callee_rtPre C hSr hd hk hF hrt, .inr ⟨?_, fun i hi => ?_, by rw [hrdi]; exact hnw⟩⟩, hdf⟩
  · rw [hrdi, hrt.2.2]
    exact mem_foldl_erase hl hxF
  · rw [hrdi, hkeep x hx hxF i hi]; exact hmap i hi

/-- **After `free` of a block of `bs`**: the memory with it freed. -/
theorem mem_free {σ : RtState} {F : List (BitVec 64 × Nat)} {d' : MachineData}
    (hk : Kept m0.dmem d.dmem) (hF : ∀ f ∈ F, f ∈ bs) (hrt : RtI rt σ0 m0 F σ d)
    (hkeep : Keep m0 bs F d) {x : BitVec 64 × Nat} (hx : x ∈ bs)
    (hrdi : reg d .rdi = x.1) (hpost : FreePost rt Sr σ x.2 d d') (hdf : d'.df = false) :
    Mem rt σ0 m0 bs (F ++ [x]) d' ∧ ∃ σ', RtPost rt Sr σ σ' (InRange x.1 x.2) d d' := by
  obtain ⟨-, -, -, hx0, -⟩ := C.blk x hx
  obtain ⟨σ', hcase⟩ := hpost
  rw [hrdi] at hcase
  obtain ⟨-, hrp, hlive⟩ := hcase.resolve_left fun h => hx0 h.1
  refine ⟨⟨hdf, ⟨σ', ⟨hrp.2.1, hrp.2.2.1, hrp.2.2.2.2.2⟩, fun a ha => ?_, ?_⟩, fun b hb hbF i hi => ?_⟩,
    σ', hrp⟩
  · rcases hrp.2.2.2.2.1 a ha with h | h | h
    · rcases hrt.2.1 a h with h | h | ⟨f, hf, hin⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨f, List.mem_append_left _ hf, hin⟩)
    · exact .inr (.inl (LayoutTables.unm_of_kept hk h))
    · exact .inr (.inr ⟨x, by simp, h⟩)
  · rw [hlive, hrt.2.2, List.foldl_append]; rfl
  · have hbF' : b ∉ F := fun h => hbF (List.mem_append_left _ h)
    have hbx : b ≠ x := fun h => hbF (by simp [h])
    obtain ⟨-, hmapb, hnwb, -, -, -, -, hapS⟩ := C.blk b hb
    have hin : InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := inRange_off hi (C.blk_lt hb)
    have hbn := inRange_nat hnwb hin
    obtain ⟨hno, -⟩ := blk_not_own C hF hrt hb hbF' hi
    rw [← hkeep b hb hbF' i hi]
    refine hrp.2.2.2.1 _ fun h => ?_
    have hT := C.T; have htop := C.top
    rcases h with h | h | h | h
    · exact hno h
    · have hs := (callee_out C hSr hd h).2.2
      unfold scratchRet at hs
      rw [inRange_iff (by rw [C.stk]; omega), C.stk] at hs
      unfold Apart at hapS
      rw [C.stk] at hapS
      omega
    · have hap := apart_of_mem C.pw hb hx hbx
      obtain ⟨-, -, hnwx, -⟩ := C.blk x hx
      have := inRange_nat hnwx h
      unfold Apart at hap; omega
    · have := hk _ (hmapb i hi)
      rw [Option.isNone_iff_eq_none.mp h] at this; cases this

end

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
