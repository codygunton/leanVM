module

public import ProverX64V3Clmul.Shim.ExecuteWithCuts
public import ProverX64V3Clmul.Shim.CpuProve
public import ProverAsm.Contract.Prove.ExecuteOnceShared
import ProverAsm.Heavy

/-!
# `execute_with`: its memory, and the state between its calls

For `execute_with_spec` (`Shim/ExecuteWith.lean`).

- `In`: the precondition's facts, by name;
- `Src`: a byte that the runtime may come to own or hand out in the call (`Source`): the runtime's, not data memory, or
in a block of the shared memory that the call may free (`Fr`);
- `Wr`: what the calls may write of the shared memory; `Rl`: what they may release;
- `Out`: the function's outer memory: the runtime's, the callees' stack, `Wr`;
- `Ent`: a byte of the function's own;
- `Fix`: a byte that neither the function nor its callees write;
- `Now`: the state between the calls, all from the entry; `Now.walk`: across the function's own writes.
-/

namespace ProverX64V3Clmul.Shim.ExecuteWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat wfro_of)
open ProverX64V3Clmul.Shim.CpuProve (stack_ok word_toNat wordOf_at fieldOf_zero)

set_option linter.unusedSectionVars false

@[expose] public section

/-! ## The function's memory -/

/-- The frame's base, the callees' RSP at their entry. -/
def base (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 frameSize

/-- The caller's objects: the result, the program, the public input, the `Vec`. -/
abbrev objs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48), (reg m0 .r9, 24)]

section
variable [Kraken.Labels] (V : ExecVocab) (H0 : BitVec 64 → Prop) (σ0 : RtState)

/-- The blocks of the shared memory that the call may free. -/
abbrev Fr (m0 : MachineData) : HeapBlock → Prop := V.frees σ0 m0.dmem H0

/-- A byte that the runtime may come to own or hand out in the call. -/
abbrev Src (m0 : MachineData) (a : BitVec 64) : Prop := Source σ0 m0 (Fr V H0 σ0 m0) a

/-- What the calls may write of the shared memory. -/
def Wr (m0 : MachineData) (a : BitVec 64) : Prop :=
  V.writes σ0 m0.dmem H0 a ∨ ∃ b, Fr V H0 σ0 m0 b ∧ InRange b.1 b.2 a

/-- What the calls may release. -/
def Rl (m0 : MachineData) (a : BitVec 64) : Prop := σ0.own a ∨ ∃ b, Fr V H0 σ0 m0 b ∧ InRange b.1 b.2 a

/-- The function's outer memory. -/
def Out (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a ∨ Wr V H0 σ0 m0 a

/-- A byte the function owns at the entry: data memory, not outer memory. -/
def Ent (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop := (m0.dmem.get? a).isSome ∧ ¬ Out V H0 σ0 S m0 a

/-- **A byte neither the function nor its callees write**, the result's aside. -/
def Fix (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (m0.dmem.get? a).isSome ∧ ¬ σ0.own a ∧ ¬ scratchRet m0 S a ∧ ¬ InRange (reg m0 .r9) 24 a ∧ ¬ Wr V H0 σ0 m0 a

end

/-- No heap memory is dirty. -/
abbrev NoH : (Nat → BitVec 64) → BitVec 64 → Prop := fun _ _ ↦ False

/-- The regions of every cut: the frame, the result, the `Vec`. -/
def frameRs (m0 : MachineData) : List (BitVec 64 × Nat) :=
  [(base m0, frameSize + 8), (reg m0 .rdi, 296), (reg m0 .r9, 24)]

/-- The function's writable bytes: the frame below the return address, the result, the `Vec`. -/
def W0 (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (base m0) frameSize a ∨ InRange (reg m0 .rdi) 296 a ∨ InRange (reg m0 .r9) 24 a

/-- A byte of the call's stack or of a caller's object. -/
def Mine (S : Nat) (m0 : MachineData) (a : BitVec 64) : Prop := scratchRet m0 S a ∨ ∃ o ∈ objs m0, InRange o.1 o.2 a

/-- **The precondition's facts**, by name. -/
structure In [Host] (V : ExecVocab) (Z : BitVec 64 → Prop) (σz : RtState) (mz : MachineData) (PR : ProgramRepr)
    (rt : Runtime) (S : Nat) (σ0 : RtState) (H0 : BitVec 64 → Prop) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m0 : MachineData) : Prop where
  pre : ExecuteWithPre PR rt S σ0 x program bl m0
  shared : SharedAt V S σ0 H0 (objs m0) m0
  inputs : InputsOff PR H0 (InRange (reg m0 .r9) 24) S σ0 program bl m0
  seg : SegCall Z σz mz S [(reg m0 .rdi, 296), (reg m0 .r9, 24)] σ0 m0
  reads : SegReads Z σz mz [(reg m0 .rsi, 216), (reg m0 .r8, 48)]
  held : HeldIn Z σz mz σ0 H0
  notSrc : ∀ q, scratchRet m0 S q ∨ InRange (reg m0 .r9) 24 q → ¬ SrcByte σz mz q

section
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m0 : MachineData}

theorem In.rtp (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) : RtPre rt S σ0 m0 := H.pre.1

theorem In.objsOk (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) : CallerObjs σ0 m0 S (objs m0) :=
  H.pre.2.2.2.2.2.2.2.2.2.2.2.1

theorem In.vec (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) : VecApart bl m0 := H.pre.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- RSP at the entry, `8` off a multiple of 16. -/
theorem In.align (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) : (rspOf m0).toNat % 16 = 8 :=
  H.pre.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ## Membership in the regions' lists -/

theorem mem_objs_v (m0 : MachineData) : (reg m0 .r9, 24) ∈ objs m0 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))

theorem mem_objs_si (m0 : MachineData) : (reg m0 .rsi, 216) ∈ objs m0 := List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem mem_objs_r8 (m0 : MachineData) : (reg m0 .r8, 48) ∈ objs m0 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))

theorem mem_frameRs_res (m0 : MachineData) : (reg m0 .rdi, 296) ∈ frameRs m0 :=
  List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem mem_frameRs_v (m0 : MachineData) : (reg m0 .r9, 24) ∈ frameRs m0 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

/-! ## Where bytes come from -/

/-- A byte of a range that does not wrap. -/
theorem inRange_of {b : BitVec 64} {n i : Nat} (hi : i < n) : InRange b n (b + BitVec.ofNat 64 i) :=
  ProverAsm.Runtime.inRange_add hi

theorem some_of_not_unm {a : BitVec 64} (h : (m0.dmem.get? a).isSome) : ¬ Unm m0 a := fun hn ↦ by
  unfold Unm at hn
  rw [Option.isNone_iff_eq_none.mp hn] at h
  cases h

/-- A byte of a block that may be freed is held. -/
theorem In.freed (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {b : HeapBlock} (hb : Fr V H0 σ0 m0 b)
    {a : BitVec 64} (ha : InRange b.1 b.2 a) : HeldMem σ0 H0 a := frees_byte H.shared.1 hb ha

/-- What the calls write of the shared memory is held. -/
theorem In.wr (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {a : BitVec 64} (h : Wr V H0 σ0 m0 a) :
    HeldMem σ0 H0 a := h.elim (V.writes_held H.shared.1) fun ⟨_, hb, ha⟩ ↦ H.freed hb ha

/-- What the runtime may take is outer memory, or was not data memory. -/
theorem src_out {a : BitVec 64} (h : Src V H0 σ0 m0 a) : Out V H0 σ0 S m0 a ∨ Unm m0 a := by
  rcases h with h | h | ⟨b, hb, h⟩
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr (.inr (.inr ⟨b, hb, h⟩)))

theorem src_rl {a : BitVec 64} (h : Src V H0 σ0 m0 a) : Rl V H0 σ0 m0 a ∨ Unm m0 a := by
  rcases h with h | h | h
  · exact .inl (.inl h)
  · exact .inr h
  · exact .inl (.inr h)

theorem rl_src {a : BitVec 64} (h : Rl V H0 σ0 m0 a) : Src V H0 σ0 m0 a := h.imp_right .inr

/-- A source's byte is not the function's. -/
theorem not_ent {a : BitVec 64} (h : Out V H0 σ0 S m0 a ∨ Unm m0 a) (he : Ent V H0 σ0 S m0 a) : False :=
  h.elim he.2 (some_of_not_unm he.1)

/-- A byte that a run from the entry released, or that was no data memory, is a source. -/
theorem kept_none {d : DataMem} (hk : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem d) {a : BitVec 64}
    (h : (d.get? a).isNone) : Src V H0 σ0 m0 a := (hk.isNoneRt h).elim rl_src fun h ↦ .inr (.inl h)

/-- **A block live at the entry that may not be freed holds no source.** -/
theorem In.live_not_src (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {b : HeapBlock} (hb : b ∈ σ0.live)
    (hn : ¬ Fr V H0 σ0 m0 b) {i : Nat} (hi : i < b.2) : ¬ Src V H0 σ0 m0 (b.1 + BitVec.ofNat 64 i) := by
  have hla := H.rtp.2.2.1
  rintro (h | h | ⟨b', hb', h⟩)
  · exact hla.1 b hb i hi h
  · exact some_of_not_unm ((hla.2.2 b hb).1 i hi) h
  · have hl' := (V.frees_held H.shared.1 hb' (Nat.zero_lt_of_lt h)).1
    exact hn (liveApart_eq hla hb hl' (inRange_of hi) h ▸ hb')

/-- **A byte of the call's stack or of a caller's object**: data memory, none that the runtime may take, none of the
shared memory. -/
theorem In.mine (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {a : BitVec 64} (h : Mine S m0 a) :
    (m0.dmem.get? a).isSome ∧ ¬ Src V H0 σ0 m0 a ∧ ¬ HeldMem σ0 H0 a := by
  have hh : ¬ HeldMem σ0 H0 a := fun hb ↦ h.elim (H.shared.2 a hb).1 fun ⟨o, ho, hp⟩ ↦ (H.shared.2 a hb).2 o ho hp
  have hm : (m0.dmem.get? a).isSome ∧ ¬ σ0.own a := by
    rcases h with h | ⟨o, ho, hp⟩
    · obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rtp
      unfold scratchRet at h
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h
      exact stack_ok H.rtp (by omega) (by omega)
    · obtain ⟨i, hi, rfl⟩ := range_offset hp
      obtain ⟨h1, -, h2⟩ := H.objsOk o ho
      exact ⟨h1 i hi, (h2 i hi).1⟩
  refine ⟨hm.1, ?_, hh⟩
  rintro (hs | hs | ⟨b, hb', hs⟩)
  · exact hm.2 hs
  · exact some_of_not_unm hm.1 hs
  · exact hh (H.freed hb' hs)

/-- A source was the runtime's at `mz`, unmapped or in a live block there. -/
theorem In.src_seg (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {a : BitVec 64} (h : Src V H0 σ0 m0 a) :
    SrcByte σz mz a :=
  H.seg.1.src (h.imp_right (·.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, (V.frees_held H.shared.1 hb (Nat.zero_lt_of_lt h)).1, h⟩))

/-! ## Bytes that stay -/

/-- The program's 216 bytes and the public input. -/
theorem In.fix_obj (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {q : BitVec 64 × Nat}
    (hq : q ∈ [(reg m0 .rsi, 216), (reg m0 .r8, 48)]) {i : Nat} (hi : i < q.2) :
    Fix V H0 σ0 S m0 (q.1 + BitVec.ofNat 64 i) := by
  have hq' : q ∈ objs m0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    exact .inr (hq.imp id .inl)
  obtain ⟨hm, hnw, ho⟩ := H.objsOk q hq'
  obtain ⟨-, -, h3⟩ := H.mine (.inr ⟨q, hq', inRange_of hi⟩)
  exact ⟨hm i hi, (ho i hi).1, (ho i hi).2, fun hv ↦ Apart.not_inRange (H.vec.objs q (List.mem_cons_of_mem _ hq)) hnw
    (H.objsOk _ (mem_objs_v m0)).2.1 hi hv, fun h ↦ h3 (H.wr h)⟩

/-- A live block with no held byte, off the stack and the `Vec`. -/
theorem In.fix_live (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {b : HeapBlock} (hb : b ∈ σ0.live)
    (hm : ¬ Meets H0 b) {i : Nat} (hi : i < b.2) (hs : ¬ scratchRet m0 S (b.1 + BitVec.ofNat 64 i))
    (hv : ¬ InRange (reg m0 .r9) 24 (b.1 + BitVec.ofNat 64 i)) : Fix V H0 σ0 S m0 (b.1 + BitVec.ofNat 64 i) :=
  have hla := H.rtp.2.2.1
  ⟨(hla.2.2 b hb).1 i hi, hla.1 b hb i hi, hs, hv, fun h ↦ free_off hla hb hm (inRange_of hi) (H.wr h)⟩

/-- The program's blocks. -/
theorem In.fix_blk (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {b : HeapBlock} (hb : b ∈ bl) {i : Nat}
    (hi : i < b.2) : Fix V H0 σ0 S m0 (b.1 + BitVec.ofNat 64 i) :=
  H.fix_live (H.pre.2.2.2.1 b hb) (H.inputs.1 b hb) hi (H.pre.2.2.2.2.1 b hb i hi) (H.vec.blocks b hb i hi)

/-- A block that may be freed has no byte that stays. -/
theorem fr_not_blk (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {b : HeapBlock} (hb : b ∈ σ0.live)
    (hm : ¬ Meets H0 b) : ¬ Fr V H0 σ0 m0 b := fun h ↦
  hm (V.frees_held H.shared.1 h (H.rtp.2.2.1.2.2 b hb).2.2.2.2.1).2

/-! ## The frame -/

/-- The frame's base, in numbers. -/
theorem base_toNat (hS0 : frameSize ≤ (rspOf m0).toNat) :
    (base m0).toNat = (rspOf m0).toNat - frameSize := rsp_sub hS0

/-- A byte of the outer stack is on the call's stack. -/
theorem scratchRet_of_out (hS : frameSize ≤ S) {a : BitVec 64}
    (h : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a) : scratchRet m0 S a := by
  unfold scratchRet
  unfold InRange at h ⊢
  omega

/-- A frame byte is on the call's stack. -/
theorem scratchRet_frame (hrt : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {i : Nat}
    (hi : i < frameSize + 8) : scratchRet m0 S (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
  omega

/-- A byte of a range of the frame is on the call's stack. -/
theorem scratchRet_of_frame (hrt : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {o n : Nat}
    (hon : o + n ≤ frameSize + 8) {p : BitVec 64} (h : InRange (base m0 + BitVec.ofNat 64 o) n p) :
    scratchRet m0 S p := by
  obtain ⟨i, hi, rfl⟩ := range_offset h
  rw [addr_add]
  exact scratchRet_frame hrt hS (by omega)

/-- A range off the call's stack is apart from the frame. -/
theorem apart_frame (hrt : RtPre rt S σ0 m0) (hS : frameSize ≤ S) {b : BitVec 64} {n : Nat}
    (hn : 0 < n) (hoff : ∀ i < n, ¬scratchRet m0 S (b + BitVec.ofNat 64 i)) :
    Apart (base m0) (frameSize + 8) b n := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  by_contra h
  obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn h
  obtain ⟨j, hj, rfl⟩ := addr_of_range h3 h4
  apply hoff j hj
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- **A byte of the function's stack or objects is its own**, off the outer stack. -/
theorem ent_mine (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {a : BitVec 64} (h : Mine S m0 a)
    (hs : ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - frameSize) a) : Ent V H0 σ0 S m0 a := by
  obtain ⟨h1, h2, h3⟩ := H.mine h
  refine ⟨h1, ?_⟩
  rintro (h | h | h)
  · exact h2 (.inl h)
  · exact hs h
  · exact h3 (H.wr h)

/-- A frame byte is the function's. -/
theorem ent_frame (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : frameSize ≤ S) {i : Nat}
    (hi : i < frameSize + 8) : Ent V H0 σ0 S m0 (base m0 + BitVec.ofNat 64 i) := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rtp
  have hb := base_toNat (m0 := m0) (by omega)
  refine ent_mine H (.inl (scratchRet_frame H.rtp hS hi)) fun h ↦ ?_
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb] at h
  omega

/-- **A byte of a caller's object is the function's.** -/
theorem ent_obj (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : frameSize ≤ S) {q : BitVec 64 × Nat}
    (hq : q ∈ objs m0) {i : Nat} (hi : i < q.2) : Ent V H0 σ0 S m0 (q.1 + BitVec.ofNat 64 i) :=
  ent_mine H (.inr ⟨q, hq, inRange_of hi⟩) fun h ↦ ((H.objsOk q hq).2.2 i hi).2 (scratchRet_of_out hS h)

/-- **The regions of every cut**: not wrapping, the function's, pairwise apart. -/
theorem frame_facts (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : frameSize ≤ S) :
    (∀ q ∈ frameRs m0, NoWrap q.1 q.2 ∧ ∀ i < q.2, Ent V H0 σ0 S m0 (q.1 + BitVec.ofNat 64 i)) ∧
      (frameRs m0).Pairwise fun q q' ↦ Apart q.1 q.2 q'.1 q'.2 := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id H.rtp
  have hb := base_toNat (m0 := m0) (by omega)
  obtain ⟨-, hnwr, hor⟩ := H.objsOk (reg m0 .rdi, 296) (List.mem_cons_self ..)
  obtain ⟨-, hnwv, hov⟩ := H.objsOk (reg m0 .r9, 24) (mem_objs_v m0)
  refine ⟨?_, ?_⟩
  · simp only [frameRs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨by unfold NoWrap; omega, fun i hi ↦ ent_frame H hS hi⟩,
      ⟨hnwr, fun i hi ↦ ent_obj H hS (q := (reg m0 .rdi, 296)) (List.mem_cons_self ..) hi⟩,
      ⟨hnwv, fun i hi ↦ ent_obj H hS (q := (reg m0 .r9, 24)) (mem_objs_v m0) hi⟩⟩
  · simp only [frameRs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨apart_frame H.rtp hS (by decide) fun j hj ↦ (hor j hj).2,
        apart_frame H.rtp hS (by decide) fun j hj ↦ (hov j hj).2⟩, H.vec.objs _ (List.mem_cons_self ..)⟩

/-! ## The cuts' regions -/

section
variable {k : Nat}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 frameSize []

theorem g0_reg (r : Reg64) : g0 m0 r.idx = reg m0 r := by
  unfold g0
  rw [entryG_low (by cases r <;> decide)]
  exact fixedG_reg m0 frameSize r

theorem entry_regions (m0 : MachineData) : entry.regions (g0 m0) = frameRs m0 := by
  show [(g0 m0 17, frameSize + 8), (g0 m0 5, 296), (g0 m0 9, 24)] = _
  rw [g0, entryG_low (by decide), entryG_low (by decide), entryG_low (by decide)]
  show [(fixedG m0 frameSize 17, frameSize + 8), (fixedG m0 frameSize Reg64.rdi.idx, 296),
    (fixedG m0 frameSize Reg64.r9.idx, 24)] = _
  rw [fixedG_reg, fixedG_reg]
  rfl

/-- **The regions of a cut past the entry** are `frameRs`. -/
theorem mk_regions {i ret : Nat} {words : List Write} {O : BitVec 64 → Prop} {rel : Option (BitVec 64 → Prop)}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize O H (mk i words ret) P g st rel) :
    (mk i words ret).regions g = frameRs m0 := by
  have h17 : g 17 = base m0 := by unfold base; rw [← hA.fixed.base]; bv_omega
  show [(g 17, frameSize + 8), (g 5, 296), (g 9, 24)] = _
  rw [h17, show g 5 = reg m0 .rdi from hA.fixed.regs .rdi,
    show g 9 = reg m0 .r9 from hA.fixed.regs .r9]
  rfl

/-- The ranges a walk may write: the frame below the return address, the result, the `Vec`. -/
def okq (q : Nat × Nat × Nat) : Bool :=
  (q.1 == 0 && decide (q.2.2 ≤ frameSize)) || (q.1 == 1 && decide (q.2.2 ≤ 296)) ||
    (q.1 == 2 && decide (q.2.2 ≤ 24))

/-- A byte a walk wrote is the function's writable memory. -/
theorem inLim_w0 {env : Env} (he : env.regions = frameRs m0) {L : List (Nat × Nat × Nat)}
    (hL : L.all okq = true) {a : BitVec 64} (h : InLim env L a)
    (hnw : NoWrap (base m0) (frameSize + 8)) (hnwr : NoWrap (reg m0 .rdi) 296)
    (hnwv : NoWrap (reg m0 .r9) 24) : W0 m0 a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.mp hL q hq
  rw [he] at hb
  unfold NoWrap at hnw hnwr hnwv
  rcases q with ⟨_ | _ | _ | r, lo, hi⟩ <;> simp [okq] at hq' <;> simp [frameRs] at hb
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inl ?_
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr (.inl ?_)
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega
  · obtain ⟨rfl, rfl⟩ := hb
    refine .inr (.inr ?_)
    rw [inRange_iff (by omega)]
    simp only at h1 h2
    omega

/-- **The function's writable bytes are its own**: on its stack or an object's; none of a GOT slot's; bytes that the run
from `mz` may write. -/
theorem w0_facts (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) (hS : frameSize ≤ S) {a : BitVec 64} (h : W0 m0 a) :
    Mine S m0 a ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) ∧
      (scratch m0 S a ∨ InRange (reg m0 .rdi) 296 a ∨ InRange (reg m0 .r9) 24 a) ∧ HeapByte Z σz mz a := by
  obtain ⟨⟨hS0, hS1, -⟩, -, -, -, -, hgoff⟩ := id H.rtp
  have hb := base_toNat (m0 := m0) (by omega)
  rcases h with h | h | h
  · obtain ⟨i, hi, rfl⟩ := range_offset h
    have hs := scratchRet_frame H.rtp hS (i := i) (by omega)
    refine ⟨.inl hs, fun l hl j hj he ↦ hgoff l hl j hj (he ▸ hs), .inl ?_, H.seg.2 _ (.inl hs)⟩
    unfold scratch
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, toNat_add_ofNat _ _ (by omega), hb]
    omega
  · exact ⟨.inr ⟨_, List.mem_cons_self .., h⟩, fun l hl j hj he ↦
        H.vec.got _ (List.mem_cons_self ..) l hl j hj (he ▸ h),
      .inr (.inl h), H.seg.2 _ (.inr ⟨_, List.mem_cons_self .., h⟩)⟩
  · exact ⟨.inr ⟨_, mem_objs_v m0, h⟩, fun l hl j hj he ↦
        H.vec.got _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) l hl j hj (he ▸ h),
      .inr (.inr h), H.seg.2 _ (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), h⟩)⟩

/-- A callee's stack is the function's call stack. -/
theorem scratchRet_callee (hrt : RtPre rt S σ0 m0) (hS : Sc + frameSize ≤ S) {d : MachineData}
    (hd : rspOf d = base m0) {a : BitVec 64} (ha : scratchRet d Sc a) : scratchRet m0 S a := by
  obtain ⟨⟨hS0, hS1, -⟩, -⟩ := id hrt
  have hb := base_toNat (m0 := m0) (by omega)
  unfold scratchRet at ha ⊢
  rw [hd] at ha
  rw [inRange_iff (by rw [rsp_sub (by omega), hb]; omega), rsp_sub (by omega), hb] at ha
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- The regions of an environment that are `frameRs` are the function's bytes. -/
theorem regions_ent (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) {rs : List (BitVec 64 × Nat)} (he : rs = frameRs m0) {r : Nat}
    {b : BitVec 64} {n : Nat} (h : rs[r]? = some (b, n)) :
    NoWrap b n ∧ ∀ i < n, Ent V H0 σ0 S m0 (b + BitVec.ofNat 64 i) := by
  rw [he] at h
  exact (frame_facts H hS).1 _ (List.mem_of_getElem? h)

theorem entry_wf (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) : (entry.envAt k (g0 m0) m0).WFRo := by
  have he : (entry.envAt k (g0 m0) m0).regions = frameRs m0 := entry_regions m0
  obtain ⟨h1, h2⟩ := frame_facts H hS
  exact wfro_of (by rw [he]; exact fun q hq ↦ (h1 q hq).1)
    (by rw [he]; exact fun q hq i hi ↦ ((h1 q hq).2 i hi).1) (by rw [he]; exact h2)

/-- The frame's region in an environment whose regions are `frameRs`. -/
theorem region0 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[0]? = some (base m0, frameSize + 8) := by rw [he]; rfl

/-- The result's region. -/
theorem region1 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[1]? = some (reg m0 .rdi, 296) := by rw [he]; rfl

/-- The `Vec`'s region. -/
theorem region2 {env : Env} (he : env.regions = frameRs m0) :
    env.regions[2]? = some (reg m0 .r9, 24) := by rw [he]; rfl

/-- The frame's base in such an environment. -/
theorem base0 {env : Env} (he : env.regions = frameRs m0) : env.base 0 = base m0 :=
  Env.base_eq (region0 he)

end

/-! ## The state between the calls -/

/-- **The state between the function's calls**, in `d`: the runtime at `σ1`, the shared memory `H1`, the blocks `hd`
handed
out. All that the runtime owns or handed out, and all new shared memory, comes from the entry's `Src`; what a next call
may write or free of the shared memory, this one may, or it is from `Src`. -/
structure Now [Kraken.Labels] (V : ExecVocab) (Z : BitVec 64 → Prop) (σz : RtState) (mz : MachineData) (rt : Runtime)
    (σ0 : RtState) (H0 : BitVec 64 → Prop) (m0 : MachineData) (σ1 : RtState) (H1 : BitVec 64 → Prop)
    (hd : List HeapBlock) (d : MachineData) : Prop where
  df : d.df = false
  hole : HoleKept m0 d
  inv : rt.Inv σ1 d.dmem
  apart : LiveApart σ1 d.dmem
  got : GotSlots σ1 d.dmem
  own : ∀ p, σ1.own p → Src V H0 σ0 m0 p
  live : ∀ b ∈ σ1.live, b ∈ σ0.live ∨ ∀ i < b.2, Src V H0 σ0 m0 (b.1 + BitVec.ofNat 64 i)
  keeps : ∀ b ∈ σ0.live, ¬ Fr V H0 σ0 m0 b → b ∈ σ1.live
  state : V.Sh.At σ1 d.dmem H1
  grow : ∀ p, HeldMem σ1 H1 p → HeldMem σ0 H0 p ∨ Src V H0 σ0 m0 p
  next : ∀ p, V.writes σ1 d.dmem H1 p → V.writes σ0 m0.dmem H0 p ∨ Src V H0 σ0 m0 p
  nextFrees : ∀ b, V.frees σ1 d.dmem H1 b → Fr V H0 σ0 m0 b ∨ ∀ i < b.2, Src V H0 σ0 m0 (b.1 + BitVec.ofNat 64 i)
  out : HandedOut σ0 m0 (Fr V H0 σ0 m0) σ1 H1 hd
  seg : RunSeg Z σz mz σ1 d

section
variable {σ1 : RtState} {H1 : BitVec 64 → Prop} {hd : List HeapBlock} {d d' : MachineData}

/-- **The entry's state.** -/
theorem In.now (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) : Now V Z σz mz rt σ0 H0 m0 σ0 H0 [] m0 where
  df := H.pre.2.1
  hole := HoleKept.refl _
  inv := H.rtp.2.1
  apart := H.rtp.2.2.1
  got := H.rtp.2.2.2.2.1
  own _ h := .inl h
  live _ h := .inl h
  keeps _ h _ := h
  state := H.shared.1
  grow _ h := .inl h
  next _ h := .inl h
  nextFrees _ h := .inl h
  out := ⟨List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  seg := H.seg.1

/-- A byte of a block handed out is a source. -/
theorem Now.hd_src (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 hd d) {b : HeapBlock} (hb : b ∈ hd) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : Src V H0 σ0 m0 p := by
  obtain ⟨i, hi, rfl⟩ := range_offset hp
  exact (N.out.2 b hb).2.2.2 i hi

/-- **A byte of the function's stack or objects, in the state**: none the runtime owns, none of the shared memory, none
of the blocks handed out. -/
theorem Now.mine (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 hd d) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    {a : BitVec 64} (h : Mine S m0 a) : ¬ σ1.own a ∧ ¬ HeldMem σ1 H1 a ∧ ∀ b ∈ hd, ¬ InRange b.1 b.2 a := by
  obtain ⟨-, h2, h3⟩ := H.mine h
  exact ⟨fun ho ↦ h2 (N.own a ho), fun hb ↦ (N.grow a hb).elim h3 h2, fun b hb hp ↦ h2 (N.hd_src hb hp)⟩

/-- A byte that a next call may write of the shared memory is outer memory, or was not data memory. -/
theorem Now.wr_out (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 hd d) {p : BitVec 64} (h : V.writes σ1 d.dmem H1 p) :
    Out V H0 σ0 S m0 p ∨ Unm m0 p := (N.next p h).elim (fun h ↦ .inl (.inr (.inr (.inl h)))) src_out

/-- A byte of a block that a next call may free is a source. -/
theorem Now.fr_src (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 hd d) {b : HeapBlock} (hb : V.frees σ1 d.dmem H1 b)
    {p : BitVec 64} (hp : InRange b.1 b.2 p) : Src V H0 σ0 m0 p := by
  rcases N.nextFrees b hb with h | h
  · exact .inr (.inr ⟨b, h, hp⟩)
  · obtain ⟨i, hi, rfl⟩ := range_offset hp
    exact h i hi

/-- **The state across the function's own writes.** -/
theorem Now.walk (N : Now V Z σz mz rt σ0 H0 m0 σ1 H1 hd d) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    (hS : frameSize ≤ S) (hdf : d'.df = d.df) (hk0 : KeptRel (rtRel (Rl V H0 σ0 m0)) m0.dmem d.dmem)
    (hk : Kept d.dmem d'.dmem) (hso : SameOutside d.dmem d'.dmem (W0 m0)) : Now V Z σz mz rt σ0 H0 m0 σ1 H1 hd d' := by
  have hm : ∀ {a}, W0 m0 a → ¬ σ1.own a ∧ ¬ HeldMem σ1 H1 a := fun h ↦
    ⟨(N.mine H (w0_facts H hS h).1).1, (N.mine H (w0_facts H hS h).1).2.1⟩
  have hs : ∀ p, H1 p → d'.dmem.get? p = d.dmem.get? p := fun p hp ↦ hso p fun hw ↦ (hm hw).2 (.inl hp)
  have hh : HoleKept d d' := HoleKept.of_sameOutside hso fun p hp ↦ by
    obtain ⟨h1, h2, -⟩ := H.mine (w0_facts H hS hp).1
    exact hk0.getRt (fun h ↦ h2 (rl_src h)) h1
  have hla := ProverX64V3Clmul.Runtime.LiveApart.of_kept N.apart hk
  obtain ⟨hc1, hc2⟩ := V.congr N.state N.apart hs
  exact
    { N with
      df := hdf.trans N.df
      hole := N.hole.trans hh
      inv := rt.inv_frame σ1 _ _ N.inv fun a ha ↦ hso a fun hw ↦ (hm hw).1 ha
      apart := hla
      got := ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside N.got hso
        fun l hl i hi h ↦ (w0_facts H hS h).2.1 l hl i hi rfl
      state := V.Sh.step N.state ⟨rfl, rfl⟩ hla hs (fun p hp ↦ (V.Sh.off N.state p hp).2.1) (fun _ hb _ ↦ hb)
        fun _ hb ↦ .inl hb
      next := fun p hp ↦ N.next p (hc1 p hp)
      nextFrees := fun b hb ↦ N.nextFrees b (hc2 b hb)
      seg := ⟨⟨N.seg.own, N.seg.live, fun q hq ↦ N.seg.gone q (by
          cases h : d.dmem.get? q with
          | none => rfl
          | some v =>
            have h1 := hk q (by rw [h]; rfl)
            rw [Option.isNone_iff_eq_none.mp hq] at h1
            cases h1),
        fun q hq ↦ (hso q fun hw ↦ hq (w0_facts H hS hw).2.2.2).trans (N.seg.same q hq)⟩,
          N.seg.hole.trans hh⟩ }

end

end

end

end ProverX64V3Clmul.Shim.ExecuteWith
