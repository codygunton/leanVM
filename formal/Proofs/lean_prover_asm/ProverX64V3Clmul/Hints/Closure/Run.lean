module

public import ProverX64V3Clmul.Hints.Closure.Model

/-!
# `TABLE`'s closure: what the run keeps

- `CCall`, `CCtx`: a call of the closure and its entry's facts; `S` the callees' stack below the
  frame's base (`U + 1312`), `N` the function's.
- `CCarry`: what the run keeps with the blocks `B` handed out so far: the runtime's state (`Frame`,
  writes on the stack, to the slot, to `TABLE` and to fresh bytes, nothing given), the pushes, the
  return address, the blocks live, apart from the stack, the slot and `TABLE`, fresh at the entry.
- `CCarry.write`: the function's own writes, to its locals, the slot, `TABLE` and the blocks.
- `CCarry.rtPre`, `consts`, `constsOff`, `heapOk`: the callees' preconditions from the frame's base.
- `CCarry.call`: a call from the frame's base that replaces some blocks.
-/

namespace ProverX64V3Clmul.Hints.ClosureProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim not_inRange_of_apart apart_of_pred
  disjoint_replace not_mem_both LiveSwap.step)
open ProverX64V3Clmul.Hints (ConstByte)

@[expose] public section

/-- A call of the closure. -/
structure CCall where
  run : RunCfg
  U : Nat
  σ0 : RtState
  slot : BitVec 64
  m0 : MachineData

namespace CCall

variable (c : CCall)

/-- The runtime of the call's run. -/
abbrev rt : Runtime := c.run.rt
/-- The callees' stack, below the frame's base. -/
def S : Nat := c.U + 1312
/-- The function's stack, below RSP. -/
def N : Nat := c.S + closureFrame
/-- The frame's base, the return slot of the calls. -/
abbrev base : BitVec 64 := stackBelow c.m0 closureFrame
/-- The local `GPow`, at RSP `24`. -/
abbrev loc : BitVec 64 := c.base + BitVec.ofNat 64 32
/-- Its copy, at RSP `672`. -/
abbrev cpy : BitVec 64 := c.base + BitVec.ofNat 64 680

theorem S_eq : c.S = c.U + 1312 := rfl
theorem N_eq : c.N = c.U + 2688 := by simp only [N, S, closureFrame]

end CCall

variable [Host]

/-- `TABLE`. -/
abbrev CCall.tab (_ : CCall) : BitVec 64 := addrOf tableLabel

/-- **The entry's facts.** -/
structure CCtx (c : CCall) : Prop where
  pre : TableClosurePre c.rt c.S c.σ0 c.slot c.m0
  /-- The run and its bytes: the stack, the data word, the slot, `TABLE`'s value, the constants. -/
  ok : c.run.OkW
  budget : c.rt.budget ≤ c.U
  stk : c.run.OnStk c.N c.m0
  self : ∀ q, InRange c.slot 8 q ∨ InRange (addrOf tableLabel) (giantOff + 8) q → c.run.Mine q
  dat : ∀ q, InRange (reg c.m0 .rdi) 8 q → ∀ d, c.run.Rd d q
  rd : ∀ q, ConstByte q → ∀ d, c.run.Rd d q

/-- A byte the runtime owned or that was unmapped at the entry. -/
def Fresh0 (c : CCall) (p : BitVec 64) : Prop := c.σ0.own p ∨ (c.m0.dmem.get? p).isNone

/-- The slot and `TABLE`'s first `656` bytes: what the closure gives its caller. -/
def Gc (c : CCall) (p : BitVec 64) : Prop := InRange c.slot 8 p ∨ InRange c.tab (giantOff + 8) p

/-- Where the run writes: the entry's stack, the slot, `TABLE` and fresh bytes. -/
def Wn (c : CCall) (p : BitVec 64) : Prop := scratch c.m0 c.N p ∨ Fresh0 c p ∨ Gc c p

/-- The entry's stack below the pushes: the callees' stacks, the calls' return slot, the locals. -/
def InLoc (c : CCall) (p : BitVec 64) : Prop := InRange (stackRegion c.m0 c.N).1 (c.N - 48) p

/-- **What the run keeps**, the blocks `B` handed out. -/
structure CCarry (c : CCall) (σ : RtState) (B : List Region) (d : MachineData) : Prop where
  fr : Frame c.rt c.σ0 σ (Wn c) (fun _ ↦ False) c.m0 d
  saves : ∀ x ∈ saved, WordAt d.dmem (c.base + BitVec.ofNat 64 x.1) 8 (reg c.m0 x.2).toNat
  ret : ∀ j < 8, d.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
    c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)
  live : BlocksLive σ d.dmem B
  disj : Disjoint (stackRegion c.m0 c.N :: (c.slot, 8) :: (c.tab, tableBytes) :: B)
  swap : LiveSwap c.σ0 σ [] B
  fresh : ∀ b ∈ B, ∀ j < b.2, Fresh0 c (b.1 + BitVec.ofNat 64 j)
  pos : ∀ b ∈ B, 0 < b.2
  hole : HoleKept c.m0 d

end

/-! ## The entry -/

public section

variable [Host] {c : CCall}

namespace CCtx

variable (C : CCtx c)
include C

theorem rtpre : RtPre c.rt c.N c.σ0 c.m0 := C.pre.1
theorem df0 : c.m0.df = false := C.pre.2.1
theorem align : (rspOf c.m0).toNat % 16 = 8 := C.pre.2.2.1
theorem consts : HintsConsts c.σ0 c.m0 c.N := C.pre.2.2.2.1
theorem data_w : WordAt c.m0.dmem (reg c.m0 .rdi) 8 c.slot.toNat := C.pre.2.2.2.2.1
theorem slot_w : WordAt c.m0.dmem c.slot 8 c.tab.toNat := C.pre.2.2.2.2.2.1
theorem slot_own : NotOwned c.σ0 [(c.slot, 8)] := C.pre.2.2.2.2.2.2.1
theorem slot_got : GotApart c.slot 8 := C.pre.2.2.2.2.2.2.2.1
theorem tab_map : Mapped c.m0.dmem c.tab (tableBytes) := C.pre.2.2.2.2.2.2.2.2.1
theorem disjAll : Disjoint [stackRegion c.m0 c.N, (reg c.m0 .rdi, 8), (c.slot, 8),
    (c.tab, tableBytes)] := C.pre.2.2.2.2.2.2.2.2.2.1
theorem tab_own : NotOwned c.σ0 [(c.tab, tableBytes)] := C.pre.2.2.2.2.2.2.2.2.2.2.1
theorem tab_got : GotApart c.tab (giantOff + 8) := C.pre.2.2.2.2.2.2.2.2.2.2.2.1
theorem g_coff : ConstsOff [(c.slot, 8), (c.tab, giantOff + 8)] := C.pre.2.2.2.2.2.2.2.2.2.2.2.2

theorem T : c.N ≤ (rspOf c.m0).toNat := C.rtpre.1.1
theorem top : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := C.rtpre.1.2.1

theorem base_toNat : c.base.toNat = (rspOf c.m0).toNat - 1376 :=
  stackBelow_toNat (by have := C.T; have := c.N_eq; simp only [closureFrame]; omega)

/-- A byte of the entry's stack (`scratchRet`), as numbers. -/
theorem stk_iff {q : BitVec 64} :
    scratchRet c.m0 c.N q ↔ (rspOf c.m0).toNat - c.N ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat + 8 :=
  scratchRet_iff C.T C.top

theorem scr_iff {q : BitVec 64} :
    scratch c.m0 c.N q ↔ (rspOf c.m0).toNat - c.N ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat :=
  scratch_iff C.T

/-- The stack, the slot and `TABLE`, apart. -/
theorem disj0 : Disjoint [stackRegion c.m0 c.N, (c.slot, 8), (c.tab, tableBytes)] := by
  obtain ⟨hw, hp⟩ := C.disjAll
  refine ⟨fun r hr ↦ hw r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto), ?_⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at hp ⊢
  exact ⟨⟨hp.1.2.1, hp.1.2.2⟩, hp.2.2⟩

/-- The slot: an object of the call with no blocks. -/
theorem heap : HeapOk c.σ0 c.m0 c.N (c.slot, 8) [] := by
  obtain ⟨hw, hp⟩ := C.disj0
  refine ⟨fun _ h ↦ absurd h List.not_mem_nil, C.slot_w.1,
    ⟨fun r hr ↦ hw r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto),
      .cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)⟩,
    C.slot_own, C.slot_got⟩
  rw [List.mem_singleton] at he
  subst he
  exact List.rel_of_pairwise_cons hp List.mem_cons_self

theorem slot_noWrap : NoWrap c.slot 8 := C.disj0.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
theorem tab_noWrap : NoWrap c.tab (tableBytes) :=
  C.disj0.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem stk_toNat : (stackRegion c.m0 c.N).1.toNat = (rspOf c.m0).toNat - c.N := by
  simp only [stackRegion]
  exact KeccakGkr.toNat_sub_of_le C.T

/-- A byte of the locals is on the entry's stack. -/
theorem inLoc_iff {q : BitVec 64} :
    InLoc c q ↔ (rspOf c.m0).toNat - c.N ≤ q.toNat ∧ q.toNat < c.base.toNat + 1328 := by
  have := C.base_toNat; have := C.T; have := C.top; have := c.N_eq
  unfold InLoc
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [C.stk_toNat]; omega), C.stk_toNat]
  omega

theorem loc_scratch {q : BitVec 64} (hq : InLoc c q) : scratch c.m0 c.N q := by
  have := C.base_toNat; have := C.T; have := C.top; have := c.N_eq; have := c.S_eq
  rw [C.inLoc_iff] at hq
  rw [C.scr_iff]
  omega

/-- **No byte of the entry's stack is fresh.** -/
theorem stk_not_fresh {q : BitVec 64} (hq : scratchRet c.m0 c.N q) : ¬ Fresh0 c q := by
  rintro (h | h)
  · exact C.rtpre.2.2.2.1 q hq h
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact not_isNone_of_isSome (C.rtpre.1.2.2 i hi) h

/-- **No byte of the slot or of `TABLE` is fresh.** -/
theorem g_not_fresh {q : BitVec 64} (hq : Gc c q) : ¬ Fresh0 c q := by
  rcases hq with hq | hq <;> rintro (h | h)
  · exact C.heap.2.2.2.1 q ⟨_, List.mem_singleton_self _, hq⟩ h
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact not_isNone_of_isSome (C.heap.2.1 i hi) h
  · exact C.tab_own q ⟨_, List.mem_singleton_self _, ExtendProof.inRange_mono (n' := tableBytes) hq (by decide)⟩ h
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact not_isNone_of_isSome (C.tab_map i (by simp only [giantOff, tableBytes] at hi ⊢; omega)) h

theorem tab_nw656 : NoWrap c.tab (giantOff + 8) := by
  have := C.tab_noWrap; unfold NoWrap at *; simp only [giantOff, tableBytes] at *; omega

/-- **No byte of `TABLE` is fresh.** -/
theorem g_not_fresh' {q : BitVec 64} (hq : InRange c.tab tableBytes q) : ¬ Fresh0 c q := by
  rintro (h | h)
  · exact C.tab_own q ⟨_, List.mem_singleton_self _, hq⟩ h
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact not_isNone_of_isSome (C.tab_map i hi) h

/-- A byte of the slot or of `TABLE` is not on the entry's stack. -/
theorem g_not_stk {q : BitVec 64} (hq : Gc c q) : ¬ scratchRet c.m0 c.N q := fun hs ↦ by
  have hst : InRange (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 q := hs
  have hsw : NoWrap (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 :=
    C.disj0.1 _ List.mem_cons_self
  rcases hq with hq | hq
  · exact not_inRange_of_apart hsw C.slot_noWrap
      (List.rel_of_pairwise_cons C.disj0.2 List.mem_cons_self) hst hq
  · exact not_inRange_of_apart hsw C.tab_noWrap
      (List.rel_of_pairwise_cons C.disj0.2 (List.mem_cons_of_mem _ List.mem_cons_self)) hst
      (ExtendProof.inRange_mono hq (by decide))

/-- A byte of the constants: not the runtime's, mapped, off the entry's stack. -/
theorem const_solid {p : BitVec 64} (hp : ConstByte p) :
    ¬ c.σ0.own p ∧ (c.m0.dmem.get? p).isSome ∧ ¬ scratchRet c.m0 c.N p := by
  rcases hp with ⟨l, hl, hp⟩ | hp | hp
  · obtain ⟨hbytes, -, hnw, hap, hown⟩ := C.consts.1 l hl
    obtain ⟨i, hi, rfl⟩ := inRange_elim hp
    exact ⟨hown i hi, by rw [hbytes i (by simpa [Field.Inv.spillBytes] using hi)]; rfl,
      fun hs ↦ not_inRange_of_apart hnw (C.disj0.1 _ List.mem_cons_self) hap hp hs⟩
  · obtain ⟨hnw, hap, hown⟩ := C.consts.2.2
    obtain ⟨i, hi, rfl⟩ := inRange_elim hp
    exact ⟨hown i hi, Field.Inv.frob_mapped C.consts.2.1.1 i hi,
      fun hs ↦ not_inRange_of_apart hnw (C.disj0.1 _ List.mem_cons_self) hap hp hs⟩
  · obtain ⟨hmap, hnw, hap, hown⟩ := C.consts.2.1.2.1
    obtain ⟨i, hi, rfl⟩ := inRange_elim hp
    exact ⟨hown i hi, hmap i hi, fun hs ↦ not_inRange_of_apart hnw (C.disj0.1 _ List.mem_cons_self) hap hp hs⟩

theorem const_not_fresh {p : BitVec 64} (hp : ConstByte p) : ¬ Fresh0 c p := by
  obtain ⟨ho, hm, -⟩ := C.const_solid hp
  rintro (h | h)
  · exact ho h
  · exact not_isNone_of_isSome hm h

/-- A byte of the constants is neither the slot's nor `TABLE`'s. -/
theorem const_not_g {p : BitVec 64} (hp : ConstByte p) : ¬ Gc c p := by
  have hco := C.g_coff
  have hs := hco _ List.mem_cons_self
  have ht := hco _ (List.mem_cons_of_mem _ List.mem_cons_self)
  rintro (hg | hg) <;> rcases hp with ⟨l, hl, hp⟩ | hp | hp
  · exact not_inRange_of_apart (C.consts.1 l hl).2.2.1 C.slot_noWrap (hs.1 l hl) hp hg
  · exact not_inRange_of_apart C.consts.2.2.1 C.slot_noWrap hs.2.1 hp hg
  · exact not_inRange_of_apart C.consts.2.1.2.1.2.1 C.slot_noWrap hs.2.2 hp hg
  · exact not_inRange_of_apart (C.consts.1 l hl).2.2.1 C.tab_nw656 (ht.1 l hl) hp hg
  · exact not_inRange_of_apart C.consts.2.2.1 C.tab_nw656 ht.2.1 hp hg
  · exact not_inRange_of_apart C.consts.2.1.2.1.2.1 C.tab_nw656 ht.2.2 hp hg

/-- A byte of the constants is none of the run's writes. -/
theorem const_not_w {p : BitVec 64} (hp : ConstByte p) : ¬ Wn c p := by
  rintro (h | h | h)
  · exact (C.const_solid hp).2.2 (ExtendProof.scratchRet_of_scratch h)
  · exact C.const_not_fresh hp h
  · exact C.const_not_g hp h

/-- The frame, up to `n` bytes from its base, is the run's. -/
theorem frIn {n : Nat} (hn : n ≤ 1384) {d : DataMem} {ro : Prop} : c.run.Has d ro c.base n := .of_mine fun i hi ↦
  C.ok.stk_mine (C.stk _ (by
    have := C.T; have := c.N_eq; have := C.top; have hb := C.base_toNat
    rw [C.stk_iff, toNat_add_of_lt (by omega), hb]; omega))

/-- A part of the frame is the run's. -/
theorem fr_mine {o n : Nat} (h : o + n ≤ 1384) : ∀ q, InRange (c.base + BitVec.ofNat 64 o) n q → c.run.Mine q := fun q hq ↦ by
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  exact C.ok.stk_mine (C.stk _ (by
    have := C.T; have := c.N_eq; have := C.top; have hb := C.base_toNat
    rw [C.stk_iff, add_off, toNat_add_of_lt (by omega), hb]; omega))

/-- The lookup, to read. -/
theorem lkIn {l : Label} (hl : l ∈ lookupLabels) {d : DataMem} {ro : Prop} (hr : ro) : c.run.Has d ro (addrOf l) 16 :=
  .of_rd hr fun _ hi ↦ C.rd _ (.inl ⟨l, hl, inRange_off0 hi⟩) d

/-- A callee's stack, from the frame's base. -/
theorem onStk {d : MachineData} (hr : rspOf d = c.base) {S : Nat} (hS : S ≤ c.S) : c.run.OnStk S d :=
  C.stk.below hr (by have : c.N = c.S + closureFrame := rfl; omega) C.T C.top

theorem budgetS : c.rt.budget ≤ c.S := by have := C.budget; have := c.S_eq; omega

end CCtx

namespace CCarry

variable {σ : RtState} {B : List Region} {d : MachineData}

theorem own_fresh (cr : CCarry c σ B d) {q : BitVec 64} (ho : σ.own q) : Fresh0 c q := by
  rcases cr.fr.2.2.2.2.1 q ho with h | h | h
  · exact .inl h
  · exact .inr h
  · exact h.elim

theorem stk_not_own (C : CCtx c) (cr : CCarry c σ B d) {q : BitVec 64} (hq : scratchRet c.m0 c.N q) :
    ¬ σ.own q := fun ho ↦ C.stk_not_fresh hq (cr.own_fresh ho)

theorem stk_mapped (C : CCtx c) (cr : CCarry c σ B d) {q : BitVec 64} (hq : scratchRet c.m0 c.N q) :
    (d.dmem.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  exact cr.fr.kept_at (C.rtpre.1.2.2 i hi) (fun h ↦ C.stk_not_fresh hq (.inl h)) id

theorem g_not_own (C : CCtx c) (cr : CCarry c σ B d) {q : BitVec 64} (hq : Gc c q) :
    ¬ σ.own q := fun ho ↦ C.g_not_fresh hq (cr.own_fresh ho)

theorem slot_mapped (C : CCtx c) (cr : CCarry c σ B d) : Mapped d.dmem c.slot 8 := fun i hi ↦
  cr.fr.kept_at (C.heap.2.1 i hi) (fun h ↦ C.g_not_fresh (.inl (inRange_off0 hi)) (.inl h)) id

theorem tab_mapped (C : CCtx c) (cr : CCarry c σ B d) : Mapped d.dmem c.tab tableBytes := fun i hi ↦
  cr.fr.kept_at (C.tab_map i hi) (fun h ↦ C.g_not_fresh' (inRange_off0 hi) (.inl h)) id

/-- The slot and `TABLE`'s first `giantOff + 8` bytes are data memory along the run. -/
theorem g_mapped (C : CCtx c) (cr : CCarry c σ B d) {q : BitVec 64} (hq : Gc c q) :
    (d.dmem.get? q).isSome := by
  rcases hq with hq | hq
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact cr.slot_mapped C i hi
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact cr.tab_mapped C i (by simp only [giantOff, tableBytes] at hi ⊢; omega)

/-- A byte of the blocks is not the runtime's. -/
theorem blk_not_own (cr : CCarry c σ B d) {q : BitVec 64} (hq : InRegions B q) : ¬ σ.own q := by
  obtain ⟨b, hb, hq⟩ := hq
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  exact cr.fr.2.2.1.1 b (cr.live b hb).1 i hi

/-- A block is apart from the entry's stack. -/
theorem blk_stk (cr : CCarry c σ B d) {b : Region} (hb : b ∈ B) :
    Apart (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 b.1 b.2 :=
  List.rel_of_pairwise_cons cr.disj.2
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))

/-- A byte of the blocks is not on the entry's stack. -/
theorem blk_not_stk (C : CCtx c) (cr : CCarry c σ B d) {q : BitVec 64} (hq : InRegions B q) :
    ¬ scratchRet c.m0 c.N q := fun hs ↦ by
  obtain ⟨b, hb, hq⟩ := hq
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  exact C.stk_not_fresh hs (cr.fresh b hb i hi)

/-- A byte of the slot or of `TABLE` is none of the blocks'. -/
theorem g_not_blk (C : CCtx c) (cr : CCarry c σ B d) {q : BitVec 64} (hq : Gc c q) :
    ¬ InRegions B q := fun ⟨b, hb, hq'⟩ ↦ by
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq'
  exact C.g_not_fresh hq (cr.fresh b hb i hi)

/-- **The frame above the locals** (the pushes, the return address), where memory agrees. -/
theorem keep_top (C : CCtx c) (cr : CCarry c σ B d) {d' : MachineData}
    (hag : ∀ q, scratchRet c.m0 c.N q → c.base.toNat + 1328 ≤ q.toNat → d'.dmem.get? q = d.dmem.get? q) :
    (∀ x ∈ saved, WordAt d'.dmem (c.base + BitVec.ofNat 64 x.1) 8 (reg c.m0 x.2).toNat) ∧
      ∀ j < 8, d'.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
        c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) := by
  have hb := C.base_toNat; have := C.T; have := C.top; have := c.N_eq; have := c.S_eq
  refine ⟨fun x hx ↦ (cr.saves x hx).of_agree fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hx' : 1328 ≤ x.1 ∧ x.1 + 8 ≤ 1376 := by
      simp only [ClosureProof.saved, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [add_off]
    refine hag _ ?_ ?_
    · rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega
    · rw [toNat_add_of_lt (by omega)]; omega
  · have e : rspOf c.m0 + BitVec.ofNat 64 j = c.base + BitVec.ofNat 64 (1376 + j) :=
      (frame_add (m0 := c.m0) 1376 j).symm
    rw [e, hag _ (by rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega)
      (by rw [toNat_add_of_lt (by omega)]; omega), ← e]
    exact cr.ret j hj

/-- **The function's own writes**, to its locals, the blocks, the slot and `TABLE`: the run keeps
what it kept. -/
theorem write (C : CCtx c) (cr : CCarry c σ B d) {d' : MachineData} (hk : Kept d.dmem d'.dmem)
    (hso : SameOutside d.dmem d'.dmem (fun q ↦ InLoc c q ∨ InRegions B q ∨ Gc c q)) :
    CCarry c σ B d' := by
  have hb := C.base_toNat; have := C.T; have := C.top; have := c.N_eq; have := c.S_eq
  have hin : ∀ q, InLoc c q → scratchRet c.m0 c.N q := fun q hq ↦
    ExtendProof.scratchRet_of_scratch (C.loc_scratch hq)
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ Gc c (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi hq ↦ hq.elim (C.heap.2.2.2.2 l hl i hi) (C.tab_got l hl i hi)
  have hfr := (KeccakGkr.Frame.ext cr.fr hk hso (fun q hq ↦ hq.elim
      (fun hq ↦ cr.stk_not_own C (hin q hq)) fun hq ↦ hq.elim cr.blk_not_own (cr.g_not_own C))
    (fun l hl i hi hq ↦ hq.elim (fun hq ↦ C.rtpre.2.2.2.2.2 l hl i hi (hin _ hq))
      fun hq ↦ hq.elim (fun ⟨b, hb', h1⟩ ↦ cr.fr.2.2.2.2.2.1.2.1 b (cr.live b hb').1 l hl i hi h1)
        (hgot l hl i hi))).mono
    (fun q hq ↦ hq.elim id fun hq ↦ hq.elim (fun hq ↦ .inl (C.loc_scratch hq)) fun hq ↦
      hq.elim (fun ⟨b, hb', h1⟩ ↦ by
        obtain ⟨i, hi, rfl⟩ := inRange_elim h1
        exact .inr (.inl (cr.fresh b hb' i hi))) fun hq ↦ .inr (.inr hq))
    fun _ h ↦ h
  obtain ⟨hs, hr⟩ := cr.keep_top C (d' := d') fun q hq hq' ↦ hso q fun h ↦ h.elim
    (fun h ↦ by
      rw [C.inLoc_iff] at h
      omega)
    fun h ↦ h.elim (fun h ↦ cr.blk_not_stk C h hq) fun h ↦ C.g_not_stk h hq
  exact ⟨hfr, hs, hr, fun b hb' ↦ ⟨(cr.live b hb').1, fun i hi ↦ hk _ ((cr.live b hb').2.1 i hi),
    (cr.live b hb').2.2⟩, cr.disj, cr.swap, cr.fresh, cr.pos,
    cr.hole.trans (HoleKept.of_sameOutside hso fun q hq ↦ hq.elim (fun hq ↦ cr.stk_mapped C (hin q hq))
      fun hq ↦ hq.elim (fun ⟨b, hb', h1⟩ ↦ (cr.live b hb').2.1.isSome_of_inRange h1) (cr.g_mapped C))⟩

/-- The run's facts at a state with the same memory. -/
theorem congr (C : CCtx c) (cr : CCarry c σ B d) {d' : MachineData} (hd : d'.dmem = d.dmem) :
    CCarry c σ B d' :=
  cr.write C (fun p h ↦ by rw [hd]; exact h) fun p _ ↦ by rw [hd]

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem rtPre (C : CCtx c) (cr : CCarry c σ B d) (hr : rspOf d = c.base) : RtPre c.rt c.S σ d := by
  have hT := C.T
  have htop := C.top
  have hb := C.base_toNat
  have := c.N_eq; have := c.S_eq
  have hsub : ∀ q, scratchRet d c.S q → scratchRet c.m0 c.N q := fun q hq ↦ by
    rw [scratchRet_iff (by rw [hr, hb]; omega) (by rw [hr, hb]; omega), hr, hb] at hq
    rw [C.stk_iff]
    omega
  refine ⟨⟨by rw [hr, hb]; omega, by rw [hr, hb]; omega, fun i hi ↦ ?_⟩, cr.fr.2.1, cr.fr.2.2.1,
    fun q hq ↦ cr.stk_not_own C (hsub q hq), cr.fr.2.2.2.2.2.1,
    fun l hl i hi hq ↦ C.rtpre.2.2.2.2.2 l hl i hi (hsub _ hq)⟩
  refine cr.stk_mapped C (hsub _ ?_)
  rw [scratchRet_iff (by rw [hr, hb]; omega) (by rw [hr, hb]; omega),
    toNat_add_of_lt (by rw [KeccakGkr.toNat_sub_of_le (by rw [hr, hb]; omega)]; rw [hr, hb]; omega),
    KeccakGkr.toNat_sub_of_le (by rw [hr, hb]; omega)]
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 1376 := by rw [hr, hb]
  omega

/-- **A call from the frame's base that replaces the blocks `O` by `N`**, given locals it leaves
unowned and `O`: the run keeps what it kept. -/
theorem call (C : CCtx c) (cr : CCarry c σ B d) (hr : rspOf d = c.base) {σ' : RtState}
    {d' : MachineData} {G Gr : BitVec 64 → Prop} {P O N Q : List Region}
    (hpost : RtPostRel c.rt c.S σ σ' G Gr d d') (hGr : ∀ q, Gr q → InRegions O q ∧ G q)
    (hG : ∀ q, G q → (InLoc c q ∧ ¬ σ'.own q) ∨ InRegions O q) (hbl : B = P ++ O ++ Q)
    (hlive : BlocksLive σ' d'.dmem N) (hswap : LiveSwap σ σ' O N) (hmv : Moved c.S σ σ' d d' O N)
    (hNp : N.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hNpos : ∀ b ∈ N, 0 < b.2)
    (hhk : HoleKept d d') : CCarry c σ' (P ++ N ++ Q) d' := by
  have hT := C.T
  have htop := C.top
  have hb := C.base_toNat
  have := c.N_eq; have := c.S_eq
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 1376 := by rw [hr, hb]
  have hO : ∀ b ∈ O, b ∈ B := fun b hb ↦ by rw [hbl]; simp [hb]
  have hdisj : Disjoint (stackRegion c.m0 c.N :: (c.slot, 8) :: ((c.tab, tableBytes) :: P ++ O ++ Q)) := by
    have := cr.disj
    rw [hbl] at this
    simpa only [List.cons_append] using this
  have hdp := hdisj.2
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons] at hdp
  obtain ⟨hx, ⟨hy, ⟨⟨-, -, hPO⟩, -, hPOQ⟩⟩⟩ := hdp
  have hPO' : ∀ b ∈ P, b ∉ O := fun b hb hb' ↦
    not_mem_both (P := P) (fun a ha ↦ hPO a (.inr ha)) hb hb' (cr.pos b (hO b hb'))
  have hQO : ∀ b ∈ Q, b ∉ O := fun b hb hb' ↦
    not_mem_both (fun a ha b hb ↦ (hPOQ a (.inr ha) b hb)) hb' hb (cr.pos b (hO b hb'))
  have hscr : ∀ q, scratch d c.S q → scratch c.m0 c.N q := fun q hq ↦ by
    rw [scratch_iff (by omega), hrd] at hq
    rw [C.scr_iff]
    omega
  have hOf : ∀ q, InRegions O q → Fresh0 c q := fun q ⟨b, hb', h1⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_elim h1
    exact cr.fresh b (hO b hb') i hi
  have hfr := NewProof.Frame.absorb ((cr.fr.trans (Frame.of_postRel hpost fun q hq ↦ (hGr q hq).2)).mono
    (fun q hq ↦ hq.elim id fun hq ↦ .inl (hscr q hq)) (G' := G) fun q hq ↦ hq.elim False.elim id)
    fun q hq ↦ (hG q hq).elim (fun h ↦ .inr ⟨.inl (C.loc_scratch h.1), h.2, fun _ ↦
      have hs := ExtendProof.scratchRet_of_scratch (C.loc_scratch h.1)
      hpost.1.2 q (fun h' ↦ h'.elim (cr.stk_not_own C hs) fun h' ↦ C.stk_not_fresh hs (hOf q (hGr q h').1)) (cr.stk_mapped C hs)⟩)
      fun h ↦ .inl (hOf q h)
  -- The frame above the locals is the callee's caller's.
  have hstk : ∀ q, scratchRet c.m0 c.N q → c.base.toNat + 1328 ≤ q.toNat →
      d'.dmem.get? q = d.dmem.get? q := fun q hq hq' ↦
    hpost.2.2.2.1 q fun h' ↦ by
      rcases h' with h' | h' | h' | h'
      · exact cr.stk_not_own C hq h'
      · rw [scratch_iff (by omega), hrd] at h'
        omega
      · rcases hG q h' with ⟨h1, -⟩ | h1
        · rw [C.inLoc_iff] at h1
          omega
        · exact C.stk_not_fresh hq (hOf q h1)
      · exact not_isNone_of_isSome (cr.stk_mapped C hq) h'
  obtain ⟨hsaves, hret⟩ := cr.keep_top C hstk
  -- A byte of the stack, the slot, `TABLE` or the other blocks: not the runtime's, mapped, none of
  -- `O`'s.
  have hsolid : ∀ z ∈ stackRegion c.m0 c.N :: (c.slot, 8) :: ((c.tab, tableBytes) :: P ++ Q), ∀ i < z.2,
      ¬ σ.own (z.1 + BitVec.ofNat 64 i) ∧ (d.dmem.get? (z.1 + BitVec.ofNat 64 i)).isSome ∧
        ¬ InRegions O (z.1 + BitVec.ofNat 64 i) := by
    intro z hz i hi
    have hzw : NoWrap z.1 z.2 := hdisj.1 z (by
      simp only [List.mem_cons, List.mem_append] at hz ⊢; tauto)
    have hzO : ∀ b ∈ O, Apart z.1 z.2 b.1 b.2 := fun b hb' ↦ by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | rfl | rfl | hz | hz
      · exact hx b (.inr (.inl (.inr hb')))
      · exact hy b (.inl (.inr hb'))
      · exact hPO _ (.inl rfl) b hb'
      · exact hPO z (.inr hz) b hb'
      · exact apart_symm (hPOQ b (.inr hb') z hz)
    have hnO : ¬ InRegions O (z.1 + BitVec.ofNat 64 i) := fun ⟨b, hb', hq⟩ ↦
      not_inRange_of_apart hzw (hdisj.1 b (by simp [hb'])) (hzO b hb') (inRange_off0 hi) hq
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | rfl | rfl | hz | hz
    · exact ⟨cr.stk_not_own C (inRange_off0 hi), cr.stk_mapped C (inRange_off0 hi), hnO⟩
    · exact ⟨cr.g_not_own C (.inl (inRange_off0 hi)), cr.slot_mapped C i hi, hnO⟩
    · refine ⟨fun ho ↦ C.g_not_fresh' (inRange_off0 hi) (cr.own_fresh ho), cr.tab_mapped C i hi, hnO⟩
    all_goals
      have hzb : z ∈ B := by rw [hbl]; simp [hz]
      exact ⟨cr.fr.2.2.1.1 z (cr.live z hzb).1 i hi, (cr.live z hzb).2.1 i hi, hnO⟩
  -- The new blocks' bytes were the runtime's, unmapped, or `O`'s.
  have hNfresh : ∀ b ∈ N, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (d.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ InRegions O (b.1 + BitVec.ofNat 64 i) :=
    fun b hb' i hi ↦ by
      rcases hmv with he | hmv
      · subst he; exact .inr (.inr ⟨b, hb', inRange_off0 hi⟩)
      · exact ((hmv b hb').2.2 i hi).1
  have hdisj' : Disjoint (stackRegion c.m0 c.N :: (c.slot, 8) :: ((c.tab, tableBytes) :: P ++ N ++ Q)) :=
    disjoint_replace hdisj (fun b hb' ↦ (hlive b hb').2.2) hNp fun b hb' z hz ↦
      apart_of_pred (P := fun q ↦ σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions O q)
        (by
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
          rcases hz with rfl | rfl | rfl | hz | hz
          · show 0 < c.N + 8; omega
          · show 0 < 8; decide
          · show 0 < tableBytes; decide
          all_goals exact cr.pos z (by rw [hbl]; simp [hz]))
        (hNpos b hb') (hdisj.1 z (by
          simp only [List.mem_cons, List.mem_append] at hz ⊢; tauto))
        (fun i hi hq ↦ by
          obtain ⟨n1, n2, n3⟩ := hsolid z hz i hi
          rcases hq with hq | hq | hq
          · exact n1 hq
          · exact not_isNone_of_isSome n2 hq
          · exact n3 hq)
        (hNfresh b hb')
  have hmem' : ∀ b, b ∈ P ++ N ++ Q ↔ (b ∈ P ++ O ++ Q ∧ b ∉ O) ∨ b ∈ N := fun b ↦ by
    simp only [List.mem_append]
    constructor
    · rintro ((hb' | hb') | hb')
      · exact .inl ⟨.inl (.inl hb'), hPO' b hb'⟩
      · exact .inr hb'
      · exact .inl ⟨.inr hb', hQO b hb'⟩
    · rintro (⟨(hb' | hb') | hb', hn⟩ | hb')
      · exact .inl (.inl hb')
      · exact absurd hb' hn
      · exact .inr hb'
      · exact .inl (.inr hb')
  refine
    { hole := cr.hole.trans hhk
      fr := hfr
      saves := hsaves
      ret := hret
      live := fun b hb' ↦ by
        rcases (hmem' b).1 hb' with ⟨hb1, hb2⟩ | hb1
        · rw [← hbl] at hb1
          obtain ⟨hl, hm, hw⟩ := cr.live b hb1
          have hl' := (hswap b).2 (.inl ⟨hl, hb2⟩)
          exact ⟨hl', (hpost.2.2.1.2.2 b hl').1, hw⟩
        · exact hlive b hb1
      disj := by simpa only [List.cons_append] using hdisj'
      swap := by
        refine LiveSwap.step (hbl ▸ cr.swap) hswap hmem' fun b hb0 _ hbO ↦ ?_
        have hp := cr.pos b (hO b hbO)
        rcases cr.fresh b (hO b hbO) 0 hp with h' | h'
        · exact C.rtpre.2.2.1.1 b hb0 0 hp h'
        · exact not_isNone_of_isSome ((C.rtpre.2.2.1.2.2 b hb0).1 0 hp) h'
      fresh := fun b hb' i hi ↦ by
        rcases (hmem' b).1 hb' with ⟨hb1, -⟩ | hb1
        · exact cr.fresh b (hbl ▸ hb1) i hi
        · rcases hNfresh b hb1 i hi with h' | h' | h'
          · exact cr.own_fresh h'
          · exact (cr.fr.none_at h').elim (fun h ↦ h.elim .inl False.elim) .inr
          · exact hOf _ h'
      pos := fun b hb' ↦ by
        rcases (hmem' b).1 hb' with ⟨hb1, -⟩ | hb1
        · exact cr.pos b (hbl ▸ hb1)
        · exact hNpos b hb1 }

/-- **A lookup's 16 bytes stay** as at the entry. -/
theorem lookup (C : CCtx c) (cr : CCarry c σ B d) {l : Label} (hl : l ∈ lookupLabels) :
    BytesAt d.dmem (addrOf l) Field.Inv.spillBytes := by
  obtain ⟨hbs, -, -⟩ := C.consts.1 l hl
  refine BytesAt.of_agree hbs fun i hi ↦ ?_
  have hp : ConstByte (addrOf l + BitVec.ofNat 64 i) :=
    .inl ⟨l, hl, inRange_off0 (by simpa [Field.Inv.spillBytes] using hi)⟩
  obtain ⟨ho, hm, hs⟩ := C.const_solid hp
  exact cr.fr.get_eq ho (C.const_not_w hp) id hm

/-- **The module's constants**, for a call from the frame's base. -/
theorem consts (C : CCtx c) (cr : CCarry c σ B d) (hr : rspOf d = c.base) :
    HintsConsts σ d c.S := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat
  have := c.N_eq; have := c.S_eq
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 1376 := by rw [hr, hb]
  have h := C.consts.of_agree (m' := d) (n' := c.S) (fun p hp ↦ ?_) hT (by omega) (by omega) (by omega)
  · exact NewProof.HintsConsts.re h fun p hp ho ↦ C.const_not_fresh hp (cr.own_fresh ho)
  · obtain ⟨ho, hm, hs⟩ := C.const_solid hp
    exact cr.fr.get_eq ho (C.const_not_w hp) id hm

/-- **The constants are apart** from a region of the stack and the blocks. -/
theorem constsOff (C : CCtx c) (cr : CCarry c σ B d) {o n : Nat} (hon : o + n ≤ 1320)
    (hn : 0 < n) {L : List Region} (hL : ∀ b ∈ L, b ∈ B) :
    ConstsOff ((c.base + BitVec.ofNat 64 o, n) :: L) := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat
  have := c.N_eq; have := c.S_eq
  have hstk : ∀ (a : BitVec 64) (k : Nat), 0 < k → NoWrap a k → (∀ i < k, ConstByte (a + BitVec.ofNat 64 i)) →
      ∀ r ∈ (c.base + BitVec.ofNat 64 o, n) :: L, Apart a k r.1 r.2 := by
    intro a k hk hnw hc r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact apart_of_pred hk hn hnw (P := fun q ↦ scratchRet c.m0 c.N q)
        (fun i hi hq ↦ (C.const_solid (hc i hi)).2.2 hq) fun j hj ↦ by
          rw [C.stk_iff, add_off, toNat_add_of_lt (by omega)]; omega
    · exact apart_of_pred hk (cr.pos r (hL r hr)) hnw (P := Fresh0 c)
        (fun i hi hq ↦ C.const_not_fresh (hc i hi) hq) (cr.fresh r (hL r hr))
  intro r hr
  refine ⟨fun l hl ↦ hstk _ 16 (by decide) (C.consts.1 l hl).2.2.1
    (fun i hi ↦ .inl ⟨l, hl, inRange_off0 hi⟩) r hr, hstk _ 6144 (by decide) C.consts.2.2.1
    (fun i hi ↦ .inr (.inl (inRange_off0 hi))) r hr, hstk _ 8 (by decide) C.consts.2.1.2.1.2.1
    (fun i hi ↦ .inr (.inr (inRange_off0 hi))) r hr⟩

/-- **An object on the stack and some of the blocks, for a call from the frame's base.** -/
theorem heapOk (C : CCtx c) (cr : CCarry c σ B d) (hr : rspOf d = c.base) {o n : Nat}
    (ho : 8 ≤ o) (hon : o + n ≤ 1328) (hn : 0 < n) {L : List Region} (hL : L.Sublist B) :
    HeapOk σ d c.S (c.base + BitVec.ofNat 64 o, n) L := by
  have hT := C.T; have htop := C.top; have hb := C.base_toNat
  have := c.N_eq; have := c.S_eq
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 1376 := by rw [hr, hb]
  have hob : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := toNat_add_of_lt (by omega)
  have hin : ∀ i < n, scratchRet c.m0 c.N (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [C.stk_iff, add_off, toNat_add_of_lt (by omega)]; omega
  have hsd : (stackRegion d c.S).1.toNat = (rspOf c.m0).toNat - c.N := by
    simp only [stackRegion]
    rw [KeccakGkr.toNat_sub_of_le (by omega), hrd]
    omega
  have hLB : ∀ b ∈ L, b ∈ B := fun b hb' ↦ hL.subset hb'
  have hsL : ∀ b ∈ L, Apart (stackRegion d c.S).1 (stackRegion d c.S).2 b.1 b.2 := fun b hb' ↦ by
    have h := cr.blk_stk (hLB b hb')
    unfold Apart at h ⊢
    rw [C.stk_toNat, show (stackRegion c.m0 c.N).2 = c.N + 8 from rfl] at h
    rw [hsd, show (stackRegion d c.S).2 = c.S + 8 from rfl]
    omega
  have hoL : ∀ b ∈ L, Apart (c.base + BitVec.ofNat 64 o) n b.1 b.2 := fun b hb' ↦
    apart_of_pred hn (cr.pos b (hLB b hb')) (by unfold NoWrap; omega) (P := Fresh0 c)
      (fun i hi hq ↦ C.stk_not_fresh (hin i hi) hq) (cr.fresh b (hLB b hb'))
  refine ⟨fun b hb' ↦ cr.live b (hLB b hb'), fun i hi ↦ cr.stk_mapped C (hin i hi),
    ⟨fun r hr' ↦ ?_, ?_⟩, fun q ⟨r, hr', hq⟩ ↦ ?_, fun l hl i hi hq ↦ ?_⟩
  · simp only [List.mem_cons] at hr'
    rcases hr' with rfl | rfl | hr'
    · unfold NoWrap; rw [hsd, show (stackRegion d c.S).2 = c.S + 8 from rfl]; omega
    · show NoWrap (c.base + BitVec.ofNat 64 o) n; unfold NoWrap; omega
    · exact cr.disj.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (hLB r hr'))))
  · refine List.Pairwise.cons (fun r hr' ↦ ?_) (List.Pairwise.cons hoL ?_)
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · unfold Apart; rw [hsd, show (stackRegion d c.S).2 = c.S + 8 from rfl, hob]; omega
      · exact hsL r hr'
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
        cr.disj.2).2).2).2.sublist hL
  · rw [List.mem_singleton] at hr'
    subst hr'
    obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact cr.stk_not_own C (hin i hi)
  · obtain ⟨j, hj, he⟩ := inRange_elim hq
    exact C.rtpre.2.2.2.2.2 l hl i hi (he ▸ hin j hj)

/-- A part of a block handed out is the run's. -/
theorem blkIn (C : CCtx c) (cr : CCarry c σ B d) {ro : Prop} {b : BitVec 64} {o m n : Nat} (hb : (b, n) ∈ B) (h : o + m ≤ n) :
    c.run.Has d.dmem ro (b + BitVec.ofNat 64 o) m := fun i hi ↦ by
  rw [add_off]
  exact C.ok.has_live cr.fr.2.1 cr.fr.2.2.1 (cr.live _ hb).1 (o + i) (by omega)

end CCarry

end

end ProverX64V3Clmul.Hints.ClosureProof
