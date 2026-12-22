module

public import ProverX64V3Clmul.Hints.New.First

/-!
# `GPow::new`: what the run keeps

- `NCall`, `NCtx`: a call of `GPow::new` and its entry's facts; `S` the callees' stack below the
  frame's base (`T + 112`), `N` the function's.
- `NCarry`: what the run keeps with the blocks `B` handed out so far: the runtime's state (`Frame`,
  writes on the stack and to fresh bytes, nothing given), the pushes, the return address, the blocks
  live, apart from the stack and `out`, fresh at the entry.
- `NCarry.write`: the function's own writes, to its locals and to the blocks.
- `NCarry.rtPre`: the runtime's precondition at a call from the frame's base.
-/

namespace ProverX64V3Clmul.Hints.NewProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Hints.ExtendProof (add_off inRange_elim not_inRange_of_apart apart_of_pred
  disjoint_replace not_mem_both LiveSwap.step)

@[expose] public section

/-- A call of `GPow::new`. -/
structure NCall where
  rt : Runtime
  T : Nat
  σ0 : RtState
  m0 : MachineData

namespace NCall

variable (c : NCall)

/-- The callees' stack, below the frame's base. -/
def S : Nat := c.T + extendFrame
/-- The function's stack, below RSP. -/
def N : Nat := c.S + gpowNewFrame
/-- The frame's base, the return slot of the calls. -/
abbrev base : BitVec 64 := stackBelow c.m0 gpowNewFrame
/-- `out`. -/
abbrev out : BitVec 64 := reg c.m0 .rdi
/-- The local `GPow`, at RSP `120`. -/
abbrev loc : BitVec 64 := c.base + BitVec.ofNat 64 128

theorem S_eq : c.S = c.T + 112 := by simp only [S, extendFrame]
theorem N_eq : c.N = c.T + 1424 := by simp only [N, S, extendFrame, gpowNewFrame]

end NCall

variable [Kraken.Labels]

/-- **The entry's facts.** -/
structure NCtx (c : NCall) : Prop where
  pre : GPowNewPre c.rt c.S c.σ0 c.m0
  hT : 48 ≤ c.T

/-- A byte the runtime owned or that was unmapped at the entry. -/
def Fresh0 (c : NCall) (p : BitVec 64) : Prop := c.σ0.own p ∨ (c.m0.dmem.get? p).isNone

/-- Where the run writes: the entry's stack and fresh bytes. -/
def Wn (c : NCall) (p : BitVec 64) : Prop := scratch c.m0 c.N p ∨ Fresh0 c p

/-- The locals and the calls' return slot: region 0's first 1288 bytes. -/
def InLoc (c : NCall) (p : BitVec 64) : Prop := InRange c.base 1288 p

/-- **What the run keeps**, the blocks `B` handed out. -/
structure NCarry (c : NCall) (σ : RtState) (B : List Region) (d : MachineData) : Prop where
  fr : Frame c.rt c.σ0 σ (Wn c) (fun _ ↦ False) c.m0 d
  saves : ∀ x ∈ saved, WordAt d.dmem (c.base + BitVec.ofNat 64 x.1) 8 (reg c.m0 x.2).toNat
  ret : ∀ j < 8, d.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
    c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)
  live : BlocksLive σ d.dmem B
  disj : Disjoint (stackRegion c.m0 c.N :: (c.out, gpowBytes) :: B)
  swap : LiveSwap c.σ0 σ [] B
  fresh : ∀ b ∈ B, ∀ j < b.2, Fresh0 c (b.1 + BitVec.ofNat 64 j)
  pos : ∀ b ∈ B, 0 < b.2

end

/-! ## The entry -/

public section

variable [Kraken.Labels] {c : NCall}

namespace NCtx

variable (C : NCtx c)
include C

theorem rtpre : RtPre c.rt c.N c.σ0 c.m0 := C.pre.1
theorem df0 : c.m0.df = false := C.pre.2.1
theorem align : (rspOf c.m0).toNat % 16 = 8 := C.pre.2.2.1
theorem consts : HintsConsts c.σ0 c.m0 c.N := C.pre.2.2.2.1
theorem heap : HeapOk c.σ0 c.m0 c.N (c.out, gpowBytes) [] := C.pre.2.2.2.2.1
theorem coff : ConstsOff [(c.out, gpowBytes)] := C.pre.2.2.2.2.2

theorem T : c.N ≤ (rspOf c.m0).toNat := C.rtpre.1.1
theorem top : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := C.rtpre.1.2.1

theorem base_toNat : c.base.toNat = (rspOf c.m0).toNat - 1312 :=
  stackBelow_toNat (by have := C.T; have := c.N_eq; simp only [gpowNewFrame]; omega)

/-- A byte of the entry's stack (`scratchRet`), as numbers. -/
theorem stk_iff {q : BitVec 64} :
    scratchRet c.m0 c.N q ↔ (rspOf c.m0).toNat - c.N ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat + 8 :=
  scratchRet_iff C.T C.top

theorem scr_iff {q : BitVec 64} :
    scratch c.m0 c.N q ↔ (rspOf c.m0).toNat - c.N ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat :=
  scratch_iff C.T

theorem disj0 : Disjoint [stackRegion c.m0 c.N, (c.out, gpowBytes)] := C.heap.2.2.1

theorem out_noWrap : NoWrap c.out gpowBytes := C.disj0.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem stk_out : Apart (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 c.out gpowBytes :=
  List.rel_of_pairwise_cons C.disj0.2 List.mem_cons_self

theorem stk_toNat : (stackRegion c.m0 c.N).1.toNat = (rspOf c.m0).toNat - c.N := by
  simp only [stackRegion]
  exact KeccakGkr.toNat_sub_of_le C.T

/-- `out`, as numbers: apart from the entry's stack. -/
theorem out_apart : c.out.toNat + gpowBytes ≤ (rspOf c.m0).toNat - c.N ∨
    (rspOf c.m0).toNat + 8 ≤ c.out.toNat := by
  have h := C.stk_out
  have := C.T
  unfold Apart at h
  rw [C.stk_toNat, show (stackRegion c.m0 c.N).2 = c.N + 8 from rfl] at h
  omega

/-- A byte of the locals is on the entry's stack. -/
theorem loc_scratch {q : BitVec 64} (hq : InLoc c q) : scratch c.m0 c.N q := by
  have := C.base_toNat; have := C.T; have := C.top; have := c.N_eq; have := c.S_eq
  unfold InLoc at hq
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), C.base_toNat] at hq
  rw [C.scr_iff]
  omega

/-- **No byte of the entry's stack is fresh.** -/
theorem stk_not_fresh {q : BitVec 64} (hq : scratchRet c.m0 c.N q) : ¬ Fresh0 c q := by
  rintro (h | h)
  · exact C.rtpre.2.2.2.1 q hq h
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact not_isNone_of_isSome (C.rtpre.1.2.2 i hi) h

/-- **No byte of `out` is fresh.** -/
theorem out_not_fresh {q : BitVec 64} (hq : InRange c.out gpowBytes q) : ¬ Fresh0 c q := by
  rintro (h | h)
  · exact C.heap.2.2.2.1 q ⟨_, List.mem_singleton_self _, hq⟩ h
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact not_isNone_of_isSome (C.heap.2.1 i hi) h

end NCtx

omit [Kraken.Labels] in
/-- **Gifts absorbed**: bytes given that the runtime owned or that were unmapped at the start, or
written and not the runtime's at the end. -/
theorem Frame.absorb {rt : Runtime} {σ0 σ : RtState} {W G : BitVec 64 → Prop} {m0 m : MachineData}
    [Kraken.Labels] (h : Frame rt σ0 σ W G m0 m)
    (hG : ∀ p, G p → (σ0.own p ∨ (m0.dmem.get? p).isNone) ∨ (W p ∧ ¬ σ.own p)) :
    Frame rt σ0 σ W (fun _ ↦ False) m0 m := by
  obtain ⟨hk, hinv, hla, hs, ho, hgs⟩ := h
  refine ⟨hk, hinv, hla, fun p hp ↦ hs p fun h ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
  · rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hG p h with (h | h) | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inl h.1)
    · exact .inr (.inr (.inr h))
  · rcases ho p hp with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rcases hG p h with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact absurd hp h.2

namespace NCarry

variable {σ : RtState} {B : List Region} {d : MachineData}

theorem own_fresh (cr : NCarry c σ B d) {q : BitVec 64} (ho : σ.own q) : Fresh0 c q := by
  rcases cr.fr.2.2.2.2.1 q ho with h | h | h
  · exact .inl h
  · exact .inr h
  · exact h.elim

theorem stk_not_own (C : NCtx c) (cr : NCarry c σ B d) {q : BitVec 64} (hq : scratchRet c.m0 c.N q) :
    ¬ σ.own q := fun ho ↦ C.stk_not_fresh hq (cr.own_fresh ho)

theorem stk_mapped (C : NCtx c) (cr : NCarry c σ B d) {q : BitVec 64} (hq : scratchRet c.m0 c.N q) :
    (d.dmem.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  exact cr.fr.1 _ (C.rtpre.1.2.2 i hi)

theorem out_not_own (C : NCtx c) (cr : NCarry c σ B d) {q : BitVec 64} (hq : InRange c.out gpowBytes q) :
    ¬ σ.own q := fun ho ↦ C.out_not_fresh hq (cr.own_fresh ho)

/-- A byte of the blocks is not the runtime's. -/
theorem blk_not_own (cr : NCarry c σ B d) {q : BitVec 64} (hq : InRegions B q) : ¬ σ.own q := by
  obtain ⟨b, hb, hq⟩ := hq
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  exact cr.fr.2.2.1.1 b (cr.live b hb).1 i hi

/-- A block is apart from the entry's stack. -/
theorem blk_stk (cr : NCarry c σ B d) {b : Region} (hb : b ∈ B) :
    Apart (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 b.1 b.2 :=
  List.rel_of_pairwise_cons cr.disj.2 (List.mem_cons_of_mem _ hb)

/-- A byte of the blocks is not on the entry's stack. -/
theorem blk_not_stk (C : NCtx c) (cr : NCarry c σ B d) {q : BitVec 64} (hq : InRegions B q) :
    ¬ scratchRet c.m0 c.N q := fun hs ↦ by
  obtain ⟨b, hb, hq⟩ := hq
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  exact C.stk_not_fresh hs (cr.fresh b hb i hi)

/-- **The frame above the locals** (the pushes, the return address), where memory agrees. -/
theorem keep_top (C : NCtx c) (cr : NCarry c σ B d) {d' : MachineData}
    (hag : ∀ q, scratchRet c.m0 c.N q → c.base.toNat + 1288 ≤ q.toNat → d'.dmem.get? q = d.dmem.get? q) :
    (∀ x ∈ saved, WordAt d'.dmem (c.base + BitVec.ofNat 64 x.1) 8 (reg c.m0 x.2).toNat) ∧
      ∀ j < 8, d'.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
        c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) := by
  have hb := C.base_toNat; have := C.T; have := C.top; have := c.N_eq; have := c.S_eq
  refine ⟨fun x hx ↦ (cr.saves x hx).of_agree fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have hx' : 1288 ≤ x.1 ∧ x.1 + 8 ≤ 1312 := by
      simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> decide
    rw [add_off]
    refine hag _ ?_ ?_
    · rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega
    · rw [toNat_add_of_lt (by omega)]; omega
  · have e : rspOf c.m0 + BitVec.ofNat 64 j = c.base + BitVec.ofNat 64 (1312 + j) :=
      (frame_add (m0 := c.m0) 1312 j).symm
    rw [e, hag _ (by rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega)
      (by rw [toNat_add_of_lt (by omega)]; omega), ← e]
    exact cr.ret j hj

/-- **The function's own writes**, to its locals and to the blocks: the run keeps what it kept. -/
theorem write (C : NCtx c) (cr : NCarry c σ B d) {d' : MachineData} (hk : Kept d.dmem d'.dmem)
    (hso : SameOutside d.dmem d'.dmem (fun q ↦ InLoc c q ∨ InRegions B q)) : NCarry c σ B d' := by
  have hb := C.base_toNat; have := C.T; have := C.top; have := c.N_eq; have := c.S_eq
  have hin : ∀ q, InLoc c q → scratchRet c.m0 c.N q := fun q hq ↦
    ExtendProof.scratchRet_of_scratch (C.loc_scratch hq)
  have hfr := (IndexNewProof.Frame.ext cr.fr hk hso (fun q hq ↦ hq.elim
      (fun hq ↦ cr.stk_not_own C (hin q hq)) cr.blk_not_own)
    (fun l hl i hi hq ↦ hq.elim (fun hq ↦ C.rtpre.2.2.2.2.2 l hl i hi (hin _ hq))
      fun ⟨b, hb', h1⟩ ↦ cr.fr.2.2.2.2.2.2.1 b (cr.live b hb').1 l hl i hi h1)).mono
    (fun q hq ↦ hq.elim id fun hq ↦ hq.elim (fun hq ↦ .inl (C.loc_scratch hq)) fun ⟨b, hb', h1⟩ ↦ by
      obtain ⟨i, hi, rfl⟩ := inRange_elim h1
      exact .inr (cr.fresh b hb' i hi))
    fun _ h ↦ h
  obtain ⟨hs, hr⟩ := cr.keep_top C (d' := d') fun q hq hq' ↦ hso q fun h ↦ h.elim
    (fun h ↦ by
      unfold InLoc at h
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
      omega)
    fun h ↦ cr.blk_not_stk C h hq
  exact ⟨hfr, hs, hr, fun b hb' ↦ ⟨(cr.live b hb').1, fun i hi ↦ hk _ ((cr.live b hb').2.1 i hi),
    (cr.live b hb').2.2⟩, cr.disj, cr.swap, cr.fresh, cr.pos⟩

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem rtPre (C : NCtx c) (cr : NCarry c σ B d) (hr : rspOf d = c.base) : RtPre c.rt c.S σ d := by
  have hT := C.T
  have htop := C.top
  have hb := C.base_toNat
  have := c.N_eq; have := c.S_eq
  have hsub : ∀ q, scratchRet d c.S q → scratchRet c.m0 c.N q := fun q hq ↦ by
    rw [scratchRet_iff (by rw [hr, hb]; omega) (by rw [hr, hb]; omega), hr, hb] at hq
    rw [C.stk_iff]
    omega
  refine ⟨⟨by rw [hr, hb]; omega, by rw [hr, hb]; omega, fun i hi ↦ ?_⟩, cr.fr.2.1, cr.fr.2.2.1,
    fun q hq ↦ cr.stk_not_own C (hsub q hq), cr.fr.2.2.2.2.2,
    fun l hl i hi hq ↦ C.rtpre.2.2.2.2.2 l hl i hi (hsub _ hq)⟩
  refine cr.stk_mapped C (hsub _ ?_)
  rw [scratchRet_iff (by rw [hr, hb]; omega) (by rw [hr, hb]; omega),
    toNat_add_of_lt (by rw [KeccakGkr.toNat_sub_of_le (by rw [hr, hb]; omega)]; rw [hr, hb]; omega),
    KeccakGkr.toNat_sub_of_le (by rw [hr, hb]; omega)]
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 1312 := by rw [hr, hb]
  omega

/-- **A call from the frame's base that replaces the blocks `O` by `N`**, given locals it leaves
unowned and `O`: the run keeps what it kept. -/
theorem call (C : NCtx c) (cr : NCarry c σ B d) (hr : rspOf d = c.base) {σ' : RtState}
    {d' : MachineData} {G : BitVec 64 → Prop} {P O N Q : List Region}
    (hpost : RtPost c.rt c.S σ σ' G d d')
    (hG : ∀ q, G q → (InLoc c q ∧ ¬ σ'.own q) ∨ InRegions O q) (hbl : B = P ++ O ++ Q)
    (hlive : BlocksLive σ' d'.dmem N) (hswap : LiveSwap σ σ' O N) (hmv : Moved c.S σ σ' d d' O N)
    (hNp : N.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hNpos : ∀ b ∈ N, 0 < b.2) :
    NCarry c σ' (P ++ N ++ Q) d' := by
  have hT := C.T
  have htop := C.top
  have hb := C.base_toNat
  have := c.N_eq; have := c.S_eq
  have hrd : (rspOf d).toNat = (rspOf c.m0).toNat - 1312 := by rw [hr, hb]
  have hO : ∀ b ∈ O, b ∈ B := fun b hb ↦ by rw [hbl]; simp [hb]
  have hdisj := cr.disj
  rw [hbl] at hdisj
  have hdp := hdisj.2
  simp only [List.pairwise_cons, List.pairwise_append, List.mem_append, List.mem_cons] at hdp
  obtain ⟨hx, ⟨hy, ⟨⟨-, -, hPO⟩, -, hPOQ⟩⟩⟩ := hdp
  have hPO' : ∀ b ∈ P, b ∉ O := fun b hb hb' ↦ not_mem_both hPO hb hb' (cr.pos b (hO b hb'))
  have hQO : ∀ b ∈ Q, b ∉ O := fun b hb hb' ↦
    not_mem_both (fun a ha b hb ↦ (hPOQ a (.inr ha) b hb)) hb' hb (cr.pos b (hO b hb'))
  have hscr : ∀ q, scratch d c.S q → scratch c.m0 c.N q := fun q hq ↦ by
    rw [scratch_iff (by omega), hrd] at hq
    rw [C.scr_iff]
    omega
  have hOf : ∀ q, InRegions O q → Fresh0 c q := fun q ⟨b, hb', h1⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_elim h1
    exact cr.fresh b (hO b hb') i hi
  have hfr := Frame.absorb ((cr.fr.trans (Frame.of_post hpost)).mono
    (fun q hq ↦ hq.elim id fun hq ↦ .inl (hscr q hq)) (G' := G) fun q hq ↦ hq.elim False.elim id)
    fun q hq ↦ (hG q hq).elim (fun h ↦ .inr ⟨.inl (C.loc_scratch h.1), h.2⟩) fun h ↦ .inl (hOf q h)
  -- The frame above the locals is the callee's caller's.
  have hstk : ∀ q, scratchRet c.m0 c.N q → c.base.toNat + 1288 ≤ q.toNat →
      d'.dmem.get? q = d.dmem.get? q := fun q hq hq' ↦
    hpost.2.2.2.1 q fun h' ↦ by
      rcases h' with h' | h' | h' | h'
      · exact cr.stk_not_own C hq h'
      · rw [scratch_iff (by omega), hrd] at h'
        omega
      · rcases hG q h' with ⟨h1, -⟩ | h1
        · unfold InLoc at h1
          rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h1
          omega
        · exact C.stk_not_fresh hq (hOf q h1)
      · exact not_isNone_of_isSome (cr.stk_mapped C hq) h'
  obtain ⟨hsaves, hret⟩ := cr.keep_top C hstk
  -- A byte of the stack, of `out` or of the other blocks: not the runtime's, mapped, none of `O`'s.
  have hsolid : ∀ z ∈ stackRegion c.m0 c.N :: (c.out, gpowBytes) :: (P ++ Q), ∀ i < z.2,
      ¬ σ.own (z.1 + BitVec.ofNat 64 i) ∧ (d.dmem.get? (z.1 + BitVec.ofNat 64 i)).isSome ∧
        ¬ InRegions O (z.1 + BitVec.ofNat 64 i) := by
    intro z hz i hi
    have hzw : NoWrap z.1 z.2 := hdisj.1 z (by
      simp only [List.mem_cons, List.mem_append] at hz ⊢; tauto)
    have hzO : ∀ b ∈ O, Apart z.1 z.2 b.1 b.2 := fun b hb' ↦ by
      simp only [List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | rfl | hz | hz
      · exact hx b (.inr (.inl (.inr hb')))
      · exact hy b (.inl (.inr hb'))
      · exact hPO z hz b hb'
      · exact apart_symm (hPOQ b (.inr hb') z hz)
    have hnO : ¬ InRegions O (z.1 + BitVec.ofNat 64 i) := fun ⟨b, hb', hq⟩ ↦
      not_inRange_of_apart hzw (hdisj.1 b (by simp [hb'])) (hzO b hb') (inRange_off0 hi) hq
    simp only [List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | rfl | hz | hz
    · exact ⟨cr.stk_not_own C (inRange_off0 hi), cr.stk_mapped C (inRange_off0 hi), hnO⟩
    · exact ⟨cr.out_not_own C (inRange_off0 hi), cr.fr.1 _ (C.heap.2.1 i hi), hnO⟩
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
  have hdisj' : Disjoint (stackRegion c.m0 c.N :: (c.out, gpowBytes) :: (P ++ N ++ Q)) :=
    disjoint_replace hdisj (fun b hb' ↦ (hlive b hb').2.2) hNp fun b hb' z hz ↦
      apart_of_pred (P := fun q ↦ σ.own q ∨ (d.dmem.get? q).isNone ∨ InRegions O q)
        (by
          simp only [List.mem_cons, List.mem_append] at hz
          rcases hz with rfl | rfl | hz | hz
          · show 0 < c.N + 8; omega
          · show 0 < gpowBytes; decide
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
    { fr := hfr
      saves := hsaves
      ret := hret
      live := fun b hb' ↦ by
        rcases (hmem' b).1 hb' with ⟨hb1, hb2⟩ | hb1
        · rw [← hbl] at hb1
          obtain ⟨hl, hm, hw⟩ := cr.live b hb1
          exact ⟨(hswap b).2 (.inl ⟨hl, hb2⟩), fun i hi ↦ hpost.1.2 _ (hm i hi), hw⟩
        · exact hlive b hb1
      disj := hdisj'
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
          · exact .inr (isNone_of_kept cr.fr.1 h')
          · exact hOf _ h'
      pos := fun b hb' ↦ by
        rcases (hmem' b).1 hb' with ⟨hb1, -⟩ | hb1
        · exact cr.pos b (hbl ▸ hb1)
        · exact hNpos b hb1 }

end NCarry

end

end ProverX64V3Clmul.Hints.NewProof
