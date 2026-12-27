module

public import ProverAsm.Contract.Prove.TranscriptAnnounce
public import ProverAsm.Transcript.X64Tier.Init.Kit
public import ProverAsm.Transcript.X64Tier.Push
public import ProverAsm.Transcript.X64Tier.AddRoot.Store

/-!
# `announce_public` inlined into `cpu::prove_execution`: the state between two scalars

An inlined `add_scalar` is a call of the method with no `call`: the callee's frame is the enclosing one and its stack is
what its own callees use. So the generic push (`Transcript.X64Tier.Push`) applies to a virtual call: the machine with
the
registers `R0`, RSP 8 above the enclosing one (`8` modulo `16`, as at an entry, the callees' return slot below it) and
RDI at the `ProverState` (`vm`, `VRegs`).

- `Base`: what holds at the fragment's start `m0`, with `n` bytes of stack below the virtual RSP: the stack, the frame
  and the round constants are data memory that the runtime does not own (`Held`);
- `St`: the state before a scalar: the `ProverState` at `960(%rsp)`, the runtime at some `σ` that owns only what it
owned
  at `m0` or what was not data memory then (`Rt0`), the proof's block made of such bytes, memory changed only in `Wr`;
- `St.pre`: the virtual call's precondition (`PsCallPre`); `St.grown`: the state after its return (`ProofGrown`).
-/

namespace ProverAsm.Transcript.X64Tier.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Commit.X64 (InRange.exists)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

/-- A byte the runtime owned at `m0`, or that was not data memory then. -/
def Rt0 (σ0 : RtState) (m0 : MachineData) (p : BitVec 64) : Prop := σ0.own p ∨ (m0.dmem.get? p).isNone

/-- A mapped byte is not unmapped. -/
theorem not_none {d : DataMem} {p : BitVec 64} (h : (d.get? p).isSome) : ¬ (d.get? p).isNone := fun hn => by
  rw [Option.isNone_iff_eq_none.mp hn] at h
  cases h

/-- **Writes to data memory leave the hole alone.** -/
theorem hole_of {m m' : MachineData} {W : BitVec 64 → Prop} (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → (m.dmem.get? p).isSome) : HoleKept m m' := fun p _ h => by
  rw [hs p fun hp => not_none (hW p hp) h]
  exact h

/-- A byte of data memory at `m0` that the runtime did not own. -/
def Held (σ0 : RtState) (m0 : MachineData) (p : BitVec 64) : Prop := ¬ σ0.own p ∧ (m0.dmem.get? p).isSome

theorem Held.not_rt {σ0 : RtState} {m0 : MachineData} {p : BitVec 64} (h : Held σ0 m0 p) : ¬ Rt0 σ0 m0 p := by
  rintro (ho | hn)
  · exact h.1 ho
  · have := h.2
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this

/-- The stack a virtual call uses, with the frame above it: `n` bytes below the frame's slot 8, then the frame's bytes
from there. -/
def stkFrame (m0 : MachineData) (n : Nat) : Region := (frameAt m0 8 - BitVec.ofNat 64 n, n + 2880)

/-- **What holds at the start** `m0`, with `n` bytes of stack below the virtual RSP. -/
structure Base [Kraken.Labels] (rt : Runtime) (n : Nat) (σ0 : RtState) (m0 : MachineData) : Prop where
  align : (rspOf m0).toNat % 16 = 0
  low : n ≤ (rspOf m0).toNat
  low16 : 16 ≤ n
  noWrap : NoWrap (rspOf m0) 2888
  apart0 : LiveApart σ0 m0.dmem
  held : ∀ p, InRange (stkFrame m0 n).1 (stkFrame m0 n).2 p → Held σ0 m0 p
  got : GotApart (stkFrame m0 n).1 (stkFrame m0 n).2
  rcHeld : ∀ i < rcSize, Held σ0 m0 (Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i)
  rcNoWrap : NoWrap Statement.TranscriptTier.rcAddr rcSize
  rcApart : Apart Statement.TranscriptTier.rcAddr rcSize (stkFrame m0 n).1 (stkFrame m0 n).2
  rc : RcAt m0.dmem

/-- The machine `d` with the registers of a virtual call. -/
def vm (R0 : Reg64s) (d : MachineData) : MachineData := { d with regs := R0 }

/-- The registers of the virtual calls: RSP 8 above the enclosing one, RDI at the `ProverState`. -/
def VRegs (m0 : MachineData) (R0 : Reg64s) : Prop :=
  R0.get64 .rsp = frameAt m0 8 ∧ R0.get64 .rdi = frameAt m0 960

theorem vregs_exists (m0 : MachineData) : ∃ R0, VRegs m0 R0 :=
  ⟨(m0.regs.set64 .rsp (frameAt m0 8)).set64 .rdi (frameAt m0 960),
    (NativeRustcX64.Sym.get64_set64_ne _ _ (by decide)).trans (NativeRustcX64.Sym.get64_set64_self _ _ _),
    NativeRustcX64.Sym.get64_set64_self _ _ _⟩

/-- What the fragment may write: the runtime's bytes, the stack below the virtual RSP, the `ProverState`, and the slot
of `duplex`'s challenge. -/
def Wr (σ0 : RtState) (n : Nat) (m0 : MachineData) (p : BitVec 64) : Prop :=
  Rt0 σ0 m0 p ∨ InRange (frameAt m0 8 - BitVec.ofNat 64 n) n p ∨ InRange (frameAt m0 960) psSize p ∨
    InRange (frameAt m0 480) scalarSize p

theorem heapOf_blocks (pv : VecHdr) : (heapOf pv).blocks = pv.block 1 := by
  simp [heapOf, PsHeap.blocks, VecHdr.block]

/-- **The state before a scalar.** -/
structure St [Kraken.Labels] (rt : Runtime) (n : Nat) (σ0 : RtState) (m0 : MachineData) (σ : RtState)
    (sponge : Sponge) (proof : List UInt8) (pv : VecHdr) (d : MachineData) : Prop where
  df : d.df = false
  inv : rt.Inv σ d.dmem
  liveApart : LiveApart σ d.dmem
  got : GotSlots σ d.dmem
  threads : SameThreads σ0 σ
  own : ∀ p, σ.own p → Rt0 σ0 m0 p
  blk : ∀ b ∈ pv.block 1, ∀ i < b.2, Rt0 σ0 m0 (b.1 + BitVec.ofNat 64 i)
  ps : ProverStateAt σ d.dmem (frameAt m0 960) sponge proof [] (heapOf pv)
  kept : KeptOff σ0.own m0.dmem d.dmem
  same : SameOutside m0.dmem d.dmem (Wr σ0 n m0)
  live : KeepsLive σ0 σ
  newLive : ∀ b ∈ σ.live, b ∈ σ0.live ∨ b ∈ pv.block 1
  hole : HoleKept m0 d

section
variable [Kraken.Labels] {rt : Runtime} {n : Nat} {σ0 : RtState} {m0 : MachineData}

/-- The base's address. -/
theorem Base.stk_toNat (hb : Base rt n σ0 m0) : (stkFrame m0 n).1.toNat = (rspOf m0).toNat + 8 - n := by
  have := hb.low
  show (frameAt m0 8 - BitVec.ofNat 64 n).toNat = _
  rw [Fragment.sub_toNat (by rw [Init.slotN hb.noWrap (by decide)]; omega), Init.slotN hb.noWrap (by decide)]

omit [Kraken.Labels] in
/-- The numbers of the stack region: from `n` bytes below `r + 8` to `r + 2888`. -/
theorem stk_sum {r n : Nat} (h2 : n ≤ r) (h3 : r + 2888 ≤ 2 ^ 64) :
    r + 8 - n + (n + 2880) = r + 2888 ∧ r + 2888 ≤ 2 ^ 64 := by
  omega

theorem Base.stk_noWrap (hb : Base rt n σ0 m0) : NoWrap (stkFrame m0 n).1 (stkFrame m0 n).2 := by
  have h1 := hb.stk_toNat
  have h2 := hb.low
  have h3 := hb.noWrap
  unfold NoWrap at h3 ⊢
  rw [h1, show (stkFrame m0 n).2 = n + 2880 from rfl, (stk_sum h2 h3).1]
  exact h3

/-- A byte of the stack, by its address. -/
theorem Base.low_iff (hb : Base rt n σ0 m0) {p : BitVec 64} : InRange (frameAt m0 8 - BitVec.ofNat 64 n) n p ↔
    (rspOf m0).toNat + 8 - n ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 := by
  have h1 : (frameAt m0 8 - BitVec.ofNat 64 n).toNat = _ := hb.stk_toNat
  have h2 := hb.low
  have h3 := hb.noWrap
  unfold NoWrap at h3
  rw [inRange_iff (by rw [h1]; omega), h1]
  omega

/-- A byte of the stack or the frame, by its address. -/
theorem Base.stk_iff (hb : Base rt n σ0 m0) {p : BitVec 64} : InRange (stkFrame m0 n).1 (stkFrame m0 n).2 p ↔
    (rspOf m0).toNat + 8 - n ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 2888 := by
  have h1 := hb.stk_toNat
  have h2 := hb.low
  have h3 := hb.noWrap
  unfold NoWrap at h3
  rw [inRange_iff hb.stk_noWrap, h1, show (stkFrame m0 n).2 = n + 2880 from rfl, (stk_sum h2 h3).1]

/-- The frame's slots are held. -/
theorem Base.slot_held (hb : Base rt n σ0 m0) {o : Nat} (ho : o < 2888) : Held σ0 m0 (frameAt m0 o) :=
  hb.held _ (hb.stk_iff.mpr (by have := hb.low16; rw [Init.slotN hb.noWrap ho]; omega))

variable {σ : RtState} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {d : MachineData}

/-- **A held byte** is data memory along the fragment, none of the runtime's and in no byte of the proof's block. -/
theorem St.held (h : St rt n σ0 m0 σ sponge proof pv d) {p : BitVec 64} (hp : Held σ0 m0 p) :
    (d.dmem.get? p).isSome ∧ ¬ σ.own p ∧ ∀ b ∈ pv.block 1, ¬ InRange b.1 b.2 p :=
  ⟨h.kept p hp.1 hp.2, fun ho => hp.not_rt (h.own p ho), fun b hb hin => by
    obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    exact hp.not_rt (h.blk b hb i hi)⟩

/-- The proof's blocks: live, mapped, not wrapping. -/
theorem St.block (h : St rt n σ0 m0 σ sponge proof pv d) : ∀ b ∈ pv.block 1,
    b ∈ σ.live ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := h.ps.2.1.2.1

/-- **A held region is apart from the proof's block.** -/
theorem St.apart_block (h : St rt n σ0 m0 σ sponge proof pv d) {a : BitVec 64} {k : Nat} (hk : 0 < k)
    (hnw : NoWrap a k) (hh : ∀ i < k, Held σ0 m0 (a + BitVec.ofNat 64 i)) :
    ∀ b ∈ pv.block 1, Apart a k b.1 b.2 := fun b hb =>
  apart_of_bytes hk (VecHdr.pos_of_mem hb (by decide)) hnw fun i hi => (h.held (hh i hi)).2.2 b hb

/-- The round constants are still at their label. -/
theorem St.rc (hb : Base rt n σ0 m0) (h : St rt n σ0 m0 σ sponge proof pv d) : RcAt d.dmem := by
  refine BytesAt.keep hb.rc h.same fun i hi hw => ?_
  have hi' : i < rcSize := Init.length_rc ▸ hi
  have h1 := hb.stk_iff (p := Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i)
  have h2 := not_inRange_of_apart hb.rcApart hb.rcNoWrap hb.stk_noWrap hi'
  rw [h1] at h2
  have hnw := hb.noWrap
  have hlow := hb.low
  have hq := hb.rcHeld i hi'
  clear hi h1
  generalize Statement.TranscriptTier.rcAddr + BitVec.ofNat 64 i = q at hw h2 hq
  rcases hw with hw | hw | hw | hw
  · exact absurd hw (Held.not_rt hq)
  · rw [hb.low_iff] at hw
    exact h2 (by omega)
  · have hw' := (Init.slot_inRange (o := 960) (n := 288) hnw (by decide) (by decide)).mp hw
    clear hw
    exact h2 (by omega)
  · have hw' := (Init.slot_inRange (o := 480) (n := 24) hnw (by decide) (by decide)).mp hw
    clear hw
    exact h2 (by omega)

/-- **The virtual call's precondition.** -/
theorem St.pre (hb : Base rt n σ0 m0) {R0 : Reg64s} (hR : VRegs m0 R0)
    (h : St rt n σ0 m0 σ sponge proof pv d) :
    PsCallPre rt n σ (reg (vm R0 d) .rdi) sponge proof [] (heapOf pv) [(Statement.TranscriptTier.rcAddr, rcSize)]
      (vm R0 d) := by
  have hrsp : rspOf (vm R0 d) = frameAt m0 8 := hR.1
  have hrdi : reg (vm R0 d) .rdi = frameAt m0 960 := hR.2
  have hlow := hb.low
  have hnw := hb.noWrap
  have hfb := Init.slotN hb.noWrap (o := 8) (by decide)
  have hal := hb.align
  have hsf := hb.stk_toNat
  have hstk : ∀ p, InRange (stkFrame m0 n).1 (n + 8) p → InRange (stkFrame m0 n).1 (stkFrame m0 n).2 p := fun p hp =>
    InRange.mono hp (by show n + 8 ≤ n + 2880; omega)
  have hregion : stackRegion (vm R0 d) n = ((stkFrame m0 n).1, n + 8) := by
    unfold stackRegion
    rw [hrsp]
    rfl
  have hscr : ∀ p, scratchRet (vm R0 d) n p → InRange (stkFrame m0 n).1 (n + 8) p := fun p hp => by
    unfold scratchRet at hp
    rw [hrsp] at hp
    exact hp
  have hpsH : ∀ i < psSize, Held σ0 m0 (frameAt m0 960 + BitVec.ofNat 64 i) := fun i hi => by
    rw [Init.frame_add]
    exact hb.slot_held (by have : i < 288 := hi; omega)
  have hpsN := Init.slotN hnw (o := 960) (by decide)
  have hPS : psSize = 288 := rfl
  have hRS : rcSize = 192 := rfl
  have hnwS : NoWrap (stkFrame m0 n).1 (n + 8) := by
    unfold NoWrap at hnw ⊢
    rw [hsf]
    omega
  have hrcA := hb.rcApart
  unfold Apart at hrcA
  rw [hsf] at hrcA
  replace hrcA : _ ∨ (rspOf m0).toNat + 8 - n + (n + 2880) ≤ _ := hrcA
  refine ⟨h.df, by rw [hrsp, hfb]; omega, ⟨⟨by rw [hrsp, hfb]; omega, by rw [hrsp, hfb]; unfold NoWrap at hnw; omega,
    fun i hi => ?_⟩, h.inv, h.liveApart, fun p hp => (h.held (hb.held p (hstk p (hscr p hp)))).2.1, h.got,
    fun l hl i hi hp => hb.got l hl i hi (hstk _ (hscr _ hp))⟩, hrdi ▸ h.ps, ?_, ?_, ?_⟩
  · rw [hrsp]
    exact (h.held (hb.held _ (hstk _ (inRange_add _ hi)))).1
  · rw [hregion, hrdi]
    show Disjoint (((stkFrame m0 n).1, n + 8) :: (Statement.TranscriptTier.rcAddr, rcSize) ::
      (frameAt m0 960, psSize) :: (heapOf pv).blocks)
    refine Disjoint.cons hnwS (fun r hr => ?_) (Disjoint.cons hb.rcNoWrap (fun r hr => ?_) h.ps.2.2.2.2.2.2)
    · rcases List.mem_cons.mp hr with rfl | hr
      · unfold Apart
        rw [hsf]
        dsimp only
        omega
      rcases List.mem_cons.mp hr with rfl | hr
      · unfold Apart
        rw [hsf]
        dsimp only
        rw [hpsN]
        omega
      · rw [heapOf_blocks] at hr
        exact h.apart_block (by omega) hnwS (fun i hi => hb.held _ (hstk _ (inRange_add _ hi))) r hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · unfold Apart
        dsimp only
        rw [hpsN]
        omega
      · rw [heapOf_blocks] at hr
        exact h.apart_block (by decide) hb.rcNoWrap hb.rcHeld r hr
  · rintro p ⟨r, hr, hin⟩
    rw [hrdi] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact (h.held (hpsH i hi)).2.1
    · rw [List.mem_singleton] at hr
      subst hr
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact (h.held (hb.rcHeld i hi)).2.1
  · rw [hrdi]
    intro l hl i hi hin
    refine hb.got l hl i hi (hb.stk_iff.mpr ?_)
    rw [Init.slot_inRange hnw (by decide) (by decide)] at hin
    omega

/-- A byte the runtime owns, that is not data memory, or that is in the proof's block, is one of `Rt0`. -/
theorem St.rt0 (h : St rt n σ0 m0 σ sponge proof pv d) {p : BitVec 64}
    (hp : σ.own p ∨ (d.dmem.get? p).isNone ∨ InRegions (pv.block 1) p) : Rt0 σ0 m0 p := by
  rcases hp with hp | hp | ⟨b, hb', hin⟩
  · exact h.own p hp
  · by_cases ho : σ0.own p
    · exact .inl ho
    · refine .inr ?_
      rw [Option.isNone_iff_eq_none]
      by_contra hne
      have := h.kept p ho (Option.isSome_iff_ne_none.mpr hne)
      rw [Option.isNone_iff_eq_none.mp hp] at this
      cases this
  · obtain ⟨i, hi, rfl⟩ := InRange.exists hin
    exact h.blk b hb' i hi

/-- **The state after a virtual call's return.** -/
theorem St.grown (hb : Base rt n σ0 m0) {R0 : Reg64s} (hR : VRegs m0 R0)
    (h : St rt n σ0 m0 σ sponge proof pv d) {sponge' : Sponge} {proof' : List UInt8} {d' : MachineData}
    (hg : ProofGrown rt n σ (reg (vm R0 d) .rdi) (heapOf pv) (fun _ ↦ False) sponge' proof' [] (vm R0 d) (vm R0 d'))
    (hh : HoleKept d d') :
    ∃ σ' pv', St rt n σ0 m0 σ' sponge' proof' pv' d' := by
  have hrsp : rspOf (vm R0 d) = frameAt m0 8 := hR.1
  have hrdi : reg (vm R0 d) .rdi = frameAt m0 960 := hR.2
  obtain ⟨σ', pv', ⟨⟨-, hk⟩, hinv, hla, hso, hown, hgot, hth⟩, hps, hsw, hmv, hno, -, hdf⟩ := hg
  rw [hrdi] at hso hown hps hno
  have hpv : (heapOf pv).proof = pv := rfl
  rw [hpv] at hk hso hown hsw hmv
  have hu : ∀ p, (d.dmem.get? p).isNone → Rt0 σ0 m0 p := fun p hp => h.rt0 (.inr (.inl hp))
  have hold : ∀ p, InRegions (pv.block 1) p → Rt0 σ0 m0 p := fun p hp => h.rt0 (.inr (.inr hp))
  refine ⟨σ', pv', hdf, hinv, hla, hgot, ⟨hth.1.trans h.threads.1, hth.2.trans h.threads.2⟩, fun p hp => ?_,
    fun b hb' i hi => ?_, hps, fun p hp hs => ?_, (h.same.trans hso).mono fun p hp => ?_, fun b hb' => ?_,
    fun b hb' => ((hsw b).mp hb').imp_left fun ⟨h1, h2⟩ => (h.newLive b h1).resolve_right h2,
    fun p h1 h2 => hh p h1 (h.hole p h1 h2)⟩
  · rcases hown p hp with h1 | h1 | h1 | h1 | h1
    · exact h.own p h1
    · exact hu p h1
    · exact absurd hp (hno p ⟨_, List.mem_singleton_self _, h1⟩)
    · exact hold p h1
    · exact h1.elim
  · rcases hmv with he | hh
    · rw [he] at hb'
      exact h.blk b hb' i hi
    · rcases ((hh b hb').2.2 i hi).1 with h1 | h1 | h1
      · exact h.own _ h1
      · exact hu _ h1
      · exact hold _ h1
  · have hR0 : ¬ Rt0 σ0 m0 p := Held.not_rt ⟨hp, hs⟩
    exact hk p (fun h1 => h1.elim (fun h1 => hR0 (h.own p h1)) fun h1 => hR0 (hold p h1)) (h.kept p hp hs)
  · rcases hp with h1 | h1 | h1 | (h1 | h1 | h1) | h1
    · exact h1
    · exact .inl (h.own p h1)
    · refine .inr (.inl ?_)
      unfold scratch at h1
      rwa [hrsp] at h1
    · exact .inr (.inr (.inl h1))
    · exact .inl (hold p h1)
    · exact h1.elim
    · exact .inl (hu p h1)
  · refine (hsw b).mpr (.inl ⟨h.live b hb', fun hold' => ?_⟩)
    have hpos := VecHdr.pos_of_mem hold' (by decide)
    have h1 := h.blk b hold' 0 hpos
    exact Held.not_rt ⟨hb.apart0.1 b hb' 0 hpos, (hb.apart0.2.2 b hb').1 0 hpos⟩ h1

/-- **The state across writes of the stack, the frame and the Fiat-Shamir state**: memory changed only in held bytes
other than the two `Vec` headers, the 240 bytes a state of `sponge'`. -/
theorem St.keep (h : St rt n σ0 m0 σ sponge proof pv d) (hb : Base rt n σ0 m0) {sponge' : Sponge}
    {d' : MachineData} (hdf : d'.df = false) (hk : Kept d.dmem d'.dmem) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ p, R p → (rspOf m0).toNat + 8 - n ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 2888 ∧ Wr σ0 n m0 p ∧
      ¬ ((rspOf m0).toNat + 1200 ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 1248))
    (hfs : FsAt d'.dmem (frameAt m0 960) sponge') : St rt n σ0 m0 σ sponge' proof pv d' := by
  have hH : ∀ p, R p → Held σ0 m0 p := fun p hp => hb.held p (hb.stk_iff.mpr ⟨(hR p hp).1, (hR p hp).2.1⟩)
  refine ⟨hdf, rt.inv_frame σ _ _ h.inv fun p hp => hs p fun hr => (h.held (hH p hr)).2.1 hp,
    LibcWitness.LiveApart.kept h.liveApart hk, LibcWitness.GotSlots.frame h.got fun l hl i hi => hs _ fun hr => ?_,
    h.threads, h.own, h.blk, ?_, fun p hp hs' => hk p (h.kept p hp hs'),
    (h.same.trans hs).mono fun p hp => hp.elim id fun hp => (hR p hp).2.2.1, h.live, h.newLive,
    fun p h1 h2 => ?_⟩
  · exact hb.got l hl i hi (hb.stk_iff.mpr ⟨(hR _ hr).1, (hR _ hr).2.1⟩)
  · refine ProverStateAt.keep_fs_rt h.ps hfs hs (fun p hp => ⟨fun hin => ?_, ?_⟩) fun b hb' => ?_
    · have h1 : InRange (frameAt m0 1200) 48 p := by
        have h2 : InRange (frameAt m0 960 + BitVec.ofNat 64 240) 48 p := hin
        rwa [Init.frame_add, show 960 + 240 = 1200 by omega] at h2
      exact (hR p hp).2.2.2 ((Init.slot_inRange (o := 1200) (n := 48) hb.noWrap (by decide) (by decide)).mp h1)
    · rintro ⟨b, hb', hin⟩
      rw [heapOf_blocks] at hb'
      exact (h.held (hH p hp)).2.2 b hb' hin
    · rw [heapOf_blocks] at hb'
      exact (h.block b hb').1
  · rw [hs p fun hr => not_none (hH p hr).2 h2]
    exact h.hole p h1 h2

end

end

end ProverAsm.Transcript.X64Tier.Announce
