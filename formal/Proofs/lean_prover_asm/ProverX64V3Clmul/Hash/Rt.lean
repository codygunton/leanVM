module

public import ProverX64V3Clmul.Hash.EntryDef
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: the runtime along the run

`RtNow c σ' L bl d`: the runtime at `σ'` in `d`; it owns only what an allocator may hand out
(`Heapish`) and the old block (after `free`); its live blocks the function's `bl` (the new table's,
handed out from the entry) then `L` (the caller's, less the old block after `free`).

A write to safe bytes (`Safe`: none of the runtime's, no GOT slot's) keeps it (`RtNow.keep`); the
frame, the header and the live blocks are safe. At a call from the frame's base (RSP `c.base`) the
runtime's precondition holds (`Entry.rtPre_call`).

`c.rel`: what the call's own calls may release, the runtime's memory at the entry and the old block.
`Alive c d`: the runtime's state in `d` with the caller's blocks live, so the old block still data memory.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- A byte of the runtime's GOT slots. -/
def GotByte [Kraken.Labels] (a : BitVec 64) : Prop :=
  ∃ l ∈ runtimeSyms, ∃ i < 8, a = gotAddr l + BitVec.ofNat 64 i

/-- A byte the function may write with the runtime at `σ'`: none of the runtime's, no GOT slot's. -/
def Safe [Kraken.Labels] (σ' : RtState) (a : BitVec 64) : Prop := ¬σ'.own a ∧ ¬GotByte a

/-- **The runtime at `σ'` in `d`**: its state; it owns only heapish bytes and the old block; its
live blocks `bl` then `L`, each of `bl` handed out from the entry. -/
structure RtNow [Kraken.Labels] {C : Copy} (c : Ctx C) (σ' : RtState) (L bl : List Region) (d : MachineData) :
    Prop where
  at' : RtAt c.rt σ' d.dmem
  own : ∀ p, σ'.own p → Heapish c p ∨ InRegions c.blk p
  threads : SameThreads c.σ σ'
  live : σ'.live = bl ++ L
  handed : ∀ b ∈ bl, Handed c.n c.σ σ' (fun _ ↦ False) c.m0 d b.1 b.2

/-- What the call's own calls may release: the runtime's memory at the entry and the old block. -/
abbrev Ctx.rel {C : Copy} (c : Ctx C) : Option (BitVec 64 → Prop) := rtRel fun p ↦ c.σ.own p ∨ InRegions c.blk p

/-- The runtime's state in `d`, the caller's blocks live. -/
def Alive [Kraken.Labels] {C : Copy} (c : Ctx C) (d : MachineData) : Prop := ∃ σ' bl, RtNow c σ' c.σ.live bl d

end

public section

variable [Kraken.Labels] {C : Copy} {c : Ctx C}

theorem mapped_kept {d d' : DataMem} (hk : Kept d d') {a : BitVec 64} {n : Nat}
    (h : Mapped d a n) : Mapped d' a n := fun i hi => hk _ (h i hi)

theorem unm_of_kept {d0 d1 : DataMem} (hk : Kept d0 d1) {a : BitVec 64} (h : (d1.get? a).isNone) :
    (d0.get? a).isNone := by
  cases h0 : d0.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- The runtime at the entry. -/
theorem rt_entry (he : Entry c) : RtNow c c.σ c.σ.live [] c.m0 :=
  ⟨⟨he.inv, he.liveApart, he.got⟩, fun _ hp => .inl (.inl hp), ⟨rfl, rfl⟩, rfl, fun _ hb => nomatch hb⟩

/-- What is no data memory after the call's own calls: heapish, or a byte of the old block. -/
theorem unm_rel {d : MachineData} (hk : KeptRel c.rel c.m0.dmem d.dmem) {a : BitVec 64} (h : (d.dmem.get? a).isNone) :
    Heapish c a ∨ InRegions c.blk a :=
  (hk.isNoneRt h).elim (fun h => h.imp_left .inl) fun h => .inl (.inr h)

/-- A byte the call's own calls may release is outer memory. -/
theorem rel_out {a : BitVec 64} (h : c.σ.own a ∨ InRegions c.blk a) : Out c a ∨ Unm c.m0 a :=
  .inl (h.imp_right .inr)

/-- A clean byte is still data memory. -/
theorem Clean.kept {b : BitVec 64} {n : Nat} (hc : Clean c b n) {d : MachineData} (hk : KeptRel c.rel c.m0.dmem d.dmem)
    {i : Nat} (hi : i < n) : (d.dmem.get? (b + BitVec.ofNat 64 i)).isSome :=
  hk.getRt (fun h => hc.2.2 i hi (h.imp_right .inr)) (hc.2.1 i hi)

/-- **The runtime after writes it allows**: none of the bytes written is the runtime's or a GOT
slot's. -/
theorem RtNow.keep {σ' : RtState} {L bl : List Region} {d d' : MachineData}
    (h : RtNow c σ' L bl d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ a, R a → Safe σ' a) : RtNow c σ' L bl d' := by
  obtain ⟨⟨hinv, ⟨hla1, hla2, hla3⟩, ⟨hg1, hg2⟩⟩, hown, hth, hlive, hhand⟩ := h
  refine ⟨⟨c.rt.inv_frame σ' _ _ hinv fun p hp => hs p fun hr => (hR p hr).1 hp,
    ⟨hla1, hla2, fun b hb => ⟨mapped_kept hk (hla3 b hb).1, (hla3 b hb).2⟩⟩,
    ⟨fun l hl => ⟨⟨mapped_kept hk (hg1 l hl).1.1, ?_⟩, (hg1 l hl).2⟩, hg2⟩⟩, hown, hth, hlive,
    fun b hb => ⟨mapped_kept hk (hhand b hb).1, (hhand b hb).2⟩⟩
  rw [← (hg1 l hl).1.2]
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [hs _ fun hr => (hR _ hr).2 ⟨l, hl, i, by simpa using hi, rfl⟩]

/-- A byte of a live block is safe. -/
theorem safe_live {σ' : RtState} {d : DataMem} (hat : RtAt c.rt σ' d) {b : Region}
    (hb : b ∈ σ'.live) {i : Nat} (hi : i < b.2) : Safe σ' (b.1 + BitVec.ofNat 64 i) := by
  refine ⟨hat.2.1.1 b hb i hi, fun ⟨l, hl, j, hj, he⟩ => ?_⟩
  have hga := hat.2.2.2.1 b hb l hl j hj
  rw [← he] at hga
  exact hga (inRange_add _ hi)

/-- A byte of a clean region is none of the runtime's. -/
theorem not_own_clean {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p ∨ InRegions c.blk p)
    {b : BitVec 64} {n : Nat} (hc : Clean c b n) {i : Nat} (hi : i < n) :
    ¬σ'.own (b + BitVec.ofNat 64 i) := fun h => by
  rcases hown _ h with (h | h) | h
  · exact hc.2.2 i hi (.inl h)
  · have := hc.2.1 i hi
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)
  · exact hc.2.2 i hi (.inr (.inr h))

namespace Entry

variable (he : Entry c)
include he

/-- A heapish byte is not on the call's stack or its return address. -/
theorem not_scratchRet_of_heapish {a : BitVec 64} (h : Heapish c a) : ¬scratchRet c.m0 c.n a := by
  intro hs
  rcases h with h | h
  · exact he.scr a hs h
  · have hlow := he.stack_noWrap
    have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
    unfold scratchRet at hs
    rw [hL, inRange_iff (by omega)] at hs
    have := he.stack.2.2 ((a - c.low).toNat) (by rw [BitVec.toNat_sub]; omega)
    rw [hL, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    exact absurd this (by decide)

/-- A byte of the stack region (the frame or the callees' stack) is not a GOT slot's. -/
theorem not_got_stack {a : BitVec 64} (h : scratchRet c.m0 c.n a) : ¬GotByte a := by
  rintro ⟨l, hl, i, hi, rfl⟩
  exact he.gotOff l hl i hi h

/-- The frame's bytes are on the stack. -/
theorem frame_scratch {i : Nat} (hi : i < 120) : scratchRet c.m0 c.n (c.base + BitVec.ofNat 64 i) := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  have hlow := he.stack_noWrap
  have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
  unfold scratchRet
  rw [hL, inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- The frame's bytes are safe. -/
theorem safe_frame {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p ∨ InRegions c.blk p)
    {i : Nat} (hi : i < 120) : Safe σ' (c.base + BitVec.ofNat 64 i) :=
  ⟨not_own_clean hown he.frame_clean hi, he.not_got_stack (he.frame_scratch hi)⟩

/-- The header's bytes are safe. -/
theorem safe_hdr {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p ∨ InRegions c.blk p)
    {i : Nat} (hi : i < 32) : Safe σ' (c.hdr + BitVec.ofNat 64 i) := by
  refine ⟨not_own_clean hown he.hdr_clean hi, ?_⟩
  rintro ⟨l, hl, j, hj, he'⟩
  exact he.hdrGot l hl j hj (by rw [← he']; exact inRange_add _ hi)

/-- The callees' stack is below the frame's base. -/
theorem base_sub : c.base - BitVec.ofNat 64 c.S = c.low := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  apply BitVec.eq_of_toNat_eq
  rw [hr3, BitVec.toNat_sub, BitVec.toNat_ofNat, hr4]
  omega

/-- The callee's stack is in the function's stack. -/
theorem scratch_sub {d : MachineData} (hd : rspOf d = c.base) {a : BitVec 64}
    (h : scratchRet d c.S a) : scratchRet c.m0 c.n a := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  have hlow := he.stack_noWrap
  have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
  unfold scratchRet at h ⊢
  rw [hd, he.base_sub] at h
  rw [hL]
  rw [inRange_iff (by omega)] at h ⊢
  omega

/-- The callee's stack below the frame is outer memory. -/
theorem scratch_out {d : MachineData} (hd : rspOf d = c.base) {a : BitVec 64}
    (h : scratch d c.S a) : Out c a := by
  unfold scratch at h
  rw [hd, he.base_sub] at h
  exact .inr (.inl h)

/-- A byte the runtime may own is not on the callee's stack. -/
theorem not_own_scratch {σ' : RtState} (hown : ∀ p, σ'.own p → Heapish c p ∨ InRegions c.blk p)
    {d : MachineData} (hd : rspOf d = c.base) {a : BitVec 64} (h : scratchRet d c.S a) :
    ¬σ'.own a := fun ho => by
  have hs := he.scratch_sub hd h
  rcases hown a ho with hh | ⟨y, hy, hin⟩
  · exact he.not_scratchRet_of_heapish hh hs
  · obtain ⟨i, hi, rfl⟩ := inRange_off hin
    have hap := he.stack_apart (List.mem_append_left _ (he.blk_regions hy))
    have hlow := he.stack_noWrap
    have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
    exact apart_not_mem hap.symm (he.blk_noWrap hy) hlow hi (by unfold scratchRet at hs; rwa [hL] at hs)

/-- A byte of the call's stack is neither the runtime's nor the old block's. -/
theorem stk_rel {a : BitVec 64} (hs : scratchRet c.m0 c.n a) : ¬(c.σ.own a ∨ InRegions c.blk a) := by
  rintro (h | ⟨y, hy, hin⟩)
  · exact he.scr a hs h
  · obtain ⟨i, hi, rfl⟩ := inRange_off hin
    have hap := he.stack_apart (List.mem_append_left _ (he.blk_regions hy))
    have hlow := he.stack_noWrap
    have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
    exact apart_not_mem hap.symm (he.blk_noWrap hy) hlow hi (by unfold scratchRet at hs; rwa [hL] at hs)

/-- The run may use a callee's stack. -/
theorem onStk {d : MachineData} (hd : rspOf d = c.base) : c.E.OnStk c.S d := fun q hq => he.stk q (he.scratch_sub hd hq)

/-- **The runtime's precondition at a call** from the frame's base. -/
theorem rtPre_call {σ' : RtState} {L bl : List Region} {d : MachineData}
    (hrt : RtNow c σ' L bl d) (hd : rspOf d = c.base) (hk : KeptRel c.rel c.m0.dmem d.dmem) :
    RtPre c.rt c.S σ' d := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  refine ⟨⟨?_, ?_, fun i hi => ?_⟩, hrt.at'.1, hrt.at'.2.1,
    fun p hp => he.not_own_scratch hrt.own hd hp, hrt.at'.2.2,
    fun l hl i hi h => he.gotOff l hl i hi (he.scratch_sub hd h)⟩
  · rw [hd, hr4]; omega
  · rw [hd, hr4]; omega
  · rw [hd, he.base_sub]
    exact hk.getRt (he.stk_rel (inRange_add _ (by omega))) (he.stack.2.2 i (by omega))

end Entry

end

end ProverX64V3Clmul.Hash
