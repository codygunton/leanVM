module

public import ProverX64V3Clmul.Execute.SegRun.Outs.Contract
public import ProverX64V3Clmul.Execute.SegRun.Outs.Walks
public import ProverX64V3Clmul.Execute.SegRun.Frame
public import ProverX64V3Clmul.Execute.SegRun.Worker.Inv
import Elf.X64.Sym.Cfg.RtPost

/-!
# The outputs' drop (x86-64): the call and what holds between drops

A call of the outputs' drop (`Call`): `OutsDropSpec`'s arguments and the entry state. Its frame
(`Call.fr`) is a `SegRun.Fr` of `outsFrame` bytes; its outer memory (`Call.Out`) the frame's (the
runtime's, the callees' stack) and the outputs' blocks, which the drops of the outputs write.

`Inv c j σ' d`: outputs `0` to `j - 1` dropped. The runtime at `σ'`, its live blocks the caller's
but those outputs' blocks; memory as at the entry but in the runtime's memory, the stack below the
entry's RSP, those blocks and what was not data memory (`Chg`).

- `Inv.start`: at the entry, none dropped;
- `Inv.leaf`: after a leaf that writes only the frame;
- `Inv.skip`: past a `None` output;
- `Inv.drop`: after `drop_glue::<Out>` of output `j`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Outs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region Disjoint BlocksLive LiveSwap
  VecHdrAt)
open ProverAsm.Model.Execute (GPowTable)
open ProverAsm.Model.Segments (SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun

@[expose] public section

/-- A call of the outputs' drop: `OutsDropSpec`'s arguments and the entry state. -/
structure Call (T : Type) where
  K : WalkKit T
  rt : Runtime
  S : Nat
  σ : RtState
  os : List (Option SegOut)
  h : VecHdr
  bl : Nat → List Region
  m0 : MachineData

namespace Call

variable {T : Type}

/-- The frame. -/
abbrev fr (c : Call T) : Fr := ⟨c.rt, c.S, outsFrame, c.σ, c.m0⟩

/-- The outputs' count. -/
abbrev n (c : Call T) : Nat := c.os.length

/-- The blocks the drop gives back. -/
abbrev all (c : Call T) : List Region := outsAll c.h c.bl c.n

/-- The entry's facts. -/
abbrev Entry [Kraken.Labels] (c : Call T) : Prop :=
  OutsDropPre c.K c.rt c.S c.σ c.os c.h c.bl c.m0

/-- The outer memory: the frame's, and the outputs' blocks. -/
def Out (c : Call T) (q : BitVec 64) : Prop :=
  c.fr.Out q ∨ InRegions (outsBlocks c.bl c.n) q

/-- What may differ from the entry once outputs `0` to `j - 1` are dropped. -/
def Chg (c : Call T) (j : Nat) (q : BitVec 64) : Prop :=
  c.σ.own q ∨ scratch c.m0 (c.S + outsFrame) q ∨ InRegions (outsBlocks c.bl j) q ∨ Unm c.m0 q

end Call

/-- **Outputs `0` to `j - 1` dropped**: the runtime at `σ'` in `d`, its live blocks the caller's but
those outputs' blocks, its memory the caller's or not data memory or those blocks; memory as at the
entry but in `Chg`; the direction flag clear. -/
structure Inv [Kraken.Labels] {T : Type} (c : Call T) (j : Nat) (σ' : RtState) (d : MachineData) :
    Prop where
  inv : c.rt.Inv σ' d.dmem
  apart : LiveApart σ' d.dmem
  got : GotSlots σ' d.dmem
  kept : Kept c.m0.dmem d.dmem
  same : SameOutside c.m0.dmem d.dmem (c.Chg j)
  own : ∀ q, σ'.own q → c.σ.own q ∨ Unm c.m0 q ∨ InRegions (outsBlocks c.bl j) q
  live : LiveSwap c.σ σ' (outsBlocks c.bl j) []
  df : d.df = false
  threads : SameThreads c.σ σ'

end

public section

variable {T : Type}

theorem outsBlocks_zero (bl : Nat → List Region) : outsBlocks bl 0 = [] := rfl

theorem outsBlocks_succ (bl : Nat → List Region) (j : Nat) :
    outsBlocks bl (j + 1) = outsBlocks bl j ++ bl j := by
  simp [outsBlocks, List.range_succ, List.flatMap_append]

theorem mem_outsBlocks {bl : Nat → List Region} {j : Nat} {b : Region} :
    b ∈ outsBlocks bl j ↔ ∃ i < j, b ∈ bl i := by
  simp [outsBlocks]

theorem outsBlocks_mono {bl : Nat → List Region} {i j : Nat} (h : i ≤ j) {b : Region}
    (hb : b ∈ outsBlocks bl i) : b ∈ outsBlocks bl j := by
  obtain ⟨k, hk, hb⟩ := mem_outsBlocks.mp hb
  exact mem_outsBlocks.mpr ⟨k, by omega, hb⟩

/-- A byte of no-wrap ranges' range. -/
theorem inRegions_mono {rs rs' : List Region} (h : ∀ b ∈ rs, b ∈ rs') {q : BitVec 64}
    (hq : InRegions rs q) : InRegions rs' q :=
  let ⟨b, hb, hq⟩ := hq; ⟨b, h b hb, hq⟩

/-- **A pairwise relation's element is erased once** when it is not related to itself. -/
theorem not_mem_erase_of_pairwise {α : Type} [BEq α] [LawfulBEq α] {R : α → α → Prop} {a : α} :
    ∀ {l : List α}, l.Pairwise R → ¬R a a → a ∉ l.erase a
  | [], _, _, h => by cases h
  | x :: t, hp, hr, h => by
    rw [List.pairwise_cons] at hp
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head] at h
      exact hr (hp.1 x h)
    · rw [List.erase_cons_tail (by simpa using hx), List.mem_cons] at h
      rcases h with h | h
      · exact hx h.symm
      · exact not_mem_erase_of_pairwise hp.2 hr h

/-- A non-empty range that does not wrap is not apart from itself. -/
theorem not_apart_self {b : BitVec 64} {n : Nat} (hn : 0 < n) : ¬Apart b n b n := by
  unfold Apart; omega

namespace Call

variable [Kraken.Labels] {c : Call T}

theorem Entry.ok (he : c.Entry) : c.fr.Ok := he.rt

/-- The blocks given back are live at the entry, data memory, not wrapping. -/
theorem Entry.all_live (he : c.Entry) {b : Region} (hb : b ∈ c.all) :
    b ∈ c.σ.live ∧ Mapped c.m0.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := he.live b hb

/-- **A byte of a block given back**: data memory at the entry, none of the runtime's, off the
stack. -/
theorem Entry.all_byte (he : c.Entry) {b : Region} (hb : b ∈ c.all) {i : Nat} (hi : i < b.2) :
    (c.m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome ∧ ¬c.σ.own (b.1 + BitVec.ofNat 64 i) ∧
      ¬scratchRet c.m0 (c.S + outsFrame) (b.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hl, hm, -⟩ := he.all_live hb
  exact ⟨hm i hi, he.rt.2.2.1.1 b hl i hi, he.liveOff b hl i hi⟩

/-- A byte in a block given back. -/
theorem Entry.all_in (he : c.Entry) {q : BitVec 64} (hq : InRegions c.all q) :
    (c.m0.dmem.get? q).isSome ∧ ¬c.σ.own q ∧ ¬scratchRet c.m0 (c.S + outsFrame) q := by
  obtain ⟨b, hb, hin⟩ := hq
  obtain ⟨i, hi, rfl⟩ := inRange_addr hin
  exact he.all_byte hb hi

omit [Kraken.Labels] in
theorem outs_sub_all {j : Nat} (hj : j ≤ c.n) {b : Region} (hb : b ∈ outsBlocks c.bl j) :
    b ∈ c.all := List.mem_append_right _ (outsBlocks_mono hj hb)

omit [Kraken.Labels] in
/-- A byte of the stack below the entry's RSP is in its stack with the return address. -/
theorem scratch_ret {m : MachineData} {n : Nat} {q : BitVec 64} (h : scratch m n q) :
    scratchRet m n q := by
  unfold scratch at h
  unfold scratchRet InRange at *
  omega

/-- **A byte that may have changed** is none of a block given back that is not yet dropped. -/
theorem Entry.chg_not (he : c.Entry) {j : Nat} {b : Region} (hb : b ∈ c.all)
    (hnot : ∀ q, InRegions (outsBlocks c.bl j) q → ¬InRange b.1 b.2 q) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : ¬c.Chg j q := by
  obtain ⟨hm, hown, hscr⟩ := he.all_in ⟨b, hb, hq⟩
  rintro (h | h | h | h)
  · exact hown h
  · exact hscr (scratch_ret h)
  · exact hnot q h hq
  · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm

/-- A byte of the stack below the entry's RSP is data memory at the entry. -/
theorem Entry.scratch_mapped (he : c.Entry) {q : BitVec 64} (hq : scratch c.m0 (c.S + outsFrame) q) :
    (c.m0.dmem.get? q).isSome := by
  obtain ⟨h1, h2, h3⟩ := he.rt.1
  obtain ⟨i, hi, rfl⟩ := inRange_addr hq
  exact h3 i (by omega)

/-- A byte of the stack below the entry's RSP is no byte of a live block of the entry's. -/
theorem Entry.scratch_not_live (he : c.Entry) {q : BitVec 64}
    (hq : scratchRet c.m0 (c.S + outsFrame) q) {b : Region} (hb : b ∈ c.σ.live) :
    ¬InRange b.1 b.2 q := fun hin ↦ by
  obtain ⟨i, hi, rfl⟩ := inRange_addr hin
  exact he.liveOff b hb i hi hq

/-- A byte of the stack below the entry's RSP is none of the runtime's while outputs are dropped. -/
theorem Entry.scratch_not_own (he : c.Entry) {j : Nat} (hj : j ≤ c.n) {σ' : RtState}
    (hown : ∀ q, σ'.own q → c.σ.own q ∨ Unm c.m0 q ∨ InRegions (outsBlocks c.bl j) q)
    {q : BitVec 64} (hq : scratchRet c.m0 (c.S + outsFrame) q) : ¬σ'.own q := fun h ↦ by
  rcases hown q h with h | h | ⟨b, hb, hin⟩
  · exact he.rt.2.2.2.1 q hq h
  · obtain ⟨h1, h2, h3⟩ := he.rt.1
    have hm : (c.m0.dmem.get? q).isSome := by
      obtain ⟨i, hi, rfl⟩ := inRange_addr hq
      exact h3 i hi
    unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact he.scratch_not_live hq (he.all_live (outs_sub_all hj hb)).1 hin

end Call

open Call

variable [Kraken.Labels] {c : Call T}

omit [Kraken.Labels] in
theorem liveSwap_nil (σ : RtState) : LiveSwap σ σ [] [] := fun b ↦ by simp

/-- **At the entry**, no output dropped. -/
theorem Inv.start (he : c.Entry) : Inv c 0 c.σ c.m0 where
  inv := he.rt.2.1
  apart := he.rt.2.2.1
  got := he.rt.2.2.2.2.1
  kept := Kept.refl _
  same := SameOutside.refl _ _
  own _ h := .inl h
  live := by rw [outsBlocks_zero]; exact liveSwap_nil _
  df := he.df
  threads := ⟨rfl, rfl⟩

/-- **After writes to the stack below the entry's RSP** (a leaf's frame). -/
theorem Inv.keep (he : c.Entry) {j : Nat} (hj : j ≤ c.n) {σ' : RtState} {d d' : MachineData}
    (hI : Inv c j σ' d) {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R)
    (hk : Kept d.dmem d'.dmem) (hR : ∀ q, R q → scratch c.m0 (c.S + outsFrame) q)
    (hdf : d'.df = false) : Inv c j σ' d' where
  inv := c.rt.inv_frame σ' _ _ hI.inv fun p hp ↦ hs p fun hr ↦
    he.scratch_not_own hj hI.own (scratch_ret (hR p hr)) hp
  apart := ⟨hI.apart.1, hI.apart.2.1, fun b hb ↦
    ⟨mapped_kept hk (hI.apart.2.2 b hb).1, (hI.apart.2.2 b hb).2⟩⟩
  got := by
    obtain ⟨g1, g2, g3⟩ := hI.got
    refine ⟨fun l hl ↦ ⟨?_, (g1 l hl).2⟩, g2, g3⟩
    refine Worker.wordAt_of_same (g1 l hl).1 fun i hi ↦ hs _ fun hr ↦ ?_
    exact he.rt.2.2.2.2.2 l hl i hi (scratch_ret (hR _ hr))
  kept := hI.kept.trans hk
  same := (hI.same.trans hs).mono fun q h ↦ by
    rcases h with h | h
    · exact h
    · exact .inr (.inl (hR q h))
  own := hI.own
  live := hI.live
  df := hdf
  threads := hI.threads

/-- **Past a `None` output** (no blocks). -/
theorem Inv.skip {j : Nat} {σ' : RtState} {d : MachineData} (hI : Inv c j σ' d)
    (hb : c.bl j = []) : Inv c (j + 1) σ' d := by
  have e : outsBlocks c.bl (j + 1) = outsBlocks c.bl j := by rw [outsBlocks_succ, hb, List.append_nil]
  exact ⟨hI.inv, hI.apart, hI.got, hI.kept, hI.same.mono fun q h ↦ by unfold Call.Chg at *; rwa [e],
    fun q hq ↦ by rw [e]; exact hI.own q hq, by rw [e]; exact hI.live, hI.df, hI.threads⟩

/-- **After `drop_glue::<Out>` of output `j`**, called from the frame's base: its `RtPost` with the
output's blocks given, the runtime taking them back. -/
theorem Inv.drop (he : c.Entry) {j : Nat} {σ' σ'' : RtState} {d1 d2 : MachineData}
    (hI : Inv c j σ' d1) (hd : rspOf d1 = c.fr.base)
    (hpost : RtPost c.rt c.S σ' σ'' (InRegions (c.bl j)) d1 d2) (hsw : LiveSwap σ' σ'' (c.bl j) [])
    (hdf : d2.df = false) : Inv c (j + 1) σ'' d2 where
  inv := hpost.2.1
  apart := hpost.2.2.1
  got := hpost.got
  threads := hI.threads.trans hpost.threads
  kept := hI.kept.trans hpost.1.2
  same := (hI.same.trans hpost.2.2.2.1).mono fun q h ↦ by
    have sub : InRegions (outsBlocks c.bl j) q → InRegions (outsBlocks c.bl (j + 1)) q :=
      inRegions_mono fun b hb ↦ outsBlocks_mono (Nat.le_succ j) hb
    have sub' : InRegions (c.bl j) q → InRegions (outsBlocks c.bl (j + 1)) q :=
      inRegions_mono fun b hb ↦ by rw [outsBlocks_succ]; exact List.mem_append_right _ hb
    rcases h with (h | h | h | h) | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (sub h)))
    · exact .inr (.inr (.inr h))
    · rcases hI.own q h with h | h | h
      · exact .inl h
      · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl (sub h)))
    · rcases he.ok.scratch_out hd h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        have h' : InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + outsFrame)) c.S q := h
        unfold scratch InRange at *
        omega
    · exact .inr (.inr (.inl (sub' h)))
    · exact .inr (.inr (.inr (unm_of_kept hI.kept h)))
  own q hq := by
    have sub : InRegions (outsBlocks c.bl j) q → InRegions (outsBlocks c.bl (j + 1)) q :=
      inRegions_mono fun b hb ↦ outsBlocks_mono (Nat.le_succ j) hb
    rcases hpost.2.2.2.2.1 q hq with h | h | h
    · rcases hI.own q h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (sub h))
    · exact .inr (.inl (unm_of_kept hI.kept h))
    · exact .inr (.inr (inRegions_mono (fun b hb ↦ by
        rw [outsBlocks_succ]; exact List.mem_append_right _ hb) h))
  live b := by
    rw [hsw b, hI.live b, outsBlocks_succ]
    simp only [List.mem_append, List.not_mem_nil, or_false, not_or]
    tauto
  df := hdf

end

end ProverX64V3Clmul.Execute.SegRun.Outs
