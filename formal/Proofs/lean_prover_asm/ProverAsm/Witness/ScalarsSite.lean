module

public import ProverAsm.Contract.Prove.ScalarsSite
public import ProverAsm.Contract.Prove.FrameDraws
public import ProverAsm.Witness.TranscriptTier

/-!
# The states before the runs of `add_scalar` calls and the draws can hold

`dX p v`: the memory `dm` of the transcript's witness (the `ProverState` at `psA`, the round constants, the GOT) with a
stack of 64 KiB below RSP `0x50000000` and `0x3000` bytes from it, all zero but the bytes `v` at `p`. On it

- `layer_slots_pre`, `layer_round_pre`, `layer_last_pre`, `open_round_pre`, `open_last_pre`, `table_round_pre`,
  `balance_shares_pre`, `opening_draw_pre`: `ScalarsPre` holds at each of the eight fragments, with the fragment's own
  frame, its registers and as many scalars as it has, each `0`;
- `after_balance_pre`, `before_point_pre`, `point_draws_pre`: `DrawsPre` holds at `prove_execution`'s three fragments.

The runtime owns nothing and the proof is empty: a state with the runtime's memory and a block that grows is not shown.
-/

@[expose] public section

namespace ProverAsm.Witness.ScalarsSite

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Witness ProverAsm.Contract.AddScalarSite
open ProverAsm.Contract.ScalarsSite ProverAsm.Contract.FrameDraws ProverAsm.Witness.TranscriptTier XmssAsm.Witness
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

attribute [local instance] ProverAsm.Witness.TranscriptTier.labels

set_option maxRecDepth 100000

/-! ## The memory -/

/-- `0x3000` bytes, zero but `v` at `p`. -/
def frameV (p : Nat) (v : List UInt8) : List UInt8 :=
  List.replicate p 0 ++ v ++ List.replicate (0x3000 - p - v.length) 0

/-- The memory: `dm`, the stack and the frame. -/
@[irreducible] def dX (p : Nat) (v : List UInt8) : DataMem :=
  storeBytes (storeBytes dm 0x4FFF0000#64 (List.replicate 0x10000 0)) 0x50000000#64 (frameV p v)

section
variable {p : Nat} {v : List UInt8}

theorem length_frameV (hp : p + v.length ≤ 0x3000) : (frameV p v).length = 0x3000 := by
  simp only [frameV, List.length_append, List.length_replicate]
  omega

theorem frameV_at (hp : p + v.length ≤ 0x3000) {i : Nat} (hi : i < 0x3000) :
    (frameV p v)[i]? = some (if p ≤ i ∧ i < p + v.length then v.getD (i - p) 0 else 0) := by
  unfold frameV
  by_cases h1 : i < p
  · rw [List.append_assoc, List.getElem?_append_left (by rw [List.length_replicate]; exact h1),
      List.getElem?_replicate, ite_eq_left h1, ite_eq_right (by omega)]
  · rw [List.append_assoc, List.getElem?_append_right (by rw [List.length_replicate]; omega), List.length_replicate]
    by_cases h2 : i < p + v.length
    · rw [List.getElem?_append_left (by omega), ite_eq_left ⟨by omega, h2⟩, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left (by omega),
        ite_eq_right (by omega)]

/-- A byte of the frame. -/
theorem frame_get (hp : p + v.length ≤ 0x3000) {i : Nat} (hi : i < 0x3000) :
    (dX p v).get? (0x50000000#64 + BitVec.ofNat 64 i) =
      some (if p ≤ i ∧ i < p + v.length then v.getD (i - p) 0 else 0) := by
  have hl := length_frameV hp
  have h := holdsAt_storeBytes (storeBytes dm 0x4FFF0000#64 (List.replicate 0x10000 0)) 0x50000000#64 (frameV p v)
    (by omega) i (by omega)
  rw [← frameV_at hp hi, List.getElem?_eq_getElem (by omega)]
  unfold dX
  exact h

/-- A byte of the stack. -/
theorem stack_get (hp : p + v.length ≤ 0x3000) {i : Nat} (hi : i < 0x10000) :
    (dX p v).get? (0x4FFF0000#64 + BitVec.ofNat 64 i) = some 0 := by
  have hl := length_frameV hp
  have h := holdsAt_storeBytes_other (bs' := frameV p v) (base := 0x50000000#64)
    (holdsAt_storeBytes dm 0x4FFF0000#64 (List.replicate 0x10000 0) (by rw [List.length_replicate]; decide))
    (by rw [List.length_replicate]; decide) (by rw [hl]; decide) (.inl (by rw [List.length_replicate]; decide)) i
    (by rw [List.length_replicate]; exact hi)
  unfold dX
  rw [h, List.getElem_replicate]

/-- A segment of `dm` below the stack is there. -/
theorem keepX (hp : p + v.length ≤ 0x3000) {a : BitVec 64} {bs : List UInt8} (h : HoldsAt dm a bs)
    (ha : a.toNat + bs.length ≤ 0x40000000) : HoldsAt (dX p v) a bs := by
  have hl := length_frameV hp
  unfold dX
  refine holdsAt_storeBytes_other (holdsAt_storeBytes_other h (by omega) (by rw [List.length_replicate]; decide)
    (.inl ?_)) (by omega) (by rw [hl]; decide) (.inl ?_)
  · show _ ≤ 0x4FFF0000
    omega
  · show _ ≤ 0x50000000
    omega

/-- The segment `k` of `dm`, below the stack. -/
theorem keepIdx (hp : p + v.length ≤ 0x3000) (k : Nat) {a : BitVec 64} {bs : List UInt8}
    (h : (segsT 0)[k]? = some (a, bs)) (ha : a.toNat + bs.length ≤ 0x40000000) : HoldsAt (dX p v) a bs :=
  keepX hp (holdsIdx k h) ha

/-- The word of the segment `k`. -/
theorem keepWord (hp : p + v.length ≤ 0x3000) (k : Nat) {a : BitVec 64} {w : UInt64} {n : Nat}
    (h : (segsT 0)[k]? = some (a, wordBytes w)) (hv : w.toNat = n) (ha : a.toNat + 8 ≤ 0x40000000) :
    ProverAsm.Runtime.WordAt (dX p v) a 8 n :=
  hv ▸ wordAt8 (keepIdx hp k h (by rw [NativeRustc.length_wordBytes]; exact ha))

/-! ## The facts of a state on it -/

theorem rcAtX (hp : p + v.length ≤ 0x3000) : RcAt (dX p v) := by
  unfold RcAt
  rw [rcAddr_eq]
  exact keepIdx hp 2 rfl (by decide +kernel)

theorem gotSlotsX (hp : p + v.length ≤ 0x3000) : GotSlots σ1 (dX p v) := by
  have key : ∀ l ∈ runtimeSyms, (Kraken.Labels.label! l).toBitVec.toNat = 0x1800 := by decide +kernel
  have h0 := gotSlots 0
  refine ⟨fun l hl ↦ ⟨?_, (h0.1 l hl).2.1, fun _ _ h ↦ h⟩, h0.2.1, h0.2.2⟩
  have := runtimeSyms_idxOf_lt l hl
  have hn := toNat_gotAddrT hl
  rw [key l hl]
  exact wordAt8 (keepX hp (holds (List.mem_append_left _ (List.mem_append_right _ (gotAddr_mem hl))))
    (by rw [NativeRustc.length_wordBytes]; omega))

theorem psAtX (hp : p + v.length ≤ 0x3000) :
    ProverStateAt σ1 (dX p v) (BitVec.ofNat 64 psA) sponge0 [] [] h0 := by
  obtain ⟨-, ⟨⟨-, -, -, a1⟩, a2, a3⟩, ⟨-, -, -, a4⟩, -, a6, a7, a8⟩ := proverStateAt (e := 0) (σ := σ1)
  exact ⟨⟨stateV, stateV_stateBytes, keepIdx hp 13 rfl (by rw [length_stateV]; decide)⟩,
    ⟨⟨keepWord hp 14 rfl rfl (by decide), keepWord hp 15 rfl rfl (by decide), keepWord hp 16 rfl rfl (by decide), a1⟩,
      blocks_nil _ rfl _ _, fun _ h ↦ absurd h (by simp)⟩,
    ⟨keepWord hp 17 rfl rfl (by decide), keepWord hp 18 rfl rfl (by decide), keepWord hp 19 rfl rfl (by decide), a4⟩,
    blocks_nil _ rfl _ _, a6, fun _ hi ↦ absurd hi (by simp), a8⟩

theorem stackX (hp : p + v.length ≤ 0x3000) {m : MachineData} (hd : m.dmem = dX p v) (hr : rspOf m = 0x50000000#64) :
    StackOk m 0x10000 := by
  refine ⟨by rw [hr]; decide, by rw [hr]; decide, fun i hi ↦ ?_⟩
  rw [hd, hr, show 0x50000000#64 - BitVec.ofNat 64 0x10000 = 0x4FFF0000#64 by decide]
  by_cases h : i < 0x10000
  · rw [stack_get hp h]
    rfl
  · rw [show 0x4FFF0000#64 + BitVec.ofNat 64 i = 0x50000000#64 + BitVec.ofNat 64 (i - 0x10000) by bv_omega,
      frame_get hp (by omega)]
    rfl

theorem rtPreX (hp : p + v.length ≤ 0x3000) {m : MachineData} (hd : m.dmem = dX p v) (hr : rspOf m = 0x50000000#64) :
    RtPre trivialRuntime 0x10000 σ1 m := by
  refine ⟨stackX hp hd hr, trivial_inv,
    ⟨fun _ hb ↦ by simp [σ1] at hb, by simp [LiveDisjoint, σ1], fun _ hb ↦ by simp [σ1] at hb⟩,
    fun _ _ h ↦ h, hd ▸ gotSlotsX hp, fun l hl i hi h ↦ ?_⟩
  have := runtimeSyms_idxOf_lt l hl
  rw [gotAddr_eqT hl] at h
  simp only [scratchRet, InRange, hr] at h
  bv_omega

end

/-! ## `ScalarsPre` -/

/-- The word of the `ProverState`'s address. -/
abbrev psW : List UInt8 := wordBytes (UInt64.ofNat psA)

/-- The state: the registers `r`, RSP `0x50000000`, the `ProverState`'s address in the slot `s.psSlot`. -/
def mX (s : ScalarsSite) (r : Reg64s) : MachineData := { fsBase := 0, regs := { r with rsp := 0x50000000 }, dmem := dX s.psSlot psW }

/-- The slots fit in the `0x3000` bytes, the scalars' off the `ProverState`'s address. -/
def slotsFit (s : ScalarsSite) (os : List Nat) : Bool :=
  decide (s.psSlot + 8 ≤ s.frame) && decide (s.frame ≤ 0x3000) &&
    os.all fun o ↦ decide (o + 24 ≤ 0x3000) && decide (o + 24 ≤ s.psSlot ∨ s.psSlot + 8 ≤ o)

/-- **`ScalarsPre` holds** on `mX`, for any fragment whose slots fit and whose registers are `r`'s. -/
theorem scalars_pre {s : ScalarsSite} {os : List Nat} {r : Reg64s} (hf : slotsFit s os = true)
    (hr : ∀ q ∈ s.start, reg (mX s r) q.1 = q.2.at (mX s r) (BitVec.ofNat 64 psA)) :
    ScalarsPre s trivialRuntime 0x10000 σ1 sponge0 [] [] h0 os (List.replicate os.length 0) (BitVec.ofNat 64 psA)
      (mX s r) := by
  simp only [slotsFit, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
  obtain ⟨⟨f1, f2⟩, f3⟩ := hf
  have h8 : psW.length = 8 := NativeRustc.length_wordBytes _
  have hp : s.psSlot + psW.length ≤ 0x3000 := by omega
  have hrsp : rspOf (mX s r) = 0x50000000#64 := rfl
  have hd : (mX s r).dmem = dX s.psSlot psW := rfl
  refine ⟨⟨rfl, by rw [hrsp]; decide, rtPreX hp hd hrsp, fun i hi ↦ ?_, fun _ _ h ↦ h, ?_, gotApart_ps,
    hd ▸ rcAtX hp, ?_, hd ▸ psAtX hp, rfl, ?_⟩, hr, fun _ _ h ↦ h, ⟨(List.length_replicate).symm, fun q hq i hi ↦ ?_⟩⟩
  · have hi : i < s.frame := hi
    rw [hd, hrsp, frame_get hp (by omega)]
    rfl
  · rw [hrsp]
    exact gotApart_above (a := 0x50000000) (by decide) (by show 0x50000000 + s.frame ≤ _; omega)
  · refine wordAt8 (w := UInt64.ofNat psA) fun i hi ↦ ?_
    have hi : i < 8 := by rwa [NativeRustc.length_wordBytes] at hi
    show (mX s r).dmem.get? (rspOf (mX s r) + BitVec.ofNat 64 s.psSlot + BitVec.ofNat 64 i) = _
    rw [hd, hrsp, BitVec.add_assoc, ← BitVec.ofNat_add, frame_get hp (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  · have hb : h0.blocks = [] := rfl
    rw [hrsp, hb, rcAddr_eq, show 0x50000000#64 - BitVec.ofNat 64 0x10000 = 0x4FFF0000#64 by decide]
    have hF : s.site.frame = s.frame := rfl
    simp only [Statement.TranscriptTier.Disjoint, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, NoWrap, Apart, hF, rcSize, psSize, psA, BitVec.toNat_ofNat]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | omega | simp
  · obtain ⟨ho, hx⟩ := List.of_mem_zip hq
    obtain ⟨g1, g2⟩ := f3 q.1 ho
    have hx := List.eq_of_mem_replicate hx
    have hz : (0 : E).toBytes = List.replicate 24 0 := by decide +kernel
    have hi' : i < 24 := by rwa [NativeProver.Transcript.length_toBytes] at hi
    show (mX s r).dmem.get? (rspOf (mX s r) + BitVec.ofNat 64 q.1 + BitVec.ofNat 64 i) = _
    rw [hd, hrsp, BitVec.add_assoc, ← BitVec.ofNat_add, frame_get hp (by omega), ite_eq_right (by omega)]
    simp only [hx, hz, List.getElem_replicate]

theorem layer_slots_pre : ScalarsPre layerSlots trivialRuntime 0x10000 σ1 sponge0 [] [] h0 layerSlotsAt
    (List.replicate layerSlotsAt.length 0) (BitVec.ofNat 64 psA)
    (mX layerSlots { r15 := 0x10000000, rbx := 0x50000ED8 }) :=
  scalars_pre (by decide +kernel) fun q hq ↦ by
    simp only [layerSlots, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem layer_round_pre : ScalarsPre layerRound trivialRuntime 0x10000 σ1 sponge0 [] [] h0 layerRoundAt
    (List.replicate layerRoundAt.length 0) (BitVec.ofNat 64 psA) (mX layerRound { r15 := 0x10000000 }) :=
  scalars_pre (by decide +kernel) fun q hq ↦ by
    simp only [layerRound, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem layer_last_pre : ScalarsPre layerLast trivialRuntime 0x10000 σ1 sponge0 [] [] h0 layerLastAt
    (List.replicate layerLastAt.length 0) (BitVec.ofNat 64 psA) (mX layerLast { r15 := 0x10000000 }) :=
  scalars_pre (by decide +kernel) fun q hq ↦ by
    simp only [layerLast, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem open_round_pre : ScalarsPre openRound trivialRuntime 0x10000 σ1 sponge0 [] [] h0 openRoundAt
    (List.replicate openRoundAt.length 0) (BitVec.ofNat 64 psA)
    (mX openRound { rbx := 0x10000000, r14 := 0x50000130 }) :=
  scalars_pre (by decide +kernel) fun q hq ↦ by
    simp only [openRound, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem open_last_pre : ScalarsPre openLast trivialRuntime 0x10000 σ1 sponge0 [] [] h0 openLastAt
    (List.replicate openLastAt.length 0) (BitVec.ofNat 64 psA) (mX openLast {}) :=
  scalars_pre (by decide +kernel) fun q hq ↦ by
    simp only [openLast, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem table_round_pre : ScalarsPre tableRound trivialRuntime 0x10000 σ1 sponge0 [] [] h0 tableRoundAt
    (List.replicate tableRoundAt.length 0) (BitVec.ofNat 64 psA) (mX tableRound { r14 := 0x10000000 }) :=
  scalars_pre (by decide +kernel) fun q hq ↦ by
    simp only [tableRound, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem balance_shares_pre : ScalarsPre balanceShares trivialRuntime 0x10000 σ1 sponge0 [] [] h0 balanceSharesAt
    (List.replicate balanceSharesAt.length 0) (BitVec.ofNat 64 psA) (mX balanceShares {}) :=
  scalars_pre (by decide +kernel) fun q hq ↦ by
    simp only [balanceShares, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem opening_draw_pre : ScalarsPre openingDraw trivialRuntime 0x10000 σ1 sponge0 [] [] h0 [] []
    (BitVec.ofNat 64 psA) (mX openingDraw {}) :=
  scalars_pre (os := []) (by decide +kernel) fun q hq ↦ by
    simp only [openingDraw, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## `DrawsPre` -/

/-- The state: the sponge at `960(%rsp)`, the buffer `0x2000` above RSP. -/
def mF : MachineData := { fsBase := 0, regs := { rsp := 0x50000000, r15 := 0x50002000 }, dmem := dX 960 stateV }

theorem draws_pre {s : DrawsSite} (hst : s.state = 960) (hf : s.frame = 1200) (hb : s.buf ≤ 168) :
    DrawsPre s 0x10000 sponge0 mF := by
  have hl : stateV.length = 240 := length_stateV
  have hp : 960 + stateV.length ≤ 0x3000 := by omega
  have hrsp : rspOf mF = 0x50000000#64 := rfl
  have h15 : reg mF .r15 = 0x50000000#64 + BitVec.ofNat 64 0x2000 := by decide
  have hd : mF.dmem = dX 960 stateV := rfl
  refine ⟨rfl, by rw [hrsp]; decide, stackX hp hd hrsp, fun i hi ↦ ?_, fun i hi ↦ ?_, hd ▸ rcAtX hp,
    ⟨stateV, stateV_stateBytes, fun i hi ↦ ?_⟩, rfl, ?_⟩
  · rw [hd, hrsp, frame_get hp (by omega)]
    rfl
  · rw [hd, h15, BitVec.add_assoc, ← BitVec.ofNat_add, frame_get hp (by omega)]
    rfl
  · show mF.dmem.get? (rspOf mF + BitVec.ofNat 64 s.state + BitVec.ofNat 64 i) = _
    rw [hd, hrsp, hst, BitVec.add_assoc, ← BitVec.ofNat_add, frame_get hp (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  · rw [hrsp, rcAddr_eq, show 0x50000000#64 - BitVec.ofNat 64 0x10000 = 0x4FFF0000#64 by decide,
      show reg mF .r15 = 0x50002000#64 from rfl]
    simp only [Statement.TranscriptTier.Disjoint, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, NoWrap, Apart, hf, rcSize, BitVec.toNat_ofNat]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> first | omega | simp

theorem after_balance_pre : DrawsPre afterBalance 0x10000 sponge0 mF := draws_pre rfl rfl (by decide)

theorem before_point_pre : DrawsPre beforePoint 0x10000 sponge0 mF := draws_pre rfl rfl (by decide)

theorem point_draws_pre : DrawsPre pointDraws 0x10000 sponge0 mF := draws_pre rfl rfl (by decide)

#guard_axioms layer_slots_pre
#guard_axioms layer_round_pre
#guard_axioms layer_last_pre
#guard_axioms open_round_pre
#guard_axioms open_last_pre
#guard_axioms table_round_pre
#guard_axioms balance_shares_pre
#guard_axioms opening_draw_pre
#guard_axioms point_draws_pre

end ProverAsm.Witness.ScalarsSite

end
