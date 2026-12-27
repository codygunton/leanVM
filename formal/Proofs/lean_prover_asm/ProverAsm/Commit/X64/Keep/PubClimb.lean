module

public import ProverAsm.Commit.X64.Keep.PubRet
public import ProverAsm.Commit.X64.Keep.PubNode
import ProverAsm.Heavy

/-!
# The segments of a sink call after its first `lock xadd`

A block's segments `3` to `65` are its rounds of a climb and an arrival, and segment `66` is one step more. This module
proves the fields of `SinkCodeSteps` for all of them at once.

- `SinkAtX b`: boundary `b`, for `3 ≤ b`. The call is at a boundary `SinkClimb`, or it returned (`SinkRet`). In the
  first case `b ≤ 66`, and a task at a node has at most `66 - b` rounds left. So the last boundary is a return.
- `sinkClimb_round`: one round. From a boundary `SinkClimb` with the task at a node, the machine gets to a stop, to the
  next `lock xadd` with one step after it into the next boundary, or to `absorb`'s epilogue with the task done.
- `sinkAtX_segN`, `sinkAtX_seg`: the field `seg` at each boundary from `3` on. A segment ends in the third form of the
  field when the call returns in it, and so does each later segment, which has no machine step.
- `sinkAtX_rep`, `sinkAtX_stable`, `sinkAtX_done`: the other fields for these boundaries.
- `sinkAt2_segXN`, `sinkAt2_segX`: segment `2` ends at `SinkAtX 3`.

The model's part is `samePRep_run`: the claim's steps of one task, from a memory that represents the state now. It asks
of the machine's memory only the nodes and the counters after the steps (`RepMem`).

The access sets are those of the task's place. `climbNd` is the set of the nodes of one climb: the group's and its
ancestors up to the climb's height. A round reads and writes no other node (`CallIn.nodes`, `sinkClimb_roundN`,
`sinkAtX_segN`). `climbRd` and `arriveWr` have the whole nodes' buffer. The theorems for them are corollaries.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (tableRegions)
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW)

@[expose] public section

/-! ## The model's steps of one task -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat} {a : BitVec 64}

/-- The one claim that the canonical places give a task past its first step and not done. -/
theorem canonLs_held {pcs : Nat → AbsorbPc} {t : Nat} {pc : AbsorbPc} (hx : pcs t = pc) (h0 : ¬ AtStart pc)
    (h1 : pc ≠ .done) :
    canonLs pcs (blockClaim t) t = some pc ∧ ∀ c', c' ≠ blockClaim t → canonLs pcs c' t = none := by
  subst hx
  refine ⟨?_, fun c' hc' ↦ ?_⟩
  · unfold canonLs
    rw [ite_eq_left (show blockClaim t = blockClaim t ∧ ¬ AtStart (pcs t) ∧ pcs t ≠ .done from ⟨rfl, h0, h1⟩)]
  · unfold canonLs
    rw [ite_eq_right]
    rintro ⟨e, -⟩
    exact hc' e

/-- **The claim's place after `n` steps of its task** is the model's place alone (`runAbsorb`), from the builder that
the memory `M` represents. -/
theorem samePRep_run_place (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first0 c) (hcw : c.stop ≤ wt) (n : Nat) {M : DataMem}
    {s : DataMem × (Claim → MLoc)}
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M s) {pc : AbsorbPc} (hs : s.2 c t = some pc) {d0 : DataMem} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free 0 (M, canonLs x.2) x) (hx : x.2 t = pc) (h0 : ¬ AtStart pc)
    (h1 : pc ≠ .done) :
    (runSteps (List.replicate n (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t))) s).2 c t =
      some (runAbsorb cx.π n pc x.1).2 := by
  obtain ⟨hcan, hfree⟩ := canonLs_held hx h0 h1
  exact (heldRun_loc hL hfa hw0 hw hc hcw n h hs).trans (congrArg some (heldRun_place hL n hR hcan hfree))

/-- **Memory after `n` steps of the claim's task represents the model's state after them.** `M` represents the state `s`
and the configuration `x`, in which the task is at `pc`. `M'` represents the builder of `x` after the `n` steps alone,
and is as `M` on the other bytes of the job and its heap. -/
theorem samePRep_run (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first0 c) (hcw : c.stop ≤ wt) (n : Nat) {M : DataMem}
    {s : DataMem × (Claim → MLoc)}
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M s) {pc : AbsorbPc} (hs : s.2 c t = some pc) {d0 : DataMem} {x : MerkleConf}
    (hR : Rep cx p base uptr N cut d0 Arena Free 0 (M, canonLs x.2) x) (hx : x.2 t = pc) (h0 : ¬ AtStart pc)
    (h1 : pc ≠ .done) {M' : DataMem} (hr : RepMem base uptr N cut d0 M' (runAbsorb cx.π n pc x.1).1)
    (hk : ∀ q, JobByte (merkleJ p base units uptr N cut tabs) (merkleHeap p) M q → ¬ InBuilder base uptr N cut q →
      M'.get? q = M.get? q) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M'
      (runSteps (List.replicate n (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t))) s) := by
  have h3 := samePRep_heldRun hL hfa hw0 hw hc hcw n h hs
  obtain ⟨hcan, hfree⟩ := canonLs_held hx h0 h1
  obtain ⟨ls2, x2, hR2, e2⟩ := rep_heldRun (c := blockClaim t) hL n hR hcan hfree
  have h5 : RepMem base uptr N cut d0 (heldRun cx base uptr N cut n pc M).1 (runAbsorb cx.π n pc x.1).1 := by
    rw [← e2]; exact hR2.1
  have hH : merkleHeap p M' = merkleHeap p M := merkleHeap_hdr _ _ fun q ⟨i, hi, e⟩ ↦
    hk q (.inl (merkleJ_hdr ⟨i, hi, e⟩)) (by rw [e]; exact (hL.hdr i hi).1)
  refine samePRep_frame (fun i hi ↦ merkleJ_hdr ⟨i, hi, rfl⟩) h3 fun q hq ↦ ?_
  by_cases hb : InBuilder base uptr N cut q
  · exact hr.builder_eq h5 hb
  · have hq2 : JobByte (merkleJ p base units uptr N cut tabs) (merkleHeap p) M q := by
      unfold JobByte at hq ⊢; rwa [hH] at hq
    exact (hk q hq2 hb).trans (heldRun_get n _ _ hb).symm

/-- **The counter of a climb's arrival is one of the builder's**, in a run with the task at a group below the whole
level. -/
theorem climb_counter {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool} {φ : Nat → Nat → GS}
    (hrun : cx.Run x B0 C B φ) {t fuel L F n : Nat} (hx : x.2 t = .node (fuel + 1) L F n) (hw : n ≠ x.1.width L)
    (hl : x.1.lanes = 4) :
    InUnits (2 ^ cx.sh.h) (L + Builder.climbHeight 4 n)
      ((F >>> Builder.climbHeight 4 n) / min unitNodes (2 ^ cx.sh.h >>> (L + Builder.climbHeight 4 n))) := by
  obtain ⟨B', φ', h1⟩ := hrun.step t
  rw [advStep_node hx hw, hl] at h1
  have h2 := (arrive_of_run h1 (t := t) (fuel := fuel) (L := L + Builder.climbHeight 4 n)
    (F := F >>> Builder.climbHeight 4 n) (n := n >>> Builder.climbHeight 4 n) (ite_eq_left rfl)).1
  have hN : (x.1.climb cx.π L F n (Builder.climbHeight 4 n)).width (L + Builder.climbHeight 4 n) =
      2 ^ cx.sh.h >>> (L + Builder.climbHeight 4 n) := by
    show (x.1.climb cx.π L F n (Builder.climbHeight 4 n)).numLeaves >>> _ = _
    rw [Builder.climb_numLeaves, hrun.inv.numLeaves]
  dsimp only at h2
  rwa [hN] at h2

end

section
variable {π : KeccakState → KeccakState}

/-- An arrival that fills its unit goes to the unit's group with the same fuel. -/
theorem arrive_fuel {B : Builder} {f L F n f' L' F' n' : Nat}
    (h : (absorbStep π (.arrive f L F n) B).2 = .node f' L' F' n') : f' = f := by
  have h' : (if B.units L (F / min unitNodes (B.width L)) + n = min unitNodes (B.width L) then
      AbsorbPc.node f L (F - F % min unitNodes (B.width L)) (min unitNodes (B.width L)) else .done) =
        .node f' L' F' n' := h
  split at h'
  · exact (AbsorbPc.node.inj h').1.symm
  · cases h'

/-- **A round lowers the fuel by one**, when the task is at a node after it. -/
theorem round_fuel {B : Builder} {f L F n f' L' F' n' : Nat}
    (h : (runAbsorb π 2 (.node (f + 1) L F n) B).2 = .node f' L' F' n') : f' = f := by
  by_cases hw : n = B.width L
  · rw [runAbsorb_whole hw] at h
    have h : AbsorbPc.done = .node f' L' F' n' := h
    cases h
  · have e : absorbStep π (.node (f + 1) L F n) B =
        (B.climb π L F n (Nat.log2 (max (n / B.lanes) 1)),
          .arrive f (L + Nat.log2 (max (n / B.lanes) 1)) (F >>> Nat.log2 (max (n / B.lanes) 1))
            (n >>> Nat.log2 (max (n / B.lanes) 1))) := by
      simp only [absorbStep, ite_eq_right hw]
    have h2 : (absorbStep π (absorbStep π (.node (f + 1) L F n) B).2
        (absorbStep π (.node (f + 1) L F n) B).1).2 = .node f' L' F' n' := h
    rw [e] at h2
    exact arrive_fuel h2

end

/-! ## A block's segments from segment `3` on -/

/-- Each segment of a block from segment `3` to segment `65` is one round. -/
theorem blockSegs_round {α : Type} (f : α → α) {j : Nat} (h2 : 2 ≤ j) (hj : j < 65) :
    (blockSegs f).getD j [] = [f, f] := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 + 1 := ⟨j - 2, by omega⟩
  have e : (blockSegs f)[k + 1 + 1]? = some [f, f] := by
    unfold blockSegs
    rw [List.getElem?_cons_succ, List.getElem?_cons_succ,
      List.getElem?_append_left (by rw [List.length_replicate]; omega), List.getElem?_replicate,
      ite_eq_left (show k < 63 by omega)]
  rw [List.getD_eq_getElem?_getD, e]
  rfl

/-- **Segment `b` of a block is two steps of the claim**, from segment `3` to segment `65`. -/
theorem pSegs_round_run (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (first0 : Nat) (c : Claim) (i : Nat)
    (s : DataMem × (Claim → MLoc)) {b : Nat} (h3 : 3 ≤ b) (hb : b < 66) :
    runSteps (((pSegs cx p base uptr N cut Arena fa first0 c i).getD b []).map (liftStep c)) s =
      runSteps (List.replicate 2 (liftStep c (cstep cx p base uptr N cut Arena fa c (first0 + i)))) s := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  have e : (mSegs (cstep cx p base uptr N cut Arena fa) first0 c i).getD j [] =
      [cstep cx p base uptr N cut Arena fa c (first0 + i), cstep cx p base uptr N cut Arena fa c (first0 + i)] :=
    blockSegs_round _ (by omega) (by omega)
  rw [pSegs_succ, e]
  rfl

/-! ## The call of `complete` in the sink call -/

/-- **What a round reads** before its `lock xadd`, for the call entered with the data `m`: what it writes (`arriveWr`),
the counters' outer box, the builder's header without its `OnceLock`, the tables, and the GOT slot of `memcpy`. -/
def climbRd [Kraken.Labels] (Ss : Nat) (m0 : MachineData) (pin : JPins) (m : MachineData) (q : BitVec 64) : Prop :=
  arriveWr Ss m0 pin m q ∨ InRange pin.up (16 * pin.ups.length) q ∨ Absorb.headO (frameAt m0 1344) q ∨
    (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q

section
variable [Kraken.Labels] {Ss Sc S0 : Nat} {m0 m : MachineData} {pin : JPins} {cx : Ctx} {C : Complete.Call}

/-- The stack of `complete` is in the sink call's. -/
theorem CallIn.stack (hxC : CallIn Sc S0 m0 pin cx m C) (hSc : Sc + Absorb.fsz ≤ Ss) {q : BitVec 64}
    (hq : scratchRet C.m0 C.S q) : scratchRet m Ss q := by
  unfold scratchRet at hq
  rw [hxC.stack_eq, hxC.rsp_eq, sub_two] at hq
  have hlt : (q - (rspOf m - BitVec.ofNat 64 (Absorb.fsz + Sc))).toNat < Absorb.fsz + Sc + 8 :=
    Nat.lt_of_lt_of_le hq (by omega)
  have h1 := scratchRet_frame (m := m) (S := Ss) (F := Absorb.fsz + Sc) (by omega) hlt
  rwa [← ProverAsm.Runtime.eq_add_of_inRange hq] at h1

/-- The stack of `complete` below its return address is off `absorb`'s frame. -/
theorem CallIn.off_frame (hxC : CallIn Sc S0 m0 pin cx m C) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hst : Ss ≤ (rspOf m).toNat) (hst2 : (rspOf m).toNat + 8 ≤ 2 ^ 64) {q : BitVec 64} (hq : scratch C.m0 C.S q) :
    ¬ absorbFrame m q := by
  intro hf
  have hlt : (q - (rspOf m - BitVec.ofNat 64 Absorb.fsz)).toNat < Absorb.fsz + 8 := hf
  have e := ProverAsm.Runtime.eq_add_of_inRange hf
  unfold scratch at hq
  rw [hxC.stack_eq, hxC.rsp_eq, e] at hq
  exact below_apart (by omega) hq

/-- What `complete` writes is in the round's set. -/
theorem CallIn.wr (hxC : CallIn Sc S0 m0 pin cx m C) (hSc : Sc + Absorb.fsz ≤ Ss) (hN : C.N = 2 ^ codeLogOf m0)
    (hc : C.cut = (builder0 4 m0).cut) {q : BitVec 64} (hq : Complete.completeWr C q) : arriveWr Ss m0 pin m q := by
  rcases hq with hq | hq
  · exact .inl (hxC.stack hSc hq)
  · refine .inr ?_
    rw [← hN, ← hc, ← hxC.np_eq]
    exact hq

/-- What `complete` reads is in the round's set. -/
theorem CallIn.rd (hxC : CallIn Sc S0 m0 pin cx m C) (hSc : Sc + Absorb.fsz ≤ Ss) (hN : C.N = 2 ^ codeLogOf m0)
    (hc : C.cut = (builder0 4 m0).cut) {q : BitVec 64} (hq : Complete.completeRd C q) : climbRd Ss m0 pin m q := by
  rcases hq with hq | hq | hq | hq
  · exact .inl (hxC.wr hSc hN hc hq)
  · have hq : InRange (reg C.m0 .rdi) 288 q := hq
    rw [hxC.p_eq] at hq
    exact .inr (.inr (.inl (Absorb.headO_low hq (Nat.le_refl _))))
  · rw [hxC.up_eq, hxC.ups_eq] at hq
    exact .inr (.inl hq)
  · exact .inr (.inr (.inr hq))

end

/-- **What a round writes** before its `lock xadd`, for the group it climbs: the call's stack and the climb's nodes. -/
def roundWr (Ss : Nat) (m0 : MachineData) (pin : JPins) (m : MachineData) (L F n : Nat) (q : BitVec 64) : Prop :=
  scratchRet m Ss q ∨ climbNd m0 pin L F n q

/-- **What a round reads** before its `lock xadd`, for the group it climbs: what it writes, the counters' outer box, the
builder's header without its `OnceLock`, the tables, and the GOT slot of `memcpy`. -/
def roundRd [Kraken.Labels] (Ss : Nat) (m0 : MachineData) (pin : JPins) (m : MachineData) (L F n : Nat)
    (q : BitVec 64) : Prop :=
  roundWr Ss m0 pin m L F n q ∨ InRange pin.up (16 * pin.ups.length) q ∨ Absorb.headO (frameAt m0 1344) q ∨
    (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q

section
variable [Host] {Ss Sc S0 : Nat} {m0 m : MachineData} {pin : JPins} {cx : Ctx} {C : Complete.Call}

/-- What `complete` writes on one climb is in the round's set. -/
theorem CallIn.wrN (hxC : CallIn Sc S0 m0 pin cx m C) (hSc : Sc + Absorb.fsz ≤ Ss) {L F n : Nat} {q : BitVec 64}
    (hq : Complete.nodeWr C (climbNd m0 pin L F n) q) : roundWr Ss m0 pin m L F n q := by
  rcases hq with hq | hq
  · exact .inl (hxC.stack hSc hq)
  · exact .inr hq

/-- What `complete` reads on one climb is in the round's set. -/
theorem CallIn.rdN (hxC : CallIn Sc S0 m0 pin cx m C) (hSc : Sc + Absorb.fsz ≤ Ss) {L F n : Nat} {q : BitVec 64}
    (hq : Complete.nodeRd C (climbNd m0 pin L F n) q) : roundRd Ss m0 pin m L F n q := by
  rcases hq with hq | hq | hq | hq
  · exact .inl (hxC.wrN hSc hq)
  · have hq : InRange (reg C.m0 .rdi) 288 q := hq
    rw [hxC.p_eq] at hq
    exact .inr (.inr (.inl (Absorb.headO_low hq (Nat.le_refl _))))
  · rw [hxC.up_eq, hxC.ups_eq] at hq
    exact .inr (.inl hq)
  · exact .inr (.inr (.inr hq))

/-- **The bytes that `complete` touches on one climb are those nodes'** (`climbNd`), for a group inside its level. -/
theorem CallIn.nodes (hxC : CallIn Sc S0 m0 pin cx m C) (hN : C.N = 2 ^ codeLogOf m0)
    (hc : C.cut = (builder0 4 m0).cut) {L F n H : Nat} (hcL : (builder0 4 m0).cut ≤ L)
    (hin : F + n ≤ 2 ^ codeLogOf m0 >>> L)
    (hH : H ≤ if n = 2 ^ codeLogOf m0 >>> L then Nat.log2 n else Builder.climbHeight 4 n) {q : BitVec 64}
    (hq : C.groupNd L F n H q) : climbNd m0 pin L F n q := by
  have h1 := climbSet_of hN (by rw [hc]; exact hcL) (by rw [hN]; exact hin) (by rw [hN]; exact hH) hq
  rwa [hxC.np_eq, hN, hc] at h1

end

section
open ProverAsm.Commit.X64.Complete

/-- **From the filled unit to the call's return or its next `lock xadd`.** From `AtNode` the machine gets to a stop, to
`complete`'s return if the group is a whole level, or to the `lock xadd` of the group's climb. The nodes' bytes are any
set `Nd` that holds the nodes of that climb. -/
theorem atNode_runN [Host] {Nd : BitVec 64 → Prop} {kq : Nat} {C : Complete.Call}
    {tr : MachineState → (MachineState → Prop) → Prop}
    (hlift : Complete.LiftN C Nd tr) (hk : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hHM : Complete.HashManyN C Nd tr) {st : MachineState} (h : AtNode kq C st)
    (hNg : C.n ≠ C.N >>> C.level → ∀ q, C.groupNd C.level C.first C.n (Builder.climbHeight 4 C.n) q → Nd q)
    (hNw : C.n = C.N >>> C.level → ∀ q, C.groupNd C.level 0 C.n (Nat.log2 C.n) q → Nd q) :
    Eventually tr (fun s ↦ AtStop s ∨ (C.Done s ∧ C.n = C.N >>> C.level) ∨
      ∃ g, At2 kq C.m0 Complete.fsz C.Out C.Hx Complete.cX C.PX g s ∧ (g 20).toNat = C.n ∧ (g 21).toNat = C.level ∧
        (g 22).toNat = C.first ∧ C.n ≠ C.N >>> C.level) st := by
  refine (atNode_climbN hlift hk h).bindR fun s hs ↦ ?_
  rcases hs with ⟨g, hA, h21, h22, h20, hne⟩ | ⟨g, hA, h21, h20, hw⟩
  · refine (to_xaddN hlift hk h.pre hHM (j := 0) (by decide) hA (fun g' _ _ hK _ q hq ↦ hNg hne q (by
      obtain ⟨e20, e21, -, e22⟩ := hK
      rwa [e20, e21, e22, h20, h21, h22] at hq)) fun _ _ _ _ h6 ↦ absurd h6 (by decide)).monoR fun s2 h2 ↦ ?_
    rcases h2 with ⟨h6, -⟩ | h2 | ⟨g', hA', -, e20, e21, -, e22⟩
    · exact absurd h6 (by decide)
    · exact .inl h2
    · exact .inr (.inr ⟨g', hA', by rw [e20]; exact h20, by rw [e21]; exact h21, by rw [e22]; exact h22, hne⟩)
  · refine (to_xaddN hlift hk h.pre hHM (j := 6) (by decide) hA (fun _ _ _ _ h4 ↦ absurd h4 (by decide))
      fun g' _ _ hK _ q hq ↦ hNw hw q (by
        obtain ⟨e20, e21, -, -⟩ := hK
        rwa [e20, e21, h20, h21] at hq)).monoR fun s2 h2 ↦ ?_
    rcases h2 with ⟨-, h2⟩ | h2 | ⟨g', -, h4, -⟩
    · exact .inr (.inl ⟨h2, hw⟩)
    · exact .inl h2
    · exact absurd h4 (by decide)

end

/-! ## The next boundary -/

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **A state after a segment from a boundary `SinkClimb` is at one too.** The call was at the boundary in `st`, with
the runtime at `σ₀`. In `st₂` memory represents `s'`. It is as in `st` off the call's stack, the nodes and the counters,
and on `absorb`'s frame, and each mapped byte stays mapped. The claim changed only its place of this block's task
(`hnext`),
which is now at `pc`, and the machine is at that place (`ClimbBack`). -/
theorem sinkClimb_of {ka kq : Nat} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hcx : KeepCtx cx T 4 m0 msg) {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (h3 : SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    {σ₀ : RtState}
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {st₂ : MachineState} {s' : DataMem × (Claim → MLoc)}
    (hrep : readPRep cx σ0 T sc 4 m0 pin w st₂.data.dmem s')
    (hfr : ∀ q, ¬ scratchRet m Ss q →
      ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
      st₂.data.dmem.get? q = st.data.dmem.get? q)
    (hag : ∀ q, absorbFrame m q → st₂.data.dmem.get? q = st.data.dmem.get? q)
    (hk : ∀ q, (st.data.dmem.get? q).isSome → (st₂.data.dmem.get? q).isSome)
    (hnext : ∀ t, t ≠ callRow cx m0 msg pin w i / 2 ^ cx.sh.b → s'.2 c t = s.2 c t) {pc : AbsorbPc}
    (hloc : s'.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some pc)
    (hback : ClimbBack rt Ss Sc S0 m0 msg pin cx ka kq w i m pc st₂) :
    SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st₂ s' := by
  have hL := layout_of_pin h hS hps
  obtain ⟨σ, hc, -⟩ := id h3.call
  obtain ⟨⟨hst, -, -, -, -, hgo⟩, -, -, -, -, -, -, hsJ, hJo, -, hoff, -, -, hrJ, -, -⟩ := id hc
  obtain ⟨⟨hinv, hla, hgs⟩, hlv, hfrsh, hno⟩ := id hsees
  have hBJ : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
      readJ m0 4 pin q := fun q hq ↦ merkleJ_builder hq
  -- the call's rows are off its stack, the nodes and the counters
  have hrs : ∀ q, InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q → ¬ scratchRet m Ss q :=
    fun q hq ↦ ProverAsm.Runtime.Fragment.not_scratchRet_of_offStack (m := { m with dmem := st.data.dmem }) hst hoff hq
  have hrb : ∀ q, InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q → ¬ readJ m0 4 pin q :=
    fun q hq ↦ by
      have h1 : ¬ readJ m0 4 pin (off (reg m .rdx) (q - reg m .rdx).toNat) := hrJ _ hq
      unfold off at h1
      rwa [← ProverAsm.Runtime.eq_add_of_inRange hq] at h1
  -- the builder's header is as in `st`
  have hdr : ∀ k < mbBytes, st₂.data.dmem.get? (frameAt m0 1344 + BitVec.ofNat 64 k) =
      st.data.dmem.get? (frameAt m0 1344 + BitVec.ofNat 64 k) := fun k hk' ↦
    hfr _ (fun hq ↦ hsJ _ hq (readJ_header k hk')) (hL.hdr k hk').1
  have hH : readHeap 4 m0 pin st₂.data.dmem = readHeap 4 m0 pin st.data.dmem :=
    congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ (pinRegions 4 m0 pin).tail)
      (merkleHeap_hdr st.data.dmem st₂.data.dmem fun q ⟨k, hk', e⟩ ↦ by rw [e]; exact hdr k hk')
  -- the runtime's clauses at `σ₀`
  have hrt : RtAt rt σ₀ st₂.data.dmem := by
    refine ⟨rt.inv_frame σ₀ _ _ hinv fun q ho ↦ hfr q (fun hq ↦ hno q (Or.inl hq) ho) fun hq ↦
        hno q (Or.inr (Or.inr (Or.inl (hBJ q hq)))) ho,
      ProverAsm.Runtime.LibcWitness.LiveApart.kept hla hk,
      ProverAsm.Runtime.LibcWitness.GotSlots.frame hgs fun l hl k hk' ↦ hfr _ (hgo l hl k hk') fun hq ↦
        (hJo _ (hBJ _ hq)).2 l hl k hk' ?_⟩
    simp [InRange]
  have hc3 := sinkCallAt_change (m := { m with dmem := st.data.dmem }) (M' := st₂.data.dmem) hc
    (fun q hq ↦ hk q (mapped_of_scratchRet hst hq)) (fun q hq ↦ hfr q (hrs q hq) fun hb ↦ hrb q hq (hBJ q hb)) hrt
    (fun b hb ↦ hlv b (by rwa [hH] at hb)) (fun q hq ↦ hno q (hq.imp_right fun hq ↦ hq.imp_right Or.inl))
    (fun b hb ↦ Or.inl (by
      show b ∈ readHeap 4 m0 pin st.data.dmem
      rw [← hH]
      exact hb))
  have hfr3 : RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ₀ st₂.data.dmem := by
    intro q hq
    rcases hq with ho | hu | ⟨k, hk', -⟩
    · exact hfrsh q (Or.inl ho)
    · refine hfrsh q (Or.inr (Or.inl ?_))
      cases hv : st.data.dmem.get? q with
      | none => rfl
      | some v =>
        have h1 := hk q (by rw [hv]; rfl)
        rw [Option.isNone_iff_eq_none.mp hu] at h1
        cases h1
    · exact absurd hk' (Nat.not_lt_zero k)
  have hct := callRow_task h hps hcx w i
  exact
    { claim := h3.claim
      lo := h3.lo
      hi := h3.hi
      call := ⟨σ₀, hc3, hfr3⟩
      once := (hdr_words (cx := cx) (p := frameAt m0 1344) (Arena := keepArena σ0 T sc 4 m0 pin) hdr).1.mpr h3.once
      rep := hrep
      kept := fun q hq hm ↦ hk q (h3.kept q hq hm)
      ret := (word_same fun j hj ↦ hag _ (by
        unfold absorbFrame
        rw [← frame_ret (rspOf m) Absorb.fsz j]
        exact ProverAsm.Runtime.inRange_add (by omega))).trans h3.ret
      next := fun t htt ↦ (hnext t (by rw [hct]; omega)).trans (h3.next t htt)
      loc := ⟨pc, hloc, hback⟩ }

/-! ## One round -/

/-- **One round of the climb**, from a boundary `SinkClimb` with the task at a node, for access sets that hold the
round's (`roundRd`, `roundWr`) and words `L` that hold each counter (`hLc`). `s'` is the model's state after the climb
and the arrival. The machine gets to one of:

- a stop;
- an atomic access to the counter of the unit that the climb arrives at, and one step after it into the boundary
  `SinkClimb` at `s'`;
- `absorb`'s epilogue, the group a whole level. The task is done, and the state is at the boundary `SinkClimb` at `s'`.

The task had fuel. If it is at a node after the round, it has one less. -/
theorem sinkClimb_roundN {ka kq : Nat}
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    {σ₀ : RtState} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {L : DataMem → List (BitVec 64 × Nat)}
    (hLc : ∀ d j u, InUnits (2 ^ codeLogOf m0) j u → (unitAddr (fun j => pin.ups.getD j 0) j u, 8) ∈ L d) {c : Claim}
    {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h3 : SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) {fuel lv F n : Nat}
    (hRd : ∀ q, roundRd Ss m0 pin m lv F n q → Rd q) (hWr : ∀ q, roundWr Ss m0 pin m lv F n q → Wr q)
    (hx : s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node fuel lv F n)) :
    let s' := runSteps (List.replicate 2 (liftStep c (cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0)
      (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) c
      (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)))) s
    1 ≤ fuel ∧
      (∀ f' L' F' n', s'.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node f' L' F' n') → f' + 1 = fuel) ∧
      Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) (fun st₁ ↦ AtStop st₁ ∨
        (AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m · s')) ∨
        (SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st₁ s' ∧
          s'.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some .done)) st := by
  intro s'
  have hL := layout_of_pin h hS hps
  obtain ⟨d0, x, C, hR, hxn, hG, hfl, ⟨e1, e2, e3, e4, e5⟩, hxC, hnode, d, σ', b, fp, done, m1, hsh, hT, h5, hA1,
    hRet⟩ := sinkClimb_node (ka := ka) (kq := kq) h hS hRI hps hcx hfa hSc h3 hx
  -- the task has fuel
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := by
    have h1 := hG.2.1
    unfold Complete.Fuel at h1
    exact ⟨fuel - 1, by omega⟩
  -- the call's block is the claim's task
  have hc : callRow cx m0 msg pin w i / 2 ^ cx.sh.b ∈ Ctx.claimBlocks (winTask cx pin w) c := by
    rw [callRow_task h hps hcx w i]
    have h1 := h3.lo
    have h2 := h3.hi
    exact List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩
  have hcw : c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b) := h3.claim.2.1
  have hns : ¬ AtStart (.node (f + 1) lv F n) := by
    rintro ⟨_, _, e⟩
    cases e
  have hnd : AbsorbPc.node (f + 1) lv F n ≠ .done := fun e ↦ by cases e
  have hpl : s'.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) =
      some (runAbsorb keccakF1600 2 (.node (f + 1) lv F n) x.1).2 := by
    have h1 := samePRep_run_place hL hfa (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hc hcw 2 h3.rep hx hR hxn hns hnd
    rw [hcx.hπ] at h1
    exact h1
  refine ⟨Nat.le_add_left 1 f, fun f' L' F' n' hn ↦ ?_, ?_⟩
  · have e := round_fuel (Option.some.inj (hpl.symm.trans hn))
    rw [e]
  -- the call's stack
  obtain ⟨σ, hcall, -⟩ := id h3.call
  obtain ⟨⟨⟨hst1, hst2, -⟩, -⟩, -, -, -, -, -, -, hsJ, -⟩ := id hcall
  have hsc : ∀ q, scratch C.m0 C.S q → scratchRet m Ss q ∧ ¬ absorbFrame m q := fun q hq ↦
    ⟨hxC.stack hSc (Absorb.scratchRet_of_scratch hq), hxC.off_frame hSc hst1 hst2 hq⟩
  have hbb : ∀ q, absorbFrame m q →
      ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q := fun q hq hq' ↦
    hsJ q (absorbFrame_stack (Nat.le_trans (Nat.le_add_left _ _) hSc) hq) (merkleJ_builder hq')
  -- the call's builder, and the memory at its entry
  have hCN : C.N = 2 ^ codeLogOf m0 := (congrArg Builder.numLeaves e1).trans hR.1.numLeaves_eq
  have hCc : C.cut = (builder0 4 m0).cut := (congrArg Builder.cut e1).trans hR.1.cut_eq
  have hr0 : RepMem pin.np (fun j => pin.ups.getD j 0) C.N C.cut d0 C.m0.dmem x.1 := by
    rw [hCN, hCc, ← hnode.mem]; exact hR.1
  have hups : ∀ j < C.ups.length, C.ups.getD j 0 = (fun j => pin.ups.getD j 0) j := fun j _ ↦ by rw [hxC.ups_eq]
  have hlan : x.1.lanes = 4 := by rw [← e1]; exact hnode.pre.shape.choose_spec.2.2.2
  -- memory after the round
  have hfin : ∀ M' : DataMem, RepMem pin.np (fun j => pin.ups.getD j 0) C.N C.cut d0 M'
        (runAbsorb keccakF1600 2 (.node (f + 1) lv F n) x.1).1 →
      (∀ q, ¬ scratch C.m0 C.S q →
        ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
        M'.get? q = st.data.dmem.get? q) → readPRep cx σ0 T sc 4 m0 pin w M' s' := fun M' hM hf ↦ by
    rw [hCN, hCc] at hM
    refine samePRep_run hL hfa (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hc hcw 2 h3.rep hx hR hxn hns hnd
      (by rw [hcx.hπ]; exact hM) fun q hj hnb ↦ hf q (fun hq ↦ ?_) hnb
    have hs := (hsc q hq).1
    rcases hj with hj | ⟨b', hb', hin⟩
    · exact hsJ q hs hj
    · exact sinkCallAt_off (m := { m with dmem := st.data.dmem }) (H := readHeap 4 m0 pin) hcall
        (readHeap_sub (lanes := 4) (pin := pin) _ _ hb') hin (Or.inl hs)
  have hnext : ∀ t, t ≠ callRow cx m0 msg pin w i / 2 ^ cx.sh.b → s'.2 c t = s.2 c t := fun t ht ↦
    runSteps_other c ht 2 s
  -- the run
  have hWc : ∀ q, Complete.nodeWr C (climbNd m0 pin lv F n) q → Wr q := fun q hq ↦ hWr q (hxC.wrN hSc hq)
  have hRc : ∀ q, Complete.nodeRd C (climbNd m0 pin lv F n) q → Rd q := fun q hq ↦ hRd q (hxC.rdN hSc hq)
  have hHM' : HashManySpecIn C.S0 := by rw [hxC.hashStack_eq]; exact hHM
  have hb' : ({ rt with pre := pr } : Runtime).budget ≤ C.S0 := by rw [hxC.hashStack_eq]; exact hb
  -- the nodes that the climb touches
  have hcL : (builder0 4 m0).cut ≤ lv := by rw [← hR.1.cut_eq]; exact hG.2.2.1
  have hin : F + n ≤ 2 ^ codeLogOf m0 >>> lv := by rw [← hR.1.numLeaves_eq]; exact hG.2.2.2.2.2.1
  have hNg : C.n ≠ C.N >>> C.level → ∀ q, C.groupNd C.level C.first C.n (Builder.climbHeight 4 C.n) q →
      climbNd m0 pin lv F n q := fun hne q hq ↦ by
    rw [hCN] at hne
    rw [e3, e5] at hne
    rw [e3, e4, e5] at hq
    exact hxC.nodes hCN hCc hcL hin (Nat.le_of_eq (ite_eq_right hne).symm) hq
  have hNw : C.n = C.N >>> C.level → ∀ q, C.groupNd C.level 0 C.n (Nat.log2 C.n) q → climbNd m0 pin lv F n q :=
    fun hwh q hq ↦ by
      rw [hCN] at hwh
      rw [e3, e5] at hwh
      rw [e3, e5] at hq
      have hF0 : F = 0 := by
        rw [← hwh] at hin
        omega
      have hq : C.groupNd lv F n (Nat.log2 n) q := by rw [hF0]; exact hq
      exact hxC.nodes hCN hCc hcL hin (Nat.le_of_eq (ite_eq_left hwh).symm) hq
  have hrun0 := atNode_runN (Complete.lift_step0InN (rt := { rt with pre := pr }) hRc hWc) hpq (hHM'.toN hRc hWc hb')
    hnode hNg hNw
  have hrun : Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) _ _ := hrun0.of_imp fun _ _ h' ↦ Or.inl h'
  refine hrun.monoR fun st₁ hs1 ↦ ?_
  rcases hs1 with hs1 | ⟨hD, hw⟩ | ⟨g, hA, g20, g21, g22, hw⟩
  · exact .inl hs1
  · -- `complete` returned: the group is a whole level
    have hw' : n = x.1.width lv := by rw [← e5, ← e3, ← e1]; exact hw
    have er := runAbsorb_whole (π := keccakF1600) (fuel := f) (L := lv) (F := F) hw'
    have hWh := hnode.whole hw
    obtain ⟨hpc, hrsp, ⟨-, hdf, -, hsv⟩, hM, hF⟩ := hD
    have htar : C.target = Builder.complete keccakF1600 (f + 1) x.1 lv F n := by
      have h1 : C.target = Builder.complete keccakF1600 64 C.st C.level C.first C.n := rfl
      rw [h1, e1, e3, e4, e5]
      exact (hG.2.2.2.2.2.2 64 hfl).1
    have hgrow : ∀ j i, (C.st.nodes j i).isSome → (C.target.nodes j i).isSome := by
      obtain ⟨kk, hk⟩ := hG.2.2.2.1
      have hk' : C.n = 2 ^ kk := e5.trans hk
      have hg := (Builder.climb_written (π := keccakF1600) (Nat.log2 C.n) C.level 0 C.n C.st ⟨0, rfl⟩
        (by rw [hk', Nat.log2_two_pow]) fun i _ hi ↦ hWh.2.2.2.2.1 i (by
          rwa [Nat.zero_add] at hi)).1
      rw [hWh.1] at hg
      exact fun j i hi ↦ hg j i hi
    obtain ⟨hM2, hout⟩ := repMem_of_mem hnode.pre hxC.np_eq (uptr := fun j => pin.ups.getD j 0) (d0 := d0) hups
      (by rw [e1]; exact hr0) hM hF hgrow
    have hf : ∀ q, ¬ scratch C.m0 C.S q →
        ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
        st₁.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦
      (hout q h1 (by rw [hCN, hCc]; exact h2)).trans (by rw [hnode.mem])
    have hrep' := hfin st₁.data.dmem (by rw [er, ← htar]; exact hM2) hf
    have hpl' : s'.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some .done := by rw [hpl, er]
    have hag : ∀ q, absorbFrame m q → st₁.data.dmem.get? q = st.data.dmem.get? q := fun q h' ↦
      hf q (fun h'' ↦ (hsc q h'').2 h') (hbb q h')
    -- the state is at `absorb`'s epilogue in some memory
    obtain ⟨dF, hq, hr⟩ := hRet
    have hE := hr st₁.data hrsp hdf hsv.1
    rw [← hpc] at hE
    have hq' : ∀ q, absorbFrame m q → dF.get? q = st.data.dmem.get? q := fun q h' ↦ hq q fun h'' ↦ h'' h'
    have hkp : ∀ q, (st.data.dmem.get? q).isSome → (st₁.data.dmem.get? q).isSome := fun q hm ↦
      hsv.2 q (by rw [← hnode.mem]; exact hm)
    refine .inr (.inr ⟨sinkClimb_of h hS hps hcx h3 hsees hrep' (fun q h1 h2 ↦ hf q (fun h' ↦ h1 (hsc q h').1) h2) hag
      hkp hnext hpl' ?_, hpl'⟩)
    exact ⟨d, dF, σ', b, fp, done, m1, hsh, hT, h5, hA1,
      .inr ⟨rfl, hE, fun q h' ↦ (hag q h').trans (hq' q h').symm⟩⟩
  · -- the `lock xadd`
    have hw' : n ≠ x.1.width lv := by rw [← e5, ← e3, ← e1]; exact hw
    obtain ⟨hat, hstep⟩ := xadd_arrive hpq (c := C) (B := x.1) e2 e1 hnode.pre hA (fuel := f) (g20.trans e5)
      (g21.trans e3) (g22.trans e4) (completeOk_written hG.1) hxC.np_eq hups hr0
    have hiu : InUnits (2 ^ codeLogOf m0) (lv + Builder.climbHeight 4 n)
        ((F >>> Builder.climbHeight 4 n) / min unitNodes (C.N >>> (lv + Builder.climbHeight 4 n))) := by
      obtain ⟨-, -, -, -, -, B0, C0, B1, φ, hrunM⟩ := id hR
      have h1 := climb_counter hrunM hxn hw' hlan
      rw [hcx.hh] at h1
      rw [hCN]
      exact h1
    refine .inr (.inl ⟨?_, step1_mono hstep fun st₂ ⟨q1, q2, q3⟩ ↦ ?_⟩)
    · obtain ⟨k, op, sz, a1, a2, a3, b', hb', a5⟩ := hat
      rw [List.mem_singleton] at hb'
      subst hb'
      exact ⟨k, op, sz, a1, a2, a3, _, hLc _ _ _ hiu, a5⟩
    · have hf : ∀ q, ¬ scratch C.m0 C.S q →
          ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q →
          st₂.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦
        (q3 q h1 (by rw [hCN, hCc]; exact h2)).1.trans (by rw [hnode.mem])
      have hag : ∀ q, absorbFrame m q → st₂.data.dmem.get? q = st.data.dmem.get? q := fun q h' ↦
        hf q (fun h'' ↦ (hsc q h'').2 h') (hbb q h')
      have hkp : ∀ q, (st.data.dmem.get? q).isSome → (st₂.data.dmem.get? q).isSome := fun q hm ↦ by
        obtain ⟨g', hA', -⟩ := id q1
        have hk : Kept C.m0.dmem st₂.data.dmem := hA'.kept
        exact hk q (by rw [← hnode.mem]; exact hm)
      refine sinkClimb_of h hS hps hcx h3 hsees (hfin _ q2 hf) (fun q h1 h2 ↦ hf q (fun h' ↦ h1 (hsc q h').1) h2) hag
        hkp hnext hpl ?_
      exact ⟨d, st₂.data.dmem, σ', b, fp, done, m1, hsh, hT, h5, hA1,
        .inl ⟨C, _, hxC, q1, hRet.move rfl rfl (fun _ _ ↦ rfl) fun q hq ↦
          ⟨hq, hag q (Classical.byContradiction fun h' ↦ hq h')⟩, fun _ _ ↦ rfl⟩⟩

/-- `sinkClimb_roundN` for the whole nodes' buffer. -/
theorem sinkClimb_round {ka kq : Nat}
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    {σ₀ : RtState} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {L : DataMem → List (BitVec 64 × Nat)}
    (hLc : ∀ d j u, InUnits (2 ^ codeLogOf m0) j u → (unitAddr (fun j => pin.ups.getD j 0) j u, 8) ∈ L d) {c : Claim}
    {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h3 : SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hRd : ∀ q, climbRd Ss m0 pin m q → Rd q)
    (hWr : ∀ q, arriveWr Ss m0 pin m q → Wr q) {fuel lv F n : Nat}
    (hx : s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node fuel lv F n)) :
    let s' := runSteps (List.replicate 2 (liftStep c (cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0)
      (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) c
      (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)))) s
    1 ≤ fuel ∧
      (∀ f' L' F' n', s'.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node f' L' F' n') → f' + 1 = fuel) ∧
      Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) (fun st₁ ↦ AtStop st₁ ∨
        (AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m · s')) ∨
        (SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st₁ s' ∧
          s'.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some .done)) st :=
  sinkClimb_roundN hpq h hS hRI hps hcx hfa hLc h3 hsees hSc hb hHM (lv := lv) (F := F) (n := n)
    (fun q hq ↦ hRd q (Or.imp_left (Or.imp_right fun hq ↦ climbSet_buf rfl hq) hq))
    (fun q hq ↦ hWr q (Or.imp_right (fun hq ↦ climbSet_buf rfl hq) hq)) hx

/-! ## The boundaries from `3` on -/

/-- **Boundary `b` of the call for block `i` of claim `c`**, for `3 ≤ b`. The call is at a boundary `SinkClimb`, and a
task at a node has at most `66 - b` rounds left, or the call returned. -/
def SinkAtX (rt : Runtime) (Ss Sc S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka kq w : Nat) (c : Claim) (i : Nat) (m : MachineData)
    (b : Nat) (st : MachineState) (s : DataMem × (Claim → MLoc)) : Prop :=
  (b ≤ 66 ∧ SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s ∧
    ∀ f L F n, s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node f L F n) → f + b ≤ 66) ∨
  SinkRet rt σ0 T sc m0 msg pin cx a w c i m st s

/-- **The field `rep`** at each of these boundaries. -/
theorem sinkAtX_rep {ka kq b : Nat} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (hx : SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m b st s) :
    readPRep cx σ0 T sc 4 m0 pin w st.data.dmem s :=
  Or.elim hx (fun h1 ↦ h1.2.1.rep) fun h1 ↦ h1.rep

/-- **The last boundary is the return** (`SinkCodeSteps.done`, `sinkRet_done`). -/
theorem sinkAtX_last {ka kq : Nat} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)} (hx : SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m 67 st s) :
    SinkRet rt σ0 T sc m0 msg pin cx a w c i m st s :=
  Or.elim hx (fun h1 ↦ absurd h1.1 (by decide)) id

/-- **The field `done` of `SinkCodeSteps`**, at the last boundary. -/
theorem sinkAtX_done {ka kq : Nat} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)}
    (hx : SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m
      (pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).length st s) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SavedOff (fun q ↦ (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh q ∧
        ¬ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q) m st.data ∧
      st.data.df = false ∧ mBl (winTask cx pin w) c (i + 1) (s.2 c) ∧
      ∃ σ', RtAt rt σ' st.data.dmem ∧ ∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ'.live := by
  rw [pSegs_length_eq] at hx
  exact sinkRet_done (sinkAtX_last hx)

/-- **The field `stable`** at each of these boundaries. -/
theorem sinkAtX_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hSs : Absorb.fsz ≤ Ss)
    {ka kq b : Nat} (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (st : MachineState)
    (s s' : DataMem × (Claim → MLoc)) (M' : DataMem)
    (hx : SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m b st s)
    (hstep : OtherStep T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s')
    (hM : readPRep cx σ0 T sc 4 m0 pin w M' s')
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh st.data.dmem M')
    (hk : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q)
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap 4 m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) :
    SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m b ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  have hloc : s'.2 c = s.2 c := by
    rcases hstep with rfl | ⟨c', -, hcc, f, -, rfl⟩
    · rfl
    · have hne : c ≠ c' := fun e ↦ hcc.1 (congrArg Claim.worker e)
      simp only [liftStep, hne, ↓reduceIte]
  rcases hx with ⟨h1, h2, h3⟩ | h4
  · exact Or.inl ⟨h1, sinkClimb_stable h hS hps hSs c i m st s s' M' h2 hstep hM hkept hk hrt, by rw [hloc]; exact h3⟩
  · exact Or.inr (sinkRet_stable h hS hps c i σ m st s s' M' h4 hstep hM hkept hk hrt)

/-- **The field `seg` of `SinkCodeSteps`** at each boundary from `3` on, for access sets that hold what the
returns access, and a round's for the group of a task at a node (`roundRd`, `roundWr`), and words `L` that hold each
counter that memory has (`hLc`).

- The call returned: the segment has no machine step (`sinkRet_seg`).
- The task is done: the segment is the run of both returns (`sinkClimb_exit`).
- The task is at a node: one round (`sinkClimb_roundN`), and after a whole level the run of both returns. Boundary `66`
  has no such task, for its fuel would be zero. -/
theorem sinkAtX_segN {ka kq b : Nat} (hb3 : 3 ≤ b)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    {σ₀ : RtState} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {L : DataMem → List (BitVec 64 × Nat)}
    (hLc : ∀ d j u, InUnits (2 ^ codeLogOf m0) j u → (unitAddr (fun j => pin.ups.getD j 0) j u, 8) ∈ L d) {c : Claim}
    {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (hx : SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m b st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hRb : ∀ q, backRd Ss m0 m q → Rd q) (hWb : ∀ q, scratchRet m Ss q → Wr q)
    (hRd : ∀ f lv F n, s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node f lv F n) →
      ∀ q, roundRd Ss m0 pin m lv F n q → Rd q)
    (hWr : ∀ f lv F n, s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node f lv F n) →
      ∀ q, roundWr Ss m0 pin m lv F n q → Wr q) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD b []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < segs.length ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 1) st₁ s') st := by
  intro segs s'
  have hF : Absorb.fsz + Complete.fsz ≤ Ss := by omega
  have hct := callRow_task h hps hcx w i
  rcases hx with ⟨hb66, h3, hfu⟩ | h4
  swap
  · exact (sinkRet_seg (b := b) (by omega) h hps hcx h4).monoR fun _ hs ↦ .inr (.inr (Or.inr hs))
  obtain ⟨pc, hpc, hback⟩ := id h3.loc
  have hcases : pc = .done ∨ ∃ f lv F n, pc = .node f lv F n := by
    obtain ⟨d, dc, σ', b', fp, done, m1, -, -, -, -, hcase⟩ := hback
    rcases hcase with ⟨C, B, -, ⟨g, -, f, hpc'⟩, -⟩ | ⟨hd, -⟩
    · by_cases hcnt : B.units (g 24).toNat ((g 33).toNat / (g 31).toNat) = (g 31).toNat
      · rw [ite_eq_left hcnt] at hpc'
        exact .inr ⟨_, _, _, _, hpc'⟩
      · rw [ite_eq_right hcnt] at hpc'
        exact .inl hpc'
    · exact .inl hd
  rcases hcases with rfl | ⟨f, lv, F, n, rfl⟩
  · -- the task is done
    have e : s' = s := pSegs_held (by omega) (by rw [← hct]; exact hpc)
    rw [e]
    exact (sinkClimb_exit hpa hpq h hS hps hfa hF h3 hpc hRb hWb).monoR fun _ hs ↦ .inr (.inr (Or.inr hs))
  -- the task is at a node
  obtain ⟨h1, h2, hrun⟩ := sinkClimb_roundN (Rd := Rd) (Wr := Wr) (L := L) (pr := pr) hpq h hS hRI hps hcx hfa hLc h3
    hsees hSc hb hHM (hRd f lv F n hpc) (hWr f lv F n hpc) hpc
  have hfb := hfu f lv F n hpc
  have e : s' = runSteps (List.replicate 2 (liftStep c (cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0)
      (2 ^ codeLogOf m0) (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) c
      (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)))) s := by
    rw [hct]
    exact pSegs_round_run cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
      (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i s hb3 (by omega)
  have hlen : b + 1 < segs.length := Nat.lt_of_lt_of_eq (show b + 1 < 67 by omega)
    (pSegs_length_eq cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).symm
  rw [e]
  refine hrun.bindR fun st₁ hs ↦ ?_
  rcases hs with hs | ⟨hat, hstep⟩ | ⟨hs, hd⟩
  · exact .done _ (.inl hs)
  · refine .done _ (.inr (.inl ⟨hlen, hat, step1_mono hstep fun st₂ hs2 ↦
      Or.inl ⟨by omega, hs2, fun f' L' F' n' hn ↦ ?_⟩⟩))
    have h5 := h2 f' L' F' n' hn
    omega
  · exact (sinkClimb_exit hpa hpq h hS hps hfa hF hs hd hRb hWb).monoR fun _ hs ↦ .inr (.inr (Or.inr hs))

/-- `sinkAtX_segN` for the whole nodes' buffer. -/
theorem sinkAtX_seg {ka kq b : Nat} (hb3 : 3 ≤ b)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    {σ₀ : RtState} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {L : DataMem → List (BitVec 64 × Nat)}
    (hLc : ∀ d j u, InUnits (2 ^ codeLogOf m0) j u → (unitAddr (fun j => pin.ups.getD j 0) j u, 8) ∈ L d) {c : Claim}
    {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (hx : SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m b st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hRd : ∀ q, climbRd Ss m0 pin m q → Rd q) (hWr : ∀ q, arriveWr Ss m0 pin m q → Wr q) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD b []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < segs.length ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 1) st₁ s') st :=
  sinkAtX_segN hb3 hpa hpq h hS hRI hps hcx hfa hLc hx hsees hSc hb hHM hS0
    (fun q hq ↦ hRd q (by
      rcases hq with hq | hq | hq
      · exact .inl (.inl hq)
      · exact .inr (.inr (.inl hq))
      · exact .inr (.inr (.inr (.inr hq)))))
    (fun q hq ↦ hWr q (.inl hq))
    (fun _ _ _ _ _ q hq ↦ hRd q (Or.imp_left (Or.imp_right fun hq ↦ climbSet_buf rfl hq) hq))
    fun _ _ _ _ _ q hq ↦ hWr q (Or.imp_right (fun hq ↦ climbSet_buf rfl hq) hq)

/-- **The field `seg` at boundary `2`**, with the boundary after it one of these (`sinkAt2_segN`).

The sets have any set `Nd` of the nodes' bytes that holds the nodes of the block's climb (`blockClimb`). -/
theorem sinkAt2_segXN {Nd : BitVec 64 → Prop} {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ₀ : RtState} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop}
    {L : DataMem → List (BitVec 64 × Nat)}
    (hLc : ∀ d j u, InUnits (2 ^ codeLogOf m0) j u → (unitAddr (fun j => pin.ups.getD j 0) j u, 8) ∈ L d) {c : Claim}
    {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hNd : ∀ q, blockClimb cx m0 pin (callRow cx m0 msg pin w i) q → Nd q)
    (hRd : ∀ q, arriveRdN Ss m0 pin (callRows cx m0 msg pin w i).length m Nd q → Rd q)
    (hWr : ∀ q, arriveWrN Ss m Nd q → Wr q) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (2 + 1 < segs.length ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) st₁ s') st := by
  intro segs s'
  obtain ⟨x, m1, -, -, -, -, hloc, -, -⟩ := sinkAt2_arriveN (pr := pr) hpa hpq h hS hRI hps hcx hfa hSs h2 hsees hbl
    hleaf hSl hSc hb hHM hS0 hNd hRd hWr
  have hfu : ∀ f lv F n, s'.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some (.node f lv F n) →
      f + (2 + 1) ≤ 66 := fun f lv F n hn ↦ by
    have e := round_fuel (f := 63) (Option.some.inj (hloc.symm.trans hn))
    omega
  have h3 : ∀ st₁, SinkAt3 rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st₁ s' →
      SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) st₁ s' := fun _ hs ↦
    Or.inl ⟨by decide, sinkAt3_toClimb hSs hs, hfu⟩
  refine (sinkAt2_segN hpa hpq h hS hRI hps hcx hfa hSs hLc h2 hsees hbl hleaf hSl hSc hb hHM hS0 hNd hRd hWr).monoR
    fun st₁ hs ↦ ?_
  rcases hs with hs | ⟨h1, hat, hstep⟩ | hs
  · exact .inl hs
  · exact .inr (.inl ⟨h1, hat, step1_mono hstep h3⟩)
  · exact .inr (.inr (h3 st₁ hs))

/-- `sinkAt2_segXN` for the whole nodes' buffer. -/
theorem sinkAt2_segX {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ₀ : RtState} {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop}
    {L : DataMem → List (BitVec 64 × Nat)}
    (hLc : ∀ d j u, InUnits (2 ^ codeLogOf m0) j u → (unitAddr (fun j => pin.ups.getD j 0) j u, 8) ∈ L d) {c : Claim}
    {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hRd : ∀ q, arriveRd Ss m0 pin (callRows cx m0 msg pin w i).length m q → Rd q)
    (hWr : ∀ q, arriveWr Ss m0 pin m q → Wr q) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (fun st₁ ↦ AtStop st₁ ∨
        (2 + 1 < segs.length ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) st₁ s') st :=
  sinkAt2_segXN (Nd := InRange pin.np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 4 m0).cut - 1)))
    hpa hpq h hS hRI hps hcx hfa hSs hLc h2 hsees hbl hleaf hSl hSc hb hHM hS0
    (fun _ hq ↦ climbSet_buf rfl hq) hRd hWr

end

end

#guard_axioms samePRep_run_place
#guard_axioms samePRep_run
#guard_axioms climb_counter
#guard_axioms round_fuel
#guard_axioms pSegs_round_run
#guard_axioms CallIn.nodes
#guard_axioms atNode_runN
#guard_axioms sinkClimb_of
#guard_axioms sinkClimb_roundN
#guard_axioms sinkClimb_round
#guard_axioms sinkAtX_rep
#guard_axioms sinkAtX_done
#guard_axioms sinkAtX_stable
#guard_axioms sinkAtX_segN
#guard_axioms sinkAtX_seg
#guard_axioms sinkAt2_segXN
#guard_axioms sinkAt2_segX

end ProverAsm.Commit.X64.Keep
