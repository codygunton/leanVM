module

public import ProverAsm.Commit.X64.Keep.PubAssemble
import ProverAsm.Heavy

/-!
# A sink call alone: the model's side and the invariant

`SinkSpec` is the contract of one call of the sink with no other claim. The boundaries of the pool's machine
(`SinkAt0` to `SinkRet`) give it, if no other claim makes a step. This file has what does not run code.

- `windowLs`, `samePRep_window`: `SinkSpec`'s precondition gives a configuration of the builder. The local states of the
  one-block claims that hold a task in it make a state of the model that the call's memory represents.
- `lone_eff`: from such a state, the segments of the call's one-block claim make the job's effect (`merkleEff`).
- `LoneInv`: what the call kept since its entry `m`, in the memory `d` with the runtime at `σ'`. The runtime's state is
  that of the entry, or it has one block more, the flags' (`live`). `LoneInv.next` carries it through a write of the
  call's stack, the job's bytes and the heap's blocks, `LoneInv.cold` through the allocation (`Grown`).
- `LoneInv.sees`: the runtime's part of a segment's precondition. `lonePost`: the sink's postcondition at the return.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## The model's state at the entry -/

/-- The memory after a claim's steps is that of the steps on the claim's own state. The steps are variables here, so no
use of this unfolds them. -/
theorem runSteps_lift_fst {σ L : Type} (c : Claim) (fs : List (σ × L → σ × L)) (s : σ × (Claim → L)) :
    (runSteps (fs.map (liftStep c)) s).1 = (runSteps fs (s.1, s.2 c)).1 :=
  congrArg Prod.fst (runSteps_lift c fs s)

open Classical in
/-- The local states of one-block claims for the configuration `pcs`, in the window whose first task is `f0`: the claim
of the block of task `t` holds `t`, if `t` is after its first step and not done. -/
noncomputable def windowLs (f0 : Nat) (pcs : Nat → AbsorbPc) : Claim → MLoc := fun c t ↦
  if f0 ≤ t ∧ c = blockClaim (t - f0) ∧ ¬ AtStart (pcs t) ∧ pcs t ≠ .done then some (pcs t) else none

theorem windowLs_some {f0 : Nat} {pcs : Nat → AbsorbPc} {c : Claim} {t : Nat}
    (h : f0 ≤ t ∧ c = blockClaim (t - f0) ∧ ¬ AtStart (pcs t) ∧ pcs t ≠ .done) :
    windowLs f0 pcs c t = some (pcs t) := ite_eq_left h

theorem windowLs_none {f0 : Nat} {pcs : Nat → AbsorbPc} {c : Claim} {t : Nat}
    (h : ¬ (f0 ≤ t ∧ c = blockClaim (t - f0) ∧ ¬ AtStart (pcs t) ∧ pcs t ≠ .done)) :
    windowLs f0 pcs c t = none := ite_eq_right h

/-- These local states are of `pcs`, if each task before the window is at its first step or done. -/
theorem windowLs_loc {f0 : Nat} {pcs : Nat → AbsorbPc} (hq : ∀ t, t < f0 → AtStart (pcs t) ∨ pcs t = .done) :
    Loc f0 (windowLs f0 pcs) pcs := by
  refine ⟨fun c t pc h ↦ ?_, fun t hall ↦ ?_⟩
  · by_cases hc : f0 ≤ t ∧ c = blockClaim (t - f0) ∧ ¬ AtStart (pcs t) ∧ pcs t ≠ .done
    · rw [windowLs_some hc] at h
      obtain ⟨h1, h2, h3, -⟩ := hc
      have e : pcs t = pc := Option.some.inj h
      refine ⟨?_, e, e ▸ h3⟩
      rw [h2]
      refine List.mem_map.mpr ⟨t - f0, List.mem_range'_1.mpr ⟨Nat.le_refl _, ?_⟩, ?_⟩
      · show t - f0 < t - f0 + (t - f0 + 1 - (t - f0)); omega
      · show f0 + (t - f0) = t; omega
    · rw [windowLs_none hc] at h
      cases h
  · by_cases h1 : f0 ≤ t
    · by_cases h2 : AtStart (pcs t)
      · exact .inl h2
      · by_cases h3 : pcs t = .done
        · exact .inr h3
        · have := hall (blockClaim (t - f0))
          rw [windowLs_some ⟨h1, rfl, h2, h3⟩] at this
          cases this
    · exact hq t (by omega)

/-- Each task has one holder. -/
theorem windowLs_one {f0 : Nat} {pcs : Nat → AbsorbPc} : HoldOne (windowLs f0 pcs) := by
  have hc : ∀ (c : Claim) t, held (windowLs f0 pcs c) t → c = blockClaim (t - f0) := fun c t h ↦
    Classical.byContradiction fun hn ↦ by
      unfold held at h
      rw [windowLs_none fun hw ↦ hn hw.2.1] at h
      cases h
  exact fun c c' t h h' ↦ (hc c t h).trans (hc c' t h').symm

/-- The claim of a block at its first step holds no task. -/
theorem windowLs_start {f0 i : Nat} {pcs : Nat → AbsorbPc} (h : AtStart (pcs (f0 + i))) :
    windowLs f0 pcs (blockClaim i) = l0 (blockClaim i) := funext fun t ↦ windowLs_none fun ⟨h1, h2, h3, _⟩ ↦ by
  have e : i = t - f0 := congrArg Claim.start h2
  exact h3 (by rw [show t = f0 + i by omega]; exact h)

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {wt : Nat} {d : DataMem}

/-- **The call's memory represents a state of the model**: the local states are `windowLs` of the configuration that the
precondition gives, `t` the call's task in the window of `wt` tasks. -/
theorem samePRep_window (hw : 0 < wt) {t : Nat} {d0 : DataMem} {x : MerkleConf}
    (hI : MerkleInv p base units uptr N cut lh tabs Arena Free d)
    (hR : RepP cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x)
    (hout : ∀ t', t' / wt ≠ t / wt → AtStart (x.2 t') ∨ x.2 t' = .done) :
    samePRep cx p base units uptr N cut lh tabs Arena Free (wt * (t / wt)) wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) d (d, windowLs (wt * (t / wt)) x.2) := by
  have e : wt * (t / wt) / wt = t / wt := Nat.mul_div_cancel_left _ hw
  have hl : Loc (wt * (t / wt)) (windowLs (wt * (t / wt)) x.2) x.2 :=
    windowLs_loc fun t' h ↦ hout t' (Nat.ne_of_lt (Nat.div_lt_of_lt_mul h))
  have hR' : RepP cx p base uptr N cut d0 Arena Free (wt * (t / wt)) (d, windowLs (wt * (t / wt)) x.2) x := by
    rcases hR with ⟨h1, h2, h3, h4, -, h6⟩ | ⟨D, a', ha, ho, ⟨h1, h2, h3, h4, -, h6⟩, hS⟩
    · exact .inl ⟨h1, h2, h3, h4, hl, h6⟩
    · exact .inr ⟨D, a', ha, ho, ⟨h1, h2, h3, h4, hl, h6⟩, hS⟩
  exact ⟨⟨hI, d0, x, hR', fun t' h ↦ hout t' (by rwa [e] at h), windowLs_one⟩, d, MerkleSame.refl d,
    fun _ h ↦ .inl h, fun _ _ ↦ rfl⟩

/-- **The call's segments make the job's effect**, from a state where the call's one-block claim holds nothing. -/
theorem lone_eff (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {f0 i f : Nat} (xs : List K)
    {s : DataMem × (Claim → MLoc)} (hl : s.2 (blockClaim i) = l0 (blockClaim i)) (ht : f / 2 ^ cx.sh.b = f0 + i) :
    (runSteps ((pSegs cx p base uptr N cut Arena (fun _ ↦ a) f0 (blockClaim i) i).flatten.map
      (liftStep (blockClaim i))) s).1 = merkleEff cx p base uptr N cut Arena a f xs s.1 := by
  have e : pBsteps cx p base uptr N cut Arena (fun _ ↦ a) f0 (blockClaim i) i =
      pSteps cx p base uptr N cut Arena (fun _ ↦ a) f0 (blockClaim i) := by
    rw [pSplit]
    show _ = (List.range' i (i + 1 - i)).flatMap (pBsteps cx p base uptr N cut Arena (fun _ ↦ a) f0 (blockClaim i))
    simp only [Nat.add_sub_cancel_left, List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hm : ∀ f1 β, Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) f1 (blockClaim β) =
      List.replicate 131 (cstep cx p base uptr N cut Arena (fun _ ↦ a) ⟨0, 0, 0⟩ (f1 + β)) := fun f1 β ↦
    mStepsL_one f1 β 0
  have h0 : ∀ c, l0 c = l0 ⟨0, 0, 0⟩ := fun _ ↦ rfl
  rw [runSteps_lift_fst, hl, h0 (blockClaim i), pFlat, e, pSteps_run hL hfa, hm, merkleEff, hm,
    h0 (blockClaim (f / 2 ^ cx.sh.b)), ht, Nat.zero_add]

end

/-! ## What the call kept -/

/-- A byte of data memory that is not the runtime's and in no GOT slot of it. -/
def LoneByte [Kraken.Labels] (σ : RtState) (d : DataMem) (q : BitVec 64) : Prop :=
  (d.get? q).isSome ∧ ¬ σ.own q ∧ ∀ l ∈ runtimeSyms, ∀ j < 8, q ≠ gotAddr l + BitVec.ofNat 64 j

/-- **What a call of the sink alone kept**, from its entry `m` with the runtime at `σ` to the memory `d` with the
runtime at `σ'`, for the job's bytes `J` and its heap `H`:

- `own`, `thr`, `live`, `heap`: the runtime owns no more than what it owned or was unmapped. The live blocks and the
  heap are the same, or both have one block more, made of such bytes;
- `same`, `kept`, `hole`: other bytes than the call's stack and the job's are as at the entry, each byte that is not the
  runtime's stays data memory, and the hole stays unmapped;
- `job`: the call's stack and the job's bytes are data memory and not the runtime's. -/
structure LoneInv [Kraken.Labels] (rt : Runtime) (Ss : Nat) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (σ σ' : RtState) (m : MachineData) (d : DataMem) : Prop where
  runtime : RtAt rt σ' d
  own : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone
  thr : SameThreads σ σ'
  live : (H d = H m.dmem ∧ σ'.live = σ.live) ∨ ∃ b, H d = b :: H m.dmem ∧ b ∉ σ.live ∧ σ'.live = b :: σ.live ∧
    ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone
  heap : ∀ b ∈ H d, b ∈ σ'.live
  same : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet m Ss q → ¬ JobByte J H d q →
    d.get? q = m.dmem.get? q
  kept : KeptOff σ.own m.dmem d
  hole : ∀ q, InHole q → (m.dmem.get? q).isNone → (d.get? q).isNone
  job : ∀ q, scratchRet m Ss q ∨ JobByte J H d q → LoneByte σ' d q

/-- **What the allocation of a block `b` gave**, from the memory `m` with the runtime at `σ` to `d` with the runtime at
`σ'`. -/
structure Grown [Kraken.Labels] (rt : Runtime) (σ σ' : RtState) (m : MachineData) (d : DataMem)
    (b : BitVec 64 × Nat) : Prop where
  runtime : RtAt rt σ' d
  own : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone
  thr : SameThreads σ σ'
  live : σ'.live = b :: σ.live
  new : b ∉ σ.live
  fresh : ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone
  kept : KeptOff σ.own m.dmem d
  hole : ∀ q, InHole q → (m.dmem.get? q).isNone → (d.get? q).isNone

theorem isNone_absurd {o : Option UInt8} (h : o.isNone) (h' : o.isSome) : False := by
  cases o with
  | none => cases h'
  | some v => cases h

section
variable [Kraken.Labels] {rt : Runtime} {Ss : Nat} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
  {σ σ' : RtState} {m : MachineData} {d d' : DataMem}

/-- A byte of a live block. -/
theorem loneByte_live (h : RtAt rt σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : LoneByte σ d q := by
  have e := eq_add_of_inRange hq
  refine ⟨?_, fun ho ↦ ?_, fun l hl j hj hl' ↦ h.2.2.2.1 b hb l hl j hj (by rw [← hl']; exact hq)⟩
  · rw [e]; exact (h.2.1.2.2 b hb).1 _ hq
  · rw [e] at ho; exact h.2.1.1 b hb _ hq ho

/-- A byte that is not a part of what the runtime may take stays one. -/
theorem LoneByte.move {q : BitVec 64} (h : LoneByte σ m.dmem q)
    (ho : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) (hk : KeptOff σ.own m.dmem d) : LoneByte σ' d q :=
  ⟨hk q h.2.1 h.1, fun hq ↦ (ho q hq).elim h.2.1 fun hn ↦ isNone_absurd hn h.1, h.2.2⟩

/-- **At the entry.** -/
theorem LoneInv.start (hrt : RtPre rt Ss σ m) (hJ : ∀ q, J q → ¬ σ.own q ∧ GotApart q 1)
    (hJm : ∀ q, J q → (m.dmem.get? q).isSome) (hH : ∀ b ∈ H m.dmem, b ∈ σ.live) :
    LoneInv rt Ss J H σ σ m m.dmem := by
  obtain ⟨hst, hinv, hla, hso, hgs, hgo⟩ := hrt
  exact
    { runtime := ⟨hinv, hla, hgs⟩
      own := fun _ h ↦ .inl h
      thr := ⟨rfl, rfl⟩
      live := .inl ⟨rfl, rfl⟩
      heap := hH
      same := fun _ _ _ _ _ ↦ rfl
      kept := fun _ _ h ↦ h
      hole := fun _ _ h ↦ h
      job := fun q hq ↦ by
        rcases hq with hq | hq | ⟨b, hb, hin⟩
        · exact ⟨ProverAsm.Runtime.mapped_of_scratchRet hst hq, hso q hq, fun l hl j hj e ↦
            hgo l hl j hj (by rw [← e]; exact hq)⟩
        · refine ⟨hJm q hq, (hJ q hq).1, fun l hl j hj e ↦ (hJ q hq).2 l hl j hj ?_⟩
          rw [← e]
          show (q - q).toNat < 1
          rw [BitVec.sub_self]
          decide
        · exact loneByte_live ⟨hinv, hla, hgs⟩ (hH b hb) hin }

/-- The invariant at a runtime with a weaker invariant. -/
theorem LoneInv.weak {rt' : Runtime} (hw : ProverAsm.Contract.Commit.Room.Weaker rt' rt)
    (h : LoneInv rt' Ss J H σ σ' m d) : LoneInv rt Ss J H σ σ' m d :=
  { h with runtime := ⟨hw _ _ h.runtime.1, h.runtime.2⟩ }

/-- **After the allocation of the flags** by the entry's call: the heap has the new block, and each other byte that is
mapped, not the runtime's, off the stack and not the job's is as at the entry. -/
theorem LoneInv.cold {b : BitVec 64 × Nat} (h : LoneInv rt Ss J H σ σ m m.dmem) (g : Grown rt σ σ' m d b)
    (hh : H d = b :: H m.dmem)
    (hs : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet m Ss q → ¬ J q → d.get? q = m.dmem.get? q) :
    LoneInv rt Ss J H σ σ' m d := by
  have hl : ∀ b' ∈ H d, b' ∈ σ'.live := fun b' hb ↦ by
    rw [hh] at hb
    rw [g.live]
    rcases List.mem_cons.mp hb with e | hb
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.heap b' hb)
  exact
    { runtime := g.runtime
      own := g.own
      thr := g.thr
      live := .inr ⟨b, hh, g.new, g.live, g.fresh⟩
      heap := hl
      same := fun q h1 h2 h3 h4 ↦ hs q h1 h2 h3 fun hj ↦ h4 (.inl hj)
      kept := g.kept
      hole := g.hole
      job := fun q hq ↦ by
        rcases hq with hq | hq | ⟨b', hb, hin⟩
        · exact (h.job q (.inl hq)).move g.own g.kept
        · exact (h.job q (.inr (.inl hq))).move g.own g.kept
        · exact loneByte_live g.runtime (hl b' hb) hin }

/-- **A write of the call's stack and the job's bytes** that does not change the heap and keeps these bytes data memory
keeps the invariant. -/
theorem LoneInv.next (h : LoneInv rt Ss J H σ σ' m d)
    (hs : ∀ q, ¬ scratchRet m Ss q → ¬ JobByte J H d q → d'.get? q = d.get? q) (hh : H d' = H d)
    (hm : ∀ q, scratchRet m Ss q ∨ JobByte J H d q → (d'.get? q).isSome) : LoneInv rt Ss J H σ σ' m d' := by
  have hj : ∀ q, JobByte J H d' q → JobByte J H d q := fun q hq ↦ by unfold JobByte at hq ⊢; rwa [hh] at hq
  have hoff : ∀ q, ¬ (scratchRet m Ss q ∨ JobByte J H d q) → d'.get? q = d.get? q := fun q hq ↦
    hs q (fun h1 ↦ hq (.inl h1)) fun h1 ↦ hq (.inr h1)
  have hk : Kept d d' := fun q hq ↦ by
    by_cases hw : scratchRet m Ss q ∨ JobByte J H d q
    · exact hm q hw
    · rw [hoff q hw]; exact hq
  exact
    { runtime := ⟨rt.inv_frame σ' d d' h.runtime.1 fun q ho ↦ hoff q fun hw ↦ (h.job q hw).2.1 ho,
        ProverAsm.Runtime.LibcWitness.LiveApart.kept h.runtime.2.1 hk,
        ProverAsm.Runtime.LibcWitness.GotSlots.frame h.runtime.2.2 fun l hl j hj ↦
          hoff _ fun hw ↦ (h.job _ hw).2.2 l hl j hj rfl⟩
      own := h.own
      thr := h.thr
      live := by rw [hh]; exact h.live
      heap := by rw [hh]; exact h.heap
      same := fun q h1 h2 h3 h4 ↦ by
        have hn : ¬ JobByte J H d q := fun hq ↦ h4 (by unfold JobByte at hq ⊢; rwa [hh])
        exact (hs q h3 hn).trans (h.same q h1 h2 h3 hn)
      kept := fun q h1 h2 ↦ hk q (h.kept q h1 h2)
      hole := fun q h1 h2 ↦ by
        have hn := h.hole q h1 h2
        rw [hoff q fun hw ↦ isNone_absurd hn (h.job q hw).1]
        exact hn
      job := fun q hq ↦ by
        have hw := hq.imp_right (hj q)
        exact ⟨hm q hw, (h.job q hw).2⟩ }

/-- **The runtime's part of a segment's precondition**, from the entry's facts on the rows and on `Fresh`. -/
theorem LoneInv.sees (h : LoneInv rt Ss J H σ σ' m d) {j : SinkJob} {xs : List K} (hf : RtFresh j σ m.dmem)
    (hr : ∀ q, InRange (reg m .rdx) (8 * xs.length) q → ¬ σ.own q ∧ (m.dmem.get? q).isSome) :
    SinkSees rt Ss j J H xs σ' m d := by
  refine ⟨h.runtime, h.heap, fun q hq ↦ hf q ?_, fun q hq ↦ ?_⟩
  · rcases hq with ho | hn | ⟨i, hi, -⟩
    · exact (h.own q ho).imp_right Or.inl
    · by_cases ho : σ.own q
      · exact .inl ho
      · refine .inr (.inl ?_)
        cases e : m.dmem.get? q with
        | none => rfl
        | some v => exact (isNone_absurd hn (h.kept q ho (by rw [e]; rfl))).elim
    · exact absurd hi (Nat.not_lt_zero _)
  · rcases hq with hq | hq | hq
    · exact (h.job q (.inl hq)).2.1
    · exact fun ho ↦ (h.own q ho).elim (hr q hq).1 fun hn ↦ isNone_absurd hn (hr q hq).2
    · exact (h.job q (.inr hq)).2.1

end

/-! ## The sink's postcondition -/

/-- The call's stack is the `S` bytes below the return address, and the return address. -/
theorem scratchRet_cases {m : MachineData} {S : Nat} (hS : S < 2 ^ 64) {q : BitVec 64} (h : scratchRet m S q) :
    scratch m S q ∨ InRange (rspOf m) 8 q := by
  have hx : ∀ r x : BitVec 64, q - r = q - (r - x) - x := fun r x ↦ by bv_omega
  unfold scratchRet InRange at h
  by_cases h1 : (q - (rspOf m - BitVec.ofNat 64 S)).toNat < S
  · exact .inl h1
  · refine .inr ?_
    unfold InRange
    rw [hx (rspOf m) (BitVec.ofNat 64 S), BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS]
    omega

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The sink's postcondition at the return of a call alone**: the invariant, and a state `s` of the model with the
job's effect that the memory represents (`hrep`). The memory `D` that is the effect up to `Same` is the machine's, with
the bytes of the call's stack from the entry `m`. -/
theorem lonePost (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    {rt' : Runtime} {σ σ' : RtState}
    {first : Nat} {xs : List K} {m m' : MachineData}
    (hI : LoneInv rt' Ss (readJ m0 4 pin) (readHeap 4 m0 pin) σ σ' m m'.dmem) (hst : StackOk m Ss)
    (hso : ∀ q, scratchRet m Ss q → ¬ σ.own q) (hsJ : ∀ q, scratchRet m Ss q → ¬ readJ m0 4 pin q)
    (hHS : HeapOffStack Ss (readHeap 4 m0 pin) m) (hfr : RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ m.dmem)
    {s : DataMem × (Claim → MLoc)} (hrep : readPRep cx σ0 T sc 4 m0 pin w m'.dmem s)
    (he : s.1 = (readJobP cx σ0 T sc 4 m0 msg pin a).eff first xs m.dmem)
    (hreg : ∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) (hdf : m'.df = false)
    (hret : word m'.dmem (rspOf m) = word m.dmem (rspOf m)) :
    Sink.SinkCallPost rt' Ss σ (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      ((readJobP cx σ0 T sc 4 m0 msg pin a).eff first xs m.dmem) m m' := by
  have hC := readHeap_composes (msg := msg) h hS hps hfa
  have hJH : JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) = JobByte (readJ m0 4 pin) (merkleHeap (frameAt m0 1344)) :=
    jobByte_readHeap
  obtain ⟨dd, hdd, ha⟩ := readPRep_final w m'.dmem s hrep
  rw [he] at hdd
  have hSs : Ss < 2 ^ 64 := Nat.lt_of_le_of_lt hst.1 (rspOf m).isLt
  have hstm : ∀ q, scratchRet m Ss q → (m.dmem.get? q).isSome := fun q hq ↦
    ProverAsm.Runtime.mapped_of_scratchRet hst hq
  -- a byte that is not `Fresh` is mapped at the entry and not the runtime's
  have hnf : ∀ q, ¬ RtMem σ 0 noLines m.dmem q → (m.dmem.get? q).isSome ∧ ¬ σ.own q := fun q hq ↦ by
    refine ⟨?_, fun ho ↦ hq (.inl ho)⟩
    cases e : m.dmem.get? q with
    | none => exact (hq (.inr (.inl (by rw [e]; rfl)))).elim
    | some v => rfl
  have hmono : ∀ b ∈ readHeap 4 m0 pin m.dmem, b ∈ readHeap 4 m0 pin m'.dmem := fun b hb ↦ by
    rcases hI.live with ⟨e, -⟩ | ⟨b0, e, -⟩ <;> rw [e]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  -- the job's bytes at the return are off the call's stack
  have hjs : ∀ q, JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) m'.dmem q → ¬ scratchRet m Ss q := fun q hq hs ↦ by
    rcases hq with hq | ⟨b, hb, hin⟩
    · exact hsJ q hs hq
    · rcases hI.live with ⟨e, -⟩ | ⟨b0, e, -, -, hn⟩ <;> rw [e] at hb
      · exact hHS b hb q hin hs
      · rcases List.mem_cons.mp hb with rfl | hb
        · exact (hn q hin).elim (hso q hs) fun h0 ↦ isNone_absurd h0 (hstm q hs)
        · exact hHS b hb q hin hs
  -- the return address
  have hretb : ∀ q, InRange (rspOf m) 8 q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ by
    have h1 : Mapped m'.dmem (rspOf m) 8 := fun i hi ↦
      (hI.job _ (.inl (scratchRet_ret (ProverAsm.Runtime.inRange_add hi)))).1
    have h2 : Mapped m.dmem (rspOf m) 8 := fun i hi ↦ hstm _ (scratchRet_ret (ProverAsm.Runtime.inRange_add hi))
    have hlt : (q - rspOf m).toNat < 8 := hq
    rw [eq_add_of_inRange hq, get?_of_word h1 hlt, get?_of_word h2 hlt, hret]
  -- off the stack's scratch bytes, the runtime's memory and the job's bytes, memory is as at the entry
  have hsame : ∀ q, ¬ RtMem σ 0 noLines m.dmem q → ¬ scratch m Ss q →
      ¬ JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) m'.dmem q → m'.dmem.get? q = m.dmem.get? q := fun q h1 h2 h3 ↦ by
    by_cases hr : InRange (rspOf m) 8 q
    · exact hretb q hr
    · exact hI.same q (hnf q h1).1 (hnf q h1).2 (fun hs ↦ (scratchRet_cases hSs hs).elim h2 hr) h3
  -- the memory that is the effect up to `Same`
  have hD : ∃ D : DataMem, (∀ q, scratch m Ss q → D.get? q = m.dmem.get? q) ∧
      ∀ q, ¬ scratch m Ss q → D.get? q = m'.dmem.get? q := by
    refine ⟨writeBytes m'.dmem (rspOf m - BitVec.ofNat 64 Ss)
      (fun i ↦ (m.dmem.get? (rspOf m - BitVec.ofNat 64 Ss + BitVec.ofNat 64 i)).getD 0) Ss,
      fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rw [get?_writeBytes _ _ _ _ Ss (Nat.le_of_lt hSs)]
      refine (ite_eq_left (show (q - (rspOf m - BitVec.ofNat 64 Ss)).toNat < Ss from hq)).trans ?_
      have hq' : InRange (rspOf m - BitVec.ofNat 64 Ss) Ss q := hq
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hstm q (ret_of_scratch hq))
      have e : m.dmem.get? (rspOf m - BitVec.ofNat 64 Ss +
          BitVec.ofNat 64 (q - (rspOf m - BitVec.ofNat 64 Ss)).toNat) = some v :=
        (congrArg m.dmem.get? (eq_add_of_inRange hq').symm).trans hv
      exact (congrArg (fun o : Option UInt8 ↦ some (o.getD 0)) e).trans hv.symm
    · rw [get?_writeBytes _ _ _ _ Ss (Nat.le_of_lt hSs)]
      exact ite_eq_right (show ¬ (q - (rspOf m - BitVec.ofNat 64 Ss)).toNat < Ss from hq)
  obtain ⟨D, hD1, hD2⟩ := hD
  have hbyte : ∀ q, JobByte (readJ m0 4 pin) (merkleHeap (frameAt m0 1344)) m'.dmem q → D.get? q = dd.get? q :=
    fun q hq ↦ (hD2 q fun hs ↦ hjs q (by rw [hJH]; exact hq) (ret_of_scratch hs)).trans (ha q hq)
  have hDdd : MerkleSame (frameAt m0 1344) (keepArena σ0 T sc 4 m0 pin) (keepFree T sc) D dd := by
    obtain ⟨o1, p1, l1, f1, -⟩ := hdr_words (cx := cx) (p := frameAt m0 1344) (Arena := keepArena σ0 T sc 4 m0 pin)
      (d := dd) (d' := D) fun i hi ↦ hbyte _ (.inl (readJ_header i hi))
    obtain ⟨o2, p2, l2, -, -⟩ := hdr_words (cx := cx) (p := frameAt m0 1344) (Arena := keepArena σ0 T sc 4 m0 pin)
      (d := dd) (d' := m'.dmem) fun i hi ↦ ha _ (.inl (readJ_header i hi))
    refine ⟨fun q h1 h2 h3 ↦ ?_, fun i hi _ ↦ hbyte _ (.inl (readJ_header i hi)), fun i hi ↦ ?_, fun ho i hi ↦ ?_,
      fun _ ↦ f1⟩
    · by_cases hj : JobByte (readJ m0 4 pin) (merkleHeap (frameAt m0 1344)) m'.dmem q
      · exact hbyte q hj
      have hj' : ¬ JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) m'.dmem q := by rw [hJH]; exact hj
      have hrm : ¬ RtMem σ 0 noLines m.dmem q := fun hr ↦ h1 (hfr q hr)
      have e2 : ((readJobP cx σ0 T sc 4 m0 msg pin a).eff first xs m.dmem).get? q = m.dmem.get? q :=
        hC.writes first xs m.dmem q fun hw ↦ hw.elim (fun hq ↦ hj (.inl hq)) fun hw ↦
          (hC.heap first xs m.dmem q hw).elim (fun ⟨b, hb, hin⟩ ↦ hj' (.inr ⟨b, hmono b hb, hin⟩)) fun hq ↦ h1 hq
      refine Eq.trans ?_ ((hdd.outside q h1 h2 h3).trans e2).symm
      by_cases hs : scratch m Ss q
      · exact hD1 q hs
      · exact (hD2 q hs).trans (hsame q hrm hs hj')
    · rw [hbyte _ (.inl (readJ_header (mbFlagsPtr + i) (by
        have h1 : mbFlagsPtr = 288 := rfl
        have h2 : mbBytes = 328 := rfl
        omega)))]
    · rw [p1]
      refine hbyte _ (.inr ⟨_, mem_merkleHeap (o2.mpr (o1.mp ho)), ?_⟩)
      show InRange (flagsPtr (frameAt m0 1344) m'.dmem) (flagsLen (frameAt m0 1344) m'.dmem) _
      rw [← p2]
      exact ProverAsm.Runtime.inRange_add (by rw [l2, ← l1]; exact hi)
  -- each new live block is in the heap
  have hnew : ∀ b ∈ σ'.live, b ∉ σ.live → b ∈ readHeap 4 m0 pin m'.dmem := fun b hb hn ↦ by
    rcases hI.live with ⟨-, e⟩ | ⟨b0, e, -, e', -⟩
    · rw [e] at hb; exact absurd hb hn
    · rw [e'] at hb
      rw [e]
      rcases List.mem_cons.mp hb with h' | h'
      · rw [h']; exact List.mem_cons_self
      · exact absurd h' hn
  refine ⟨⟨σ', ⟨D, hDdd.trans hdd, fun q hq ↦ (hD2 q fun hs ↦ hq (.inl hs)).symm⟩, hI.runtime, fun b hb ↦ ?_, hI.heap,
    hI.own, fun b hb hn q hq ↦ ?_, fun b hb ↦ ?_, hmono, hnew, fun q hq ↦ ?_, hI.thr⟩,
    ⟨hreg, fun q hq hm ↦ hI.kept q (fun ho ↦ hq (.inl ho)) hm⟩, hdf, hI.hole⟩
  · rcases hI.live with ⟨-, e⟩ | ⟨b0, -, -, e, -⟩ <;> rw [e]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  · rcases hI.live with ⟨-, e⟩ | ⟨b0, -, -, e, hf⟩ <;> rw [e] at hb
    · exact absurd hb hn
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact (hf q hq).imp_right Or.inl
      · exact absurd hb hn
  · rcases hI.live with ⟨e, -⟩ | ⟨b0, e, hn, -, -⟩ <;> rw [e] at hb
    · exact .inl hb
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact .inr (.inl hn)
      · exact .inl hb
  · have hj : ¬ JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) m'.dmem q := fun hj ↦
      hj.elim (fun hj ↦ hq (.inl hj)) fun hj ↦ hq (.inr (.inr (.inl hj)))
    refine hsame q (fun hr ↦ hq (.inr (.inr (.inr (.inr ⟨hr, ?_⟩))))) (fun hs ↦ hq (.inr (.inr (.inr (.inl hs))))) hj
    rintro ⟨b, hb, hn, -, hin⟩
    refine hj (.inr ⟨b, hnew b hb ?_, hin⟩)
    exact hn.elim id fun ⟨_, hi, _⟩ ↦ absurd hi (Nat.not_lt_zero _)

end

end

#guard_axioms samePRep_window
#guard_axioms lone_eff
#guard_axioms LoneInv.start
#guard_axioms LoneInv.cold
#guard_axioms LoneInv.next
#guard_axioms LoneInv.sees
#guard_axioms lonePost

end ProverAsm.Commit.X64.Keep
