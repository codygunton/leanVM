module

public import ProverAsm.Commit.X64.Keep.PubCtr
import ProverAsm.Heavy

/-!
# The access sets of a sink call from boundary `2` on

`SinkCodeSteps` has one read set and one write set for each boundary. This module gives them for the boundaries from `2`
on (`laterRd`, `laterWr`), for the parameters of `sinkRd` and `sinkWr`.

- Boundary `2`: the call's stack and the nodes of its block's climb (`blockClimb`). It also reads the counters' outer
  box, the builder's header, the rows, the tables, and the GOT slots of `memset` and `memcpy`.
- Each boundary from `3` on: the call's stack and the nodes of the climb of the group at which the claim's task is
  (`placeNd`). A task that is done has no such nodes. It also reads the counters' outer box, the builder's header, the
  tables, and the GOT slot of `memcpy`.

So the nodes in a set are those of one group and its ancestors in the segment. The whole nodes' buffer is in no set.

- `sinkAt2_segSets`, `sinkAtX_segSets`: the field `seg` for these sets and the words `sinkL` with `ctrWords`.
- `laterWr_in`: the conclusion of the field `wrIn`. `laterSets_keep`: the field `keep`. The sets read of the model's
  state only the claim's own places, which no other claim's step changes.

Not here: the fields `excl` and `atomicOnly`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (tableRegions)
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-- **The nodes of the climb of a task at the place `pc`**: those of its group, for a task at a node. -/
def placeNd (m0 : MachineData) (pin : JPins) (pc : Option AbsorbPc) (q : BitVec 64) : Prop :=
  ∃ f lv F n, pc = some (.node f lv F n) ∧ climbNd m0 pin lv F n q

/-- **What a segment from boundary `3` on writes**, with the claim's task at the place `pc`: the call's stack and the
nodes of the task's climb. -/
def placeWr (Ss : Nat) (m0 : MachineData) (pin : JPins) (m : MachineData) (pc : Option AbsorbPc) (q : BitVec 64) :
    Prop :=
  scratchRet m Ss q ∨ placeNd m0 pin pc q

/-- **What a segment from boundary `3` on reads**, with the claim's task at the place `pc`: what it writes, the
counters' outer box, the builder's header without its `OnceLock`, the tables, and the GOT slot of `memcpy`. -/
def placeRd [Kraken.Labels] (Ss : Nat) (m0 : MachineData) (pin : JPins) (m : MachineData) (pc : Option AbsorbPc)
    (q : BitVec 64) : Prop :=
  placeWr Ss m0 pin m pc q ∨ InRange pin.up (16 * pin.ups.length) q ∨ Absorb.headO (frameAt m0 1344) q ∨
    (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q

/-- **`Wr` from boundary `2` on**, for the window `w`. -/
def laterWr [Host] (Ss : Nat) (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (w : Nat) : SegSet
  | _, i, _, m, 2, _, q => arriveWrN Ss m (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q
  | c, i, _, m, _, s, q => placeWr Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q

/-- **`Rd` from boundary `2` on**, for the window `w`. -/
def laterRd [Host] (Ss : Nat) (m0 : MachineData) (msg : List K) (pin : JPins) (cx : Ctx) (w : Nat) : SegSet
  | _, i, _, m, 2, _, q =>
    arriveRdN Ss m0 pin (callRows cx m0 msg pin w i).length m (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q
  | c, i, _, m, _, s, q => placeRd Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q

/-- **The conclusion of the field `wrIn`** from boundary `2` on. The nodes are the builder's, so they are the job's. -/
theorem laterWr_in [Host] {Ss : Nat} {m0 : MachineData} {msg : List K} {pin : JPins} {cx : Ctx} {w : Nat}
    {H : DataMem → List (BitVec 64 × Nat)} {Q : Prop} (c : Claim) (i : Nat) (σ : RtState)
    (m : MachineData) {b : Nat} (hb : 2 ≤ b) (s : DataMem × (Claim → MLoc)) (q : BitVec 64)
    (hq : sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s q) :
    JobByte (readJ m0 4 pin) H s.1 q ∨ scratchRet m Ss q ∨ Q := by
  have hnd : ∀ {L F n : Nat}, climbNd m0 pin L F n q → JobByte (readJ m0 4 pin) H s.1 q := fun h ↦
    Or.inl (merkleJ_builder (climbSet_builder h))
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  cases k with
  | zero =>
    have hq : arriveWrN Ss m (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := hq
    rcases hq with hq | hq
    · exact Or.inr (Or.inl hq)
    · exact Or.inl (hnd hq)
  | succ k =>
    have hq : placeWr Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := hq
    rcases hq with hq | ⟨f, lv, F, n, -, hq⟩
    · exact Or.inr (Or.inl hq)
    · exact Or.inl (hnd hq)

/-- The sets from boundary `2` on are the same in two states with the claim at the same places. -/
theorem laterSets_congr [Host] {Ss : Nat} {m0 : MachineData} {msg : List K} {pin : JPins} {cx : Ctx} {w : Nat}
    (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) {b : Nat} (hb : 2 ≤ b) {s s' : DataMem × (Claim → MLoc)}
    (hloc : s'.2 c = s.2 c) (q : BitVec 64) :
    (sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m b s q →
        sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m b s' q) ∧
      (sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s q →
        sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s' q) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  cases k with
  | zero => exact ⟨fun hq ↦ hq, fun hq ↦ hq⟩
  | succ k =>
    have e1 : placeRd Ss m0 pin m (s'.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q =
        placeRd Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := by rw [hloc]
    have e2 : placeWr Ss m0 pin m (s'.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q =
        placeWr Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := by rw [hloc]
    exact ⟨fun hq ↦ e1.mpr hq, fun hq ↦ e2.mpr hq⟩

/-- **The field `keep`** from boundary `2` on: another claim's step does not change the claim's places. -/
theorem laterSets_keep [Host] {Ss : Nat} {m0 : MachineData} {msg : List K} {pin : JPins} {cx : Ctx}
    {w T n : Nat} {steps : Claim → List (DataMem × MLoc → DataMem × MLoc)} (c : Claim) (i : Nat) (σ : RtState)
    (m : MachineData) {b : Nat} (hb : 2 ≤ b) {s s' : DataMem × (Claim → MLoc)} (hstep : OtherStep T n steps c s s')
    (q : BitVec 64) :
    (sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m b s q →
        sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m b s' q) ∧
      (sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s q →
        sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s' q) := by
  refine laterSets_congr c i σ m hb ?_ q
  rcases hstep with rfl | ⟨c', -, hcc, f, -, rfl⟩
  · rfl
  · have hne : c ≠ c' := fun e ↦ hcc.1 (congrArg Claim.worker e)
    simp only [liftStep, hne, ↓reduceIte]

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The field `seg` at boundary `2`** for these sets and the words `sinkL` (`sinkAt2_segXN`), for each
`pre` of the runtime. -/
theorem sinkAt2_segSets {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ σ₀ : RtState} {pr : RtState → Prop} {c : Claim} {i : Nat} {m : MachineData}
    {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss σ0 T sc 4 m0 msg pin cx a ka w c i m st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } (sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m 2 s)
        (sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m 2 s))
      (fun st₁ ↦ AtStop st₁ ∨
        (2 + 1 < segs.length ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (2 + 1) st₁ s') st :=
  sinkAt2_segXN (pr := pr) (L := sinkL m0 (ctrWords m0 pin))
    (Nd := blockClimb cx m0 pin (callRow cx m0 msg pin w i)) hpa hpq h hS hRI hps hcx hfa hSs sinkL_ctr h2 hsees
    hbl hleaf hSl hSc hb hHM hS0 (fun _ hq ↦ hq) (fun _ hq ↦ hq) fun _ hq ↦ hq

/-- **The field `seg` at each boundary from `3` on** for these sets and the words `sinkL` (`sinkAtX_segN`),
for each `pre` of the runtime. -/
theorem sinkAtX_segSets {ka kq b : Nat} (hb3 : 3 ≤ b)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hRI : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    {σ σ₀ : RtState} {pr : RtState → Prop} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)}
    (hx : SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m b st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc) :
    let segs := pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
    let s' := runSteps ((segs.getD b []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } (sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m b s)
        (sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s))
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < segs.length ∧ AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m (b + 1) st₁ s') st := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
  have hR : ∀ q, placeRd Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q →
      sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c i σ m (k + 3) s q := fun _ hq ↦ hq
  have hW : ∀ q, placeWr Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q →
      sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m (k + 3) s q := fun _ hq ↦ hq
  refine sinkAtX_segN (pr := pr) (L := sinkL m0 (ctrWords m0 pin)) hb3 hpa hpq h hS hRI hps hcx hfa sinkL_ctr hx hsees
    hSc hb hHM hS0 (fun q hq ↦ hR q ?_) (fun q hq ↦ hW q (Or.inl hq)) (fun f lv F n hn q hq ↦ hR q ?_)
    fun f lv F n hn q hq ↦ hW q ?_
  · rcases hq with hq | hq | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inr (Or.inr (Or.inl hq))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hq)))
  · rcases hq with (hq | hq) | hq
    · exact Or.inl (Or.inl hq)
    · exact Or.inl (Or.inr ⟨f, lv, F, n, hn, hq⟩)
    · exact Or.inr hq
  · rcases hq with hq | hq
    · exact Or.inl hq
    · exact Or.inr ⟨f, lv, F, n, hn, hq⟩

end

end

#guard_axioms laterWr_in
#guard_axioms laterSets_congr
#guard_axioms laterSets_keep
#guard_axioms sinkAt2_segSets
#guard_axioms sinkAtX_segSets

end ProverAsm.Commit.X64.Keep
