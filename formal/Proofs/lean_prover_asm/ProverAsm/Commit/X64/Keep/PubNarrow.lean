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
def placeNd (P : Place) (pc : Option AbsorbPc) (q : BitVec 64) : Prop :=
  ∃ f lv F n, pc = some (.node f lv F n) ∧ climbNd P lv F n q

/-- **What a segment from boundary `3` on writes**, with the claim's task at the place `pc`: the call's stack and the
nodes of the task's climb. -/
def placeWr (Ss : Nat) (P : Place) (m : MachineData) (pc : Option AbsorbPc) (q : BitVec 64) :
    Prop :=
  scratchRet m Ss q ∨ placeNd P pc q

/-- **What a segment from boundary `3` on reads**, with the claim's task at the place `pc`: what it writes, the
counters' outer box, the builder's header without its `OnceLock`, the tables, and the GOT slot of `memcpy`. -/
def placeRd [Host] (Ss : Nat) (P : Place) (m : MachineData) (pc : Option AbsorbPc)
    (q : BitVec 64) : Prop :=
  placeWr Ss P m pc q ∨ InRange P.up (16 * P.ups.length) q ∨ Absorb.headO P.hdr q ∨
    (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memcpy") 8 q

/-- **`Wr` from boundary `2` on**, for the window `w`. -/
def laterWr [Host] (Ss : Nat) (P : Place) (cx : Ctx) (w : Nat) : SegSet
  | _, i, _, m, 2, _, q => arriveWrN Ss m (blockClimb cx P (callRow cx P w i)) q
  | c, i, _, m, _, s, q => placeWr Ss P m (s.2 c (callRow cx P w i / 2 ^ cx.sh.b)) q

/-- **`Rd` from boundary `2` on**, for the window `w`. -/
def laterRd [Host] (Ss : Nat) (P : Place) (cx : Ctx) (w : Nat) : SegSet
  | _, i, _, m, 2, _, q =>
    arriveRdN Ss P (callRows cx P w i).length m (blockClimb cx P (callRow cx P w i)) q
  | c, i, _, m, _, s, q => placeRd Ss P m (s.2 c (callRow cx P w i / 2 ^ cx.sh.b)) q

/-- The sets from boundary `2` on are the same in two states with the claim at the same places. -/
theorem laterSets_congr [Host] {Ss : Nat} {P : Place} {cx : Ctx} {w : Nat}
    (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) {b : Nat} (hb : 2 ≤ b) {s s' : DataMem × (Claim → MLoc)}
    (hloc : s'.2 c = s.2 c) (q : BitVec 64) :
    (sinkRd Ss P (laterRd Ss P cx w) c i σ m b s q →
        sinkRd Ss P (laterRd Ss P cx w) c i σ m b s' q) ∧
      (sinkWr Ss P (laterWr Ss P cx w) c i σ m b s q →
        sinkWr Ss P (laterWr Ss P cx w) c i σ m b s' q) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  cases k with
  | zero => exact ⟨fun hq ↦ hq, fun hq ↦ hq⟩
  | succ k =>
    have e1 : placeRd Ss P m (s'.2 c (callRow cx P w i / 2 ^ cx.sh.b)) q =
        placeRd Ss P m (s.2 c (callRow cx P w i / 2 ^ cx.sh.b)) q := by rw [hloc]
    have e2 : placeWr Ss P m (s'.2 c (callRow cx P w i / 2 ^ cx.sh.b)) q =
        placeWr Ss P m (s.2 c (callRow cx P w i / 2 ^ cx.sh.b)) q := by rw [hloc]
    exact ⟨fun hq ↦ e1.mpr hq, fun hq ↦ e2.mpr hq⟩

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Ss Sc S0 : Nat} {P : Place} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The field `seg` at boundary `2`** for these sets and the words `sinkL` (`sinkAt2_segXN`), for each
`pre` of the runtime. -/
theorem sinkAt2_segSets {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : P.Ok) (hRI : P.Image) (hcx : P.CtxOk cx 4)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    (hSs : Absorb.fsz ≤ Ss) {σ σ₀ : RtState} {pr : RtState → Prop} {c : Claim} {i : Nat} {m : MachineData}
    {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h2 : SinkAt2 rt Ss P cx a ka w c i m st s)
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ P.readHeap
      (callRows cx P w i) σ₀ m st.data.dmem) {Sl : Nat} (hbl : rt.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc) :
    let segs := pSegs cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
      P.Arena (fun _ ↦ a) (winTask cx P w) c i
    let s' := runSteps ((segs.getD 2 []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } (sinkRd Ss P (laterRd Ss P cx w) c i σ m 2 s)
        (sinkWr Ss P (laterWr Ss P cx w) c i σ m 2 s))
      (fun st₁ ↦ Stp st₁ ∨
        (2 + 1 < segs.length ∧ AtomicAt Host.exe (sinkL P (ctrWords P) st₁.data.dmem) st₁ ∧
          _root_.step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 P cx a ka kq w c i m (2 + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 P cx a ka kq w c i m (2 + 1) st₁ s') st :=
  sinkAt2_segXN (pr := pr) (L := sinkL P (ctrWords P))
    (Nd := blockClimb cx P (callRow cx P w i)) hpa hpq h hRI hcx hfa hSs sinkL_ctr h2 hsees
    hbl hleaf hSl hSc hb hHM hS0 (fun _ hq ↦ hq) (fun _ hq ↦ hq) fun _ hq ↦ hq

/-- **The field `seg` at each boundary from `3` on** for these sets and the words `sinkL` (`sinkAtX_segN`),
for each `pre` of the runtime. -/
theorem sinkAtX_segSets {ka kq b : Nat} (hb3 : 3 ≤ b)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : P.Ok) (hRI : P.Image) (hcx : P.CtxOk cx 4)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    {σ σ₀ : RtState} {pr : RtState → Prop} {c : Claim} {i : Nat} {m : MachineData} {st : MachineState}
    {s : DataMem × (Claim → MLoc)}
    (hx : SinkAtX rt Ss Sc S0 P cx a ka kq w c i m b st s)
    (hsees : SinkSees rt Ss (P.readJobP cx a) P.readJ P.readHeap
      (callRows cx P w i) σ₀ m st.data.dmem) (hSc : Sc + Absorb.fsz ≤ Ss)
    (hb : rt.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc) :
    let segs := pSegs cx P.hdr P.np P.uptr (2 ^ P.N) P.cut
      P.Arena (fun _ ↦ a) (winTask cx P w) c i
    let s' := runSteps ((segs.getD b []).map (liftStep c)) s
    Eventually (SegStepIn Host.exe { rt with pre := pr } (sinkRd Ss P (laterRd Ss P cx w) c i σ m b s)
        (sinkWr Ss P (laterWr Ss P cx w) c i σ m b s))
      (fun st₁ ↦ Stp st₁ ∨
        (b + 1 < segs.length ∧ AtomicAt Host.exe (sinkL P (ctrWords P) st₁.data.dmem) st₁ ∧
          _root_.step1 Host.exe st₁ (SinkAtX rt Ss Sc S0 P cx a ka kq w c i m (b + 1) · s')) ∨
        SinkAtX rt Ss Sc S0 P cx a ka kq w c i m (b + 1) st₁ s') st := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
  have hR : ∀ q, placeRd Ss P m (s.2 c (callRow cx P w i / 2 ^ cx.sh.b)) q →
      sinkRd Ss P (laterRd Ss P cx w) c i σ m (k + 3) s q := fun _ hq ↦ hq
  have hW : ∀ q, placeWr Ss P m (s.2 c (callRow cx P w i / 2 ^ cx.sh.b)) q →
      sinkWr Ss P (laterWr Ss P cx w) c i σ m (k + 3) s q := fun _ hq ↦ hq
  refine sinkAtX_segN (pr := pr) (L := sinkL P (ctrWords P)) hb3 hpa hpq h hRI hcx hfa sinkL_ctr hx hsees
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

#guard_axioms laterSets_congr
#guard_axioms sinkAt2_segSets
#guard_axioms sinkAtX_segSets

end ProverAsm.Commit.X64.Keep
