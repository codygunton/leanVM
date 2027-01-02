module

public import ProverAsm.Commit.X64.Keep.SegLeaves

/-!
# An uncut tree's block from its claim to `complete`'s entry, under a step relation

In an uncut tree `absorb` hashes the block's rows into the block's leaves and calls `complete`. The run here holds under
each step relation that takes `absorb`'s own steps (`LiftO`) and has the contracts of its callees (`BlockCalls`). The
program's own steps are one such relation, and the confined steps of a segment (`step0In`) are another. The cut tree is
in `Keep/SegCutTree.lean`, which has the join of the two trees.

- `Absorb.BlockCalls`: the contracts of `absorb`'s callees before `complete`, each called within `blockRd` and
  `blockWr`. `Absorb.BlockCalls.confined`, `Absorb.liftO_confined`: the confined steps have them.
- `Absorb.cS_to_intoR`: from `cS` to `complete`'s entry.

Not here: `complete` itself, and the model's state.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Statement.Keccak (LeafHashPre LeafHashPost leafHashSym leafHashStack HashManyPre HashManyPost hashManySym
  hashManyStack)
open ProverAsm.Keccak.X64 (HashManySpecIn memcpy_specR hashManyRd hashManyWr)
open LeanVM.Parameters

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **The contracts of `absorb`'s callees before `complete`** under the step relation `tr`: `LeafHasher::hash` with `Sl`
bytes of stack for its own callees, `hash_many_from_state_uninit` with `Sh`, `memcpy` with `Sm`. Each is called within
the block's sets, `blockRd` and `blockWr`. -/
structure BlockCalls (rt : Runtime) (tr : MachineState → (MachineState → Prop) → Prop) (S : Nat) (m0 : MachineData) (st : Builder)
    (np : BitVec 64) (first : Nat) (xs : List K) (Sl Sh Sm : Nat) : Prop where
  leaf : SpecR tr (Kraken.label! leafHashSym)
    (fun m ↦ LeafHashPre rt Sl m ∧ (∀ q, LeafHash.leafHashRd Sl m q → blockRd S m0 st np first xs q) ∧
      ∀ q, LeafHash.leafHashWr Sl m q → blockWr S m0 st np first xs q) (LeafHashPost Sl)
  many : SpecR tr (Kraken.label! hashManySym)
    (fun m ↦ HashManyPre rt Sh m ∧ (∀ q, hashManyRd Sh m q → blockRd S m0 st np first xs q) ∧
      ∀ q, hashManyWr Sh m q → blockWr S m0 st np first xs q) (HashManyPost Sh)
  copy : SpecR tr (Kraken.label! "memcpy")
    (fun m ↦ MemcpyPre m ∧ StackOk m Sm ∧ DataRule rt (CopyMem Sm m) m ∧
      (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m Sm q → blockRd S m0 st np first xs q) ∧
      ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m Sm q → blockWr S m0 st np first xs q)
    (fun m m' ↦ UpToScratch Sm MemcpyPost m m' ∧ m'.df = false)

/-- The callees' confined contracts, within sets that hold the block's. -/
theorem BlockCalls.confined {rt' : Runtime} {Sl Sh Sm : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hbh : rt'.budget ≤ Sh) (hHM : HashManySpecIn Sh) (hbm : rt'.budget ≤ Sm)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, blockRd S m0 st np first xs q → Rd q)
    (hWr : ∀ q, blockWr S m0 st np first xs q → Wr q) :
    BlockCalls rt' (step0In Host.exe rt' Rd Wr) S m0 st np first xs Sl Sh Sm where
  leaf m h := leafHash_specR hleaf hbl m ⟨h.1, fun q hq ↦ hRd q (h.2.1 q hq), fun q hq ↦ hWr q (h.2.2 q hq)⟩
  many m h := hHM.specR hbh m ⟨h.1, fun q hq ↦ hRd q (h.2.1 q hq), fun q hq ↦ hWr q (h.2.2 q hq)⟩
  copy m h := memcpy_specR hbm m
    ⟨h.1, h.2.1, h.2.2.1, fun q hq ↦ hRd q (h.2.2.2.1 q hq), fun q hq ↦ hWr q (h.2.2.2.2 q hq)⟩

/-- `absorb`'s own steps, under the confined step relation. -/
theorem liftO_confined {rt' : Runtime} {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, blockRd S m0 st np first xs q → Rd q)
    (hWr : ∀ q, blockWr S m0 st np first xs q → Wr q) : LiftO S m0 (step0In Host.exe rt' Rd Wr) := fun _ _ hs ↦
  .step _ _ (.inl (step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (leadRd_block hq)) (fun q hq ↦ hWr q (.inl hq)) hs))) fun _ h ↦ .done _ h

/-- **From the claimed block to `complete`'s entry in an uncut tree**, under any step relation that takes `absorb`'s own
steps and has its callees' contracts: the machine gets to `complete`'s entry, every return of `complete` in
its contract at `cC`. `HashedOk` is the premise of `cS_into`. -/
theorem cS_to_intoR {rt' : Runtime} {tr : MachineState → (MachineState → Prop) → Prop} (hL : LiftO S m0 tr) {Sl Sh Sm Sc : Nat}
    (hB : BlockCalls rt' tr S m0 st np first xs Sl Sh Sm) (hp : NativeRustcX64.Placed code k)
    (hfix : ∀ p b, rt'.Fixes p b → rt.Fixes p b) (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : HashedOk st first xs) (hcut : st.cut = 0)
    (hS : fsz ≤ S) (hSl : leafHashStack Sl + fsz ≤ S) (hSc : Sc + fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own)) :
    Eventually tr (fun s ↦ IntoTree rt Sc 4 m0 st np up ups first xs (fun s ↦ ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
          (rtRel σ0.own)) s) s0 := by
  -- the accesses of `LeafHasher::hash`
  have hargs : ∀ m, HashArgs m0 0 (8 * xs.length) (rowsOf st.leaves.rowBytes xs).length
      (np + BitVec.ofNat 64 (32 * first)) m → LeafHashPre rt Sl m →
      LeafHashPre rt' Sl m ∧ (∀ q, LeafHash.leafHashRd Sl m q → blockRd S m0 st np first xs q) ∧
        ∀ q, LeafHash.leafHashWr Sl m q → blockWr S m0 st np first xs q := by
    intro m ⟨hrsp, hrdi, hrsi, hrdx, hrcx, hr8⟩ hP
    rw [BitVec.add_zero] at hrsi
    obtain ⟨hW, hR⟩ := leaf_sets (first := first) (xs := xs) (np := np) (m := m) (apre_rt h) hSl hcut
      ⟨hrsp, hrdi, hrsi, hrdx, hrcx, hr8⟩
    exact ⟨⟨hP.1.weaken hfix, hP.2⟩, hR, hW⟩
  refine (cS_stepR hL hp h hS hSl hB.leaf (fun _ ↦ hargs) hA).bindR fun s hs ↦ ?_
  rcases hs with ⟨g', hA' | hA'⟩
  · exact cU_intoR hL hp h hC hS hSc hA'
  · exact (hA'.p.2.1 hcut).elim

end

end

end ProverAsm.Commit.X64.Absorb

#guard_axioms ProverAsm.Commit.X64.Absorb.cS_stepR
#guard_axioms ProverAsm.Commit.X64.Absorb.cU_intoR
#guard_axioms ProverAsm.Commit.X64.Absorb.cS_to_intoR
