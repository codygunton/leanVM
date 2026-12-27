module

public import ProverAsm.Commit.X64.Keep.SegLeaves

/-!
# An uncut tree's block from its claim to `complete`'s first `lock xadd`, the accesses confined

In an uncut tree `absorb` hashes the block's rows into the block's leaves and calls `complete`. This file confines the
part that `Keep/SegLeaves.lean` leaves open, for this tree only, so the whole run is confined.

The runs, from `Absorb.cS_stepR` and `Absorb.cU_intoR`, with the sets of `Keep/SegLeaves.lean`:

- `Absorb.cS_to_intoIn`: from `cS` to a stop or to `complete`'s entry, within `blockRd` and `blockWr`: the only bytes
  written are the stack's and those of the block's leaf digests.
- `cS_to_xaddIn_uncut`: from `cS` to a stop, to `absorb`'s epilogue after `complete` returned, or to the `lock xadd`,
  within `segRd` and `segWr`: from `complete`'s entry on, the bytes written can be anywhere in the nodes' buffer.

Not here: a cut tree (`st.cut ≠ 0`, `Keep/SegCutTree.lean`), the `lock xadd` itself, and the model's state.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Statement.Keccak (LeafHashPre leafHashStack)
open LeanVM.Parameters

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **From the claimed block to `complete`'s entry in an uncut tree, confined**: each step within `Rd` and `Wr`, which
hold `blockRd` and `blockWr`, the machine gets to a stop or to `complete`'s entry, every return of `complete` in its
contract at `cC`. `LeafHash.leaf_hash_specIn_placed` gives `hleaf`. `HashedOk` is the premise of `cS_into`. -/
theorem cS_to_intoIn {rt' : Runtime} (hp : NativeRustcX64.Placed code k)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : HashedOk st first xs) (hcut : st.cut = 0)
    (hS : fsz ≤ S) {Sl Sc : Nat} (hb : rt'.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + fsz ≤ S) (hSc : Sc + fsz ≤ S) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, blockRd S m0 st np first xs q → Rd q) (hWr : ∀ q, blockWr S m0 st np first xs q → Wr q)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own)) :
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨ IntoTree Sc 4 m0 st np up ups first xs (fun s ↦ ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
          (rtRel σ0.own)) s) s0 := by
  have hL : LiftL S m0 (step0In Host.exe rt' Rd Wr) := fun _ _ hs ↦ .inl (step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (leadRd_block hq)) (fun q hq ↦ hWr q (.inl hq)) hs))
  -- the accesses of `LeafHasher::hash`
  have hargs : ∀ m, HashArgs m0 0 (8 * xs.length) (rowsOf st.leaves.rowBytes xs).length
      (np + BitVec.ofNat 64 (32 * first)) m → LeafHashPre Sl m →
      LeafHashPre Sl m ∧ (∀ q, LeafHash.leafHashRd Sl m q → Rd q) ∧ ∀ q, LeafHash.leafHashWr Sl m q → Wr q := by
    intro m ⟨hrsp, hrdi, hrsi, hrdx, hrcx, hr8⟩ hP
    rw [BitVec.add_zero] at hrsi
    obtain ⟨hW, hR⟩ := leaf_sets (first := first) (xs := xs) (np := np) (m := m) (apre_rt h) hSl hcut
      ⟨hrsp, hrdi, hrsi, hrdx, hrcx, hr8⟩
    exact ⟨hP, fun q hq ↦ hRd q (hR q hq), fun q hq ↦ hWr q (hW q hq)⟩
  refine (cS_stepR hL hp h hS hSl (leafHash_specR hleaf hb) (fun _ ↦ hargs) hA).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨g', hA' | hA'⟩
  · exact .done _ (.inl hs)
  · exact (cU_intoR hL hp h hC hS hSc hA').monoR fun _ h ↦ .inr h
  · exact (hA'.p.2.1 hcut).elim

end

end

end ProverAsm.Commit.X64.Absorb

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)
open LeanVM.Parameters

@[expose] public section

/-- **From the claimed block to `complete`'s first `lock xadd` in an uncut tree, confined** (`cS_to_xadd`): `absorb`
placed at `ka` and `complete` at `kq`, each step within `Rd` and `Wr`, which hold `segRd` and `segWr`, the machine gets
to a stop, to `absorb`'s epilogue `cC` after `complete` returned, or to the `lock xadd`, which it has not run. -/
theorem cS_to_xaddIn_uncut [Host] {rt rt' : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hcut : st.cut = 0) (hS : Absorb.fsz ≤ S) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hSc : Sc + Absorb.fsz ≤ S)
    (hb : rt'.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, segRd S m0 st np up ups first xs q → Rd q)
    (hWr : ∀ q, segWr S m0 st np q → Wr q) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cS
      (Absorb.PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0
        (rtRel σ0.own)) :
    let Ret := fun s : MachineState ↦ ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
        (rtRel σ0.own)
    Eventually (step0In Host.exe rt' Rd Wr)
      (fun s ↦ AtStop s ∨ Ret s ∨ AtXadd kq Sc S0 m0 st np up ups first xs Ret s) s0 := by
  intro Ret
  obtain ⟨-, -, -, hsh, hbk, -⟩ := hA.p
  refine (Absorb.cS_to_intoIn hpa h hC hcut hS hbl hleaf hSl hSc (fun q hq ↦ hRd q (.inr (.inr hq)))
    (fun q hq ↦ hWr q (blockWr_seg h hsh hbk hq)) hA).bindR fun s hs ↦ ?_
  rcases hs with hs | hs
  · exact .done _ (.inl hs)
  · exact into_to_xaddIn hpq (Absorb.apre_rt h) hSc hb hHM hS0 hRd hWr hs

end

#guard_axioms Absorb.cS_stepR
#guard_axioms Absorb.cU_intoR
#guard_axioms Absorb.cS_to_intoIn
#guard_axioms cS_to_xaddIn_uncut

end ProverAsm.Commit.X64.Keep
