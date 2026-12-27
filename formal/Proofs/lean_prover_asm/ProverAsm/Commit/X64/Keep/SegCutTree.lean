module

public import ProverAsm.Commit.X64.Absorb.ASpec
public import ProverAsm.Commit.X64.Keep.CutSets
public import ProverAsm.Commit.X64.Keep.SegLeavesInto

/-!
# A block from its claim to `complete`'s first `lock xadd`, the accesses confined, in both trees

`Keep/SegLeavesInto.lean` confines the run in an uncut tree (`st.cut = 0`). This file adds the cut tree, which the
prover uses, and joins the two. The sets are those of `Keep/SegLeaves.lean`.

- `Absorb.chunks_loopR`: the chunks' loop (`absorb_loop`), from chunk `0`'s head to `complete`'s entry. It is the table
  of cuts of `Absorb/ASpec.lean` (`anode`, `afact`, `aμ`) under each step relation that takes `absorb`'s own steps and
  has its callees' contracts (`BlockCalls`).
- `Absorb.cS_to_intoR_cut`, `Absorb.cS_to_intoR_any`: from `cS` to a stop or to `complete`'s entry, in a cut tree and in
  both trees.
- `Absorb.cS_to_intoIn_any`: the last one confined to `blockRd` and `blockWr`: the only bytes written are the stack's
and those of the block's digests at the cut.
- `cS_to_xaddIn`: in both trees, from `cS` to a stop, to `absorb`'s epilogue after `complete` returned, or to the
  `lock xadd`, within `segRd` and `segWr`.

`memcpy` is one step of `step0In`, with the runtime's budget as its stack, so it needs no premise.

Not here: the `lock xadd` itself and the model's state.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Statement.Keccak (LeafHashPre leafHashStack hashManyStack)
open ProverAsm.Keccak.X64 (HashManySpecIn)
open LeanVM.Parameters

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **The chunks' loop** (`absorb_loop`), under any step relation that takes `absorb`'s own steps and has its callees'
contracts: from chunk `0`'s head through every chunk's leaves, climb and tops, to the cut tree's call of `complete`,
every return in its contract at `cC`. -/
theorem chunks_loopR {tr : MachineState → (MachineState → Prop) → Prop} (hL : LiftO S m0 tr) {Sl Sh Sm Sc : Nat}
    (hB : BlockCalls tr S m0 st np first xs Sl Sh Sm) (hp : NativeRustcX64.Placed code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hC : HashedOk st first xs) (hS : fsz ≤ S)
    (hSl : leafHashStack Sl + fsz ≤ S) (hSh : hashManyStack Sh + fsz ≤ S) (hSm : Sm + fsz ≤ S) (hSc : Sc + fsz ≤ S)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cH
      (PH rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs 0) g s0
        (rtRel σ0.own)) :
    Eventually tr (IntoTree Sc lanes m0 st np up ups first xs fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
          (rtRel σ0.own)) s0 := by
  have hrt := apre_rt h
  -- the accesses of `LeafHasher::hash` on a chunk
  have hcL : ∀ (kc len cnt : Nat) (m : MachineData), HashArgs m0 (kc * len) len cnt (frameAt m0 96) m →
      (kc + 1) * len ≤ 8 * xs.length → cnt ≤ 256 → LeafHashPre Sl m →
      LeafHashPre Sl m ∧ (∀ q, LeafHash.leafHashRd Sl m q → blockRd S m0 st np first xs q) ∧
        ∀ q, LeafHash.leafHashWr Sl m q → blockWr S m0 st np first xs q := by
    intro kc len cnt m ha hlen hcnt hP
    obtain ⟨hW, hR⟩ := chunk_sets (st := st) (np := np) (first := first) hrt hSl ha hlen hcnt
    exact ⟨hP, hR, hW⟩
  have h33 : (g 33).toNat = 0 := hA.p.2.1.1
  refine Cfg.spec2R anode (fun _ _ _ => False) (afact rt S lanes σ0 st np up ups fp done first xs m0) (aμ st xs)
    (fun j g s hA => ?_) (j := 0) { hA with p := afact_H.2 (by rw [h33]; exact hA.p) }
  match j, hA with
  | 0, hA =>
    exact Eventually.monoR (cL_stepR hL hp h hS hSl hB.leaf (kc := (g 33).toNat) (g := g)
      (fun m => hcL _ _ _ m) { hA with p := afact_H.1 hA.p }) fun s' ⟨g', h'⟩ => by
        have e := h'.p.1.2.1.1
        refine .inr ⟨1, g', { h' with p := afact_L.2 (by rw [e]; exact h'.p) }, ?_⟩
        simp only [aμ]; rw [e]; omega
  | 1, hA =>
    have hP := afact_L.1 hA.p
    have hkn := hP.1.2.2
    rw [aChunks_eq hP.1.1.2.2.2.1] at hkn
    exact Eventually.monoR (cI0_stepR hL hp h hS (kc := (g 33).toNat) (g := g) { hA with p := hP })
      fun s' ⟨g', h'⟩ => by
        have e := h'.p.1.2.1.1
        have e43 := h'.p.2.2.1
        refine .inr ⟨2, g', { h' with p := afact_I.2 (by rw [e, e43, Nat.sub_zero, Nat.sub_self]; exact h'.p) }, ?_⟩
        simp only [aμ]; rw [e, e43, Nat.sub_zero, chunk_mul _ _ _ hkn]; omega
  | 2, hA =>
    have hP := afact_I.1 hA.p
    have e43 := hP.2.2.1
    exact Eventually.monoR (cK_stepR hL hp h hS hSh hB.many
      (fun _ ha => hashMany_sets hrt hSh ha)
      (kc := (g 33).toNat) (t := st.cut - (g 43).toNat) (g := g) { hA with p := hP }) fun s' ⟨g', h'⟩ => by
        have e := h'.p.1.2.1.1
        have e43' := h'.p.2.2.1
        refine .inr ⟨3, g', { h' with p := afact_K.2 (by
          rw [e, show st.cut - (g' 43).toNat = st.cut - (g 43).toNat by omega]; exact h'.p) }, ?_⟩
        simp only [aμ]; rw [e]; omega
  | 3, hA =>
    have hP := afact_K.1 hA.p
    have htc := hP.2.1
    have e43 := hP.2.2.1
    exact Eventually.monoR (cK_nextR hL hp h hS hSm hB.copy
      (fun _ ha => tops_sets hrt hSm ha)
      (kc := (g 33).toNat) (t := st.cut - (g 43).toNat) (g := g) { hA with p := hP }) fun s' h' => by
        rcases h' with ⟨g', h'⟩ | ⟨g', h'⟩
        · have e := h'.p.1.2.1.1
          have e43' := h'.p.2.2.1
          have htc' := h'.p.2.1
          refine .inr ⟨2, g', { h' with p := afact_I.2 (by
            rw [e, show st.cut - (g' 43).toNat = st.cut - (g 43).toNat + 1 by omega]; exact h'.p) }, ?_⟩
          simp only [aμ]; rw [e]; omega
        · have e := h'.p.2.1.1
          refine .inr ⟨4, g', { h' with p := (afact_M (j := 0)).2 (by rw [e, Nat.add_sub_cancel]; exact h'.p) }, ?_⟩
          simp only [aμ]; rw [e]; omega
  | j + 4, hA =>
    have hP := afact_M.1 hA.p
    have e46 := hP.2.1.1
    exact Eventually.monoR (cM_nextR hL hp h hC hS hSc (kc := (g 46).toNat - 1) (g := g) { hA with p := hP })
      fun s' h' => by
        rcases h' with ⟨g', h'⟩ | h'
        · have e := h'.p.2.1.1
          refine .inr ⟨0, g', { h' with p := afact_H.2 (by rw [e]; exact h'.p) }, ?_⟩
          simp only [aμ]; rw [e, ← e46]; omega
        · exact .inl h'

/-- **From the claimed block to `complete`'s entry in a cut tree** (`cS_to_intoR` for an uncut one). -/
theorem cS_to_intoR_cut {tr : MachineState → (MachineState → Prop) → Prop} (hL : LiftO S m0 tr) {Sl Sh Sm Sc : Nat}
    (hB : BlockCalls tr S m0 st np first xs Sl Sh Sm) (hp : NativeRustcX64.Placed code k)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : HashedOk st first xs) (hcut : st.cut ≠ 0)
    (hS : fsz ≤ S) (hSl : leafHashStack Sl + fsz ≤ S) (hSh : hashManyStack Sh + fsz ≤ S) (hSm : Sm + fsz ≤ S)
    (hSc : Sc + fsz ≤ S) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own)) :
    Eventually tr (fun s => AtStop s ∨ IntoTree Sc 4 m0 st np up ups first xs (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
          (rtRel σ0.own)) s) s0 := by
  refine (cS_stepR hL hp h hS hSl hB.leaf (fun h0 => (hcut h0).elim) hA).bindR fun s hs => ?_
  rcases hs with hs | ⟨g', hA' | hA'⟩
  · exact .done _ (.inl hs)
  · exact (hcut hA'.p.1).elim
  · exact (c28_stepR hL hp h hS hA').bindR fun s ⟨g, hA⟩ =>
      (chunks_loopR hL hB hp h hC hS hSl hSh hSm hSc hA).monoR fun _ h => .inr h

/-- **From the claimed block to `complete`'s entry in both trees**, under any step relation that takes `absorb`'s own
steps and has its callees' contracts: the machine gets to a stop or to `complete`'s entry, every return of `complete` in
its contract at `cC`. `HashedOk` is the premise of `cS_into`. -/
theorem cS_to_intoR_any {tr : MachineState → (MachineState → Prop) → Prop} (hL : LiftO S m0 tr) {Sl Sh Sm Sc : Nat}
    (hB : BlockCalls tr S m0 st np first xs Sl Sh Sm) (hp : NativeRustcX64.Placed code k)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : HashedOk st first xs) (hS : fsz ≤ S)
    (hSl : leafHashStack Sl + fsz ≤ S) (hSh : hashManyStack Sh + fsz ≤ S) (hSm : Sm + fsz ≤ S) (hSc : Sc + fsz ≤ S)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own)) :
    Eventually tr (fun s => AtStop s ∨ IntoTree Sc 4 m0 st np up ups first xs (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
          (rtRel σ0.own)) s) s0 := by
  by_cases hcut : st.cut = 0
  · exact cS_to_intoR hL hB hp h hC hcut hS hSl hSc hA
  · exact cS_to_intoR_cut hL hB hp h hC hcut hS hSl hSh hSm hSc hA

/-- **`cS_to_intoR_any`, confined**: each step within `Rd` and `Wr`, which hold `blockRd` and `blockWr`.
`LeafHash.leaf_hash_specIn_placed` gives `hleaf` and `HashMany.hash_many_specIn` gives `hHM`. -/
theorem cS_to_intoIn_any {rt' : Runtime} (hp : NativeRustcX64.Placed code k)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : HashedOk st first xs)
    (hS : fsz ≤ S) {Sl Sh Sc : Nat} (hbl : rt'.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + fsz ≤ S) (hbh : rt'.budget ≤ Sh) (hHM : HashManySpecIn Sh)
    (hSh : hashManyStack Sh + fsz ≤ S) (hSc : Sc + fsz ≤ S) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, blockRd S m0 st np first xs q → Rd q) (hWr : ∀ q, blockWr S m0 st np first xs q → Wr q)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own)) :
    Eventually (step0In Host.exe rt' Rd Wr) (fun s => AtStop s ∨ IntoTree Sc 4 m0 st np up ups first xs (fun s => ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
          (rtRel σ0.own)) s) s0 := by
  -- `memcpy`'s stack: the runtime's budget
  have hSm : rt'.budget + fsz ≤ S := by
    have : Sl ≤ leafHashStack Sl := by unfold leafHashStack; omega
    omega
  exact cS_to_intoR_any (liftO_confined hRd hWr)
    (BlockCalls.confined hbl hleaf hbh hHM (Nat.le_refl _) hRd hWr) hp h hC hS hSl hSh hSm hSc hA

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

/-- **From the claimed block to `complete`'s first `lock xadd`, confined, in both trees** (`cS_to_xadd`): `absorb`
placed at `ka` and `complete` at `kq`, each step within `Rd` and `Wr`, which hold `segRd` and `segWr`, the machine gets
to a stop, to `absorb`'s epilogue `cC` after `complete` returned, or to the `lock xadd`, which it has not run. A cut
tree's climb calls `hash_many_from_state_uninit` by the contract `hHM` that `complete` uses, on `complete`'s stack
bound (`hS0`). -/
theorem cS_to_xaddIn [Host] {rt rt' : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hS : Absorb.fsz ≤ S) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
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
  refine (Absorb.cS_to_intoIn_any hpa h hC hS hbl hleaf hSl hb hHM (by omega) hSc
    (fun q hq ↦ hRd q (.inr (.inr hq))) (fun q hq ↦ hWr q (blockWr_seg h hsh hbk hq)) hA).bindR fun s hs ↦ ?_
  rcases hs with hs | hs
  · exact .done _ (.inl hs)
  · exact into_to_xaddIn hpq (Absorb.apre_rt h) hSc hb hHM hS0 hRd hWr hs

end

#guard_axioms Absorb.chunks_loopR
#guard_axioms Absorb.cS_to_intoR_any
#guard_axioms Absorb.cS_to_intoIn_any
#guard_axioms cS_to_xaddIn

end ProverAsm.Commit.X64.Keep
