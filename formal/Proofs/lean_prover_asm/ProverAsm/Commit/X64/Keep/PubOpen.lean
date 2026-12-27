module

public import ProverAsm.Commit.X64.Keep.PubApart
public import ProverAsm.Commit.X64.Keep.PubAssemble
import ProverAsm.Heavy

/-!
# `SinkCodeStepsOff InHole` with only `excl` on the `OnceLock` open

`laterOpen` proves `LaterOpen` for the sets `laterRd` and `laterWr`: the runs (`sinkAt2_segSets`, `sinkAtX_segSets`),
the writes, `atomicOnly` (`callAt_atomicOnly`), `keep` (`laterSets_keep`) and `excl`. For `excl` off the `OnceLock` see
`callAt_excl`. On the `OnceLock` a call at boundary `1` or later writes nothing, and a call at boundary `2` or later
accesses nothing (`laterSets_once`). So two such calls do not meet there, if one of them is at boundary `2` or later.

`sinkCodeStepsOff_of_once`, `winRealizedOff_of_once`: what is left is `OnceExcl`, `excl` on the bytes of the `OnceLock`
for a call at boundary `0` and a call at boundary `0` or `1`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Contract.Commit (SinkCodeStepsOff)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

section
variable [Host] {rt : Runtime} {S Ss Sc Sx S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {ka ki kq w : Nat}
  {O : List (BitVec 64 × Nat)}

/-- **The writes from boundary `2` on are of the call's stack and the nodes' buffer.** -/
theorem laterWr_sub (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (s : DataMem × (Claim → MLoc))
    (q : BitVec 64) (hb : 2 ≤ b) (hq : laterWr Ss m0 msg pin cx w c i σ m b s q) : arriveWr Ss m0 pin m q := by
  rcases two_or_three hb with rfl | ⟨k, rfl⟩
  · have hq : arriveWrN Ss m (blockClimb cx m0 pin (callRow cx m0 msg pin w i)) q := hq
    rcases hq with hq | hn
    · exact Or.inl hq
    · exact Or.inr (climbSet_buf rfl hn)
  · have hq : placeWr Ss m0 pin m (s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b)) q := hq
    rcases hq with hq | ⟨_, _, _, _, _, hn⟩
    · exact Or.inl hq
    · exact Or.inr (climbSet_buf rfl hn)

/-- From boundary `2` on the sets `sinkRd` and `sinkWr` are the later sets. -/
theorem sinkSets_later {lr lw : SegSet} {c : Claim} {i : Nat} {σ : RtState} {m : MachineData} {b : Nat} (hb : 2 ≤ b)
    {s : DataMem × (Claim → MLoc)} : sinkRd Ss m0 lr c i σ m b s = lr c i σ m b s ∧
      sinkWr Ss m0 lw c i σ m b s = lw c i σ m b s := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
  exact ⟨rfl, rfl⟩

/-- **`LaterSeg` for `laterRd` and `laterWr`.** -/
theorem laterSeg_sets
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hRI : ReadImage m0) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx) :
    LaterSeg rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w (laterRd Ss m0 msg pin cx w)
      (laterWr Ss m0 msg pin cx w) := by
  intro c i σ m b st s σ₀ hb _ hA hsees
  rcases two_or_three hb with rfl | ⟨k, rfl⟩
  · exact sinkAt2_segSets (σ := σ) hpa hpq h hS hRI hps hcx hfa (by omega) hA hsees hbl hleaf hSl hSx hb0 hHM hS0
  · exact sinkAtX_segSets (σ := σ) (b := k + 3) (by omega) hpa hpq h hS hRI hps hcx hfa hA hsees hSx hb0 hHM hS0

/-- **`excl` for two calls, one of them at boundary `2` or later.** -/
theorem laterSets_excl (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hcx : KeepCtx cx T 4 m0 msg) (ha : ∀ q, InRange a cx.G0 q → InHole q) (c c' : Claim) (i i' : Nat)
    (σ σ' : RtState) (m m' : MachineData) (b b' : Nat) (st st' : MachineState) (s : DataMem × (Claim → MLoc))
    (q : BitVec 64) (hbb : 2 ≤ b ∨ 2 ≤ b') (hcc : Concurrent c c')
    (hA : pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s)
    (hA' : pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c' i' σ' m' b' st' s)
    (hw : sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c i σ m b s q)
    (hj : JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) s.1 q) :
    ¬ sinkRd Ss m0 (laterRd Ss m0 msg pin cx w) c' i' σ' m' b' s q ∧
      ¬ sinkWr Ss m0 (laterWr Ss m0 msg pin cx w) c' i' σ' m' b' s q := by
  by_cases ho : InRange (off (frameAt m0 1344) 288) 24 q
  swap
  · exact callAt_excl h hS hps hcx ha hcc hA.base.1 hA'.base.1 hA.base.2 hA'.base.2 hA.place hA.off hw hj ho
  -- a byte of the `OnceLock`
  have hrep := callAt_rep hA.base.1
  by_cases hb : 2 ≤ b
  · exact absurd (Or.inr hw) (laterSets_once h hS hps c i σ hb hA.base.2 hrep ho)
  have hb' : 2 ≤ b' := hbb.resolve_left hb
  have h1 := laterSets_once (s := s) h hS hps c' i' σ' hb' hA'.base.2 hrep ho
  exact ⟨fun hq ↦ h1 (Or.inl hq), fun hq ↦ h1 (Or.inr hq)⟩

/-- **`LaterOpen` for `laterRd` and `laterWr`.** -/
theorem laterOpen
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hRI : ReadImage m0) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (ha : ∀ q, InRange a cx.G0 q → InHole q)
    (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx) :
    LaterOpen rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w (laterRd Ss m0 msg pin cx w)
      (laterWr Ss m0 msg pin cx w) O where
  wrSub := laterWr_sub
  seg := laterSeg_sets hpa hpq h hS hps hRI hcx hfa hSx hbl hleaf hSl hb0 hHM hS0
  atomicOnly c i σ m b st s q hb hA hq := by
    obtain ⟨e1, e2⟩ := sinkSets_later (Ss := Ss) (m0 := m0) (lr := laterRd Ss m0 msg pin cx w)
      (lw := laterWr Ss m0 msg pin cx w) (c := c) (i := i) (σ := σ) (m := m) hb (s := s)
    exact callAt_atomicOnly h hS hps c i σ m st s q hA.base.1 hA.base.2 (by rw [e1, e2]; exact hq)
  keep c i σ m b _ s s' q hb _ hstep := by
    have h1 := laterSets_keep (Ss := Ss) (m0 := m0) (msg := msg) (pin := pin) (cx := cx) (w := w) c i σ m hb hstep q
    obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
    exact h1
  excl c c' i i' σ σ' m m' b b' st st' s q hbb hcc hA hA' hw hj _ :=
    laterSets_excl h hS hps hcx ha c c' i i' σ σ' m m' b b' st st' s q hbb hcc hA hA' hw hj

/-- **`SinkCodeStepsOff InHole` for the published job on the window `w`**, from the exclusion on the `OnceLock`
(`OnceExcl`). -/
theorem sinkCodeStepsOff_of_once {kc kf : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hRI : ReadImage m0) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (ha : ∀ q, InRange a cx.G0 q → InHole q) (hbc : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss)
    (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx)
    (honce : OnceExcl rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w (laterRd Ss m0 msg pin cx w)
      (laterWr Ss m0 msg pin cx w) O) :
    SinkCodeStepsOff InHole Host.exe rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin)
      (readHeap 4 m0 pin) T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)
      (sinkL m0 (ctrWords m0 pin)) O
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w))
      (pBsteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w))
      MerkleInst.l0 (readPReady cx σ0 T sc 4 m0 msg pin a w)
      (MerkleSame (frameAt m0 1344) (keepArena σ0 T sc 4 m0 pin) (keepFree T sc))
      (readPRepAt cx σ0 T sc 4 m0 pin a w) (mBl (winTask cx pin w))
      (sinkRd Ss m0 (laterRd Ss m0 msg pin cx w)) (sinkWr Ss m0 (laterWr Ss m0 msg pin cx w))
      (pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w))
      (pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w) :=
  sinkCodeStepsOff_of_open hpc hpa hpi hpf h hS hps hRI hcx hfa ha hbc hSs
    (laterOpen hpa hpq h hS hps hRI hcx hfa ha hSx hbl hleaf hSl hb0 hHM hS0) honce

/-- **The premise of `pubWinAdmissible`** (`WinRealizedOff InHole`), from the exclusion on the `OnceLock`. -/
theorem winRealizedOff_of_once {kc kf : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hRI : ReadImage m0) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (ha : ∀ q, InRange a cx.G0 q → InHole q) (hbc : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss)
    (hSx : Sx + Absorb.fsz ≤ Ss) {Sl : Nat} (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx)
    (hOa : AlignedWords O) (honce : OnceExcl rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w
      (laterRd Ss m0 msg pin cx w) (laterWr Ss m0 msg pin cx w) O) :
    WinRealizedOff InHole rt Ss σ0 T sc 4 m0 msg cx pin a w :=
  winRealizedOff_of_open hpc hpa hpi hpf h hS hps hRI hcx hfa ha hbc hSs hOa
    (laterOpen hpa hpq h hS hps hRI hcx hfa ha hSx hbl hleaf hSl hb0 hHM hS0) honce

end

end

#guard_axioms laterSeg_sets
#guard_axioms laterSets_excl
#guard_axioms laterOpen
#guard_axioms sinkCodeStepsOff_of_once
#guard_axioms winRealizedOff_of_once

end ProverAsm.Commit.X64.Keep
