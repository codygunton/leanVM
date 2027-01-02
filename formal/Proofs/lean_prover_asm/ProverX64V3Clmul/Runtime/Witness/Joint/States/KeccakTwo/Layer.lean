import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Call
import ProverX64V3Clmul.KeccakGkr.WitLayer.WordsTarget
import ProverAsm.Heavy

/-!
# C9.05: a call of `Witness::layer` beside a pool of two threads

`layer_words_two`: all premises of `LayerReturnsStates` but the placed code hold together at one state of the two-thread model host, for the witness that is rebuilt from the column of one step, and for each round `r ≤ 24`.
The premises name no pool. The state has one that is ready, with a second worker, and the clauses `RtPre` and `PoolReady` are stated too.
-/

namespace ProverAsm.Witness.KeccakTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Witness.EntryLoaded (nat_add)
open ProverAsm.Statement.Commit.X64
open ProverAsm.Model.KeccakGkr.Witness
open ProverX64V3Clmul.KeccakGkr

/-- **The premises of `LayerReturnsStates` on a call**, but the placed code. -/
structure LayerPremises [Kraken.Labels] (S : Nat) (shape : Shape) (instances : Nat) (inputs : Array KeccakState) (col : Array K) (R : BitVec 64 → Prop) (m : MachineData) : Prop where
  stack : 16 ≤ S
  valid : shape.Valid
  inputs : ∀ l < 25, ∀ x < (instances + 511) / 512 * 512, colBuf col (l * shape.n + x) = Keccak.lane (inputOf inputs x) l
  past : ∀ x, (instances + 511) / 512 * 512 ≤ x → inputOf inputs x = zeroState
  round : (reg m .rsi).toNat ≤ 24
  block : (reg m .rdx).toNat < shape.nBlocks
  stackOk : StackOk m S
  df : m.df = false
  witness : Prove.WitnessMAt R m.dmem (reg m .rdi) (fromCommitted shape instances (colBuf col) fun _ ↦ 0)
  wrap : NoWrap (reg m .rdi) 88
  header : ∀ i < 88, R (reg m .rdi + BitVec.ofNat 64 i) ∧ (m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i)).isSome
  mapped : ∀ p, R p → (m.dmem.get? p).isSome
  apart : ∀ p, scratchRet m S p → ¬ R p

/-- **The registers and the memory at the call** for round `r` of block `0`. -/
def mLay [Kraken.Labels] [End] (r : Nat) (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x22000008, rdi := 0x20002000, rsi := BitVec.ofNat 64 r, rdx := 0 }
  dmem := dT G C entK

section
variable [Kraken.Labels] [End] {G C : Label → Nat}

theorem layer_words_two (hF : HostFacts G C) (hT : ThreadFacts C) {B S r : Nat} (hS : 16 ≤ S) (hS' : S ≤ 0x100000) (hr : r ≤ 24) :
    LayerPremises S ⟨9, 12⟩ 1 inputsV colV ObjK (mLay r G C) ∧ RtPre ((wrt B).unmapped InHole) S sK (mLay r G C) ∧ PoolReady sK 2 pE wE cellW (scW C) (mLay r G C).dmem := by
  have hD := data_keccak
  have hs : StackAt (mLay r G C) S 0x21F00000 0x22000008 := stack_keccak rfl hS'
  have hrt : RtPre ((wrt B).unmapped InHole) S sK (mLay r G C) := rtPre_unmapped (rt := wrt B) (hs.rtPre hF hD rfl) (none_hole hD)
  have hc := entry_two (G := G) (B := B) (S := 4096) hF hT (Nat.le_refl _) (by decide)
  have hw := hc.witness
  rw [show (callK B 4096 G C).w = wV from rfl, wV_eq] at hw
  have ho := hc.objs (reg (mK G C) .rsi, 88) List.mem_cons_self
  refine ⟨{
    stack := hS
    valid := validV
    inputs := colV_inputs
    past := inputsV_past
    round := by show (BitVec.ofNat 64 r).toNat ≤ 24; rw [BitVec.toNat_ofNat]; omega
    block := by show (0#64).toNat < (Shape.mk 9 12).nBlocks; rw [blocksV]; decide
    stackOk := hrt.1
    df := rfl
    witness := hw
    wrap := ho.1
    header := ho.2
    mapped := hc.rdMap
    apart := fun p hp h ↦ ?_ }, hrt, ready_two hF hT hD⟩
  have h1 := hs.inside hp
  have h2 := obj_at hF h
  omega

end

end ProverAsm.Witness.KeccakTwo

#guard_axioms ProverAsm.Witness.KeccakTwo.layer_words_two
