module

public import ProverX64V3Clmul.Execute.ExecOnce.WitnessBlocks
import ProverX64V3Clmul.Shim.ExecuteWithFirst
import ProverX64V3Clmul.Shim.EntryImage
import ProverAsm.Heavy

/-!
# The witness's own blocks through both calls of `execute_once` (x86-64)

The caller of `cpu::prove` may own the blocks that the witness's elements name (`CallerOwn`). The two calls of `execute_once` are on the way of one run, so their preconditions have to come with one representation of the witness.

- `owned_shrink`: a witness whose blocks are in some list has them in the list of exactly these blocks;
- **`caller_repr`**: a representation `PR` for this call of `cpu::prove`: with a caller that owns the blocks it says so, else it is `shimRepr`. Each precondition of `execute_once` for `PR` is one for `shimRepr`, and has `OwnElems` as long as these blocks are live;
- `AtFirstOnce.empty`: the lanes' `Vec` has no buffer at the first call;
- **`live_after`**: the first call keeps them live. It may free the lanes' buffer, which is not there, and blocks of the shared memory, which these are not.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input SliceAt)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (HeapBlock ProgramRepr elemsBlocks elemBlocks)
open ProverAsm.Model.End.Repr (CallShape callRepr shimRepr)
open ProverX64V3Clmul.Shim (WitnessIn CpuProvePreGot)
open ProverX64V3Clmul.Shim.CpuProve (AtWith)
open ProverX64V3Clmul.Shim.ExecuteWith (AtFirstOnce)
open LeanVM.Parameters (E)

public section

/-- **The list of exactly the elements' own blocks serves too.** -/
theorem owned_shrink [CallShape] {d : DataMem} {p : BitVec 64} {ws : List (String × List (List E))} {wb L : List HeapBlock} (hw : WitnessIn (owned L) d p.toNat ws wb) : WitnessIn (owned (elemsBlocks d p 0 ws.length)) d p.toNat ws wb := by
  intro d' hd
  have h' := hw d' hd
  have hs : WitnessIn shimRepr d p.toNat ws wb := fun d' hd ↦ (slice_owned (hw d' hd)).1
  have same : ∀ {q}, InRegions wb q → d'.get? q = d.get? q := fun ⟨b, hb, hin⟩ ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hin
    exact hd b hb i hi
  have e : elemsBlocks d' p 0 ws.length = elemsBlocks d p 0 ws.length := elems_same (hs d fun _ _ _ _ ↦ rfl) fun i hi b hm j hj ↦ by
    rcases List.mem_cons.mp hm with rfl | hm
    · exact same (witness_array hs hi hj)
    · exact same (owned_in hw (List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, hm⟩) hj)
  refine ⟨h'.1, h'.2.1, h'.2.2.1, fun i hi ↦ ⟨(h'.2.2.2 i hi).1, fun b hb ↦ ⟨?_, ((h'.2.2.2 i hi).2 b hb).2⟩⟩⟩
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hb
  exact e ▸ List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, hb⟩

section
variable [Kraken.Labels] {rt : Runtime} {S ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}

/-- **One representation for the whole call of `cpu::prove` at `m0`**, with a list `L` of blocks that the caller owns; `L` is empty if the caller is not known to own the elements' blocks. -/
theorem caller_repr [CallShape] (hp : CpuProvePreGot callRepr rt S σ0 x program bl ρ m0) (hi : InputsOff callRepr H0 (fun _ ↦ False) S σ0 program bl m0) :
    ∃ (PR : ProgramRepr) (L : List HeapBlock), (∀ {d p q bl}, PR.programAt d p q bl → callRepr.programAt d p q bl) ∧ CpuProvePreGot PR rt S σ0 x program bl ρ m0 ∧ InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0 ∧
      (∀ b ∈ L, b ∈ σ0.live ∧ ¬ Meets H0 b) ∧
      ∀ {V : ExecVocab} {Z : BitVec 64 → Prop} {rt' : Runtime} {S' : Nat} {σ : RtState} {H : BitVec 64 → Prop} {bl' : List HeapBlock} {seg : Bool} {m : MachineData},
        ExecuteOncePre V Z σ0 m0 (PR.only (· = program)) rt' S' σ H x program bl' seg m →
        ExecuteOncePre V Z σ0 m0 callRepr rt' S' σ H x program bl' seg m ∧ ((∀ b ∈ L, b ∈ σ.live) → ∀ Lw, CallerOwn rt S σ0 H0 x program bl ρ m0 Lw → OwnElems σ H m program) := by
  by_cases h : ∃ Lw, CallerOwn rt S σ0 H0 x program bl ρ m0 Lw
  swap
  · refine ⟨callRepr, [], id, hp, hi, fun _ hb ↦ absurd hb List.not_mem_nil, fun h' ↦ ⟨{ h' with prog := (ProverAsm.Model.End.programAt_only.1 h'.prog).1, inputs := h'.inputs }, fun _ Lw O ↦ absurd ⟨Lw, O⟩ h⟩⟩
  obtain ⟨Lw, ⟨h1, h2, h3, h4, h5, h6, ⟨wb, hw, h7⟩, h8⟩, ⟨g1, wb', hw', g2⟩, hL⟩ := h
  refine ⟨owned (elemsBlocks m0.dmem (reg m0 .rdx) 0 program.decoded.witness.length), elemsBlocks m0.dmem (reg m0 .rdx) 0 program.decoded.witness.length, id, ⟨h1, h2, h3, h4, h5, owned_shrink hw m0.dmem fun _ _ _ _ ↦ rfl, ⟨wb, owned_shrink hw, h7⟩, h8⟩, ⟨g1, wb', owned_shrink hw', g2⟩, fun b hb ↦ ?_, fun h' ↦ ?_⟩
  · -- its first byte is in a block that holds the witness; both are live, so they are one
    have hl := hL b ((slice_owned h6).2 b hb)
    have h0 := (h1.2.2.1.2.2 b hl).2.2.2.2.1
    obtain ⟨c, hc, hx⟩ := owned_in hw' hb h0
    obtain ⟨c1, c2, -⟩ := g2 c hc
    obtain rfl := liveApart_eq h1.2.2.1 hl c1 (inRange_offset h0) hx
    exact ⟨c1, c2⟩
  · have h' : ExecuteOncePre _ _ _ _ (owned (elemsBlocks m0.dmem (reg m0 .rdx) 0 program.decoded.witness.length)) _ _ _ _ _ _ _ _ _ := { h' with prog := (ProverAsm.Model.End.programAt_only.1 h'.prog).1, inputs := h'.inputs }
    exact ⟨{ h' with prog := h'.prog, slice := (slice_owned h'.slice).1, inputs := inputsOff_owned h'.inputs }, fun hL _ _ ↦ (h'.own hL).2⟩

/-- **The first call keeps live each block `L` that has no shared byte**, where the lanes' `Vec` has no buffer. -/
theorem live_after {V : ExecVocab} {Z W : BitVec 64 → Prop} {PR : ProgramRepr} {S' : Nat} {σ σ' σz : RtState} {H H' : BitVec 64 → Prop} {m m' mz : MachineData} {bl' : List HeapBlock} {seg : Bool} {L : List HeapBlock}
    (hs : SharedStep V rt S' σ σ' H H' W (fun b ↦ b ∈ onceBuf m ∨ V.frees σ m.dmem H b) m m') (h : ExecuteOncePre V Z σz mz PR rt S' σ H x program bl' seg m) (he : onceBuf m = []) (hL : ∀ b ∈ L, b ∈ σ.live ∧ ¬ Meets H b) :
    ∀ b ∈ L, b ∈ σ'.live := fun b hb ↦ by
  obtain ⟨h1, h2⟩ := hL b hb
  refine hs.keeps b h1 fun hf ↦ hf.elim (fun hf ↦ ?_) fun hf ↦ h2 (V.frees_held h.shared.1 hf (h.rt.2.2.1.2.2 b h1).2.2.2.2.1).2
  rw [he] at hf
  exact absurd hf List.not_mem_nil

end

/-- **The lanes' `Vec` has no buffer at the first call of `execute_once`** in the call of `cpu::prove` at `m0`. -/
theorem _root_.ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.empty [Host] {V : ExecVocab} {PR : ProgramRepr} {rt : Runtime} {kp kw S Sc ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {w c : MachineState} (hc : AtFirstOnce kw w.data c) (hw : AtWith kp m0 w) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0) (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem)
    (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) (hSc : 672 ≤ Sc) (hS : Sc + 1024 ≤ S) : onceBuf c.data = [] := by
  obtain rfl : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  exact hc.noBuf (S := Sc) hSc (with_in_post (Z := callMine S m0) hw hρ hpre hsh hin hu hl (fun _ ↦ .inl) (fun _ ↦ .inr) hS).1

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.caller_repr
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.live_after
#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtFirstOnce.empty
