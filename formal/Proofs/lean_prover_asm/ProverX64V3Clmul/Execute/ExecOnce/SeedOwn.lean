module

public import ProverAsm.Contract.Prove.HoldStarted
public import ProverAsm.Contract.Prove.PublishCaller
public import ProverX64V3Clmul.Execute.ExecOnce.SeedAtRun
import ProverX64V3Clmul.Shim.EntryImage
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The witness's own blocks, from `start`'s return to the call of `execute_once` (x86-64)

`cpu::prove`'s precondition says that some live blocks hold the witness. It does not say that they are the blocks that the elements' words name (`elemsBlocks`): a word that names a buffer
of length 0 is not read. `start` says it. Here a representation of the witness carries it, so no contract's text changes.

- `owned L`: `shimRepr` for a witness whose own blocks are in the list `L` and are data memory;
- `startPost_owned`: what `start` returns is so for some list `L` of live blocks;
- `owned_in`: blocks that hold such a witness have each byte of its own blocks;
- **`ExecuteOncePre.own`**: at a call for `owned L`, `L` live, the elements' own blocks are live, have no shared byte and are none of the lanes' buffer;
- `ExecVocab.pin`: the names of the shared memory, with the memory that they hold fixed;
- **`once_of_prove`**: from `cpu::prove`'s call to a call of `execute_once`, with its precondition, in the runtime's state and the shared memory of `cpu::prove`'s call. It is for each
  representation of the program and the witness.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input SliceAt)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (HeapBlock ProgramRepr EntryTypes StartPost elemsBlocks elemBlocks fieldOf)
open ProverAsm.Model.End.Repr (shimRepr ElemAt restrict_eq elemBlocks_congr)
open ProverAsm.Model.Orch (Callees Blocks)
open ProverX64V3Clmul.Shim (WitnessIn CpuProvePreGot ProgramDropSpec cpuProveLabel)
open LeanVM.Parameters (E)

/-! ## The representation -/

/-- **`shimRepr` for a witness whose own blocks are in `L`** and are data memory. -/
@[expose] public def owned [CallShape] (L : List HeapBlock) : ProgramRepr where
  progOf := callRepr.progOf
  progOf_frame := callRepr.progOf_frame
  witnessElem d e x := callRepr.witnessElem d e x ∧ ∀ b ∈ elemBlocks d e, b ∈ L ∧ Mapped d b.1 b.2
  witnessElem_frame {d d' e x} h h48 hb := by
    refine ⟨callRepr.witnessElem_frame h.1 h48 hb, ?_⟩
    rw [elemBlocks_congr h.1 fun b hm i hi ↦ (List.mem_cons.mp hm).elim (fun e ↦ by subst e; exact h48 i hi) fun hm ↦ hb b hm i hi]
    exact fun b hm ↦ ⟨(h.2 b hm).1, fun i hi ↦ by rw [hb b hm i hi]; exact (h.2 b hm).2 i hi⟩

public section

variable {d : DataMem} {p : BitVec 64} {ws : List (String × List (List E))} {wb L : List HeapBlock}

/-- A slice of `owned L` is one of `shimRepr`, with the elements' own blocks in `L`. -/
theorem slice_owned [CallShape] (h : SliceAt 48 8 (owned L).witnessElem d p.toNat ws) :
    SliceAt 48 8 callRepr.witnessElem d p.toNat ws ∧ ∀ b ∈ elemsBlocks d p 0 ws.length, b ∈ L := by
  refine ⟨⟨h.1, h.2.1, h.2.2.1, fun i hi ↦ (h.2.2.2 i hi).1⟩, fun b hb ↦ ?_⟩
  obtain ⟨i, hi, hb⟩ := List.mem_flatMap.mp hb
  exact ((elem_at h (by simpa using (List.mem_range'_1.mp hi).2)).2 b hb).1

open ProverX64V3Clmul.Shim.EntryImage in
/-- **Blocks that hold such a witness have each byte of its own blocks**: without one the witness is not there. -/
theorem owned_in [CallShape] (hw : WitnessIn (owned L) d p.toNat ws wb) {b : HeapBlock} (hb : b ∈ elemsBlocks d p 0 ws.length) {j : Nat} (hj : j < b.2) :
    InRegions wb (b.1 + BitVec.ofNat 64 j) := by
  refine Classical.byContradiction fun hn ↦ ?_
  obtain ⟨i, hi, hb⟩ := List.mem_flatMap.mp hb
  have he := elem_at (hw (d.erase (b.1 + BitVec.ofNat 64 j)) fun c hc k hk ↦ get?_erase_ne fun e ↦ hn ⟨c, hc, e ▸ inRange_offset hk⟩)
    (show i < ws.length by simpa using (List.mem_range'_1.mp hi).2)
  have ne : ∀ {q : BitVec 64}, ((d.erase (b.1 + BitVec.ofNat 64 j)).get? q).isSome → q ≠ b.1 + BitVec.ofNat 64 j := fun h e ↦ by
    rw [e, get?_erase_self] at h
    cases h
  have h1 : ElemAt _ _ _ := he.1
  have e := elemBlocks_congr (d' := d) h1 fun c hc k hk ↦ (get?_erase_ne (ne (by
    rcases List.mem_cons.mp hc with rfl | hc
    · have h2 := h1.1 k hk
      rwa [restrict_eq h2] at h2
    · exact (he.2 c hc).2 k hk))).symm
  exact ne ((he.2 b (e ▸ hb)).2 j hj) rfl

/-- **What `start` returns is in `owned L`**, for a list `L` of blocks that are live there. `L` depends on the memory `d` at the return only. -/
theorem startPost_owned {x : Input} {outp res : BitVec 64} {σ1 σ' : RtState} {m1 : MachineData} (h : StartPost shimRepr x outp res σ1 m1 σ' d) (ha : LiveApart σ' d) :
    ∃ L : List HeapBlock, (∀ b ∈ L, b ∈ σ'.live) ∧ ∀ σ2 m2, StartPost shimRepr x outp res σ2 m2 σ' d → StartPost (owned L) x outp res σ2 m2 σ' d := by
  by_cases h0 : fieldOf d res 0 = 2 ^ 64 - 1
  · -- an error: no witness
    refine ⟨[], fun _ hb ↦ absurd hb List.not_mem_nil, fun σ2 m2 h ↦ ?_⟩
    obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h7⟩ := h
    refine ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ?_⟩
    rcases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o with s | ⟨q, o'⟩
    · simp only [hs] at h7 ⊢
      exact h7
    · simp only [hs] at h7
      exact absurd h0 h7.1
  -- the elements' own blocks, all among those that `start` handed out
  have own : ∀ {σ2 : RtState} {m2 : MachineData}, StartPost shimRepr x outp res σ2 m2 σ' d →
      ∀ b ∈ elemsBlocks d (BitVec.ofNat 64 (fieldOf d res 28)) 0 (fieldOf d res 29), b ∈ σ'.live := fun {σ2 m2} h b hb ↦ by
    obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h7⟩ := h
    rcases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o with s | ⟨q, o'⟩
    · simp only [hs] at h7
      exact absurd h7.1 h0
    · simp only [hs] at h7
      obtain ⟨-, p', bl, -, -, -, -, -, -, -, -, -, e12⟩ := h7
      exact (e12.2 b (List.mem_append_right _ (List.mem_append_left _ hb))).2.1
  refine ⟨elemsBlocks d (BitVec.ofNat 64 (fieldOf d res 28)) 0 (fieldOf d res 29), own h, fun σ2 m2 h2 ↦ ?_⟩
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h7⟩ := h2
  refine ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ?_⟩
  rcases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o with s | ⟨q, o'⟩
  · simp only [hs] at h7
    exact absurd h7.1 h0
  · simp only [hs] at h7 ⊢
    obtain ⟨e1, p', bl, e2, e3, e4, e5, e6⟩ := h7
    refine ⟨e1, p', bl, e2, e3, ⟨e4.1, e4.2.1, e4.2.2.1, fun i hi ↦ ⟨e4.2.2.2 i hi, fun b hb ↦ ?_⟩⟩, e5, e6⟩
    rw [BitVec.ofNat_add] at hb
    have hm : b ∈ elemsBlocks d (BitVec.ofNat 64 (fieldOf d res 28)) 0 (fieldOf d res 29) :=
      List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, hb⟩
    exact ⟨hm, (ha.2.2 b (own h b hm)).1⟩

/-! ## `cpu::prove`'s call and `execute_once`'s -/

section
variable [Kraken.Labels] {V : ExecVocab} {Z H O : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {rt : Runtime} {S ρ : Nat} {x : Input}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool}

omit [Kraken.Labels] in
theorem inputsOff_owned [CallShape] (h : InputsOff (owned L) H O S σ program bl m) : InputsOff callRepr H O S σ program bl m := by
  obtain ⟨h1, wb, hw, h2⟩ := h
  exact ⟨h1, wb, fun d' hd ↦ (slice_owned (hw d' hd)).1, h2⟩

theorem cpuPre_owned [CallShape] (h : CpuProvePreGot (owned L) rt S σ x program bl ρ m) : CpuProvePreGot callRepr rt S σ x program bl ρ m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨wb, hw, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, (slice_owned h6).1, ⟨wb, fun d' hd ↦ (slice_owned (hw d' hd)).1, h7⟩, h8⟩

/-- **The elements' own blocks at a call of `execute_once`** for `owned L`, `L` live: they are live, have no shared byte and are none of the lanes' buffer. It is a call for `callRepr`. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.own [CallShape] (h : ExecuteOncePre V Z σ0 m0 (owned L) rt S σ H x program bl seg m) (hL : ∀ b ∈ L, b ∈ σ.live) :
    ExecuteOncePre V Z σ0 m0 callRepr rt S σ H x program bl seg m ∧
      ∀ b ∈ elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length, b ∈ σ.live ∧ ¬ Meets H b ∧ b ∉ onceBuf m := by
  refine ⟨{ h with prog := h.prog, slice := (slice_owned h.slice).1, inputs := inputsOff_owned h.inputs }, fun b hb ↦ ?_⟩
  have hl := hL b ((slice_owned h.slice).2 b hb)
  have h0 := (h.rt.2.2.1.2.2 b hl).2.2.2.2.1
  obtain ⟨-, wb, hw, hwb⟩ := h.inputs
  -- the first byte is in one of the blocks that hold the witness; both are live, so they are one
  obtain ⟨c, hc, hx⟩ := owned_in hw hb h0
  obtain ⟨c1, c2, c3⟩ := hwb c hc
  obtain rfl := liveApart_eq h.rt.2.2.1 hl c1 (inRange_offset h0) hx
  exact ⟨c1, c2, fun hy ↦ (c3 0 h0).2 ⟨b, List.mem_append_right _ hy, inRange_offset h0⟩⟩

end

end

/-- **The names `V`, with the shared memory that they hold fixed** at `H0`. -/
@[expose] public def _root_.ProverAsm.Contract.Prove.EntryImage.ExecVocab.pin [Kraken.Labels] (V : ExecVocab) (H0 : BitVec 64 → Prop) : ExecVocab where
  Sh :=
    { At := fun σ d H ↦ V.Sh.At σ d H ∧ H = H0
      off := fun h ↦ V.Sh.off h.1
      step := fun h h1 h2 h3 h4 h5 h6 ↦ ⟨V.Sh.step h.1 h1 h2 h3 h4 h5 h6, h.2⟩ }
  writes := V.writes
  frees := V.frees
  topology h := V.topology h.1
  writes_held h := V.writes_held h.1
  frees_held h := V.frees_held h.1
  congr h := V.congr h.1

public section

/-- No run in memory. -/
private def noRun : ExecRepr RunTrace Unit where
  execAt _ _ _ _ := False
  execAt_move h _ _ := h
  lanesAt _ _ _ _ := False
  lanesAt_frame h _ := h
  lanesAt_ptr h := h.elim

/-- **From a call of `cpu::prove` to a call of `execute_once`**, with its precondition, in the same state `σ0` of the runtime and with the same shared memory `H0`. The run cannot go past
such a call: it stops there. -/
theorem once_of_prove [Host] {PR : ProgramRepr} {V : ExecVocab} {rt : Runtime} {S Sc So kp kw ρ : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {m0 : MachineData} {x : Input}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (hcp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp)
    (hcw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0) (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0)
    (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q) (hmc : MemcpySpec rt Sc) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Kraken.label! executeOnceLabel ∧ ∃ bl' seg,
      ExecuteOncePre V (fun q ↦ callMine S m0 q ∨ HeldMem σ0 H0 q) σ0 m0 PR rt So σ0 H0 x program bl' seg st.data) ⟨m0, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨C, hC, hrun⟩ := callees_one (Block := Unit)
    ⟨({ cells := fun _ ↦ ProverAsm.Model.Execute.Cell.unwritten, pages := 0, len := 0 } : ProverAsm.Model.Execute.Memory), 0, 0, [],
      (⟨⟨#[], #[], #[], #[], #[], #[]⟩, #[], 0⟩ : RunTrace)⟩ ⟨[]⟩
  have hpre' : CpuProvePreGot (PR.only (· = program)) (rt.watch (· = σ0)) S σ0 x program bl ρ m0 := by
    obtain ⟨g1, g2, g3, g4⟩ := hpre
    exact ⟨rtPre_watch.2 ⟨g1, rfl⟩, g2, ProverAsm.Model.End.programAt_only.2 ⟨g3, rfl⟩, g4⟩
  have hin' : InputsOff (PR.only (· = program)) H0 (fun _ ↦ False) S σ0 program bl m0 := by
    obtain ⟨g1, wb, g2, g3⟩ := hin
    exact ⟨g1, wb, g2, g3⟩
  refine (cpu_prove_shared_mid (ι := Empty) (V := V.pin H0) (C := C) (XR := noRun) (Z := callMine S m0) (Stp' := fun i ↦ i.elim) (XR' := fun i ↦ i.elim) hcp hρ hpre'
    ⟨⟨hsh.1, rfl⟩, hsh.2⟩ hin' hu hl (fun _ ↦ .inl) (fun _ ↦ .inr) (fun p ↦ hC p _ _) (fun h ↦ h.elim) (fun i ↦ i.elim)
    (ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hcw (hrun x) (fun σ H p bl' seg m h ↦ .done _ (.inr ?_)) hSo) (fun i ↦ i.elim) (hmc.of_inv fun σ d h ↦ ⟨σ, d, h.1, fun _ hq ↦ ⟨hq, rfl⟩⟩) hS).mono
      fun _ h ↦ h.elim id fun ⟨i, _⟩ ↦ i.elim
  obtain ⟨g1, g2⟩ := ProverAsm.Model.End.programAt_only.1 h.prog
  have g2 : p = program := g2
  obtain ⟨g3, g4⟩ := rtPre_watch.1 h.rt
  have g4 : σ = σ0 := g4
  have g5 : H = H0 := h.shared.1.2
  subst g2 g4 g5
  exact ⟨rfl, bl', seg, { h with rt := g3, prog := g1, shared := ⟨h.shared.1.1, h.shared.2⟩, inputs := h.inputs }⟩

end

#guard_axioms owned_in
#guard_axioms startPost_owned
#guard_axioms ProverAsm.Contract.Prove.EntryImage.ExecuteOncePre.own
#guard_axioms once_of_prove

end ProverX64V3Clmul.Execute.ExecOnce
