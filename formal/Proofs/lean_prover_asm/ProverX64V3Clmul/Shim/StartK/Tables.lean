module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Shim.StartK.Contract
public import ProverX64V3Clmul.Shim.ProgramNew.Post
public import ProverX64V3Clmul.Shim.ProgramNew.Kit

/-!
# `start`'s `TABLES` part, from `Program::new`'s return to `start`'s return

What `StartLeaves` asks of `TABLES` is `TablesLeft` and the success clause. This module proves the pieces of both that do not depend on the walk: the blocks `start` hands out are none of `TABLES`' buffers, `TablesLeft` from the facts `TabRet` that the walk carries, the step at `Program::new`'s return, the step of a callee that writes none of `TABLES`, and the step of the leaf that writes `res` alone.

Open: the walk of `start` that establishes `TabRet`'s fields, in particular the statics' frame through every callee. `RandomState::new` is such a callee only under a contract whose write set is the keys' regions (`Confine.lean`), not the statics memory `SM`, which contains `tablesRegion`.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverX64V3Clmul.Shim.ProgramNew (tablesRegion TabFrom NewFrom TabSince)

@[expose] public section

variable [Kraken.Labels]

/-! ## Blocks -/

omit [Kraken.Labels] in
/-- `TABLES`' buffers are none of the blocks that `start` hands out, from the facts at `Program::new`'s call and return. `GF` is `TABLES`' buffers at the return, `GP` at the call, `live` the live set at the call; `cbl` is the compiled program's blocks (which the program keeps), `nbl` the blocks `Program::new` adds, `wbl` the witness's. -/
theorem tables_off_blocks {GF GP cbl nbl wbl live : List HeapBlock}
    (hgb : ∀ b ∈ GF, b ∈ GP ∨ b ∉ live) (hnbl : ∀ b ∈ nbl, b ∉ GF)
    (hcG : ∀ b ∈ cbl, b ∉ GP) (hcL : ∀ b ∈ cbl, b ∈ live)
    (hwG : ∀ b ∈ wbl, b ∉ GP) (hwL : ∀ b ∈ wbl, b ∈ live) :
    ∀ b ∈ GF, b ∉ cbl ++ nbl ++ wbl := by
  intro b hb hin
  rcases hgb b hb with h | h
  · rcases List.mem_append.mp hin with h' | h'
    · rcases List.mem_append.mp h' with h'' | h''
      · exact hcG b h'' h
      · exact hnbl b h'' hb
    · exact hwG b h' h
  · rcases List.mem_append.mp hin with h' | h'
    · rcases List.mem_append.mp h' with h'' | h''
      · exact h (hcL b h'')
      · exact hnbl b h'' hb
    · exact h (hwL b h')

/-- A block of fresh bytes is none of `TABLES`' buffers at the entry: those are live, so mapped and not the runtime's (`LiveApart`), while a fresh byte was the runtime's or not data memory. -/
theorem fresh_off_tables {σ : RtState} {m : MachineData} (htab : Build.X64.GPowTablesAt σ m.dmem)
    (hla : LiveApart σ m.dmem) {b : HeapBlock} (hb : b ∈ Build.X64.gPowBlocks m.dmem)
    (hfr : ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) :
    False := by
  have hl := ProgramNew.gPowBlocks_live htab hb
  obtain ⟨hmap, -, -, -, hpos, -⟩ := hla.2.2 b hl
  rcases hfr 0 hpos with ho | hu
  · exact hla.1 b hl 0 hpos ho
  · have := hmap 0 hpos
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

/-- The witness's blocks are none of `TABLES`' buffers at `Program::new`'s call, when `TABLES`' 56 bytes are as at the entry `m0` (runtime `σ0`) and the blocks are fresh (handed out since the entry: each byte the runtime's or not data memory then). -/
theorem wblocks_off_tables {σ0 : RtState} {m0 m1 : MachineData} {wbl : List HeapBlock}
    (htab : Build.X64.GPowTablesAt σ0 m0.dmem) (hla : LiveApart σ0 m0.dmem)
    (hsame : ∀ i < 56, m1.dmem.get? (tablesRegion.1 + BitVec.ofNat 64 i) =
      m0.dmem.get? (tablesRegion.1 + BitVec.ofNat 64 i))
    (hfr : ∀ b ∈ wbl, ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨
      (m0.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone) :
    ∀ b ∈ wbl, b ∉ Build.X64.gPowBlocks m1.dmem := by
  intro b hb hin
  rw [ProgramNew.gPowBlocks_frame hsame] at hin
  exact fresh_off_tables htab hla hin (hfr b hb)

omit [Kraken.Labels] in
/-- A block handed out since the entry and live now is `Handed`. `hstk` says the call's stack is data memory and not the runtime's, which `RtPre` gives. -/
theorem handed_of_new {S : Nat} {σ σ' : RtState} {m m' : MachineData} {b : HeapBlock}
    (hla : LiveApart σ' m'.dmem) (hb : b ∈ σ'.live)
    (hnew : ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone)
    (hstk : ∀ a, scratchRet m S a → ¬ σ.own a ∧ (m.dmem.get? a).isSome) :
    Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2 := by
  obtain ⟨hmap, hnw, -⟩ := hla.2.2 b hb
  refine ⟨hmap, hnw, fun i hi ↦ ⟨(hnew i hi).elim .inl fun h ↦ .inr (.inl h), hla.1 b hb i hi, fun hs ↦ ?_⟩⟩
  obtain ⟨hno, hsome⟩ := hstk _ hs
  rcases hnew i hi with ho | hn
  · exact hno ho
  · rw [Option.isNone_iff_eq_none.mp hn] at hsome
    cases hsome

/-- `TABLES` not built (the `Once` word `3`): no buffers. -/
theorem gPowBlocks_of_word3 {d : DataMem} (h : WordAt d (tablesRegion.1 + 48#64) 4 3) :
    Build.X64.gPowBlocks d = [] := by
  have h3 : wordOf d (addrOf Build.X64.gPowTablesLabel + 48#64) 4 = 3 := h.2
  simp [Build.X64.gPowBlocks, h3]

/-! ## `TablesLeft` -/

/-- What the walk of `start` carries about `TABLES`, from the entry `(σ, m)` to a cut `(σ', m')`: `TABLES` at `σ'`; its buffers are those at the entry or blocks not live then, and its 56 bytes are as at the entry or built since (`TabFrom`, whose built-case component is not asked, hence `False`); the live blocks new since the entry were handed out then (`NewFrom`); the runtime's invariant for the live blocks; the call's stack; and, if `TABLES` was built at the entry, it and its buffers are unchanged. -/
structure TabRet (S : Nat) (σ σ' : RtState) (m m' : MachineData) : Prop where
  tabAt : Build.X64.GPowTablesAt σ' m'.dmem
  tabFrom : TabFrom False σ m m'.dmem
  new : NewFrom σ m σ'
  live : LiveApart σ' m'.dmem
  stack : ∀ a, scratchRet m S a → ¬ σ.own a ∧ (m.dmem.get? a).isSome
  keptBuilt : WordAt m.dmem (tablesRegion.1 + 48#64) 4 0 →
    AgreeOn m.dmem m'.dmem (tablesRegion :: Build.X64.gPowBlocks m.dmem)

/-- `TablesLeft` from the walk's facts, in its four parts: (i) `TABLES` at `σ'`; (ii) built at the call, it and its buffers are kept (`keptBuilt`); not built at the call, it is (iii) unchanged or (iv) built by the call, its buffers new and handed out. -/
theorem TabRet.left {S : Nat} {σ σ' : RtState} {m m' : MachineData}
    (h : TabRet S σ σ' m m') : TablesLeft S σ σ' m m' := by
  obtain ⟨-, hgb, hts⟩ := h.tabFrom
  refine ⟨h.tabAt, h.keptBuilt, fun h3 ↦ ?_⟩
  rcases hts with hs | ⟨-, h0⟩
  · exact .inl fun r hr i hi ↦ by
      obtain rfl := List.mem_singleton.mp hr
      exact hs i hi
  · refine .inr ⟨h0, fun b hb ↦ ?_⟩
    have hl : b ∈ σ'.live := ProgramNew.gPowBlocks_live h.tabAt hb
    have hnl : b ∉ σ.live := by
      rcases hgb b hb with hm | hn
      · rw [gPowBlocks_of_word3 h3] at hm
        cases hm
      · exact hn
    exact ⟨hl, hnl, handed_of_new h.live hl (h.new b hl hnl) h.stack⟩

/-- At the entry nothing has changed. -/
theorem tabFrom_entry {σ : RtState} {m : MachineData} : TabFrom False σ m m.dmem :=
  ⟨fun h ↦ h.elim, fun _ hb ↦ .inl hb, .inl fun _ _ ↦ rfl⟩

/-- `TabFrom` at `Program::new`'s return from `TabFrom` at its call, whatever `Program::new` returned. `σ0` is `start`'s entry, `σp` the runtime at the call (every block live at the entry is still live), `m1` the call's memory, `m2` the return's. -/
theorem tabFrom_after_programNew {rt : Runtime} {S : Nat} {σ0 σp : RtState} {m0 m1 m2 : MachineData}
    {cbs : List UInt8} {prog : List ProverAsm.Model.Execute.Op} {cbl : List HeapBlock}
    (hF : TabFrom False σ0 m0 m1.dmem) (hk : KeepsLive σ0 σp)
    (hpost : ProgramNew.ProgramNewPostTab rt S σp cbs prog cbl m1 m2) :
    TabFrom False σ0 m0 m2.dmem := by
  obtain ⟨⟨σr, -, -, htab, hgb, -, -⟩, -⟩ := hpost
  exact ProgramNew.TabFrom.step hF hk hgb (fun h ↦ h.elim) htab

/-! ## The frame of the callees before `Program::new` -/

/-- A callee that writes none of `TABLES` and its buffers keeps them, by `RtPost`'s `SameOutside`: a byte outside the runtime's memory, the callee's stack, the write set `W` and the unmapped bytes is as it was. Every callee of `start` before `Program::new` is of this kind except `RandomState::new` under the existing contract, whose write set is `SM`, which contains `tablesRegion`; with the contract of `Confine.lean`, its write set is the keys' regions. -/
theorem tab_frame_call {rt : Runtime} {S : Nat} {σ σ' : RtState} {W : BitVec 64 → Prop} {m m' : MachineData}
    (hp : RtPost rt S σ σ' W m m')
    (hnot : ∀ r ∈ tablesRegion :: Build.X64.gPowBlocks m.dmem, ∀ i < r.2,
      ¬ σ.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ scratch m S (r.1 + BitVec.ofNat 64 i) ∧
        ¬ W (r.1 + BitVec.ofNat 64 i) ∧ (m.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome) :
    AgreeOn m.dmem m'.dmem (tablesRegion :: Build.X64.gPowBlocks m.dmem) := by
  intro r hr i hi
  obtain ⟨h1, h2, h3, h4⟩ := hnot r hr i hi
  refine hp.2.2.2.1 _ ?_
  rintro (h | h | h | h)
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · rw [Option.isNone_iff_eq_none.mp h] at h4
    cases h4

/-! ## `start`'s return -/

/-- A leaf that writes `res` alone keeps `TABLES`, when its 56 bytes and its buffers lie outside `res`. -/
theorem tab_leaf {σ : RtState} {d d' : DataMem} {res : BitVec 64}
    (hsame : ∀ p, ¬ InRange res 296 p → d'.get? p = d.get? p)
    (h56 : ∀ i < 56, ¬ InRange res 296 (tablesRegion.1 + BitVec.ofNat 64 i))
    (hbuf : ∀ b ∈ Build.X64.gPowBlocks d, ∀ i < b.2, ¬ InRange res 296 (b.1 + BitVec.ofNat 64 i))
    (htab : Build.X64.GPowTablesAt σ d) :
    Build.X64.GPowTablesAt σ d' ∧ Build.X64.gPowBlocks d' = Build.X64.gPowBlocks d ∧ TabSince d d' := by
  have ht : ∀ i < 56, d'.get? (tablesRegion.1 + BitVec.ofNat 64 i) = d.get? (tablesRegion.1 + BitVec.ofNat 64 i) :=
    fun i hi ↦ hsame _ (h56 i hi)
  exact ⟨ProgramNew.gPowTablesAt_frame htab ht fun b hb i hi ↦ hsame _ (hbuf b hb i hi),
    ProgramNew.gPowBlocks_frame ht, .inl ht⟩

end

end ProverX64V3Clmul.Shim.StartK

#guard_axioms ProverX64V3Clmul.Shim.StartK.tables_off_blocks
#guard_axioms ProverX64V3Clmul.Shim.StartK.fresh_off_tables
#guard_axioms ProverX64V3Clmul.Shim.StartK.wblocks_off_tables
#guard_axioms ProverX64V3Clmul.Shim.StartK.handed_of_new
#guard_axioms ProverX64V3Clmul.Shim.StartK.TabRet.left
#guard_axioms ProverX64V3Clmul.Shim.StartK.tabFrom_after_programNew
#guard_axioms ProverX64V3Clmul.Shim.StartK.tab_frame_call
#guard_axioms ProverX64V3Clmul.Shim.StartK.tab_leaf
