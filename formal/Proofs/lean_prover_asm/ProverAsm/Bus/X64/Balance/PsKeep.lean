module

public import ProverAsm.Bus.X64.Balance.Call
public import ProverAsm.Transcript.X64Tier.Common

/-!
# `leaf::prove_balance`: the `ProverState`'s bytes

`Out` holds the `ProverState`'s regions (`psRegs`: the transcript's calls write them), so a cut's frame says nothing
of their bytes. They are data memory at the entry (`ps_mapped`), none of the runtime's and off the stack (`ps_facts`),
so the runtime never owns them (`ps_not_own`) and no block it hands out holds one (`ps_not_new`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap BlocksLive psSize proofOff openingsOff)
open ProverAsm.Statement.Bus.X64
open ProverAsm.Transcript.X64Tier (FsAt.mapped)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-- The `ProverState`'s address, the eighth stack word. -/
def psOf (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (stackArg m0 8)

/-- The `ProverState`'s regions: its 288 bytes and its heap blocks. -/
abbrev psRegs (m0 : MachineData) (a : BalanceArgs) : List (BitVec 64 × Nat) := a.ps.regions (psOf m0)

/-- **A `ProverState`'s 288 bytes are data memory.** -/
theorem psAt_mapped {σ : RtState} {d : DataMem} {ps : BitVec 64} {sp : LeanVM.Protocol.Compile.Sponge}
    {proof : List UInt8} {os : List (List UInt8)} {h : PsHeap} (hps : ProverStateAt σ d ps sp proof os h) :
    Mapped d ps psSize := fun i hi => by
  obtain ⟨hfs, ⟨⟨h0, h8, h16, -⟩, -⟩, ⟨o0, o8, o16, -⟩, -⟩ := hps
  have hPS : psSize = 288 := rfl
  have e : ∀ (a : BitVec 64) (o j : Nat), a + BitVec.ofNat 64 o + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (o + j) :=
    fun a o j => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have e8 : ∀ (a : BitVec 64) (j : Nat), a + 8#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (8 + j) :=
    fun a j => e a 8 j
  have e16 : ∀ (a : BitVec 64) (j : Nat), a + 16#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (16 + j) :=
    fun a j => e a 16 j
  by_cases h1 : i < 240
  · exact FsAt.mapped hfs i h1
  by_cases h2 : i < 248
  · have := h0.1 (i - 240) (by omega)
    rwa [e, show proofOff + (i - 240) = i by show 240 + (i - 240) = i; omega] at this
  by_cases h3 : i < 256
  · have := h8.1 (i - 248) (by omega)
    rwa [e8, e, show proofOff + (8 + (i - 248)) = i by show 240 + (8 + (i - 248)) = i; omega] at this
  by_cases h4 : i < 264
  · have := h16.1 (i - 256) (by omega)
    rwa [e16, e, show proofOff + (16 + (i - 256)) = i by show 240 + (16 + (i - 256)) = i; omega] at this
  by_cases h5 : i < 272
  · have := o0.1 (i - 264) (by omega)
    rwa [e, show openingsOff + (i - 264) = i by show 264 + (i - 264) = i; omega] at this
  by_cases h6 : i < 280
  · have := o8.1 (i - 272) (by omega)
    rwa [e8, e, show openingsOff + (8 + (i - 272)) = i by show 264 + (8 + (i - 272)) = i; omega] at this
  · have := o16.1 (i - 280) (by omega)
    rwa [e16, e, show openingsOff + (16 + (i - 280)) = i by show 264 + (16 + (i - 280)) = i; omega] at this

/-- **A `ProverState`'s heap blocks are live and data memory.** -/
theorem psAt_blocks {σ : RtState} {d : DataMem} {ps : BitVec 64} {sp : LeanVM.Protocol.Compile.Sponge}
    {proof : List UInt8} {os : List (List UInt8)} {h : PsHeap} (hps : ProverStateAt σ d ps sp proof os h) :
    BlocksLive σ d h.blocks := by
  obtain ⟨-, hpr, -, hol, hlen, hsl, -⟩ := hps
  intro b hb
  simp only [PsHeap.blocks, List.mem_append, List.mem_flatMap] at hb
  rcases hb with (hb | hb) | ⟨s, hs, hb⟩
  · exact hpr.2.1 b hb
  · exact hol b hb
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact (hsl i (by omega) hi).2.1 b hb

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- The `ProverState` at the entry. -/
theorem pre_ps (h : BalanceEntry rt S σ0 a m0) : PsPre σ0 (psOf m0) a.ps m0.dmem := h.ps

/-- A region of the `ProverState`'s is off the stack, none of the runtime's at the entry, apart from the GOT slots. -/
theorem ps_entry (h : BalanceEntry rt S σ0 a m0) {r : BitVec 64 × Nat} (hr : r ∈ psRegs m0 a) :
    OffStack m0 S r.1 r.2 ∧ (∀ i < r.2, ¬σ0.own (off r.1 i)) ∧ GotApart r.1 r.2 :=
  h.regions.1 r (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))

/-- **The `ProverState`'s bytes are data memory at the entry.** -/
theorem ps_mapped (h : BalanceEntry rt S σ0 a m0) {p : BitVec 64}
    (hp : InRegions (psRegs m0 a) p) : (m0.dmem.get? p).isSome := by
  have hps := (pre_ps h).1
  obtain ⟨r, hr, hq⟩ := hp
  have hreg := ps_entry h hr
  simp only [PsArgs.regions, List.mem_cons] at hr
  have hnw := hreg.1.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hq
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := r.1) (a := p) (n := r.2) (by omega) (by omega)
  rcases hr with rfl | hr
  · exact psAt_mapped hps i hi
  · exact (psAt_blocks hps r hr).2.1 i hi

/-- **The `ProverState`'s bytes** are none of the runtime's at the entry, off its stack, and data memory. -/
theorem ps_facts (h : BalanceEntry rt S σ0 a m0) {p : BitVec 64}
    (hp : InRegions (psRegs m0 a) p) : ¬σ0.own p ∧ ¬scratchRet m0 S p ∧ (m0.dmem.get? p).isSome := by
  have hm := ps_mapped h hp
  obtain ⟨r, hr, hq⟩ := hp
  have hreg := ps_entry h hr
  have hnw := hreg.1.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hq
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := r.1) (a := p) (n := r.2) (by omega) (by omega)
  exact ⟨hreg.2.1 i hi, offStack_not_ret h hreg.1 hi, hm⟩

/-- The `ProverState`'s bytes are none of the runtime's along the function. -/
theorem ps_not_own (h : BalanceEntry rt S σ0 a m0) {σ : RtState} {d : MachineData}
    (hrt : RtAt rt σ0 m0 σ d) {p : BitVec 64} (hp : InRegions (psRegs m0 a) p) : ¬σ.own p :=
  entry_not_own hrt (ps_facts h hp).2.2 (ps_facts h hp).1

/-- A block the runtime handed out holds no byte of the `ProverState`. -/
theorem ps_not_new (h : BalanceEntry rt S σ0 a m0) {σ : RtState} {d : MachineData}
    {b : BitVec 64} {n : Nat} (hnb : NewBlk σ0 m0 σ d b n) {p : BitVec 64} (hp : InRegions (psRegs m0 a) p) :
    ¬InRange b n p := fun hq => by
  have hnw := hnb.2.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hq
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := p) (n := n) (by omega) (by omega)
  obtain ⟨ho, -, hm⟩ := ps_facts h hp
  rcases (hnb.2.2 i hi).1 with h1 | h1
  · exact ho h1
  · unfold Unm at h1; rw [Option.isNone_iff_eq_none.mp h1] at hm; cases hm

end

end

end ProverAsm.Bus.X64.Balance
