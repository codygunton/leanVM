module

public import ProverAsm.Bus.X64.Balance.Call
public import ProverAsm.Transcript.X64Tier.Common

/-!
# `leaf::prove_balance`: the `ProverState` kept up to the samples

`Out` holds the `ProverState`'s regions (`psRegs`: the transcript's calls write them), so a cut's frame says nothing
of their bytes. Up to the samples (432) nothing writes them: `PsKept` carries their bytes as at the entry, and the
runtime's live blocks at the entry still live (the `ProverState`'s blocks among them). Its bytes are data memory at
the entry (`ps_mapped`), none of the runtime's and off the stack (`ps_facts`), so no leaf that writes the frame
(`PsKept.leaf`), no new block (`ps_not_new`) and no call into the runtime (`ps_not_own`) reaches them.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (ProverStateAt PsHeap BlocksLive psSize proofOff openingsOff)
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Statement.Bus.X64
open ProverAsm.Transcript.X64Tier (FsAt.mapped)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

@[expose] public section

/-- The `ProverState`'s address, the eighth stack word. -/
def psOf (m0 : MachineData) : BitVec 64 := BitVec.ofNat 64 (stackArg m0 8)

/-- The `ProverState`'s regions: its 288 bytes and its heap blocks. -/
abbrev psRegs (m0 : MachineData) (a : BalanceArgs) : List (BitVec 64 × Nat) := a.ps.regions (psOf m0)

/-- **The `ProverState` as at the entry**: the entry's live blocks still live, its regions' bytes the entry's. -/
def PsKept (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (σ : RtState) (d : MachineData) : Prop :=
  (∀ b ∈ σ0.live, b ∈ σ.live) ∧ ∀ p, InRegions (psRegs m0 a) p → d.dmem.get? p = m0.dmem.get? p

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
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData}

/-- The `ProverState` at the entry. -/
theorem pre_ps (h : BalancePre rt S σ0 T pool wp cell sc a m0) : PsPre σ0 (psOf m0) a.ps m0.dmem := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hps, -⟩ := h
  exact hps

/-- **The `ProverState`'s bytes are data memory at the entry.** -/
theorem ps_mapped (h : BalancePre rt S σ0 T pool wp cell sc a m0) {p : BitVec 64}
    (hp : InRegions (psRegs m0 a) p) : (m0.dmem.get? p).isSome := by
  have hps := (pre_ps h).1
  obtain ⟨r, hr, hq⟩ := hp
  simp only [PsArgs.regions, List.mem_cons] at hr
  have hreg := (pre_regs h).entry (r := r) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_cons_of_mem _ (by simp only [PsArgs.regions, List.mem_cons]; exact hr)))))
  have hnw := hreg.1.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hq
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := r.1) (a := p) (n := r.2) (by omega) (by omega)
  rcases hr with rfl | hr
  · exact psAt_mapped hps i hi
  · exact (psAt_blocks hps r hr).2.1 i hi

/-- **The `ProverState`'s bytes** are none of the runtime's at the entry, off its stack, and data memory. -/
theorem ps_facts (h : BalancePre rt S σ0 T pool wp cell sc a m0) {p : BitVec 64}
    (hp : InRegions (psRegs m0 a) p) : ¬σ0.own p ∧ ¬scratchRet m0 S p ∧ (m0.dmem.get? p).isSome := by
  have hm := ps_mapped h hp
  obtain ⟨r, hr, hq⟩ := hp
  have hreg := (pre_regs h).entry (r := r) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_cons_of_mem _ hr))))
  have hnw := hreg.1.1
  unfold NoWrap at hnw
  rw [inRange_iff hnw] at hq
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := r.1) (a := p) (n := r.2) (by omega) (by omega)
  exact ⟨hreg.2.1 i hi, offStack_not_ret h hreg.1 hi, hm⟩

/-- The `ProverState`'s bytes are none of the runtime's along the function. -/
theorem ps_not_own (h : BalancePre rt S σ0 T pool wp cell sc a m0) {σ : RtState} {d : MachineData}
    (hrt : RtAt rt σ0 m0 σ d) {p : BitVec 64} (hp : InRegions (psRegs m0 a) p) : ¬σ.own p :=
  entry_not_own hrt (ps_facts h hp).2.2 (ps_facts h hp).1

/-- A block the runtime handed out holds no byte of the `ProverState`. -/
theorem ps_not_new (h : BalancePre rt S σ0 T pool wp cell sc a m0) {σ : RtState} {d : MachineData}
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

omit [Kraken.Labels] in
/-- `PsKept` at the entry. -/
theorem psKept_entry : PsKept σ0 m0 a σ0 m0 := ⟨fun _ h => h, fun _ _ => rfl⟩

omit [Kraken.Labels] in
/-- **`PsKept` across a change of memory** outside the `ProverState`, the live blocks kept. -/
theorem PsKept.frame {σ σ' : RtState} {d d' : MachineData} (hk : PsKept σ0 m0 a σ d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hR : ∀ p, InRegions (psRegs m0 a) p → ¬R p)
    (hl : ∀ b ∈ σ.live, b ∈ σ'.live) : PsKept σ0 m0 a σ' d' :=
  ⟨fun b hb => hl b (hk.1 b hb), fun p hp => (hs p (hR p hp)).trans (hk.2 p hp)⟩

/-- **`PsKept` across a call into the runtime** (`RtPost`, the runtime at `σ`), entered at the frame's base with `Sr`
bytes of stack, its gift `G` none of the `ProverState`'s, the live blocks kept. -/
theorem PsKept.rtCall (h : BalancePre rt S σ0 T pool wp cell sc a m0) {Sr : Nat} (hSr : Sr + fsz ≤ S)
    {σ σ' : RtState} {d d' : MachineData} (hk : PsKept σ0 m0 a σ d) (hrt : RtAt rt σ0 m0 σ d)
    (hd : rspOf d = rspOf m0 - BitVec.ofNat 64 fsz) {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d d')
    (hG : ∀ p, InRegions (psRegs m0 a) p → ¬G p) (hl : ∀ b ∈ σ.live, b ∈ σ'.live) (hkd : Kept m0.dmem d.dmem) :
    PsKept σ0 m0 a σ' d' := by
  refine hk.frame hpost.2.2.2.1 (fun p hp hc => ?_) hl
  rcases hc with ho | hsc | hg | hu
  · exact ps_not_own h hrt hp ho
  · exact (ps_facts h hp).2.1 (scratch_below h hSr hd hsc).1
  · exact hG p hp hg
  · have := hkd _ (ps_facts h hp).2.2
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **`PsKept` across a leaf that writes only the frame below the return address.** -/
theorem PsKept.leaf (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H c P g st) (h0 : c.rs[0]? = some (17, fsz + 72))
    {Sy : SState} {st1 : MachineState} (hm : Match (c.envAt k g st.data) Sy st1.data)
    (hw : writesWithin Sy [(0, 0, fsz)] = true) {σ : RtState} (hk : PsKept σ0 m0 a σ st.data) :
    PsKept σ0 m0 a σ st1.data :=
  ⟨hk.1, fun p hp => (leaf_kept h hS hA h0 hm hw (ps_facts h hp).2.1).trans (hk.2 p hp)⟩

end

end

end ProverAsm.Bus.X64.Balance
