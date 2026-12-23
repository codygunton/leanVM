module

public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
public import ProverAsm.Runtime.X64.GrowOneSmall
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne2
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne2

/-!
# The verifier's `RawVec<u16>::grow_one`

The verifier crate's copy of `grow_one` for `u16` (`Program::new`'s blocks loop pushes a word's
index into an entry's `Vec<u16>`) calls the verifier's `finish_grow` with the alignment `2` and the
size `2`. `finish_grow`'s contract for every alignment (`FgSpecAl`) serves it; for a capacity of at
most `2^15` the new block has at most `2^17` bytes, so `FgPostAl` gives `FgPost` (a size at most
`2^63 - 8`, `malloc`'s alignment to `8`), which `GrowOne.entry_step` and `GrowOne.post_step` take.
-/

namespace ProverAsm.Runtime.X64.GrowOneU16

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

set_option Elab.async false

@[expose] public section

/-- `RawVec<u16>` (`verifier`)'s `grow_one`. -/
def u16GrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVectE8grow_oneCs2L9M1WNSt1a_8verifier"

end

sym_walk u16WE := run ProverX64V3Clmul.Isa.RawVecGrowOne2.code
    (jumpTable ProverX64V3Clmul.Isa.RawVecGrowOne2.code) [] (GrowOne.entry 16).i
    (GrowOne.entry 16).S

sym_walk u16WP := run ProverX64V3Clmul.Isa.RawVecGrowOne2.code
    (jumpTable ProverX64V3Clmul.Isa.RawVecGrowOne2.code) [] (GrowOne.post 16).i
    (GrowOne.post 16).S

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}

/-- `FgPostAl` is `FgPost` for a new block of `8` to `2^17` bytes. -/
theorem fgPost_of_al (h8 : 8 ≤ nbOf 2 m) (h17 : nbOf 2 m ≤ 2 ^ 17)
    (h : FgPostAl rt S 2 σ m m') : FgPost rt S 2 σ m m' := by
  obtain ⟨hdf, σ', hpost, hown, hcase⟩ := h
  exact ⟨hdf, σ', hpost, hown, hcase.imp_right fun ⟨h0, _, hq, hal, hrest⟩ =>
    ⟨h0, by omega, hq, hal 3 (by decide) h8, hrest⟩⟩

end

/-- **The verifier's `finish_grow` meets its contract for every alignment**, given the
allocator's. -/
theorem fg_specAl_verifier [Host] {k : Nat}
    (hp : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k) {rt : Runtime}
    {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    FgSpecAl verifierFgSym rt S size := by
  rw [← verifier_copy.2]
  exact fg_specAl_relabel _ (verifier_copy.1 ▸ hp) hmal hre hS

/-- **The verifier's `RawVec<u16>::grow_one` meets its contract for a capacity of at most
`2^15`**, given the contract of the verifier's `finish_grow` for every alignment with 48 bytes less
of stack. -/
theorem u16_small [Host] {k : Nat} (hp : Placed ProverX64V3Clmul.Isa.RawVecGrowOne2.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpecAl verifierFgSym rt Sf 2) (hS : Sf + 48 ≤ S) :
    GrowOneSmallFor u16GrowOneSym 2 2 rt S := by
  intro σ0 h hcap m0 hpre
  rw [show Kraken.label! u16GrowOneSym = Host.addrOf k from hp.label (j := 0) rfl]
  -- the state at `finish_grow`'s call, its new block at most `2^17` bytes
  have hbr : ∀ σ m, FgCore rt Sf 2 σ h m → reg m .r8 = BitVec.ofNat 64 2 →
      (∀ b, some 2 = some b → reg m .r9 = BitVec.ofNat 64 b) →
      FgPreAl rt Sf 2 σ m ∧ 8 ≤ nbOf 2 m ∧ nbOf 2 m ≤ 2 ^ 17 := by
    intro σ m hc h8 h9
    have hr8 : (reg m .r8).toNat = 2 := by rw [h8]; rfl
    have hr9 : (reg m .r9).toNat = 2 := by rw [h9 2 rfl]; rfl
    have hnb : nbOf 2 m = 2 * max (2 * h.cap.toNat) 4 := by unfold nbOf; rw [hc.2.2.1]
    have h8n := hc.2.2.2.1
    exact ⟨⟨hc.1, hc.2.1, ⟨by omega, by omega⟩, hr9, by omega, hc.2.2.2.2⟩, h8n, by omega⟩
  have hfg' : ∀ σ, Spec (Kraken.label! verifierFgSym)
      (fun m ↦ FgPreAl rt Sf 2 σ m ∧ 8 ≤ nbOf 2 m ∧ nbOf 2 m ≤ 2 ^ 17) (FgPost rt Sf 2 σ) :=
    fun σ m hm => (hfg σ m hm.1).mono fun _ ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, fgPost_of_al hm.2.1 hm.2.2 h3⟩
  exact Eventually.bind (GrowOne.entry_step hp
    (u16WE.trans (rfl : _ = some [callLeaf verifierFgSym 2 (some 2) 16])) hfg' hbr hS (by decide)
    hpre) fun st ⟨g, hA⟩ => GrowOne.post_step hp (u16WP.trans rfl) hpre (by omega) (by decide) (by decide) hA

#guard_axioms u16_small
#guard_axioms fg_specAl_verifier

end ProverAsm.Runtime.X64.GrowOneU16
