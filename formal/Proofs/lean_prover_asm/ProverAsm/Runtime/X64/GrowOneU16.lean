module

public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
public import ProverAsm.Runtime.X64.GrowOneSmall
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne2
public meta import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne2
import ProverAsm.Heavy

/-!
# The verifier's `RawVec<u16>::grow_one`

The verifier crate's copy of `grow_one` for `u16` (`Program::new`'s blocks loop pushes a word's
index into an entry's `Vec<u16>`) calls the verifier's `finish_grow` with the alignment `2` and the
size `2`. `finish_grow`'s contract for every alignment (`FgSpecAl`) serves it; for a capacity of at
most `2^15` the new block has at most `2^17` bytes, so `FgPostAl` for the alignment `2` gives it for `8`,
which `GrowOne.entry_step` and `GrowOne.post_ret` take. For the same reason its error is the
allocator's (`AllocError`), never the capacity overflow: `handle_error` is called with RDI, the
error's alignment, not `0` (`u16_err_alloc`).
-/

namespace ProverAsm.Runtime.X64.GrowOneU16

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Runtime.X64.Reserve (OutR)

set_option Elab.async false

public section

@[expose] public section

/-- `raw_vec::handle_error`, which `grow_one` calls on `finish_grow`'s error. -/
def handleErrorSym : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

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

/-- `FgPostAl` for an alignment `al ≤ 8` is `FgPostAl` for `8`, for a new block of at most `2^17`
bytes. -/
theorem fgPost8_of_al {al : Nat} (hal : al ≤ 8) (h17 : nbOf 2 m ≤ 2 ^ 17)
    (h : FgPostAl al rt S 2 σ m m') : FgPostAl 8 rt S 2 σ m m' := by
  obtain ⟨hdf, σ', hpost, hown, hcase⟩ := h
  exact ⟨hdf, σ', hpost, hown, hcase.imp
    (fun ⟨h1, hl, he, hk⟩ => ⟨h1, hl, fun _ => he (by omega), hk⟩)
    fun ⟨h0, _, hrest⟩ => ⟨h0, by omega, hrest⟩⟩

end

/-- **The verifier's `finish_grow` meets its contract for every alignment**, given the
allocator's. -/
theorem fg_specAl_verifier [Host] {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k) {rt : Runtime}
    {S Sr size : Nat} (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 80 ≤ S) :
    FgSpecAl verifierFgSym rt S size := by
  rw [← verifier_copy.2]
  exact fg_specAl_relabel _ (verifier_copy.1 ▸ hp) hmal hre hS

/-- **The u16 copy's error is the allocator's**: at the cut after `finish_grow`, for a capacity of at
most `2^15`, its error leaf calls `handle_error` with RDI, the error's alignment, not `0`: the
`AllocError` arm (an allocation failure), never the capacity overflow (`GrowOne.PostG`'s error arm,
`FgPostAl`'s error fact, for a new block of at most `2^17` bytes). -/
theorem u16_err_alloc [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {h : VecHdr}
    {m0 : MachineData} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutR σ0 S 2 h m0) NoH (post 16) (PostG rt σ0 S 2 h m0) g st
      (rtRel (Reserve.RlsR σ0 2 h)))
    (hcap : h.cap.toNat ≤ 2 ^ 15)
    (hl : ((postLeaves 16)[0]'(by decide)).Holds ((post 16).envAt k g st.data) k st') :
    st'.pc = Kraken.label! handleErrorSym ∧ reg st'.data .rdi ≠ 0 := by
  obtain ⟨hm, hc, hpc⟩ := hl
  refine ⟨hpc.1, ?_⟩
  obtain ⟨-, hn, htag⟩ := hA.p
  rw [show reg st'.data .rdi = g 22 from hm.regs .rdi _ rfl]
  rcases htag with ⟨-, he, -⟩ | ⟨h0, -⟩
  · exact he (by rw [hn]; omega)
  · exfalso
    have hc1 : (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 21)) (.lit 1)).eval
        ((post 16).envAt k g st.data) = true := hc.1
    have hv : ((post 16).envAt k g st.data).vars 21 = 0#64 := h0
    simp only [SBool.eval, Sym.eval, hv] at hc1
    revert hc1
    decide

/-- **The verifier's `RawVec<u16>::grow_one` stops only at a failed allocation for a capacity of
at most `2^15`**, given the contract of the verifier's `finish_grow` for every alignment with 48 bytes less
of stack. -/
theorem u16_small_fail [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecGrowOne2.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpecAl verifierFgSym rt Sf 2) (hS : Sf + 48 ≤ S) :
    GrowOneSmallFail u16GrowOneSym 2 2 rt S := by
  intro σ0 h hcap m0 hpre
  rw [show Kraken.label! u16GrowOneSym = Host.addrOf k from hp.label (j := 0) rfl]
  -- the state at `finish_grow`'s call, its new block at most `2^17` bytes
  have hbr : ∀ σ m, FgCore rt Sf 2 σ h m → reg m .r8 = BitVec.ofNat 64 2 →
      (∀ b, some 2 = some b → reg m .r9 = BitVec.ofNat 64 b) →
      FgPreAl rt Sf 2 σ m ∧ nbOf 2 m ≤ 2 ^ 17 := by
    intro σ m hc h8 h9
    have hr8 : (reg m .r8).toNat = 2 := by rw [h8]; rfl
    have hr9 : (reg m .r9).toNat = 2 := by rw [h9 2 rfl]; rfl
    have hnb : nbOf 2 m = 2 * max (2 * h.cap.toNat) 4 := by unfold nbOf; rw [hc.2.2.1]
    exact ⟨⟨hc.1, hc.2.1, ⟨by omega, by omega⟩, hr9, by omega, hc.2.2.2.2⟩, by omega⟩
  have hfg' : ∀ σ, Spec (Kraken.label! verifierFgSym)
      (fun m ↦ FgPreAl rt Sf 2 σ m ∧ nbOf 2 m ≤ 2 ^ 17) (FgPostAl 8 rt Sf 2 σ) :=
    fun σ m hm => (hfg σ m hm.1).mono fun _ ⟨h1, h2, h3⟩ =>
      ⟨h1, h2, fgPost8_of_al hm.1.2.2.1.2 hm.2 h3⟩
  exact Eventually.bind (GrowOne.entry_step hp
    (u16WE.trans (rfl : _ = some [callLeaf verifierFgSym 2 (some 2) 16])) hfg'
    ⟨by decide, Nat.le_refl _⟩ hbr hS (by decide) hpre) fun st ⟨g, hA⟩ =>
      At2.walk hp hA (cuts := []) (u16WP.trans rfl) ⟨rfl, trivial, trivial⟩ ⟨fun _ h' => .done _ (.inr (u16_err_alloc hA hcap h')),
        fun _ h' => .done _ (.inl (GrowOne.post_ret hpre (by omega) (by decide) (by decide) hA h')), trivial⟩

/-- **The verifier's `RawVec<u16>::grow_one` meets `GrowOneSmallFor`.** -/
theorem u16_small [Host] {k : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecGrowOne2.code k)
    {rt : Runtime} {S Sf : Nat} (hfg : FgSpecAl verifierFgSym rt Sf 2) (hS : Sf + 48 ≤ S) :
    GrowOneSmallFor u16GrowOneSym 2 2 rt S := (u16_small_fail hp hfg hS).small

#guard_axioms u16_small
#guard_axioms u16_small_fail
#guard_axioms u16_err_alloc
#guard_axioms fg_specAl_verifier

end

end ProverAsm.Runtime.X64.GrowOneU16
