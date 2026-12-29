module

public import ProverAsm.Runtime.X64.GrowOne
public meta import ProverAsm.Runtime.X64.GrowOne
public import ProverAsm.Runtime.X64.AllocStop
public import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.GrowOneVerifier
import ProverAsm.Heavy

/-!
# `RawVec<usize>::grow_one`: the stop of a failed allocation

`GrowOne.grow_one_fg` says that a run which does not return is at a stop entry. `finish_grow` returns more: if the new
block's size is one that `Layout` accepts, its error has the layout's alignment, so `raw_vec::handle_error` gets it in
RDI (`AllocStop`), and not the 0 of a capacity overflow. `grow_one_stop` keeps that, as `SpecOrAllocIf` with the size as
the condition. `usize_stop` is the verifier crate's copy for `usize`.
-/

namespace ProverAsm.Runtime.X64.GrowOneStop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverAsm.Runtime.X64.FinishGrow
    ProverAsm.Runtime.X64.GrowOne

set_option Elab.async false

sym_walk usizeWE := run ProverX64V3Clmul.Runtime.GrowOneVerifier.code
  (jumpTable ProverX64V3Clmul.Runtime.GrowOneVerifier.code) [] (GrowOne.entry 16).i (GrowOne.entry 16).S

sym_walk usizeWP := run ProverX64V3Clmul.Runtime.GrowOneVerifier.code
  (jumpTable ProverX64V3Clmul.Runtime.GrowOneVerifier.code) [] (GrowOne.post 16).i (GrowOne.post 16).S

@[expose] public section

/-- The label of `RawVec<usize>::grow_one` in the verifier's crate. -/
def usizeSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecjE8grow_oneCs2L9M1WNSt1a_8verifier"

/-- **`grow_one` stops only at a failed allocation**, when `Layout` accepts the new block's size. -/
theorem grow_one_stop [Host] {code : List Directive} {jt : List (Nat × Nat)} {n k : Nat} {fgL sym : Label}
    {rt : Runtime} {S Sf size : Nat} (hp : NativeRustcX64.Placed code k) (hsym : code[0]? = some (.label sym))
    (hE : run code jt [] (GrowOne.entry n).i (GrowOne.entry n).S = some [callLeaf fgL 8 (some size) n])
    (hP : run code jt [] (GrowOne.post n).i (GrowOne.post n).S = some (postLeaves n)) (hfg : FgSpec fgL rt Sf size)
    (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hsz64 : size < 2 ^ 64) (σ0 : RtState) (h : VecHdr) :
    SpecOrAllocIf (size * max (2 * h.cap.toNat) 4 + 8 ≤ 2 ^ 63) (Kraken.label! sym) (GrowOnePreFor size rt S σ0 h)
      (GrowOnePostFor size 8 rt S σ0 h) := by
  intro m0 hpre
  rw [show Kraken.label! sym = Host.addrOf k from hp.label (j := 0) hsym]
  refine Eventually.bind (entry_step (Pre := fun σ m => FgPre rt Sf size σ m ∧ (reg m .r8).toNat = 8) (al := 8)
    hp hE (fun σ m ⟨hm, hr⟩ => (hfg σ m hm).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hr ▸ h3⟩) (by decide) ?_ hS hsz hpre)
    fun st ⟨g, hA⟩ => ?_
  · intro σ m hc h8 h9
    have hr8 : (reg m .r8).toNat = 8 := by rw [h8]; rfl
    have hr9 : (reg m .r9).toNat = size := by
      rw [h9 size rfl, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hsz64
    exact ⟨⟨hc.1, hc.2.1, ⟨by omega, by omega⟩, hr9, hc.2.2.2⟩, hr8⟩
  · refine At2.walk hp hA (cuts := []) (jt := jt) hP ⟨rfl, trivial, trivial⟩
      ⟨fun st' ⟨hm, hcd, hpc⟩ => .done _ (.inr ?_),
        fun st' h' => .done _ (.inl (post_ret hpre (by omega) hsz (Nat.dvd_refl 8) hA h')), trivial⟩
    have hat : st'.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" :=
      hpc.call_stop (Stp := fun st => st.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error")
        fun _ h => h
    refine ⟨⟨_, by simp [stopEntries], hat⟩, fun hc => .inr ⟨hat, ?_⟩⟩
    obtain ⟨-, h20, ⟨-, he⟩ | ⟨h21, -⟩⟩ := hA.p
    · rw [show reg st'.data .rdi = g 22 from hm.regs .rdi (.var 22) rfl]
      exact he (by rw [h20]; exact hc)
    · have h1 : CmpOp.eq.apply .W32 ((UnOp.bytes 0 4).apply .W64 (g 21)) (BitVec.ofNat 64 1) = true := hcd.1
      rw [h21] at h1
      exact absurd h1 (by decide)

/-- **The verifier's copy for `usize`**, with 128 bytes more of stack than the allocator's. -/
theorem usize_stop [Host] {k kf : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.GrowOneVerifier.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code kf) {rt : Runtime} {S Sr : Nat}
    (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S) (σ0 : RtState) (h : VecHdr) :
    SpecOrAllocIf (8 * max (2 * h.cap.toNat) 4 + 8 ≤ 2 ^ 63) (Kraken.label! usizeSym) (GrowOnePreFor 8 rt S σ0 h)
      (GrowOnePostFor 8 8 rt S σ0 h) :=
  grow_one_stop (n := 16) hp rfl (usizeWE.trans (rfl : _ = some [callLeaf verifierFgSym 8 (some 8) 16]))
    (usizeWP.trans rfl) (fg_spec_verifier (S := Sr + 80) hpf hmal hre (Nat.le_refl _)) (by omega) (by decide) (by
        decide)
    σ0 h

#guard_axioms usize_stop

end

end ProverAsm.Runtime.X64.GrowOneStop
