module

public import ProverAsm.Runtime.X64.Fmt.Num
public import ProverAsm.Runtime.X64.Fmt.Inner
import ProverAsm.Runtime.Mono

/-!
# `format_inner`'s contract, from the pinned code

`formatInner_spec`: `FormatInnerSpec` (`ProverAsm.Contract.Runtime.Format`) from the thirteen functions' placed code
(`FmtPlaced`) and the runtime's `malloc`, `realloc` and `memcpy`.
-/

namespace ProverAsm.Runtime.X64.Fmt

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime.X64.Fmt.Disp ProverAsm.Runtime.X64.Fmt.WStr

set_option Elab.async false

@[expose] public section

/-- **The code of `format!`** is in the program. -/
structure FmtPlaced [Host] : Prop where
  inner : ∃ k, Placed ProverX64V3Clmul.Runtime.FormatInner.code k
  write : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtWrite.code k
  writeStr : ∃ k, Placed ProverX64V3Clmul.Runtime.StringWriteStr.code k
  reserve : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveAlloc.code k
  grow : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code k
  pad : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtPad.code k
  padIntegral : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtPadIntegral.code k
  writePrefix : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtWritePrefix.code k
  strVerifier : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtStrVerifier.code k
  strCore : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtStrCore.code k
  string : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtString.code k
  usize : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtUsize.code k
  u32 : ∃ k, Placed ProverX64V3Clmul.Runtime.FmtU32.code k

end

public section

section
variable [Host] {rt : Runtime} {S S0 : Nat}

/-- **`write_str` meets its contract.** -/
theorem writeStr_spec (hp : FmtPlaced) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec S0)
    (hS : S0 + 160 ≤ S) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64) (b : SBuf) (bs : List UInt8) :
    WSpec writeStrLabel rt S σ L a b bs (WStrPre rt S σ L a b bs) := by
  obtain ⟨_, hg⟩ := hp.grow
  obtain ⟨_, hr⟩ := hp.reserve
  obtain ⟨_, hw⟩ := hp.writeStr
  exact wstr_spec_of (Sf := S0 + 112) (Sm := S0) hw (by omega) (by omega)
    (fun _ _ ↦ Rsv.rsv_spec (Sf := S0 + 48) hr (by omega) fun _ _ _ ↦ Grow.grow_spec hg hmal hre (Nat.le_refl _)) hmc

/-- **Each argument's `Display::fmt` meets its contract.** -/
theorem disp_spec (hp : FmtPlaced) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec S0)
    (hS : S0 + 208 ≤ S) (hS' : 224 ≤ S) (σ : RtState) (L : List (BitVec 64 × Nat)) (a : BitVec 64) (b : SBuf)
    (x : FmtArg) (t : List UInt8) : ∀ l ∈ x.fmts, WSpec l rt S σ L a b t (DispPre rt S σ L a b x t) := by
  obtain ⟨_, hpd⟩ := hp.pad
  obtain ⟨_, hpi⟩ := hp.padIntegral
  obtain ⟨_, hpx⟩ := hp.writePrefix
  have pad : ∀ σ b, WSpec padSym rt S σ L a b t (PadPre rt S σ L a b t) := fun _ _ ↦
    pad_spec hpd (by omega) fun σ b ↦ writeStr_spec hp hmal hre hmc (by omega) σ L a b t
  have padI : ∀ σ b, WSpec padIntSym rt (S - 48) σ L a b t (PadIntPre rt (S - 48) σ L a b t) := fun _ _ ↦
    padInt_spec (Sf := 48) hpi (by omega) (fun _ _ ↦ prefix_spec hpx (Nat.le_refl _))
      fun σ b ↦ writeStr_spec hp hmal hre hmc (by omega) σ L a b t
  intro l hl
  cases x with
  | str p q n =>
    simp only [FmtArg.fmts, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · obtain ⟨_, h⟩ := hp.strVerifier
      exact strVerifier_spec h pad
    · obtain ⟨_, h⟩ := hp.strCore
      exact strCore_spec h pad
  | string p q n =>
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨_, h⟩ := hp.string
    exact string_spec h pad
  | u32 p =>
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨_, h⟩ := hp.u32
    exact Num.u32_spec (Sf := S - 48) h (by omega) padI
  | usize p =>
    obtain rfl := List.mem_singleton.mp hl
    obtain ⟨_, h⟩ := hp.usize
    exact Num.usize_spec (Sf := S - 48) h (by omega) padI

/-- **`format_inner` meets its contract.** -/
theorem formatInner_spec (hp : FmtPlaced) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0) (hmc : MemcpySpec S0)
    (hS : S0 + 400 ≤ S) (hS' : 416 ≤ S) : FormatInnerSpec rt S := by
  obtain ⟨_, hi⟩ := hp.inner
  obtain ⟨_, hw⟩ := hp.write
  refine Inner.inner_spec (Sf := S - 80) hi (by omega) (hmal.up (by omega)) fun _ L a _ _ _ _ ↦ ?_
  exact Write.write_spec (Sf := S - 192) hw (by omega)
    (fun σ b bs ↦ writeStr_spec hp hmal hre hmc (by omega) σ L a b bs)
    fun σ b x t ↦ disp_spec hp hmal hre hmc (by omega) (by omega) σ L a b x t

end

end

#guard_axioms formatInner_spec

end ProverAsm.Runtime.X64.Fmt
