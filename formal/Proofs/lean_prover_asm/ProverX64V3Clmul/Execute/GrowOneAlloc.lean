module

public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteCellGrowOne
public import ProverAsm.Runtime.X64.FinishGrow
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Runtime.X64.GrowOneU32
public import ProverX64V3Clmul.Shim.Spec
import ProverAsm.Heavy
import all ProverAsm.Runtime.X64.GrowOneCopies
import all ProverAsm.Runtime.X64.GrowOneU32

/-!
# `RawVec<T>::grow_one` stops only on an allocation failure

`GrowOneSpecFor` lets a copy of `grow_one` stop at any stop entry. Its code has one, `raw_vec::handle_error`
(`GrowOne.post_step`), and that is one of the entries of a failed allocation (`allocFailureEntries`):
`GrowOneAllocFor`. `grow_one_alloc` proves it from the two walks of a copy, as `GrowOne.grow_one_fg` proves
`GrowOneSpecFor`; the copy that `Mem::grow` calls (`cell_alloc`) follows from `malloc`'s and `realloc`'s contracts, with
`128` bytes of stack above theirs.

`handle_error` also ends a capacity overflow (RDI `0`), which `AtAllocFailure` does not tell from a failed allocation
(decision 14 (c)).
-/

namespace ProverAsm.Runtime.X64.GrowOneAlloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.X64.FinishGrow ProverAsm.Runtime.X64.GrowOne ProverAsm.Runtime.X64.GrowOneCopies
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Shim (SpecOrAlloc)

set_option Elab.async false

public section

/-- **`grow_one`'s copy `sym` stops only on an allocation failure**, for elements of `size` bytes aligned to `align`. -/
@[expose] def GrowOneAllocFor [Host] (sym : Label) (size align : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h, SpecOrAlloc (Kraken.label! sym) (GrowOnePreFor size rt S σ h) (GrowOnePostFor size align rt S σ h)

variable [Host] {k kf : Nat} {rt : Runtime} {S S0 Sf : Nat}

/-- **A copy that passes the alignment in R8 and the size in R9 meets `GrowOneAllocFor`**, given the contract of the
`finish_grow` it calls, for an alignment that divides `8`. -/
theorem grow_one_alloc {code : List Directive} {jt : List (Nat × Nat)} {fgL sym : Label} {n size align : Nat}
    (hp : NativeRustcX64.Placed code k) (hsym : code[0]? = some (.label sym))
    (hE : run code jt [] (GrowOne.entry n).i (GrowOne.entry n).S = some [callLeaf fgL align (some size) n])
    (hP : run code jt [] (GrowOne.post n).i (GrowOne.post n).S = some (postLeaves n))
    (hfg : FgSpec fgL rt Sf size) (hS : Sf + 48 ≤ S) (hsz : 2 ≤ size) (hsz64 : size < 2 ^ 64)
    (hdvd : align ∣ 8) (h0 : 0 < align) : GrowOneAllocFor sym size align rt S := by
  have ha8 : align ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  intro σ0 h m0 hpre
  rw [show Kraken.label! sym = Host.addrOf k from hp.label (j := 0) hsym]
  have hbr : ∀ σ m, FgCore rt Sf size σ h m → reg m .r8 = BitVec.ofNat 64 align →
      (∀ b, some size = some b → reg m .r9 = BitVec.ofNat 64 b) →
      FgPre rt Sf size σ m ∧ (reg m .r8).toNat = align := by
    intro σ m hc h8 h9
    have hr8 : (reg m .r8).toNat = align := by
      rw [h8, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hr9 : (reg m .r9).toNat = size := by
      rw [h9 size rfl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsz64
    exact ⟨⟨hc.1, hc.2.1, ⟨by omega, by omega⟩, hr9, hc.2.2.2⟩, hr8⟩
  exact Eventually.bind (GrowOne.entry_step (Pre := fun σ m => FgPre rt Sf size σ m ∧ (reg m .r8).toNat = align)
    hp hE (fun σ m ⟨hm, hr⟩ => (hfg σ m hm).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, hr ▸ h3⟩) ⟨h0, ha8⟩ hbr hS hsz hpre)
    fun st ⟨g, hA⟩ => GrowOne.post_step (Stp := ProverAsm.Statement.AtAllocFailure) hp hP hpre (by omega) hsz hdvd
      (fun _ h => ⟨_, by simp [ProverAsm.Statement.allocFailureEntries], h⟩) hA

/-! ## The copy that `Mem::grow` calls -/

/-- `grow_one` for `Box<[Cell; PAGE]>`. -/
theorem cell_alloc (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.ExecuteCellGrowOne.code k)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt S0)
    (hre : ReallocSpec rt S0) (hS : S0 + 128 ≤ S) : GrowOneAllocFor cellGrowOneSym 8 8 rt S :=
  grow_one_alloc hp rfl (cellWE.trans (rfl : _ = some [callLeaf fgSym 8 (some 8) 16])) (cellWP.trans rfl)
    (FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (show S0 + 80 + 48 ≤ S by omega)
    (by decide) (by decide) (by decide) (by decide)

end

#guard_axioms grow_one_alloc
#guard_axioms cell_alloc

end ProverAsm.Runtime.X64.GrowOneAlloc
