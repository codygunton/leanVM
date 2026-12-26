module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ShuntNextHole
public import ProverX64V3Clmul.Execute.WalkMem.CallHole
import ProverAsm.Heavy

/-!
# A call on the `Mem` that may report a conflict leaves the hole alone (x86-64)

`WalkMem/CallHole.lean` for `Mem::conflict` and `Mem::spread`, whose result is an `ExecError`'s 104 bytes:

- `ErrArgs.holed`: their arguments at the runtime `rt.holed H`, `H` unmapped;
- `MemConflictHoleSpec`, `MemSpreadHoleSpec`: the two contracts with the hole left alone,
  `memConflictHole_of_holed` and `memSpreadHole_of_holed` from the contracts at those runtimes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk (u32Arg errBytes NewErrAt)
open ProverX64V3Clmul.Execute.SegWalk.Keccak (outOk_holed)

@[expose] public section

/-- **`Mem::conflict`** (`MemConflictSpec`), the hole left alone. -/
def MemConflictHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), SpecOrStop (Kraken.label! memConflictLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m ∧
      u32Arg m .rdx < x.used)
    (fun m m' ↦ (∃ eb, MemCallPost rt S σ (reg m .rsi) hm x tb x (InRange (reg m .rdi) errBytes) eb
        (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem (reg m .rdi) f pc eb ∧
          WordAt m.dmem (reg m .rsi + 764#64) 4 pc ∧ (∀ i < 4, f i = some 0) ∧
          (∀ b ∈ eb, b ∉ hm'.blocks x) ∧
          ∀ w, WordAt m.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w →
            WordAt m'.dmem (addrOf tableLabel + BitVec.ofNat 64 onceOff) 4 w) m m') ∧ HoleKept m m')

/-- **`Mem::spread`** (`MemSpreadSpec`), the hole left alone. -/
def MemSpreadHoleSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ hm (x : Mem GPow) tb (v : E), SpecOrStop (Kraken.label! memSpreadLabel)
    (fun m ↦ MemCallPre rt S σ (reg m .rsi) hm x tb m ∧ ErrArgs σ S (reg m .rsi) hm x tb v m)
    (fun m m' ↦ (match x.spread (u32Arg m .rdx) v with
      | .ok x' => MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) errBytes) []
          (fun _ m' ↦ WordAt m'.dmem (reg m .rdi) 8 (2 ^ 64 - 1)) m m'
      | .error _ => ∃ x' eb, MemCallPost rt S σ (reg m .rsi) hm x tb x' (InRange (reg m .rdi) errBytes) eb
          (fun hm' m' ↦ ∃ f pc, NewErrAt m'.dmem (reg m .rdi) f pc eb ∧ (∀ i < 4, f i = some 0) ∧
            ∀ b ∈ eb, b ∉ hm'.blocks x') m m') ∧ HoleKept m m')

end

public section

/-- **The arguments at the runtime that also owns `H`**, unmapped at the entry. -/
theorem ErrArgs.holed [Kraken.Labels] {H : BitVec 64 → Prop} {σ : RtState} {S : Nat} {ma : BitVec 64}
    {hm : MemHdrs} {x : Mem GPow} {tb : Option GPowHdr} {v : E} {m : MachineData}
    (h : ErrArgs σ S ma hm x tb v m) (hH : ∀ p, H p → m.dmem.get? p = none) :
    ErrArgs (σ.holed H) S ma hm x tb v m := by
  obtain ⟨o1, o2, hap, ht1, ht2, hem, hwr, hco, hvt, hw, hec, R, hs, hin, hR⟩ := h
  exact ⟨outOk_holed hH o1, outOk_holed hH o2, hap, ht1, ht2, hem, hwr, hco, hvt, hw,
    errConstsAt_holed hH hec, R, hs, hin,
    fun q hq ↦ ⟨RtState.holed_not_own hH (hR q hq).1 (hR q hq).2.1, (hR q hq).2⟩⟩

variable [Host] {rt : Runtime} {S : Nat}

/-- **`Mem::conflict` leaves the hole alone**, from its contract at the runtimes that also own bytes of
the hole. -/
theorem memConflictHole_of_holed (h : ∀ H, (∀ p, H p → InHole p) → MemConflictSpec (rt.holed H) S) :
    MemConflictHoleSpec rt S := by
  intro σ hm x tb v m ⟨P, ha, hlt⟩
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ hm x tb v m
    ⟨P.holed hH, ha.holed hH, hlt⟩).mono fun st hst ↦ hst.imp_left fun ⟨hpc, hsp, hr⟩ ↦
      ⟨hpc, hsp, ?_⟩
  obtain ⟨eb, hr⟩ := hr
  obtain ⟨hr, hH'⟩ := hr.unholed hH
  exact ⟨⟨eb, hr⟩, holeKept_of_unmapped hH'⟩

/-- **`Mem::spread` leaves the hole alone**, from its contract at the runtimes that also own bytes of
the hole. -/
theorem memSpreadHole_of_holed (h : ∀ H, (∀ p, H p → InHole p) → MemSpreadSpec (rt.holed H) S) :
    MemSpreadHoleSpec rt S := by
  intro σ hm x tb v m ⟨P, ha⟩
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ hm x tb v m
    ⟨P.holed hH, ha.holed hH⟩).mono fun st hst ↦ hst.imp_left fun ⟨hpc, hsp, hr⟩ ↦
      ⟨hpc, hsp, ?_⟩
  cases he : x.spread (u32Arg m .rdx) v with
  | ok x' =>
    simp only [he] at hr ⊢
    obtain ⟨hr, hH'⟩ := hr.unholed hH
    exact ⟨hr, holeKept_of_unmapped hH'⟩
  | error e =>
    simp only [he] at hr ⊢
    obtain ⟨x', eb, hr⟩ := hr
    obtain ⟨hr, hH'⟩ := hr.unholed hH
    exact ⟨⟨x', eb, hr⟩, holeKept_of_unmapped hH'⟩

end

#guard_axioms memConflictHole_of_holed
#guard_axioms memSpreadHole_of_holed

end ProverX64V3Clmul.Execute.WalkMem
