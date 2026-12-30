module

public import ProverX64V3Clmul.Execute.WalkMem.ContractIn
public import ProverX64V3Clmul.Execute.WalkMem.RowsMove
import ProverAsm.Heavy

/-!
# The `KECCAK` steps' `Vec` after an error of `walk::<Mem>` (x86-64)

After an error the caller drops the steps' `Vec`. The contract of `walk::<Mem>` (`WalkMemPost`) gives its header then, and not that its pointer is one of a `Vec`: aligned and not null.
The walk keeps that (`VecsForm`), so here is a second form of the contract that says it.

- `LanesForm d a`: the `Vec` at `a` has an aligned pointer that is not null; `LanesOnErr d res a`: so it is, where the result at `res` is an error;
- `LanesPin`: whether the proofs of the serial part of `segments::run` carry that clause; so one proof serves the contract with it and the one without;
- **`WalkMemSpecLanes`**: `WalkMemSpecIn` with `LanesOnErr`; `WalkMemSpecLanes.plain`: it gives `WalkMemSpecIn`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (walk)
open ProverX64V3Clmul.Execute.SegRun (ErrAt)
open ProverX64V3Clmul.Runtime (SpecOrFail)

@[expose] public section

/-- **The `Vec` of the `KECCAK` steps at `a` has an aligned pointer, not null**: the allocator's, or `Vec::new`'s. -/
def LanesForm (d : DataMem) (a : BitVec 64) : Prop := ∃ hk n, VecHdrAt d a hk n ∧ hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0

/-- **`LanesForm` where the result at `res` is an error**: its first word is a capacity, below `2 ^ 63`; an `Ok` has `2 ^ 64 - 1` there. -/
def LanesOnErr (d : DataMem) (res a : BitVec 64) : Prop := wordOf d res 8 < 2 ^ 63 → LanesForm d a

/-- **Whether the proofs of `segments::run`'s serial part also follow the steps' `Vec` after an error** (`on`). Where it is off, they say what they say without the clause. -/
class LanesPin where
  on : Prop

/-- **`WalkMemRetSpecIn` with the steps' `Vec` after an error.** -/
def WalkMemRetSpecLanes [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan prog x es stop bl tb, WalkIn stop x →
    SpecOrFail (Kraken.label! ExecuteMem.entryLabel) (WalkMemPre K rt S σ plan prog x es stop bl tb)
      (fun _ ↦ ∃ e, walk plan stop x.2.2 x.1 x.2.1 = .error e)
      (fun m m' ↦ WalkMemRet K rt S σ plan prog x es stop bl m m' ∧ LanesOnErr m'.dmem (reg m .rdi) (reg m .r8))

/-- **`WalkMemRetSpecLanes` with a capacity overflow only where `W` holds.** -/
def WalkMemRetSpecLanesIf [Host] (W : Prop) (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan prog x es stop bl tb, WalkIn stop x →
    SpecOrFail (Kraken.label! ExecuteMem.entryLabel) (WalkMemPre K rt S σ plan prog x es stop bl tb)
      (fun _ ↦ (∃ e, walk plan stop x.2.2 x.1 x.2.1 = .error e) ∧ W)
      (fun m m' ↦ WalkMemRet K rt S σ plan prog x es stop bl m m' ∧ LanesOnErr m'.dmem (reg m .rdi) (reg m .r8))

/-- **`WalkMemSpecIn` with the steps' `Vec` after an error.** -/
def WalkMemSpecLanes [Host] (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan prog x es stop bl tb, WalkIn stop x →
    SpecOrFail (Kraken.label! ExecuteMem.entryLabel) (WalkMemPre K rt S σ plan prog x es stop bl tb)
      (fun _ ↦ ∃ e, walk plan stop x.2.2 x.1 x.2.1 = .error e)
      (fun m m' ↦ WalkMemPost K rt S σ plan prog x es stop bl m m' ∧ LanesOnErr m'.dmem (reg m .rdi) (reg m .r8))

/-- **`WalkMemSpecLanes` with a capacity overflow only where `W` holds**: with `W` false each stop is a failed allocation. -/
def WalkMemSpecLanesIf [Host] (W : Prop) (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ plan prog x es stop bl tb, WalkIn stop x →
    SpecOrFail (Kraken.label! ExecuteMem.entryLabel) (WalkMemPre K rt S σ plan prog x es stop bl tb)
      (fun _ ↦ (∃ e, walk plan stop x.2.2 x.1 x.2.1 = .error e) ∧ W)
      (fun m m' ↦ WalkMemPost K rt S σ plan prog x es stop bl m m' ∧ LanesOnErr m'.dmem (reg m .rdi) (reg m .r8))

end

public section

variable {d d' : DataMem} {a res : BitVec 64} {hk : VecHdr} {n : Nat}

/-- The header at `a` is the one that has the form. -/
theorem LanesForm.of_hdr (h : LanesForm d a) (hv : VecHdrAt d a hk n) : hk.ptr ≠ 0 ∧ hk.ptr.toNat % 8 = 0 := by
  obtain ⟨_, _, h1, h2⟩ := h
  exact (vecHdrAt_unique hv h1).1 ▸ h2

/-- In memory that agrees on the header's 24 bytes. -/
theorem LanesForm.of_agree (h : LanesForm d a) (hag : ∀ p, InRange a 24 p → d'.get? p = d.get? p) : LanesForm d' a := by
  obtain ⟨hk, n, h1, h2⟩ := h
  exact ⟨hk, n, ProverX64V3Clmul.Hints.VecHdrAt.of_agree h1 hag, h2⟩

/-- An `Ok` is no error. -/
theorem LanesOnErr.of_ok (h : WordAt d res 8 (2 ^ 64 - 1)) : LanesOnErr d res a := fun hw ↦ by
  rw [h.2] at hw
  exact absurd hw (by decide)

/-- Where the result holds an error. -/
theorem LanesOnErr.form {eb : List Region} (h : LanesOnErr d res a) (he : ErrAt d res eb) : LanesForm d a := by
  obtain ⟨_, _, _, _, _, h0, hlt, -⟩ := he
  exact h (h0.2.symm ▸ hlt)

/-- **The return's contract allows more where `W` does.** -/
theorem WalkMemRetSpecLanesIf.imp [Host] {W W' : Prop} {K : MemWalkKit} {rt : Runtime} {S : Nat} (h : WalkMemRetSpecLanesIf W K rt S) (hW : W → W') : WalkMemRetSpecLanesIf W' K rt S :=
  fun σ plan prog x es stop bl tb hin m hm ↦ (h σ plan prog x es stop bl tb hin m hm).mono fun _ h ↦ h.imp_right (·.imp (And.imp_right hW))

/-- **The contract allows more where `W` does.** -/
theorem WalkMemSpecLanesIf.imp [Host] {W W' : Prop} {K : MemWalkKit} {rt : Runtime} {S : Nat} (h : WalkMemSpecLanesIf W K rt S) (hW : W → W') : WalkMemSpecLanesIf W' K rt S :=
  fun σ plan prog x es stop bl tb hin m hm ↦ (h σ plan prog x es stop bl tb hin m hm).mono fun _ h ↦ h.imp_right (·.imp (And.imp_right hW))

/-- **The contract that allows a capacity overflow for each error.** -/
theorem WalkMemSpecLanesIf.all [Host] {W : Prop} {K : MemWalkKit} {rt : Runtime} {S : Nat} (h : WalkMemSpecLanesIf W K rt S) : WalkMemSpecLanes K rt S :=
  fun σ plan prog x es stop bl tb hin m hm ↦ (h σ plan prog x es stop bl tb hin m hm).mono fun _ h ↦ h.imp_right (·.imp And.left)

/-- **The contract without the clause.** -/
theorem WalkMemSpecLanes.plain [Host] {K : MemWalkKit} {rt : Runtime} {S : Nat} (h : WalkMemSpecLanes K rt S) : WalkMemSpecIn K rt S :=
  fun σ plan prog x es stop bl tb hin m hm ↦ (h σ plan prog x es stop bl tb hin m hm).mono fun _ h ↦ h.imp_left fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.1⟩

end

end ProverX64V3Clmul.Execute.WalkMem
