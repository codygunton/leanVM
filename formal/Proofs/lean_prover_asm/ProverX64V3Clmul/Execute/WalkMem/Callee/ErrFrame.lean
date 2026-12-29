module

public import ProverX64V3Clmul.Execute.SegWalk.ErrCallees
public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Calib.Run

/-!
# `ExecError::new`'s read-only arguments from a callee's frame (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Callee.Closure20`: `errNew_frame`, `errNew_frame80`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Closure20

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Calib
open ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Execute.SegWalk ProverX64V3Clmul.KeccakGkr

/-- **`ExecError::new`'s read-only arguments from a callee's frame of `F` bytes** (`{closure#20}`'s,
`Mem::conflict`'s, `GenericShunt::next`'s): at `m` with `S + F` bytes of stack, the callee pushed
its frame (RSP `F` lower at `m'`, the call's return slot included) and wrote memory only in the
frame's `F` bytes and in `X`, which holds none of the program's sites' bytes and none of the
strings'. Then the fault at the frame's `o` (past the return slot, inside the frame) is a
`ConstArea` for the call with `S` bytes (the frame lies in the callee's stack, none of the
runtime's), and the program's sites' bytes (`SitesOff`) and the strings (`ErrConstsAt`) the caller
gave stay. -/
public theorem errNew_frame [Kraken.Labels] {S F o : Nat} {σ : RtState} {m m' : MachineData}
    {X : BitVec 64 → Prop} (hT : S + F ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hown : ∀ p, scratchRet m (S + F) p → ¬ σ.own p) (ho : 8 ≤ o) (hoF : o + faultBytes ≤ F)
    (hr : rspOf m' = rspOf m - BitVec.ofNat 64 F)
    (hs : SameOutside m.dmem m'.dmem (fun q ↦ InRange (stackBelow m F) F q ∨ X q))
    {p : BitVec 64} (hso : SitesOff σ m (S + F) p) (hsx : ∀ q, sitesFoot m.dmem p q → ¬ X q)
    (hec : ErrConstsAt σ m (S + F))
    (hex : ∀ pr ∈ errConsts, ∀ i < pr.2.length, ¬ X (addrOf pr.1 + BitVec.ofNat 64 i)) :
    Hints.ConstArea σ m' S (stackBelow m F + BitVec.ofNat 64 o) faultBytes ∧ SitesOff σ m' S p ∧
      ErrConstsAt σ m' S := by
  have hF : faultBytes = 72 := rfl
  have hbN : (stackBelow m F).toNat = (rspOf m).toNat - F :=
    show (rspOf m - BitVec.ofNat 64 F).toNat = _ from toNat_sub_of_le (by omega)
  have hr'N : (rspOf m').toNat = (rspOf m).toNat - F := by
    rw [hr]; exact toNat_sub_of_le (by omega)
  have hSN : (rspOf m - BitVec.ofNat 64 (S + F)).toNat = (rspOf m).toNat - (S + F) :=
    toNat_sub_of_le hT
  have hS'N : (rspOf m' - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - F - S := by
    rw [toNat_sub_of_le (by omega : S ≤ (rspOf m').toNat), hr'N]
  have hfN : (stackBelow m F + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - F + o := by
    rw [toNat_add_of_lt (by omega), hbN]
  -- The callee's stack at `m'` and its frame lie in the stack at `m`.
  have hstk : ∀ q, scratchRet m' S q → scratchRet m (S + F) q := by
    intro q hq
    unfold scratchRet at hq ⊢
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hS'N]; omega), hS'N] at hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hSN]; omega), hSN]
    omega
  have hfr : ∀ q, InRange (stackBelow m F) F q → scratchRet m (S + F) q := by
    intro q hq
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hbN]; omega), hbN] at hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hSN]; omega), hSN]
    omega
  refine ⟨⟨?_, ?_, fun i hi ↦ hown _ ?_⟩, fun q hq ↦ ?_, ⟨fun pr hpr ↦ ?_, fun r hr ↦
    Hints.ConstArea.of_stack (hec.2 r hr) hT (by omega) (by omega) (by omega)⟩⟩
  · unfold NoWrap; rw [hfN, hF]; omega
  · unfold Apart; rw [hfN, hS'N, hF]; omega
  · have hi' : (stackBelow m F + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat =
        (rspOf m).toNat - F + o + i := by
      rw [toNat_add_of_lt (by rw [hfN]; omega), hfN]
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hSN]; omega), hSN, hi']
    omega
  · -- The sites' bytes are as at `m`: none of them is the frame's or in `X`.
    have hq' := sitesFoot_of_agree (fun q hq ↦ hs q fun h ↦
      h.elim (fun h ↦ (hso q hq).2 (hfr q h)) (hsx q hq)) hq
    exact ⟨(hso q hq').1, fun h ↦ (hso q hq').2 (hstk q h)⟩
  · -- The strings' bytes are as at `m`: apart from the stack, so from the frame, and not in `X`.
    obtain ⟨hnw, hap, -⟩ := hec.2 _ (List.mem_map_of_mem (f := fun p ↦ (addrOf p.1, p.2.length)) hpr)
    dsimp only at hnw hap
    refine Hints.BytesAt.of_agree (hec.1 pr hpr) fun i hi ↦ hs _ fun h ↦ ?_
    rcases h with h | h
    · have h1 := hfr _ h
      unfold NoWrap at hnw
      unfold Apart at hap
      rw [hSN] at hap
      have hi' : (addrOf pr.1 + BitVec.ofNat 64 i).toNat = (addrOf pr.1).toNat + i :=
        toNat_add_of_lt (by omega)
      unfold scratchRet at h1
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hSN]; omega), hSN, hi'] at h1
      omega
    · exact hex pr hpr i hi h

/-- **`ExecError::new`'s read-only arguments from a callee's 80-byte frame** (`{closure#20}`'s,
`Mem::conflict`'s): `errNew_frame` with the fault at the frame's `8`, nothing written outside the
frame. -/
public theorem errNew_frame80 [Kraken.Labels] {S : Nat} {σ : RtState} {m m' : MachineData}
    (hT : S + 80 ≤ (rspOf m).toNat) (htop : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hown : ∀ p, scratchRet m (S + 80) p → ¬ σ.own p)
    (hr : rspOf m' = rspOf m - BitVec.ofNat 64 80)
    (hs : SameOutside m.dmem m'.dmem (InRange (stackBelow m 80) 80)) {p : BitVec 64}
    (hso : SitesOff σ m (S + 80) p) (hec : ErrConstsAt σ m (S + 80)) :
    Hints.ConstArea σ m' S (stackBelow m 80 + BitVec.ofNat 64 8) faultBytes ∧ SitesOff σ m' S p ∧
      ErrConstsAt σ m' S :=
  errNew_frame (X := fun _ ↦ False) hT htop hown le_rfl (by decide) hr
    (fun q hq ↦ hs q fun h ↦ hq (.inl h)) hso (fun _ _ h ↦ h) hec fun _ _ _ _ h ↦ h

end ProverX64V3Clmul.Execute.WalkMem.Closure20
