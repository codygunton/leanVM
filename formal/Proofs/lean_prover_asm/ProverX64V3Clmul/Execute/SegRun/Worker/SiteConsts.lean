module

public import ProverX64V3Clmul.Execute.ErrConsts
public import ProverX64V3Clmul.Hints.Words
public import ProverAsm.Runtime.Mono
public import ProverAsm.Bus.X64.LayoutTables.Kit

/-!
# The memory-agreement lemmas for `HintsConsts` and `ErrConstsAt` at a call's entry

NOT A CLOSED WORKER LINK. `HintsConsts.of_agree` (`Hints/Words.lean`) moves `HintsConsts` to a memory that
agrees on the constants, for a smaller stack. This module adds the other half: the memory a call's entry
changes is only the `j` bytes below the caller's RSP (its pushes and the return address), which a constant
area apart from the caller's stack never meets (`agree_of_apart`); and `ErrConstsAt`, which had no such
lemma. `hintsConsts_entry` and `errConsts_entry` give `WorkerPre.hints` and `WorkerPre.errConsts` from the
caller's facts at the entry `j` bytes below it (as `Worker/Site.lean`'s `StackPre.of_entry`).
Owner: ProofC12Alloc (WorkerSite-4); consumer: the worker's call sites (`StackPre`'s producers' callers).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker.SiteConsts

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Hints
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Execute (errConstRegions errConsts ErrConstsAt ErrBytesAt)

public section

variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {m0 m : MachineData}

/-- **A region apart from the caller's stack is not changed by the entry's pushes**: the memory of `m`
differs from `m0`'s only in the `j` bytes below `rspOf m0`, inside the stack's `S0` bytes. -/
theorem agree_of_apart {S0 j : Nat} {a : BitVec 64} {n : Nat} (h : RtPre rt S0 σ m0) (hj : j ≤ S0)
    (hnw : NoWrap a n) (hap : Apart a n (rspOf m0 - BitVec.ofNat 64 S0) (S0 + 8))
    (hw : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 j) j)) :
    ∀ p, InRange a n p → m.dmem.get? p = m0.dmem.get? p := by
  intro p hp
  apply hw
  intro hq
  have h1 : S0 ≤ (rspOf m0).toNat := h.1.1
  have h2 : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := h.1.2.1
  have e0 : (rspOf m0 - BitVec.ofNat 64 S0).toNat = (rspOf m0).toNat - S0 := rsp_sub h1
  have ej : (rspOf m0 - BitVec.ofNat 64 j).toNat = (rspOf m0).toNat - j := rsp_sub (by omega)
  rw [inRange_iff hnw] at hp
  rw [inRange_iff (by rw [ej]; omega), ej] at hq
  unfold Apart at hap
  rw [e0] at hap
  omega

/-- **`ErrConstsAt` stays** where memory agrees on the strings, for a smaller stack inside the one they
were apart from (`HintsConsts.of_agree`'s twin). -/
theorem ErrConstsAt.of_agree {m' : MachineData} {n n' : Nat} (h : ErrConstsAt σ m n)
    (hag : ∀ p, InRegions errConstRegions p → m'.dmem.get? p = m.dmem.get? p)
    (hn : n ≤ (rspOf m).toNat) (hn' : n' ≤ (rspOf m').toNat)
    (h1 : (rspOf m).toNat - n ≤ (rspOf m').toNat - n') (h2 : (rspOf m').toNat ≤ (rspOf m).toNat) :
    ErrConstsAt σ m' n' := by
  obtain ⟨hb, hr⟩ := h
  refine ⟨fun p hp ↦ BytesAt.of_agree (hb p hp) fun i hi ↦ hag _ ⟨(addrOf p.1, p.2.length),
    List.mem_map.mpr ⟨p, hp, rfl⟩, inRange_off0 hi⟩, fun r hr' ↦ (hr r hr').of_stack hn hn' h1 h2⟩

/-- **`HintsConsts` at the worker's entry**, `j` bytes below the caller's RSP, from the caller's at `S0`. -/
theorem hintsConsts_entry {S0 Sw j : Nat} (h : RtPre rt S0 σ m0) (hS : Sw + j ≤ S0)
    (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j)
    (hk : Kept m0.dmem m.dmem) (hw : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 j) j))
    (hc : HintsConsts σ m0 S0) : HintsConsts σ m Sw := by
  have h1 : S0 ≤ (rspOf m0).toNat := h.1.1
  have e : (rspOf m).toNat = (rspOf m0).toNat - j := by
    rw [hrsp]; exact rsp_sub (by omega)
  refine HintsConsts.of_agree hc (m' := m) hk (fun p hp ↦ ?_) h1 (by omega) (by omega) (by omega)
  rcases hp with ⟨l, hl, hin⟩ | hin
  · obtain ⟨-, -, hca⟩ := hc.1 l hl
    exact agree_of_apart h (by omega) hca.1 hca.2.1 hw p hin
  · exact agree_of_apart h (by omega) hc.2.2.1 hc.2.2.2.1 hw p hin

/-- **`ErrConstsAt` at the worker's entry**, `j` bytes below the caller's RSP, from the caller's at `S0`. -/
theorem errConsts_entry {S0 Sw j : Nat} (h : RtPre rt S0 σ m0) (hS : Sw + j ≤ S0)
    (hrsp : rspOf m = rspOf m0 - BitVec.ofNat 64 j)
    (hw : SameOutside m0.dmem m.dmem (InRange (rspOf m0 - BitVec.ofNat 64 j) j))
    (hc : ErrConstsAt σ m0 S0) : ErrConstsAt σ m Sw := by
  have h1 : S0 ≤ (rspOf m0).toNat := h.1.1
  have e : (rspOf m).toNat = (rspOf m0).toNat - j := by
    rw [hrsp]; exact rsp_sub (by omega)
  have hag : ∀ p, InRegions errConstRegions p → m.dmem.get? p = m0.dmem.get? p := by
    rintro p ⟨r, hr, hin⟩
    exact agree_of_apart h (by omega) (hc.2 r hr).1 (hc.2 r hr).2.1 hw p hin
  exact ErrConstsAt.of_agree hc hag h1 (by omega) (by omega) (by omega)

end

end ProverX64V3Clmul.Execute.SegRun.Worker.SiteConsts
