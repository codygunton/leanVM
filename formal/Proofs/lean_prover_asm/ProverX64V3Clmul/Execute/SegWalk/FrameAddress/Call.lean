module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Exit

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): a call's frame

What both of the handler's calls (the cache's `insert`, `ExecError::new`) need at their call
leaf: the windows below the loop's RSP `R` (`window_iff`), the frame's bytes (`frame_byte`,
`frame_sub`), a callee's stack inside the handler's (`out_window`, `scratch_W`), and the call's
memory effect outside the cut's regions (`rc_frame`, with `RcIns`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt not_inRange_of_apart'
  not_isNone_of_isSome)

public section

/-- The windows below the handler's RSP `R` as intervals: the handler's callees' (`S + 8` bytes
and the 8 at `R`), a callee's stack at `R - 8` (`S` bytes, and with its return slot). -/
theorem window_iff {R p : BitVec 64} {S : Nat} (h1 : S + 8 ≤ R.toNat) (h2 : R.toNat + 8 ≤ 2 ^ 64) :
    (InRange (R - BitVec.ofNat 64 (S + 8)) (S + 8 + 8) p ↔
      R.toNat - (S + 8) ≤ p.toNat ∧ p.toNat < R.toNat + 8) ∧
    (InRange (R - 8#64 - BitVec.ofNat 64 S) S p ↔
      R.toNat - 8 - S ≤ p.toNat ∧ p.toNat < R.toNat - 8) ∧
    (InRange (R - 8#64 - BitVec.ofNat 64 S) (S + 8) p ↔
      R.toNat - 8 - S ≤ p.toNat ∧ p.toNat < R.toNat) := by
  have e1 : (R - BitVec.ofNat 64 (S + 8)).toNat = R.toNat - (S + 8) := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h1
  have e8 : (R - 8#64).toNat = R.toNat - 8 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  have e2 : (R - 8#64 - BitVec.ofNat 64 S).toNat = R.toNat - 8 - S := by
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
  refine ⟨?_, ?_, ?_⟩
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1]
    constructor <;> intro h <;> omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e2]
    constructor <;> intro h <;> omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e2]
    constructor <;> intro h <;> omega

variable [Host] {k : Nat} {c : HCtx} {o : Nat}

/-- **A frame byte** is data memory at the entry, not the runtime's, in no block of the
segment. -/
theorem frame_byte (H : HFrame c) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) :
    (c.m0.dmem.get? p).isSome ∧ ¬ c.σ.own p ∧ ¬ InRegions c.h.blocks p := by
  refine ⟨?_, H.frame.notOwned p ⟨_, List.mem_singleton_self _, hp⟩, fun ⟨r, hr, hin⟩ ↦ ?_⟩
  · have := H.frame.mapped _ hp
    rwa [base_off] at this
  · have hm : r ∈ c.regs := mem_segRegions hr
    exact not_inRange_of_apart' H.frame.noWrap (H.on.held.disj.1 r hm) (H.frame.seg r hm) hp hin

/-- A frame byte from its address's bounds. -/
theorem frame_of (H : HFrame c) {p : BitVec 64} (h1 : c.R.toNat - 8 ≤ p.toNat)
    (h2 : p.toNat < c.R.toNat - 8 + frameRegBytes) (h8 : 8 ≤ c.R.toNat) :
    InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  show InRange (c.R - 8#64) frameRegBytes p
  have hnw : NoWrap (c.R - 8#64) frameRegBytes := H.frame.noWrap
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8]
  exact ⟨h1, h2⟩

/-- What the cache insert may write outside the cut `cov`'s regions: the callees' outer memory or
memory unmapped at the entry. -/
def RcIns (E : Env) (c : HCtx) (a : BitVec 64) : Prop :=
  (Out c a ∨ Unm c.m0 a) ∧
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
      ∀ i < n, b + BitVec.ofNat 64 i ≠ a


/-- **A sub-range of the frame**, from `R + (j - 8)` (region 0's offset `j`), `n` bytes. -/
theorem frame_sub (H : HFrame c) {j n : Nat} (hj : 8 ≤ j) (hn : j + n ≤ frameRegBytes)
    (h0 : 0 < n) :
    NoWrap (c.R + BitVec.ofNat 64 (j - 8)) n ∧
      (c.R + BitVec.ofNat 64 (j - 8)).toNat = c.R.toNat - 8 + j ∧
      ∀ p, InRange (c.R + BitVec.ofNat 64 (j - 8)) n p →
        InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  have h8 : 8 ≤ c.R.toNat := by
    have := H.on.rt.1.1
    rw [H.rsp] at this
    omega
  have hnwF : NoWrap (c.R - 8#64) frameRegBytes := H.frame.noWrap
  unfold NoWrap at hnwF
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8] at hnwF
  have e : (c.R + BitVec.ofNat 64 (j - 8)).toNat = c.R.toNat - 8 + j := by
    rw [toNat_add_of_lt (by simp only [frameRegBytes] at hnwF hn; omega)]
    omega
  refine ⟨by unfold NoWrap; rw [e]; simp only [frameRegBytes] at hnwF hn; omega, e,
    fun p hp ↦ ?_⟩
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; simp only [frameRegBytes] at hnwF hn; omega),
    e] at hp
  exact frame_of H (by omega) (by omega) h8

/-- **A callee's stack inside the handler's**: a byte of the handler's callees' window (`S + 8`
bytes below `R` and the 8 at `R`) outside a callee's at `R - 8` (`S` bytes and its return slot)
is a frame byte. -/
theorem out_window (H : HFrame c) {m1 : MachineData} (hr1 : rspOf m1 = c.R - 8#64)
    {p : BitVec 64} (h1 : scratchRet c.m0 (c.S + 8) p) (h2 : ¬ scratchRet m1 c.S p) :
    (c.m0.dmem.get? p).isSome ∧ ¬ c.σ.own p ∧ ¬ InRegions c.h.blocks p := by
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  unfold scratchRet at h1 h2
  rw [H.rsp] at h1
  rw [hr1] at h2
  obtain ⟨w1, -, w3⟩ := window_iff (p := p) hT1 hT2
  rw [w1] at h1
  rw [w3] at h2
  exact frame_byte H (frame_of H (by omega) (by simp only [frameRegBytes]; omega) (by omega))

/-- **A callee's stack is the handler's to write.** -/
theorem scratch_W (H : HFrame c) {m1 : MachineData} (hr1 : rspOf m1 = c.R - 8#64)
    {p : BitVec 64} (h : scratch m1 c.S p) : c.W p := by
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  unfold scratch at h
  rw [hr1] at h
  obtain ⟨w1, w2, -⟩ := window_iff (p := p) hT1 hT2
  rw [w2] at h
  refine Or.inl ?_
  show scratchRet c.m0 (c.S + 8) p
  unfold scratchRet
  rw [H.rsp, w1]
  omega

/-- **A call's memory effect at the cut after it**: a byte the call changed is in the call's own
ranges `clim`, the callees' outer memory or unmapped at the entry; one in a region of the cut
before the call is neither (`At2.outer`, mapped at the entry), so such a byte is `RcIns`'s. -/
theorem rc_frame {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {Hh : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k c.m0 8 (Out c) Hh B P g st) (hborn : B.born = [])
    (hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome) {d1 d2 : MachineData}
    {clim : List (Nat × Nat × Nat)} {N : BitVec 64 → Prop}
    (chg : ∀ a, d2.dmem.get? a ≠ d1.dmem.get? a →
      InLim (B.envAt k g st.data) clim a ∨ Out c a ∨ Unm c.m0 a) :
    SameOutside d1.dmem d2.dmem
      (fun a ↦ InLim (B.envAt k g st.data) clim a ∨ RcIns (B.envAt k g st.data) c a ∨ N a) := by
  intro a ha
  by_contra hne
  rcases chg a hne with hL | hOU
  · exact ha (.inl hL)
  · by_cases hr : ∃ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g st.data).regions[r]? = some (b, n) ∧
        ∃ i < n, b + BitVec.ofNat 64 i = a
    · obtain ⟨r, b, n, hb, i, hi, rfl⟩ := hr
      have hnot := hA.outer r b n hb (fun h ↦ by rw [hborn] at h; cases h) i hi
      have hmap := hmap0 r b n hb i hi
      rcases hOU with h | h
      · exact hnot h
      · exact not_isNone_of_isSome hmap h
    · exact ha (.inr (.inl ⟨hOU, fun r b n hb i hi he ↦ hr ⟨r, b, n, hb, i, hi, he⟩⟩))

theorem RcIns.out {E : Env} {a : BitVec 64} (h : RcIns E c a) : Out c a ∨ Unm c.m0 a := by
  unfold RcIns at h
  exact h.1

theorem RcIns.apart {E : Env} {r : Nat} {b : BitVec 64} {n i : Nat}
    (hb : E.regions[r]? = some (b, n)) (hi : i < n) : ¬ RcIns E c (b + BitVec.ofNat 64 i) :=
  fun h ↦ by
    unfold RcIns at h
    exact h.2 r b n hb i hi rfl

omit [Host] in
/-- A byte of the cut's region `r` (base `b`, `sz` bytes) at offsets `[lo, hi)` is in the range
`(r, lo, hi)`. -/
theorem inLim_of {E : Env} {r lo hi sz : Nat} {b a : BitVec 64} (hb : E.regions[r]? = some (b, sz))
    (h1 : b.toNat + lo ≤ a.toNat) (h2 : a.toNat < b.toNat + hi) : InLim E [(r, lo, hi)] a :=
  ⟨(r, lo, hi), List.mem_singleton_self _, b, sz, hb, h1, h2⟩

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
