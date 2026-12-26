module

public import ProverX64V3Clmul.Execute.SegRun.Launch.Site
public import ProverX64V3Clmul.Execute.SegRun.Top.Safe

/-!
# `segments::run` part (c): the kit's frame at the segments' dispatch (x86-64)

`launch_pool` runs the kit's dispatch in `segments::run`'s own frame. `LaunchFrame` is what it asks
of the kit's context: its base, and its stack within the call's. The kit's frame ends with the return address (`2464`
bytes from `R - 16`), so its stack is the call's scratch stack and those 8 bytes (`scratchRet`): the scratch stack alone
(`scratch`) does not hold it.

- `LaunchFrame.ret_word`: a byte of the kit's stack off the scratch stack is the return address's, which no dispatch
  writes.
- `segCtx`: the context at `Launch`, and that it has these facts: `segCtx_frameOk`, `segCtx_frame`, and
  `segCtx_blocks_off`, the call's blocks and `TABLE`'s memory off its stack (the stack's half of `launch_pool`'s `hBf`).
  With the last example's numbers the frame's hypotheses hold together.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Hints

@[expose] public section

/-- Entry `i` of the workers' array is in the array. -/
theorem inRange_entry {wp q : BitVec 64} {T i : Nat} (hi : i < T)
    (h : InRange (wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q) : InRange wp (workerBytes * T) q := by
  obtain ⟨hj, he⟩ := ProverX64V3Clmul.Execute.SegRun.Top.eq_add_of_inRange h
  generalize (q - (wp + BitVec.ofNat 64 (workerBytes * i))).toNat = j at hj he
  have e : q - wp = BitVec.ofNat 64 (workerBytes * i + j) := by
    rw [← he, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  show (q - wp).toNat < workerBytes * T
  rw [e, BitVec.toNat_ofNat]
  have h1 := Nat.mod_le (workerBytes * i + j) (2 ^ 64)
  have h2 := Nat.mul_le_mul_left workerBytes hi
  rw [Nat.mul_succ] at h2
  omega

/-- **The kit's context `dc` in `segments::run`'s frame**: its frame from `R - 16`, its stack the call's scratch stack
and return address. -/
structure LaunchFrame [Kraken.Labels] (c : Ctx) (dc : DispCtx) : Prop where
  base : dc.base = c.R - 16#64
  stk : ∀ q, segK.Stk dc q → scratchRet c.m0 (c.S + segRunFrame) q

/-- **The kit's context of the segments' dispatch**, for the dispatcher's words `X`: the frame from `R - 16`, the
callees' `S + walkFrame` bytes below `R - 8`. -/
def segCtx [Host] (c : Ctx) (X : DispPool) : DispCtx :=
  ⟨c.rt, X, c.R - 16#64, c.sb, c.S + WalkMem.walkFrame⟩

end

public section

/-- **The kit's stack off the scratch stack is the return address**, at `R + 2440`. -/
theorem LaunchFrame.ret_word [Kraken.Labels] {c : Ctx} {dc : DispCtx} (h : LaunchFrame c dc) {q : BitVec 64}
    (hq : segK.Stk dc q) (hn : ¬ scratch c.m0 (c.S + segRunFrame) q) :
    ∃ j < 8, q = c.R + BitVec.ofNat 64 (2440 + j) := by
  obtain ⟨n, hn8, rfl⟩ := DispKit.eq_add_of_inRange (h.stk q hq)
  have hN : c.S + segRunFrame ≤ n := Nat.le_of_not_lt fun hlt ↦ hn (DispKit.inRange_of_lt _ hlt)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  refine ⟨j, by omega, ?_⟩
  have e1 : rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame) + BitVec.ofNat 64 (c.S + segRunFrame + j) =
      rspOf c.m0 + BitVec.ofNat 64 j := by
    rw [← DispKit.add_add_ofNat, BitVec.sub_add_cancel]
  have e2 : c.R + BitVec.ofNat 64 (2440 + j) = rspOf c.m0 + BitVec.ofNat 64 j := by
    rw [← DispKit.add_add_ofNat]
    show rspOf c.m0 - 2440#64 + 2440#64 + _ = _
    rw [BitVec.sub_add_cancel]
  exact e1.trans e2.symm

private theorem sub_nat' (x : BitVec 64) {n : Nat} (h : n ≤ x.toNat) :
    (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

variable [Host]

/-- The kit's stack at `Launch` is the call's: the entry's scratch stack and return address. -/
theorem segCtx_stk (c : Ctx) (X : DispPool) (q : BitVec 64) :
    segK.Stk (segCtx c X) q ↔ scratchRet c.m0 (c.S + segRunFrame) q := by
  have e : c.S + WalkMem.walkFrame - 8 + 2464 = c.S + segRunFrame + 8 := by
    have h1 := segRunFrame_eq
    have h2 : 8 ≤ WalkMem.walkFrame := by decide
    omega
  show InRange c.sb (c.S + WalkMem.walkFrame - 8 + 2464) q ↔ InRange c.sb (c.S + segRunFrame + 8) q
  rw [e]

/-- **`segCtx` is in `segments::run`'s frame.** -/
theorem segCtx_frame (c : Ctx) (X : DispPool) : LaunchFrame c (segCtx c X) :=
  ⟨rfl, fun q hq ↦ (segCtx_stk c X q).mp hq⟩

/-- **The frame's numbers** (`FrameOk`) for `segCtx`, from the entry's RSP: the call's stack below it, the return
address below `2 ^ 64`, `8` modulo `16`. -/
theorem segCtx_frameOk (c : Ctx) (X : DispPool) (h1 : c.S + segRunFrame ≤ (rspOf c.m0).toNat)
    (h2 : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64) (h3 : (rspOf c.m0).toNat % 16 = 8) : FrameOk segK (segCtx c X) := by
  have hF := segRunFrame_eq
  have hW : 8 ≤ WalkMem.walkFrame := by decide
  have hsb : c.sb.toNat = (rspOf c.m0).toNat - (c.S + segRunFrame) := sub_nat' _ h1
  have hR : c.R.toNat = (rspOf c.m0).toNat - 2440 := sub_nat' (rspOf c.m0) (n := 2440) (by omega)
  have hbase : (c.R - 16#64).toNat = c.R.toNat - 16 := sub_nat' c.R (n := 16) (by omega)
  exact
    { S8 := by
        show 8 ≤ c.S + WalkMem.walkFrame
        omega
      lo := by
        show c.sb.toNat + (c.S + WalkMem.walkFrame - 8) = (c.R - 16#64).toNat
        omega
      top := by
        show (c.R - 16#64).toNat + 2464 ≤ 2 ^ 64
        omega
      f16 := by decide
      al := by
        show (c.R - 16#64).toNat % 16 = 0
        omega }

/-- **The call's blocks and `TABLE`'s memory are off the kit's stack**: the stack's half of `launch_pool`'s `hBf`. -/
theorem segCtx_blocks_off {c : Ctx} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) (henv : RunEnv c σ tb d) (X : DispPool) {q : BitVec 64}
    (hq : InRegions lv q ∨ TableMem tb q) : ¬ segK.Stk (segCtx c X) q := fun hs ↦ by
  have hs' := (segCtx_stk c X q).mp hs
  rcases hq with ⟨r, hr, hin⟩ | hq
  · exact (h.live_safe (h.live_of_lv hr) hin).2 hs'
  · exact henv.table_off h hq hs'

/-- **The frame's hypotheses hold together** on a concrete stack: RSP `2 ^ 47 - 4104` at the entry, `4096` bytes for
the callees. -/
example (c : Ctx) (X : DispPool) (hS : c.S = 4096) (hr : rspOf c.m0 = 140737488351224#64) :
    FrameOk segK (segCtx c X) ∧ LaunchFrame c (segCtx c X) ∧ (segCtx c X).rt = c.rt :=
  ⟨segCtx_frameOk c X (by rw [hS, hr]; decide) (by rw [hr]; decide) (by rw [hr]; decide), segCtx_frame c X, rfl⟩

end

#guard_axioms LaunchFrame.ret_word
#guard_axioms segCtx_frameOk
#guard_axioms segCtx_blocks_off

end ProverX64V3Clmul.Execute.SegRun.Launch
