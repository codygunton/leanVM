module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNextSpec
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.SegWalk.Handler
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): `next`'s precondition from the loop

The placed write calls the adapter's `next` (`Callee.ShuntNextSpec`) with its iterator in the
frame (at `1968(%rsp)` for the first call, at `1680(%rsp)` in the loop): the program's pointer
`&72(%rsp)` (the program at `72`, the pc at `80`), the base's `&1484(%rsp)`, `start` and `end`
(`u32`s at `16` and `20`), the residual `&464(%rsp)`. `On.shuntNextPre`: from the loop's state,
the spills and the call (RSP `R - 8`), with those words in memory, `ShuntNextPre`. The sites and
the strings are as for `ExecError::new` (`On.errNewPre`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le)
open ProverX64V3Clmul.Execute.WalkMem.E5.Pre (slot_off)
open ProverX64V3Clmul.Execute.WalkMem.Callee (ShuntNextPre)

@[expose] public section

variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **`next`'s precondition from the loop** (see the module's docstring): the loop's state `s` at
`m0`, the handler's spills (`W0`, off what `Held` reads), the call at RSP `R - 8` with RDI the
iterator at `it(%rsp)` (apart from the words it points to), its fields and those words in memory. -/
theorem On.shuntNextPre {m0 m : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ c.memScratch p) ∧
      ¬ HeldReads c s p)
    {it : Nat} (hit : it + 40 ≤ frameBytes) (h72 : it + 32 ≤ 72 ∨ 84 ≤ it)
    (h1484 : it + 32 ≤ 1484 ∨ 1488 ≤ it) (h464 : it + 20 ≤ 464 ∨ 568 ≤ it + 16)
    (hrdi : reg m .rdi = c.slot it) {pc base j n : Nat}
    (hw0 : WordAt m.dmem (c.slot it) 8 (c.slot 72).toNat)
    (hw8 : WordAt m.dmem (c.slot (it + 8)) 8 (c.slot 1484).toNat)
    (hwj : WordAt m.dmem (c.slot (it + 16)) 4 j) (hwn : WordAt m.dmem (c.slot (it + 20)) 4 n)
    (hw24 : WordAt m.dmem (c.slot (it + 24)) 8 (c.slot 464).toNat)
    (hprog : WordAt m.dmem (c.slot 72) 8 c.ph.program.toNat)
    (hpc : WordAt m.dmem (c.slot 80) 4 pc) (hbase : WordAt m.dmem (c.slot 1484) 4 base)
    (hres : WordAt m.dmem (c.slot 464) 8 (2 ^ 64 - 1)) :
    ShuntNextPre c.rt c.S s.σ (c.slot 72) (c.slot 1484) (c.slot 464) c.ph.program pc base j n
      m := by
  have P := h.memCallPre hrsp hdf hk0 hs0 hW0
  have H1 : Held c s m.dmem := h.held.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ (hW0 p hw).2 hp
  have hnw := h.frame_noWrap
  obtain ⟨hS, hR⟩ := h.stackN
  have hF : frameBytes = 2696 := rfl
  have hE : SegWalk.errBytes = 104 := rfl
  have hR8 : (c.R - 8#64).toNat = c.R.toNat - 8 := toNat_sub_of_le (S := 8) (by omega)
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have hstk : (rspOf m - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
    rw [hrsp, toNat_sub_of_le (by rw [hR8]; omega), hR8]
  have e : rspOf m - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; abel
  have hoff : ∀ k : Nat, c.slot it + BitVec.ofNat 64 k = c.slot (it + k) := slot_off c it
  have t1968 := slot_toNat hnw (o := it) (by omega)
  have t1984 := slot_toNat hnw (o := it + 16) (by omega)
  have t72 := slot_toNat hnw (o := 72) (by omega)
  have t1484 := slot_toNat hnw (o := 1484) (by omega)
  have t464 := slot_toNat hnw (o := 464) (by omega)
  have hnw' := hnw
  unfold NoWrap at hnw'
  -- The sites' bytes are the plan's reads: none of the runtime's, off the callee's stack.
  have hsites : SegWalk.SitesAt m.dmem c.ph.program := c.K.shared_sites _ _ _ _ _ H1.shared
  have hsoff : SegWalk.SitesOff s.σ m c.S c.ph.program := fun q hq ↦ by
    obtain ⟨hno, -, -, hst⟩ := H1.readsOk q (c.K.shared_sitesReads _ _ _ _ _ H1.shared q hq)
    refine ⟨hno, fun hs ↦ hst (inRange_mono (n := c.S + 8) (by omega) ?_)⟩
    unfold scratchRet at hs
    rwa [e] at hs
  unfold ShuntNextPre
  rw [hrdi]
  refine ⟨P.rt, hdf, P.align, hw0,
    by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hoff]; exact hw8,
    by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hoff]; exact hwj,
    by rw [show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, hoff]; exact hwn,
    by rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, hoff]; exact hw24, hprog,
    by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, slot_off]; exact hpc, hbase, hres,
    ?_, h.slotOut hrsp hk0 (o := 464) (n := SegWalk.errBytes) (by omega) (by decide), ?_,
    fun d' hd' ↦ SegWalk.SitesAt.of_foot hsites fun q hq ↦ hd' q (hsoff q hq).2, hsoff,
    H1.errConstsAt hrsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hoff]
    exact h.slotOut hrsp hk0 (o := it + 16) (n := 4) (by omega) (by decide)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hoff]
    unfold Apart; rw [t1984, t464]; omega
  · unfold NoWrap; rw [t1968]; omega
  · unfold Apart; rw [t1968, hstk]; omega
  · unfold NoWrap; rw [t72]; omega
  · unfold Apart; rw [t72, hstk]; omega
  · unfold Apart; rw [t1968, t72]; omega
  · unfold NoWrap; rw [t1484]; omega
  · unfold Apart; rw [t1484, hstk]; omega
  · unfold Apart; rw [t1968, t1484]; omega
  · -- `start`'s bytes are frame bytes, none of the plan's reads.
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hoff]
    intro q hq hin
    have hr := c.K.shared_sitesReads _ _ _ _ _ H1.shared q hq
    refine H1.reads q ⟨c.frameReg, hFr, ?_⟩ hr
    have := slot_range hnw (o := it + 16) (n := 4) (by omega) (by decide) hin
    show InRange (c.R - 8#64) frameBytes q
    rw [Runtime.inRange_iff hnw']
    omega
  · -- The strings are apart from the frame.
    intro r hr
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hoff]
    have hap := (H1.errConsts.2 r hr).2.2.1 c.frameReg hFr
    unfold Apart at hap ⊢
    rw [t1984]
    have : (c.frameReg).1.toNat = (c.R - 8#64).toNat := rfl
    have : (c.frameReg).2 = frameBytes := rfl
    omega

end

#guard_axioms On.shuntNextPre

end ProverX64V3Clmul.Execute.WalkMem
