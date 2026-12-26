module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.Calls

/-!
# `Mem::spread` (x86-64): the walks' further regions

The regions the walks add after the frame, the `Mem` and `v` (`senv`'s `rs`), each `Off` (mapped,
not wrapping, apart from the frame and the `Mem`) during the run:

- `SInv.off_out`: the result (`out`, `104` bytes);
- `SInv.off_got`: a runtime function's GOT slot;
- `SInv.off_held`: a block held, of the `Mem` or of `spread`'s own.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Spread

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome scratchRet_iff
  toNat_sub_of_le toNat_add_of_lt)
open ProverX64V3Clmul.Execute.SegWalk (base_off handed_byte inRange_of_lt errBytes)

public section

variable [Kraken.Labels] {c : SCtx} {s : St} {tmp : List Region} {m : MachineData}

/-- A byte of the frame is one of the call's stack. -/
theorem SCtx.Pre.frame_in (hP : c.Pre) {q : BitVec 64} (hq : InRange c.F frameBytes q) :
    scratchRet c.m0 c.T q := by
  have hT := hP.1.rt.1.1
  have htop := hP.1.rt.1.2.1
  have hF := hP.F_toNat
  have e : c.T = c.S + 352 := rfl
  have hnw : c.F.toNat + 360 ≤ 2 ^ 64 := hP.base.frameNw
  rw [Sym.inRange_iff hnw] at hq
  rw [scratchRet_iff hT htop]
  omega

/-- **Apart from the frame**: a range of which no byte is the call's stack. -/
theorem SCtx.Pre.apart_frame (hP : c.Pre) {a : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, ¬ scratchRet c.m0 c.T (a + BitVec.ofNat 64 i)) : Apart c.F frameBytes a n :=
  apart_of_notIn (by decide) hn hP.base.frameNw fun i hi hin ↦ h i hi (hP.frame_in hin)

/-- **Apart from the frame**: a range apart from the call's stack. -/
theorem SCtx.Pre.apart_frame' (hP : c.Pre) {a : BitVec 64} {n : Nat} (hn : 0 < n) (hnw : NoWrap a n)
    (h : Apart a n (rspOf c.m0 - BitVec.ofNat 64 c.T) (c.T + 8)) : Apart c.F frameBytes a n :=
  hP.apart_frame hn fun _ hi hs ↦ not_inRange_of_apart' hnw (Calib.frame_noWrap hP.1.rt.1) h
    (inRange_of_lt _ hi) hs

/-- No byte of the result is one a run hands out. -/
theorem SCtx.Pre.out_ext (hP : c.Pre) : ∀ i < errBytes, ¬ c.Src (c.out + BitVec.ofNat 64 i) := by
  obtain ⟨hom, honw, hoown, -, -⟩ := hP.2.1
  exact hP.notSrc honw hom
    (fun i hi ho ↦ hoown _ ⟨_, List.mem_singleton_self _, inRange_of_lt _ hi⟩ ho)
    (fun r hr ↦ (hP.2.2.2.1 r (List.mem_cons_of_mem _ hr)).1)

/-- **The result** is a further region. -/
theorem SInv.off_out (h : SInv c s tmp m) (hP : c.Pre) : Off c.F c.ma m.dmem c.out errBytes := by
  obtain ⟨hom, honw, -, -, hoap⟩ := hP.2.1
  exact ⟨fun i hi ↦ h.step.frame.1 _ (hom i hi), honw,
    hP.apart_frame' (by decide) honw hoap, apart_symm (hP.2.2.2.1 _ List.mem_cons_self).1⟩

/-- **A GOT slot of the runtime** is a further region. -/
theorem SInv.off_got (h : SInv c s tmp m) (hP : c.Pre) {l : Label} (hl : l ∈ runtimeSyms) :
    Off c.F c.ma m.dmem (gotAddr l) 8 := by
  obtain ⟨hw, hnw, -⟩ := (h.step.frame.2.2.2.2.2).1.1 l hl
  refine ⟨hw.1, hnw, hP.apart_frame (by decide) fun i hi ↦ hP.1.rt.2.2.2.2.2 l hl i hi, ?_⟩
  exact apart_of_notIn (by decide) (by decide) (hP.1.held.disj.1 _ List.mem_cons_self)
    fun i hi hin ↦ hP.1.held.got _ List.mem_cons_self l hl i hi hin

/-- A block held is apart from the frame and the `Mem`, mapped, not wrapping. -/
theorem SInv.off_held (h : SInv c s tmp m) (hP : c.Pre) {b : Region}
    (hb : b ∈ s.hm.blocks s.x ++ tmp) : Off c.F c.ma m.dmem b.1 b.2 := by
  have hB := h.bheld
  obtain ⟨-, hmap, hnw⟩ := hB.live b hb
  have hpos := hB.pos b hb
  refine ⟨hmap, hnw, hP.apart_frame hpos fun i hi hs ↦
    src_not_stack hs (h.src hP hb (inRange_of_lt _ hi)), ?_⟩
  rcases List.mem_append.mp hb with hb' | hb'
  · exact List.rel_of_pairwise_cons h.held.disj.2 hb'
  · exact apart_symm ((h.tmpLive b hb').2.2 _ List.mem_cons_self)

end

end ProverX64V3Clmul.Execute.WalkMem.Spread
