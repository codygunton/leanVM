module

public import ProverX64V3Clmul.Execute.WalkMem.MemCall
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held
public import ProverX64V3Clmul.Execute.WalkMem.ErrCopy

/-!
# `walk::<Mem>`'s handlers: the loop's state after `ExecError::new` (x86-64)

A handler that fails calls `ExecError::new(out, program, pc, &fault)` with `out` and the fault in
its frame. The call leaves the `Mem`: `MemCallPost.of_keep` states its postcondition
(`ErrNewPost`) as a call on the `Mem` that writes only `out`, and `On.of_memCall` puts the loop's
state back together. `On.of_errNew`: from the loop's state at `m0`, spills and the call, the loop
holds the state with the runtime's new state and `TABLE`'s, a `Step` handing out the error's
blocks, and the error at `out`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverAsm.Model.Hints (babyTable)
open ProverX64V3Clmul.Execute.SegWalk (ErrNewPost NewErrAt errBytes u32Arg)

@[expose] public section

variable [Host] {c : Ctx} {s : LS} {L : Nat}

/-- **The loop after `ExecError::new`**: from the loop's state `s` at `m0`, the handler spills
frame bytes and the hint name (`W0`, off what `Held` reads and the fixed locals) and calls
`ExecError::new` (RSP `R - 8`) into `out`, frame bytes off what `Held` reads and the fixed locals;
it returns in `ErrNewPost`, RSP back at `R`. Then the loop holds the state with the callee's
runtime and `TABLE`, a `Step` from `m0` handing out the error's blocks `eb`, and the error at
`out` owns them. -/
theorem On.of_errNew {m0 m m' : MachineData} (h : On c s L m0)
    (hrsp : rspOf m = c.R - 8#64) (hdf : m.df = false) (hk0 : Kept m0.dmem m.dmem)
    {W0 : BitVec 64 → Prop} (hs0 : SameOutside m0.dmem m.dmem W0)
    (hW0 : ∀ p, W0 p → (InRange (c.R - 8#64) frameBytes p ∨ InRange c.hintName.1 c.hintName.2 p) ∧
      ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    (hout : ∀ p, InRange (reg m .rdi) errBytes p →
      InRange (c.R - 8#64) frameBytes p ∧ ¬ HeldReads c s p ∧ ¬ slotBytes c p)
    {f : Nat → Option UInt8} (hpost : ErrNewPost c.rt c.S s.σ f m m')
    (hrsp' : rspOf m' = c.R) (hbaby : BabyBlocksPos) :
    ∃ (σ' : RtState) (tb' : Option GPowHdr) (eb : List Region),
      On c { s with σ := σ', tb := tb' } L m' ∧ Step c s { s with σ := σ', tb := tb' } eb m0 m' ∧
      NewErrAt m'.dmem (reg m .rdi) f (u32Arg m .rdx) eb := by
  obtain ⟨hdf', σ', eb, hrp, hno, hnew, hswap, hhand⟩ := hpost
  have P := h.memCallPre hrsp hdf hk0 hs0 fun p hp ↦ ⟨(hW0 p hp).1, (hW0 p hp).2.1⟩
  have H1 : Held c s m.dmem := h.held.of_agree hk0 fun p hp ↦ hs0 p fun hw ↦ (hW0 p hw).2.1 hp
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  have hFr : c.frameReg ∈ s.regions c := by rw [regions_cons]; exact List.mem_cons_self
  -- `out` is in the frame: off the `Mem`'s footprint and `TABLE`'s memory.
  have hfoot : ∀ p, InRange (reg m .rdi) errBytes p →
      ¬ memFoot c.ma s.hm s.mem p ∧ ¬ TableMem s.tb p := by
    intro p hp
    have hf := (hout p hp).1
    refine ⟨?_, ?_⟩
    · rintro (⟨r, hr, hpr⟩ | ⟨h0, hpc⟩)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact not_inRange_of_apart
            (h.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide)
              rfl rfl) hnwF (h.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])) hf hpr
        · exact H1.frame_not_block hf ⟨r, LS.mem_blocks.1 hr, hpr⟩
      · have hmask : WordAt m.dmem (c.ma + 704#64) 8 0 := by
          have e : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have hm := H1.mem.mem.links.hdr.mask
          rwa [e, h0] at hm
        have hE := H1.empty.1 _ H1.mem.mem.links.hdr.ptr hmask
        exact not_inRange_of_apart (hE.2.2.2.2 _ hFr) hE.1 hnwF hpc hf
    · rintro (hT | ⟨x, hx, b, hb, hpb⟩)
      · exact not_inRange_of_apart (H1.offTable _ hFr).1 hnwF H1.table.2.1 hf hT
      · have ht := H1.table
        unfold Hints.DlogTableAt at ht
        rw [hx] at ht
        exact not_inRange_of_apart ((H1.offTable _ hFr).2 x hx b hb) hnwF
          (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb)) hf hpb
  have hmc := MemCallPost.of_keep P (out := reg m .rdi) (n := errBytes) (eb := eb)
    (ret := fun hm' m' ↦ hm' = s.hm ∧ NewErrAt m'.dmem (reg m .rdi) f (u32Arg m .rdx) eb) hfoot
    (KeccakGkr.Frame.of_post hrp) hrp.1 hdf' hno hswap hhand ⟨rfl, hnew⟩
  obtain ⟨σ'', hm', tb', hon, hstep, rfl, hE⟩ :=
    h.of_memCall hrsp hk0 hs0 hW0 hmc (fun p hp ↦ hout p hp) hrsp' hbaby
  exact ⟨σ'', tb', eb, hon, hstep, hE⟩

end

end ProverX64V3Clmul.Execute.WalkMem
