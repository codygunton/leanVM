module

public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop

/-!
# A bit or limb handler's loop (x86-64): leaving it at the next hint

A loop of `put` pieces (`PutKit.Loop`) leaves for the hint loop's next hint (250) from a leaf of a
piece's walk that writes nothing.

- `piece_end`: at a piece's cut, the handler's end over the piece's context;
- `leaf_next`: such a leaf, the handler's end at the piece's entry and the loop's step to it: the
  handler's `HandlerNext`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF FrIn Stepped rs regions_rs cut_rsp
  stepped_keep stepped_trans)
open ProverX64V3Clmul.Execute.SegWalk.PutEach (kept)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat}

/-- **The handler's end at a piece's cut** `A` over the frame and the segment (RSP `R`, R15 the
entry's), its dirty ranges in the handler's `fwRs`: over the piece's context. -/
theorem piece_end {X : PCtx} (H : HFrame X.d) {fwRs : List (Nat × Nat)} {A : Cut2}
    (hArs : A.rs = rs) (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    (hA15 : A.S.reg .r15 = some (.var 15)) (hD : DirtyIn A.dirty fwRs = true)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st) (hg : Gh X g) (hdf : st.data.df = false) :
    HandlerEnd X.d (PutEach.frameW X.d fwRs) kept st.data := by
  have hreg := regions_rs (k := k) (B := A) (rest := []) (by rw [hArs, List.append_nil]) (g := g)
    (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (A.envAt k g st.data).regions[0]? = some (X.d.R - 8#64, 2808) := by rw [hreg]; rfl
  have h1 : (A.envAt k g st.data).regions[1]? = some (X.d.sa, 272) := by rw [hreg]; rfl
  exact exit_endG H hA h0 hArsp
    (fun r hr ↦ by simp only [kept, List.mem_singleton] at hr; subst hr; exact hA15) hdf
    (fun _ hd hp ↦ dirty_fw H hD h0 h1 hd hp)

/-- **Leaving at the next hint**: the handler's end at `m` with the machine stepped there to `s1`,
a piece `X` over the context at `m` at its cut `A` (as `piece_end`) stepped to `s2`, then a leaf
that writes nothing and keeps RSP and R15: `HandlerNext` to `s2`. -/
theorem leaf_next {c : HCtx} (H : HFrame c) {fwRs : List (Nat × Nat)} {s1 : SegMem GPow}
    (hown : s1.seg.own = c.s.seg.own) {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}
    {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s1 tb'
      c.m0 m) (hE : HandlerEnd c (PutEach.frameW c fwRs) kept m) {X : PCtx}
    (hX : X.d = c.at σ' h' s1 tb' m) (HX : HFrame X.d) {fr : List (Nat × Nat)} (hfr : FrIn X fr)
    {A : Cut2} (hArs : A.rs = rs) (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    (hA15 : A.S.reg .r15 = some (.var 15)) (hD : DirtyIn A.dirty fwRs = true)
    {s2 : SegMem GPow} {Q : SegHdrs → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PF X fr s2 Q) g st) (hso : s2.seg.own = X.d.s.seg.own)
    {S : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hnil : writesWithin S [] = true) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (h15 : S.reg .r15 = some (.var 15)) :
    HandlerNext c (PutEach.frameW c fwRs) kept s2 st'.data := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hsame := Arith.Put.same_of_nil hA.wf hm hnil
  have hr : rspOf st.data = X.d.R :=
    cut_rsp (B := A) (rest := []) (by rw [hArs, List.append_nil]) hArsp hA hg
  have hE1 := piece_end HX hArs hArsp hA15 hD hA hg hdf
  have hst' : Stepped X fr s2 (fun _ ↦ True) st'.data :=
    stepped_keep HX hst hr (hm.kept_ro hA.wf) hsame hso fun _ _ ↦ trivial
  have hE2 : HandlerEnd X.d (PutEach.frameW X.d fwRs) kept st'.data :=
    { rsp := by
        show st'.data.regs.get64 .rsp = _
        rw [hm.regs .rsp _ hrsp]
        show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = X.d.R
        rw [(PutKit.base_rs (k := k) (B := A) (rest := []) (by rw [hArs, List.append_nil])).1,
          hg.base]
        exact BitVec.sub_add_cancel _ _
      saved := fun r hr' ↦ by
        simp only [kept, List.mem_singleton] at hr'
        subst hr'
        show st'.data.regs.get64 .r15 = _
        rw [hm.regs .r15 _ h15]
        exact hA.fixed.regs .r15
      df := hm.df.trans hdf
      keep := fun p hp hn ↦ (hsame p).trans (hE1.keep p hp hn) }
  rcases X with ⟨d, t, v, ex⟩
  dsimp only at hX hfr hst' hE2
  subst hX
  exact ⟨HandlerEnd.after hE (c' := c.at σ' h' s1 tb' m) rfl rfl
      (hE2 : HandlerEnd (c.at σ' h' s1 tb' m) (PutEach.frameW c fwRs) kept st'.data),
    stepped_trans H hown hs hE.rsp ⟨_, t, v, ex⟩ rfl hfr hst'⟩

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
