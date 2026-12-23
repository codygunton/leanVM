module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Seg
import Mathlib.Tactic.IntervalCases

/-!
# An opcode handler's row piece (x86-64): its entry at a cut

A piece's entry cut is `mkCut D i [] regs ws`: the frame, the segment and `malloc`'s GOT slot,
`baseWords` and the piece's own words `ws`, its registers `regs`. At the piece's entry `r.m`, with
the ghosts `r.gE x`, `entry_at` gives `RC.At` from the piece's registers and words alone:

- `wf_rs0`: the three regions mapped and apart;
- `baseWords_known`: `baseWords`' bytes at the piece's entry (`RC.Pre`'s words, `got_facts`);
- `entry_at`;
- `Seg.hf`: a cut's machine is a handler's frame (`FrameAddress`'s lemmas apply at a cut).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **A cut over the three base regions is well formed** where they are mapped. -/
theorem wf_rs0 (P : r.Pre) {B : Cut2} (hrs : B.rs = rs0 ++ []) {g : Nat → BitVec 64} (hg : r.Gh g)
    {d : MachineData} (hmF : Mapped d.dmem (r.c.R - 8#64) 2808) (hmS : Mapped d.dmem r.c.sa 272)
    (hmG : Mapped d.dmem (gotAddr "malloc") 8) : (B.envAt k g d).WFRo := by
  have hreg := regions_gh (k := k) hrs hg (d := d)
  obtain ⟨-, hgnw, hFG, hSG, -⟩ := got_facts P
  have hFS : Apart (r.c.R - 8#64) 2808 r.c.sa 272 := P.fr.seg _ List.mem_cons_self
  refine Env.wf_of_ro (by
    rw [hreg]
    exact ⟨⟨hmF, P.fr.noWrap⟩, ⟨hmS, P.on.held.disj.1 _ List.mem_cons_self⟩, ⟨hmG, hgnw⟩,
      trivial⟩) ?_
  intro i j b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hi : i < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hj : j < 3 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases i <;> interval_cases j <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne | exact hFS | exact hFS.symm | exact hFG | exact hFG.symm
    | exact hSG | exact hSG.symm

/-- **`baseWords`' bytes at the piece's entry.** -/
theorem baseWords_known (P : r.Pre) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = rs0 ++ more) {g : Nat → BitVec 64} (hg : r.Gh g) :
    ∀ w ∈ baseWords, ∀ i < w.n, r.m.dmem.get? ((B.envAt k g r.m).base w.r +
      BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (B.envAt k g r.m)) i) := by
  obtain ⟨b0, b1, b2⟩ := base_gh (k := k) hrs hg (d := r.m)
  obtain ⟨hgw, -⟩ := got_facts P
  intro w hw i hi
  simp only [baseWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
  · rw [b0]
    refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.segW)) ?_ i hi
    show ((B.envAt k g r.m).base 1 + BitVec.ofInt 64 0).toNat = _
    rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  · rw [b0]
    refine known_of_wordAt (FrameAddress.frameW P.pendW) ?_ i hi
    show ((B.envAt k g r.m).base 1 + BitVec.ofInt 64 48).toNat = _
    rw [b1]; rfl
  · rw [b0]
    refine known_of_wordAt (FrameAddress.frameW P.fixW) ?_ i hi
    show ((B.envAt k g r.m).base 1 + BitVec.ofInt 64 24).toNat = _
    rw [b1]; rfl
  · rw [b2]
    exact known_of_wordAt (off := 0) (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hgw) rfl i hi
  · rw [b0]
    exact known_of_wordAt (FrameAddress.frameW P.pcW)
      (by show (g 33).toNat = _; rw [hg.pc]
          exact toNat_ofNat_of_wordAt P.pcW (by decide)) i hi

/-- **The piece's entry is at its entry cut** `mkCut D i [] regs ws`, the ghosts `r.gE x`: from
its registers `regs` and words `ws` at the entry, and its facts `Q`. -/
theorem entry_at (P : r.Pre) {D : List (Nat × Nat × Nat)} {i : Nat} {regs : List (Reg64 × Sym)}
    {ws : List Write} {ret : Nat} (x : Nat → BitVec 64)
    (hregs : ∀ p ∈ regs, r.m.regs.get64 p.1 =
      p.2.eval ((mkCut D i [] regs ws (ret := ret)).envAt k (r.gE x) r.m))
    (hws : ∀ w ∈ ws, ∀ j < w.n,
      r.m.dmem.get? (((mkCut D i [] regs ws (ret := ret)).envAt k (r.gE x) r.m).base w.r +
        BitVec.ofNat 64 (w.off + j)) =
      some (Sym.byteOf (w.v.eval ((mkCut D i [] regs ws (ret := ret)).envAt k (r.gE x) r.m)) j))
    {Q : (Nat → BitVec 64) → MachineData → Prop} (hQ : Q (r.gE x) r.m) :
    r.At k (mkCut D i [] regs ws (ret := ret)) Q (r.gE x) ⟨r.m, Host.addrOf (k + i)⟩ := by
  set B := mkCut D i [] regs ws (ret := ret) with hB
  have hg := gE_gh P x
  have hfx : Fixed r.m 8 (r.gE x) := gE_fixed x
  have hrs : B.rs = rs0 ++ [] := rfl
  obtain ⟨b0, -, b2⟩ := base_gh (k := k) hrs hg (d := r.m)
  refine ⟨rfl, hfx, wf_rs0 P hrs hg P.fr.mapped (P.on.held.mapped _ List.mem_cons_self)
    (got_facts P).1.1, ?_, fun _ h ↦ h, fun _ _ ↦ rfl, ?_, ?_, ⟨hg, P.mid.df, hQ⟩⟩
  · refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ ?_)
      (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    · simp only [hB, mkCut, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false] at hp
      rcases hp with rfl | hp | rfl
      · show rspOf r.m = (B.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
        rw [b0, P.mid.rsp]; exact (BitVec.sub_add_cancel _ _).symm
      · exact hregs p hp
      · exact (hfx.regs .r15).symm
    · simp only [hB, mkCut, List.mem_append] at hw
      rcases hw with hw | hw
      · exact baseWords_known P hrs hg w hw j hj
      · exact hws w hw j hj
    · simp only [hB, mkCut, List.mem_singleton] at hp
      subst hp
      exact b2
  · intro j b n hr _
    have hreg := regions_gh (k := k) hrs hg (d := r.m)
    have hr' : (B.envAt k (r.gE x) r.m).regions[j]? = some (b, n) := hr
    rw [hreg] at hr'
    have hj3 : j < 3 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases j <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame P
    · exact out_seg P
    · exact (got_facts P).2.2.2.2
  · intro j hj
    simp [hB, mkCut] at hj

/-- **A cut's machine is a handler's frame**: the context `pctx` at the cut, RSP `R`. -/
theorem Seg.hf (P : r.Pre) {σc : RtState} {hc : SegHdrs} {sc : ProverAsm.Model.Segments.SegMem
    ProverAsm.Model.Hints.GPow} {tbc : Option GPowHdr} {d : MachineData} (hS : r.Seg σc hc sc tbc d)
    (hr : rspOf d = r.c.R) (hdf : d.df = false) : HFrame (pctx r.c σc hc sc tbc d) where
  rsp := hr
  on := Seg.on P hS hr hdf
  align := P.align
  frame := (Seg.frameOk P hS).1
  lookupsOff := (Seg.frameOk P hS).2
  ownPaged := ownPaged_of_own P.op.ownPaged (hS.own.trans P.own)

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
