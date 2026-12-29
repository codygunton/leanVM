module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.PowLeaves
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Cert
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Event

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), the write under a run: the cuts' regions

The write's cuts are within the bytes of the run `E`: `cutW` (the g-power table and the lookup, read only, beside the frame and the segment), `cutCov` (also the stride
and the first power, read only), `cutEV` (the new event's place).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Write

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF EV Shape)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {E : RunCfg} {k : Nat} {W : WCtx}

/-- **A cut over `rsW` and the read-only regions `rest`** is within the run's bytes. -/
theorem cut_roW (hR : E.Ok) (hI : HIn E (pctx W)) {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rsW ++ rest) (hro : B.ro = [2, 3, 4, 5]) (hl : rest.length ≤ 2)
    {g : Nat → BitVec 64} (hg : Gh (px W) g) (d : DataMem) (hm : ∀ q ∈ rest, ∀ i < q.2, E.Rd d (g q.1 + BitVec.ofNat 64 i)) : B.In (E.Rd d) (E.Wr d) g := by
  refine PutKit.cut_in (X := px W) (rest := (50, 648) :: (51, 16) :: rest) hR hI (by rw [hrs]; rfl) hg fun j q hq i hi ↦ ⟨?_, fun h ↦ absurd ?_ h⟩
  · rcases List.mem_cons.1 (List.mem_of_getElem? hq) with rfl | hq
    · dsimp only at hi ⊢
      rw [(wgh hg).ga]
      exact hI.ga d _ (inRange_at _ hi)
    rcases List.mem_cons.1 hq with rfl | hq
    · dsimp only at hi ⊢
      rw [(wgh hg).lk]
      exact hI.consts d _ (.inl ⟨spillLabel, spill_mem, inRange_at _ hi⟩)
    · exact hm q hq i hi
  · have := (List.getElem?_eq_some_iff.1 hq).1
    simp only [List.length_cons] at this
    rw [hro]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- A cut over the frame, the segment, the table and the lookup. -/
theorem cutW (hR : E.Ok) (hI : HIn E (pctx W)) {B : Cut2} (hrs : B.rs = rsW) (hro : B.ro = [2, 3, 4, 5]) {g : Nat → BitVec 64} (hg : Gh (px W) g) (d : DataMem) :
    B.In (E.Rd d) (E.Wr d) g := cut_roW hR hI (rest := []) (by rw [hrs, List.append_nil]) hro (by decide) hg d fun _ h ↦ nomatch h

/-- **A product's cut**: also the stride, in the strides' block, and the first power, in the table. -/
theorem cutCov (hR : E.Ok) (hI : HIn E (pctx W)) (H : WPre W) {B : Cut2} (hrs : B.rs = rsCov) (hro : B.ro = [2, 3, 4, 5]) {g : Nat → BitVec 64} (hg : Gh (px W) g)
    {j : Nat} (hj : W.s.mem.g.covers j = true) (h59 : g 59 = strideA W j) (h60 : g 60 = firstA W j) (d : DataMem) : B.In (E.Rd d) (E.Wr d) g := by
  have hj := (FrameAddress.covers_iff _ _).1 hj
  refine cut_roW hR hI (rest := [(59, 8), (60, 8)]) hrs hro (by decide) hg d fun q hq i hi ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> dsimp only at hi ⊢
  · rw [h59, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hcap : W.s.mem.g.strides.size ≤ W.c.gh.cap.toNat := H.on.held.gpow.1.2.2.2
    exact hI.gblocks d _ ⟨(W.c.gh.strides, 8 * W.c.gh.cap.toNat), List.mem_cons_self, inRange_at _ (by omega)⟩
  · rw [h60, BitVec.add_assoc, ← BitVec.ofNat_add]
    have := Nat.mod_lt j (show 0 < 64 by decide)
    exact hI.ga d _ (inRange_at _ (by unfold gpowBytes; omega))

/-- **A new event's place**, in the events' block, the machine at `b`. -/
theorem cutEV (hR : E.Ok) {X : PCtx} (hI : HIn E X.d) {B : Cut2} {fr : List (Nat × Nat)} {os : List Nat} (hS : Shape B [(23, 32)] os) {b : SegMem GPow} {q : Prop}
    {g : Nat → BitVec 64} {d : MachineData} (hP : EV X fr b q g d) : B.In (E.Rd d.dmem) (E.Wr d.dmem) g := by
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, -, hlt, -, h23⟩ := hP
  refine PutKit.cut_one hR hI hS.rs hg ?_
  rw [h23]
  exact (hI.has_block hR hs.frame.2.1 hs.frame.2.2.1 hs.held hs.g (Arith.Put.events_block hlt)).sub (by dsimp only; omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Write
