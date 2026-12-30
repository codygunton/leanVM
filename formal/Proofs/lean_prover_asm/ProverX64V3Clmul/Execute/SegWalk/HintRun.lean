module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Err
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Cert
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.HeapBase
public import ProverX64V3Clmul.Execute.SegWalk.GetKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.RunStep
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Bits

/-!
# A hint handler's pieces under a run (x86-64)

`On ρ k z`: the walk's code is placed at `k`, and the frame, the segment and the hint of the handler's context `z` are bytes of the run `ρ`. It takes the place of
`Placed code k` in a handler's proof: a piece whose context is a later machine of the same handler has it too (`On.at`).

- `On.walk`: a walk from a cut, given the cut's certificate;
- the cuts' certificates: the frame and the segment (`On.rs`, `On.fs`), with the page's slot (`On.pg`), the slot's cell (`On.cell`), the new event (`On.ev` after an observe, `On.evP`
  after a write); `run_cut` finds one of these from the cut's facts. With the hint (`On.hintC`), the hint and a lookup (`On.hintL`); the frame and a lookup (`On.frameL`);
- `bitsBaseS_ranges`, `soAt_ranges` (`soAt_core`), `putEachSeg_ranges`: the bits' base, an observe and a loop's writes keep the segment's ranges;
- `errIn_of`: the error's first 12 bytes in registers at an exit cut.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The handler `z` runs under `ρ`** (see the module's docstring). -/
structure On [Host] (ρ : RunCfg) (k : Nat) (z : HCtx) : Prop where
  code : Placed SegmentsSegment.code k
  ok : ρ.Ok
  full : ρ.Full
  hin : HIn ρ z
  hint : Reads ρ (InRange z.q hintBytes)

end

public section

variable [Host] {ρ : RunCfg} {k : Nat}

/-- **A walk from a cut.** -/
theorem On.walk {z : HCtx} (h : On ρ k z) {jt : List (Nat × Nat)} {cuts : List Nat} {m0 : MachineData} {fsz : Nat} {O : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 fsz O H A P g st rel) (hin : A.In (ρ.Rd st.data.dmem) (ρ.Wr st.data.dmem) g) {lv : List Leaf}
    (hw : run SegmentsSegment.code jt cuts A.i A.S = some lv) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually ρ.tr R st') lv) : Eventually ρ.tr R st :=
  At2.walkE h.ok h.code hA hin hw hret cont

/-- **The handler at a later machine**: a step from its entry, the segment's ranges kept, room in its lists. -/
theorem On.at {c : HCtx} (h : On ρ k c) (hf : ∃ P, SitesFoot c P) {S : Nat} {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
    {m : MachineData} (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb' c.m0 m) (hr : SegMem.SameRanges c.s s') (hroom : Room ρ s' 1 1) :
    On ρ k (c.at σ' h' s' tb' m) where
  code := h.code
  ok := h.ok
  full := h.full
  hint := h.hint
  hin := by
    obtain ⟨P, hP⟩ := hf
    exact h.hin.next rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs.g hr.1 hr.reads hs.empty (fun d hd q hq ↦
      sitesFoot_of_agree (fun q hq ↦ by
        have hp := hP.foot _ (fun _ _ ↦ rfl) q hq
        exact (hd q fun hin ↦ hP.w q hp (.inr hin)).trans (hP.step hP.w hs hp)) hq) hroom

/-- **A step from the handler's entry keeps the data memory mapped.** -/
theorem On.kept {c : HCtx} (h : On ρ k c) (H : HFrame c) {S : Nat} {W : BitVec 64 → Prop} {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
    {m : MachineData} (hs : SegStep c.rt S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W σ' h' s' tb' c.m0 m) : Kept c.m0.dmem m.dmem :=
  h.full.kept (h.hin.rt ▸ H.on.rt.2.1) (h.hin.rt ▸ hs.frame.2.1) hs.frame.2.2.1 (G := InRegions c.h.blocks) (fun _ ⟨b, hb, hq⟩ ↦ ⟨b, (H.on.held.live b hb).1, hq⟩) hs.frame.1

/-! ## The cuts' certificates -/

variable {X : PCtx} {g : Nat → BitVec 64} {B : Cut2}

/-- The frame and the segment. -/
theorem On.rs (hg : Gh X g) (h : On ρ k X.d) (hrs : B.rs = PutKit.rs) (d : DataMem) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  PutKit.cut_rs h.ok h.hin hrs hg.base hg.sa d

/-- The frame and the segment, from their ghosts. -/
theorem On.fs {z : HCtx} (h : On ρ k z) (hrs : B.rs = PutKit.rs) (h17 : g 17 = z.R - 8#64) (h20 : g 20 = z.sa) (d : DataMem) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  PutKit.cut_rs (X := ⟨z, 0, 0, []⟩) h.ok h.hin hrs h17 h20 d

/-- The page's slot, which the code only reads. -/
theorem On.pg {fr : List (Nat × Nat)} {b : SegMem GPow} {d : MachineData} (hP : PutKit.PPb X fr b g d) (h : On ρ k X.d) (hrs : B.rs = PutKit.rs ++ [(21, 8)])
    (hro : 2 ∈ B.ro) : B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨hg, -, -, -, -, -, -, hn, h21, -⟩ := hP
  refine PutKit.cut_in h.ok h.hin hrs hg fun j q hq i hi ↦ ?_
  match j with
  | 0 =>
    obtain rfl : (21, 8) = q := by simpa using hq
    refine ⟨?_, fun h ↦ absurd hro h⟩
    dsimp only at hi ⊢
    rw [h21, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.hin.pgt _ _ (ProverAsm.Runtime.inRange_at _ (by omega))
  | j + 1 => simp at hq

/-- The slot's cell. -/
theorem On.cell {fr : List (Nat × Nat)} {b : SegMem GPow} {d : MachineData} (hP : PutKit.PCb X fr b g d) (h : On ρ k X.d) (hrs : B.rs = PutKit.rs ++ [(22, 32)]) :
    B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, hp, -⟩ := hP
  exact PutKit.cut_one h.ok h.hin hrs hg (PutKit.slot_has h.ok h.hin hs hp)

/-- The new event's place, after a write. -/
theorem On.evP {fr : List (Nat × Nat)} {d : MachineData} (hP : PutKit.PV X fr g d) (h : On ρ k X.d) (hrs : B.rs = PutKit.rs ++ [(23, 32)]) :
    B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, -, -, -, hlt, -, h23⟩ := hP
  refine PutKit.cut_one h.ok h.hin hrs hg ?_
  rw [h23]
  exact (h.hin.has_block h.ok hs.frame.2.1 hs.frame.2.2.1 hs.held hs.g (Arith.Put.events_block hlt)).sub (by dsimp only; omega)

/-- The new event's place, after an observe. -/
theorem On.ev {fr : List (Nat × Nat)} {b : SegMem GPow} {d : MachineData} (hP : GetKit.OVAt b X fr g d) (h : On ρ k X.d) (hrs : B.rs = PutKit.rs ++ [(23, 32)]) :
    B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨⟨hg, -, σ2, h2, tb2, hs, -, -, hlt, -, h23⟩, -⟩ := hP
  refine PutKit.cut_one h.ok h.hin hrs hg ?_
  rw [h23]
  exact (h.hin.has_block h.ok hs.frame.2.1 hs.frame.2.2.1 hs.held hs.g (Arith.Put.events_block hlt)).sub (by dsimp only; omega)

/-- The hint's first `n` bytes (ghost `x`), which the code only reads. -/
theorem On.hintC {x n : Nat} (hg : Gh X g) (hx : g x = X.d.q) (h : On ρ k X.d) (hrs : B.rs = PutKit.rs ++ [(x, n)]) (hro : 2 ∈ B.ro) (d : DataMem)
    (hn : n ≤ hintBytes := by decide) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  PutKit.cut_in h.ok h.hin hrs hg fun j q hq i hi ↦ by
    match j with
    | 0 =>
      obtain rfl : (x, n) = q := by simpa using hq
      refine ⟨?_, fun h ↦ absurd hro h⟩
      dsimp only at hi ⊢
      rw [hx]
      exact h.hint d _ (ProverAsm.Runtime.inRange_at _ (by omega))
    | j + 1 => simp at hq

/-- The hint's first `n` bytes (ghost `x`) and a lookup (ghost `y`), which the code only reads. -/
theorem On.hintL {x n y : Nat} (hg : Gh X g) (hx : g x = X.d.q) {l : Label} (hl : l ∈ lookupLabels) (hy : g y = addrOf l) (h : On ρ k X.d)
    (hrs : B.rs = PutKit.rs ++ [(x, n), (y, 16)]) (hro : B.ro = [2, 3]) (d : DataMem) (hn : n ≤ hintBytes := by decide) : B.In (ρ.Rd d) (ρ.Wr d) g :=
  PutKit.cut_in h.ok h.hin hrs hg fun j q hq i hi ↦ by
    match j with
    | 0 =>
      obtain rfl : (x, n) = q := by simpa using hq
      refine ⟨?_, fun h ↦ absurd (by rw [hro]; simp) h⟩
      dsimp only at hi ⊢
      rw [hx]
      exact h.hint d _ (ProverAsm.Runtime.inRange_at _ (by omega))
    | 1 =>
      obtain rfl : (y, 16) = q := by simpa using hq
      refine ⟨?_, fun h ↦ absurd (by rw [hro]; simp) h⟩
      dsimp only at hi ⊢
      rw [hy]
      exact h.hin.consts d _ (.inl ⟨l, hl, ProverAsm.Runtime.inRange_at _ hi⟩)
    | j + 2 => simp at hq

/-- The frame and a lookup, which the code only reads. -/
theorem On.frameL {z : HCtx} (h : On ρ k z) {x y : Nat} (hx : g x = z.R - 8#64) {l : Label} (hl : l ∈ lookupLabels) (hy : g y = addrOf l)
    (hrs : B.rs = [(x, FrameAddress.frameBytes + 8), (y, 16)]) (hro : 1 ∈ B.ro) (d : DataMem) : B.In (ρ.Rd d) (ρ.Wr d) g := by
  intro r b n hb i hi
  unfold Cut.regions at hb
  rw [show B.toCut.rs = _ from hrs] at hb
  match r with
  | 0 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [hx] using hb
    have := h.ok.stk d _ (h.hin.frame _ (ProverAsm.Runtime.inRange_at _ hi))
    exact ⟨this.1, fun _ ↦ this.2⟩
  | 1 =>
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [hy] using hb
    exact ⟨h.hin.consts d _ (.inl ⟨l, hl, ProverAsm.Runtime.inRange_at _ hi⟩), fun h ↦ absurd hro h⟩
  | r + 2 => simp at hb

/-- **A cut over the frame and the segment**, or with the page's slot, the slot's cell or the new event: its certificate from the run `h` and the cut's facts `p`. -/
macro "run_cut " h:term:max p:term:max : term => `(by first
  | exact On.rs ($p).1 $h rfl _
  | exact On.rs ($p).1.1 $h rfl _
  | exact On.fs $h rfl ($p).1.1 ($p).1.2 _
  | exact On.pg $p $h rfl (by decide)
  | exact On.cell $p $h rfl
  | exact On.cell ($p).1 $h rfl
  | exact On.evP $p $h rfl
  | exact On.ev $p $h rfl)

/-! ## The model -/

omit [Host] in
/-- **The bits' base keeps the segment's ranges.** -/
theorem bitsBaseS_ranges {fp nbits b : Nat} {bits : LeanVM.Prover.Exec.BitsDest} {s s1 : SegMem GPow}
    (h : ProverAsm.Model.Execute.bitsBaseS (M := SegMem GPow) fp bits nbits s = .ok (b, s1)) : SegMem.SameRanges s s1 :=
  ProverAsm.Model.Execute.bitsBaseS_pres (SegMem.ranges_preserves s) fp bits nbits s b s1 (.refl s) h

omit [Host] in
/-- An observe keeps the segment's ranges, cache and table. -/
theorem soAt_core {b : SegMem GPow} : SegMem.SameCore b (GetKit.soAt b X) := SegMem.observe_core b X.t

omit [Host] in
/-- An observe keeps the segment's ranges. -/
theorem soAt_ranges {b : SegMem GPow} : SegMem.SameRanges b (GetKit.soAt b X) := soAt_core.1

omit [Host] in
/-- A loop's writes keep the segment's ranges. -/
theorem putEachSeg_ranges {s : SegMem GPow} {b : Nat} {f : Nat → LeanVM.Parameters.E} (j : Nat) : SegMem.SameRanges s (PutEach.putEachSeg s b f j) := by
  induction j with
  | zero => exact .refl s
  | succ j ih =>
    rw [PutEach.putEachSeg_succ]
    exact ih.trans (SegMem.put_ranges _ _ _)

/-- **The error's first 12 bytes in registers** at an exit cut: `ra` the word at `192(%rsp)`
(ghost 40), `rb`'s low half the `u32` at `200(%rsp)` (ghost 42's low half). -/
theorem errIn_of {c : HCtx} {P : (Nat → BitVec 64) → MachineData → Prop}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH B P g st)
    (h0 : (B.envAt k g st.data).regions[0]? = some (c.R - 8#64, FrameAddress.frameBytes + 8))
    {ra rb : Reg64} (hw40 : (⟨0, 200, 8, .var 40⟩ : Write) ∈ B.words)
    (hw42 : (⟨0, 208, 8, .var 42⟩ : Write) ∈ B.words) (hra : B.S.reg ra = some (.var 40))
    (hrb : B.S.reg rb = some (.un (.bytes 0 4) .W64 (.var 42))) :
    WordAt st.data.dmem (c.R + 192#64) 8 (reg st.data ra).toNat ∧
      WordAt st.data.dmem (c.R + 200#64) 4 ((reg st.data rb).setWidth 32).toNat := by
  have hb0 : (B.envAt k g st.data).base 0 = c.R - 8#64 := Env.base_eq h0
  have w40 := Arith.Put.cut_word hA hw40 (x := (g 40).toNat) rfl (by simpa using (g 40).isLt)
  have w42 := Arith.Put.cut_word hA hw42 (x := (g 42).toNat) rfl (by simpa using (g 42).isLt)
  rw [hb0, FrameAddress.sub8_add _ 200 (by decide)] at w40
  rw [hb0, FrameAddress.sub8_add _ 208 (by decide)] at w42
  refine ⟨?_, ?_⟩
  · have hr : reg st.data ra = g 40 := hA.m.regs ra _ hra
    rw [hr]
    exact w40
  · have hr : reg st.data rb = (Sym.un (.bytes 0 4) .W64 (.var 42)).eval (B.envAt k g st.data) :=
      hA.m.regs rb _ hrb
    have w4 : WordAt st.data.dmem (c.R + 200#64) 4 (wordOf st.data.dmem (c.R + 200#64) 4) := ⟨fun i hi ↦ w42.1 i (by omega), rfl⟩
    have hlow := ObsKit.word_low w42.1 w4
    rw [FrameAddress.word_of_wordAt w42, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hlow
    rw [← hlow] at w4
    have e : ((reg st.data rb).setWidth 32).toNat = (g 42).toNat % 256 ^ 4 := by
      rw [hr]
      simp only [Sym.eval, UnOp.apply, BitVec.toNat_setWidth]
      unfold Sym.bytesOf
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat]
      show (g 42).toNat % 2 ^ (8 * 4) % 2 ^ 64 % 2 ^ 32 = _
      omega
    rw [e]
    exact w4

end

end ProverX64V3Clmul.Execute.SegWalk
