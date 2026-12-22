module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.A1
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.Tests

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(a)`, its second own range

`observe(aa)` from 6287 (`E2`, `a` outside the first own range): BL the second range's test; in
it, its page's bound and the page table's slot (`PA2`); outside, `Segment::over` (`OA`); then the
cell (`CA`, `QC`): kept, given up on, or an `Unwritten` event (`GA0`, `GA`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (wordAt_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (Cell CellState)

@[expose] public section

/-- At `E2` (6287): `a` outside the first own range. -/
def QE2 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ inRange r.s.seg.own.1 r.aa = false

/-- At `PA2` (6971): `a` own (second range), its page in range, region 2 its slot, BL `0`. -/
def QPA2 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac r.s d ∧ r.s.own r.aa = true ∧ r.aa / 65536 < r.c.n ∧
    g 60 = r.c.pgt + BitVec.ofNat 64 (8 * (r.aa / 65536)) ∧ low .W8 (g 65) = 0#8

/-- **At a cell's cut** (`CA`, `CB`): `MulMid` at the slot's machine, region 2 (ghost 63) the
slot's cell, BL whether the cell is not own. -/
def QC [Kraken.Labels] (r : PC) (s0 : SegMem GPow) (x : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  r.Gh g ∧ MulMid r.c r.aa r.ab r.ac (s0.slot x).2 d ∧ CellAt d.dmem (g 63) (s0.slot x).1 ∧
    low .W8 (g 65) = if !(s0.own x) then 1#8 else 0#8

end

public section

variable [Host] {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

/-- The second own range's ends, loaded at a cut. -/
theorem own2_loads {A : Cut2} {more : List (Nat × Nat)} (hAk : CutOk A more) (hg : r.Gh g)
    {s0 : SegMem GPow} (M : MulMid r.c r.aa r.ab r.ac s0 st.data) :
    (Sym.load 1 232 4).eval (A.envAt k g st.data) = BitVec.ofNat 64 s0.seg.own.2.1 ∧
      (Sym.load 1 236 4).eval (A.envAt k g st.data) = BitVec.ofNat 64 s0.seg.own.2.2 ∧
      s0.seg.own.2.1 < 2 ^ 32 ∧ s0.seg.own.2.2 < 2 ^ 32 := by
  obtain ⟨σ1, h1, tb1, H, -⟩ := M.held
  have W := segWords H
  exact ⟨seg_load hAk.rs hg W.2.2.2.2.1, seg_load hAk.rs hg W.2.2.2.2.2.1,
    lt32_of_word4 W.2.2.2.2.1, lt32_of_word4 W.2.2.2.2.2.1⟩

/-- **From `PA2`**: the page's pointer, the cell. -/
theorem from_PA2 (hp : Placed code k) (P : r.Pre) (hA : AtP k r PA2 (QPA2 r) g st)
    {T : MachineState → Prop}
    (hnext : ∀ {g' st'}, AtP k r CA (QC r r.s r.aa) g' st' → Eventually (step1 Host.exe) T st') :
    Eventually (step1 Host.exe) T st := by
  obtain ⟨hg, M, hown, hi, h60, hbl⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, hcell, hsl⟩ := slot_own H hown hi
  have hptr : (Sym.load 2 0 8).eval (PA2.envAt k g st.data) = r.c.pg (r.aa / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8 (r.c.pg (r.aa / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 PA2_ok.rs) hw, ofNat_toNat]
  have haa : r.aa < 2 ^ 64 := by
    have := P.pre.aaLt; unfold ProverAsm.Model.Execute.maxCells at this; omega
  have hca : (cellA 56).eval (PA2.envAt k g st.data) = cellAddr r.c.pg r.aa :=
    (cellA_eval hptr hg.aa haa).trans (cellAddr_eq _ _).symm
  refine hA.walk hp wPA2 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm wr_none.2.2.2.2.2.2.1
  refine hnext (AtP.toNew (σ := [(63, cellA 56)]) hA PA2_ok CA_ok hg hm hpc ok_PA2_CA.1
    ⟨rfl, rfl, rfl, rfl⟩ hca (cell_region H hF hi) (no_alias rfl) fun hr hdf h12 hbp ↦ ⟨gh_of hg ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩)
  · rw [hsl]
    exact MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12 hbp
  · show CellAt _ ((cellA 56).eval (PA2.envAt k g st.data)) _
    rw [hca]
    exact ProverX64V3Clmul.Execute.SegWalk.CellAt.agree hcell fun i _ ↦ hsame _
  · show low .W8 (g 65) = _
    rw [hbl, hown]; rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
