module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB.B2

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL`: `written(b)`, its second own range

From `PB2` and `OB` the cell (`CB`); from `CB` the cell's state: kept, given up on, or an
`Unwritten` event (`GB0`, `GB`, after `grow_one` if the events are full); then the exits.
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

/-- At `PB2` (7664): `QPB`, BL `0`. -/
def QPB2 [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  QPB r g d ∧ low .W8 (g 65) = 0#8

/-- After `over(ab)` (`OB`, 7657): `QO`, BL `1`, `b` not own. -/
def QOB [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  QO r (sA r) r.ab g d ∧ low .W8 (g 65) = 1#8 ∧ (sA r).own r.ab = false ∧ XJ r g

/-- At `CB` (7667). -/
def QCB [Kraken.Labels] (r : PC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  QC r (sA r) r.ab g d ∧ XJ r g

/-- `b`'s observe, an `Unwritten` event: its outcome, its cell not written. -/
def EvB (r : PC) : Prop :=
  (sA r).observe r.ab = (((sA r).slot r.ab).1, ((sA r).slot r.ab).2.event (.unwritten r.ab)) ∧
    ((sA r).slot r.ab).1.state ≠ .written

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : PC} {g : Nat → BitVec 64} {st : MachineState}

/-- **From `PB2`**: the page's pointer, the cell. -/
theorem from_PB2 (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r PB2 (QPB2 r) g st)
    {T : MachineState → Prop}
    (hnext : ∀ {g' st'}, AtP k r CB (QCB r) g' st' → Eventually ρ.tr T st') :
    Eventually ρ.tr T st := by
  obtain ⟨⟨hg, M, hown, hi, h60, hX⟩, hbl⟩ := hA.p
  obtain ⟨σ1, h1, tb1, H, hF⟩ := M.held
  obtain ⟨hslot, hcell, hsl⟩ := slot_own H hown hi
  have hptr : (Sym.load 2 0 8).eval (PB2.envAt k g st.data) = r.c.pg (r.ab / 65536) := by
    have hw : WordAt st.data.dmem (g 60 + BitVec.ofNat 64 0) 8 (r.c.pg (r.ab / 65536)).toNat := by
      rw [h60, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← pageCells_eq]
      exact hslot
    rw [Get.load_of (base2 PB2_ok.rs) hw, ofNat_toNat]
  have hab : r.ab < 2 ^ 64 := by
    have := P.pre.abLt; unfold ProverAsm.Model.Execute.maxCells at this; omega
  have hca : (cellA 57).eval (PB2.envAt k g st.data) = cellAddr r.c.pg r.ab :=
    (cellA_eval hptr hg.ab hab).trans (cellAddr_eq _ _).symm
  refine At2.walkE Y.ok hp hA (Y.cut_slot hg rfl hi h60) wPB2 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm wr_none.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine hnext (AtP.toNew (σ := [(63, cellA 57)]) hA PB2_ok CB_ok hg hm hpc ok_PB2_CB.1
    ⟨rfl, rfl, rfl, rfl⟩ hca (cell_region H hF hi) (no_alias rfl)
    fun hr hdf h12 hbp h15 ↦ ⟨⟨gh_of hg ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, .inl ⟨hown, hi, hca⟩⟩, xj_of rfl hX⟩)
  · rw [hsl]
    exact MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr (hdf.trans M.df) h12 hbp h15
  · show CellAt _ ((cellA 57).eval (PB2.envAt k g st.data)) _
    rw [hca]
    exact ProverX64V3Clmul.Execute.SegWalk.CellAt.agree hcell fun i _ ↦ hsame _
  · show low .W8 (g 65) = _
    rw [hbl, hown]; rfl

/-- **From `OB`**: the cell. -/
theorem from_OB (Y : r.Run ρ) (hp : Placed code k) (P : r.Pre) (hA : AtP k r OB (QOB r) g st)
    {T : MachineState → Prop}
    (hnext : ∀ {g' st'}, AtP k r CB (QCB r) g' st' → Eventually ρ.tr T st') :
    Eventually ρ.tr T st := by
  have hQ : QOB r g st.data := hA.p
  obtain ⟨hQO, hbl, ho, hX⟩ := hQ
  obtain ⟨hg, M, -, hcell, hcl⟩ := hQO
  refine At2.walkE Y.ok hp hA (Y.cut_cell (Y.ranges.trans (SegMem.observe_ranges _ _)) hg rfl hcl) wOB ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hsame := leaf_none hA hm wr_none.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg' : r.Gh (gOf [] (OB.envAt k g st.data)) := gh_of hg ⟨rfl, rfl, rfl, rfl⟩
  have h63 : gOf [] (OB.envAt k g st.data) 63 = g 63 := gOf_var rfl
  have h65 : gOf [] (OB.envAt k g st.data) 65 = g 65 := gOf_var rfl
  have hfr := fresh_le (B := CB) (d := st1.data) (g' := gOf [] (OB.envAt k g st.data))
    (p := 3) (by decide)
  have hok : edgeOk2 [] OB CB 3 wOB.S0 OB.dirty = true := ok_OB_CB.1
  have hB := AtP.step (B := CB) (Q' := QCB r) (σ := []) (p := 3) hA hm hpc hok OB_ok CB_ok hfr
    (no_alias rfl) hg' fun hr hdf h12 hbp h15 ↦ by
      refine ⟨⟨hg', ?_, ?_, ?_, h63 ▸ hcl.of_same hsame⟩, xj_of rfl hX⟩
      · exact MulMid.frame P.op M (leaf_kept' hA hm) (fun p _ ↦ hsame p) hr
          (hdf.trans M.df) h12 hbp h15
      · rw [h63]
        exact ProverX64V3Clmul.Execute.SegWalk.CellAt.agree hcell fun i _ ↦ hsame _
      · rw [h65, ho]
        exact hbl
  exact hnext hB

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.ObsAB
