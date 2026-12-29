module

public import ProverX64V3Clmul.Execute.SegRun.Top.AtFin
public import ProverX64V3Clmul.Pool.FinishCall.Passes
public import ProverAsm.Model.Segments.RowsPc

/-!
# The source rows' pcs at `finish`, from the segments' run (x86-64)

`AtFin.srcRowPc'`: at `AtFin`, each row that `RowSet::append` will read holds at its pc offset a pc below its output's offsets' count.
The row is one of its segment's walk (`OutsRan.rows`), so its pc is inside the program (`segRows_pc`), and the output has as many
offsets as the program has instructions (`OutsHeld.counts`, `OwnHeld.len`).

`AtFin.srcPcs` is this in the words of `finish`'s proof (`FinG.SrcPcs`), for values `F` whose memory and frame are `AtFin`'s and whose
words are those that `FinStack` and `FinRows` place.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segRows_pc)
open ProverX64V3Clmul.Execute.WalkMem (rowBytes rowFields rowAddr tableHdr tableOf chunkRows)
open ProverX64V3Clmul.Execute.SegRun (passRows)
open ProverX64V3Clmul.Pool.FinishCall (FinG outA)
open ProverX64V3Clmul.Trace.Append (Tbl)
open ProverX64V3Clmul.Hints (GPowHdr)

public section

/-- **A row's pc is among its fields**, at its table's pc offset. -/
theorem pc_mem_rowFields (tbl : Tbl) {e : ProverAsm.Model.Trace.Emit} (h : tableOf e.ins = tbl.idx) (cs : List Nat) (br : Nat) :
    (tbl.kind.pcOff, 4, e.pc.toNat) ∈ rowFields e cs br := by
  revert h
  unfold rowFields
  cases e.ins <;> cases tbl <;> simp [tableOf, Tbl.idx, Tbl.kind, RowKind.pcOff]

section
variable [Host] {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState} {tb : Option GPowHdr}
  {st : MachineState} {F : FinG}

/-- **A source row's pc at `AtFin`**: row `i` of chunk `cc` of output `j`'s table `tbl` holds at its pc offset a pc below the
output's offsets' count. -/
theorem AtFin.srcRowPc' (h : AtFin c s t yp p n es' bl own σ tb st) (hd : F.d = st.data.dmem) (hR : F.R = c.R) (hs : F.FinStack)
    (hr : F.FinRows) (tbl : Tbl) {j : Nat} (hj : j < F.L) {cc : Nat} (hc : cc < F.A.nc tbl j) {i : Nat} (hi : i < F.A.cl tbl j cc) :
    ∃ pc, WordAt st.data.dmem (F.A.src tbl j cc + BitVec.ofNat 64 (tbl.kind.size * i) + BitVec.ofNat 64 tbl.kind.pcOff) 4 pc ∧
      pc < F.A.ol j := by
  obtain ⟨_, gs, _, ob, obl, -, -, -, -, -, -, -, hobl, h24, -, h16, -⟩ := h.model
  have wL := hs.wL
  have wBase := hs.wBase
  have ol := hr.ol j hj
  have cp := hr.cp tbl j hj
  have nc := hr.nc tbl j hj
  have hsw := hr.srcW tbl j hj cc hc
  have hl := hr.cl tbl j hj cc hc
  rw [hd] at wL wBase ol cp nc hsw hl
  rw [hR] at wL wBase
  have eL : F.L = gs.length := wL.2.symm.trans h16.2
  have eb : F.base = ob := BitVec.eq_of_toNat_eq (wBase.2.symm.trans h24.2)
  have hj' : j < gs.length := eL ▸ hj
  -- output `j`'s offsets: as many as the program's instructions
  have hol' : F.A.ol j = c.plan.prog.size := by
    obtain ⟨m, hm0, hmj⟩ := hobl.counts
    obtain ⟨_, _, hown, -⟩ := hobl.held
    have h1 := hmj j hj'
    rw [← eb] at h1
    exact (ol.2.symm.trans h1.2).trans (hm0.2.symm.trans hown.len.2)
  -- output `j`'s rows: its segment's walk's
  obtain ⟨rs, rh, hsr, hro, -⟩ := hobl.rows j hj' c.prog h.ins
  obtain ⟨hRt, hf⟩ := hro.2 tbl.idx (Nat.lt_succ_of_le tbl.idx_le)
  have eA : ∀ k : Nat, SegRun.slot ob j + 48#64 + BitVec.ofNat 64 (32 * tbl.idx) + BitVec.ofNat 64 k =
      outA F.base j + 48#64 + BitVec.ofNat 64 (tbl.H + k) := fun k ↦ by
    rw [BitVec.add_assoc (SegRun.slot ob j + 48#64), ← BitVec.ofNat_add, eb]
    rfl
  have hp := hRt.1.2.1
  have hn := hRt.1.2.2.1
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, eA] at hp
  rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, eA] at hn
  have ecp : F.A.cp tbl j = (tableHdr rh tbl.idx).outer.ptr := BitVec.eq_of_toNat_eq (cp.2.symm.trans hp.2)
  have enc : F.A.nc tbl j = (tableHdr rh tbl.idx).chunks.length := nc.2.symm.trans hn.2
  have hc' : cc < (tableHdr rh tbl.idx).chunks.length := enc ▸ hc
  obtain ⟨-, hv⟩ := hRt.2.2.2 cc hc'
  have evec : (F.A.Q F.base F.L 0 tbl).vec j cc = (tableHdr rh tbl.idx).outer.ptr + BitVec.ofNat 64 (24 * cc) := by
    show F.A.cp tbl j + BitVec.ofNat 64 (24 * cc) = _
    rw [ecp]
  rw [evec] at hsw hl
  have esrc : F.A.src tbl j cc = ((tableHdr rh tbl.idx).chunks[cc]).ptr := BitVec.eq_of_toNat_eq (hsw.2.symm.trans hv.2.1.2)
  have ecl : F.A.cl tbl j cc = min chunkRows ((passRows tbl.idx rs).length - chunkRows * cc) := hl.2.symm.trans hv.2.2.1.2
  -- the row: `chunkRows * cc + i` of the table
  have hi' : i < min chunkRows ((passRows tbl.idx rs).length - chunkRows * cc) := ecl ▸ hi
  obtain ⟨hi1, hi2⟩ := Nat.lt_min.1 hi'
  have hi1' : i < 16384 := hi1
  have hlt : chunkRows * cc + i < (passRows tbl.idx rs).length := by
    have h2 : i < (passRows tbl.idx rs).length - 16384 * cc := hi2
    show 16384 * cc + i < _
    omega
  obtain ⟨fs, hfs⟩ : ∃ fs, (passRows tbl.idx rs)[chunkRows * cc + i]? = some fs :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  have hfs' := hfs
  rw [passRows, List.getElem?_map] at hfs'
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hfs'
  have hrm := List.mem_of_getElem? hr
  rw [List.mem_filter] at hrm
  have htab : tableOf r.emit.ins = tbl.idx := of_decide_eq_true hrm.2
  have hw4 := hf _ _ hfs _ (pc_mem_rowFields tbl htab _ _)
  refine ⟨r.emit.pc.toNat, ?_, hol' ▸ segRows_pc h.nonempty hsr r hrm.1⟩
  have e1 : (chunkRows * cc + i) / chunkRows = cc := by
    show (16384 * cc + i) / 16384 = cc
    omega
  have e2 : (chunkRows * cc + i) % chunkRows = i := by
    show (16384 * cc + i) % 16384 = i
    omega
  have e3 : rowBytes.getD tbl.idx 0 = tbl.kind.size := by cases tbl <;> rfl
  have eaddr : rowAddr (tableHdr rh tbl.idx) (rowBytes.getD tbl.idx 0) (chunkRows * cc + i) =
      F.A.src tbl j cc + BitVec.ofNat 64 (tbl.kind.size * i) := by
    unfold WalkMem.rowAddr
    rw [e1, e2, e3, esrc]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc', Option.getD_some]
  rw [eaddr] at hw4
  exact hw4

/-- **`FinG.SrcPcs` from `AtFin`**: the premise that `finish`'s proof has on the segments' run. -/
theorem AtFin.srcPcs (h : AtFin c s t yp p n es' bl own σ tb st) (hd : F.d = st.data.dmem) (hR : F.R = c.R) (hs : F.FinStack)
    (hr : F.FinRows) : F.SrcPcs := fun tbl _ hj _ hc _ hi ↦ by
  obtain ⟨pc, hw, hlt⟩ := h.srcRowPc' hd hR hs hr tbl hj hc hi
  exact ⟨pc, hlt, by rw [hd]; exact hw⟩

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.srcRowPc'
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.AtFin.srcPcs
