module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Row.RowWalk
public import ProverX64V3Clmul.Execute.WalkMem.E5.Row.Fields
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.InChunk
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the `Krow` pushed into the last chunk

From `6596` (the `Krow` table's `n` rows not a multiple of `CHUNK`: the last chunk has room), the
row's walks (`krowWalk`) push the step's row in place (`RowPushed.of_inChunk`, `On.of_rows`) and
reach the back edge `5720` (`push_inChunkK`, `KPushPost`). The row's counts are the staged words'
halves (`krow_count`), which `KPushRun` has as the steps' (`rowCounts` of `esCnt`); its bytecode count
`1264(%rsp)`'s, the steps' `esBc`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Row

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (sub_mapped)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (FrameAt)
open ProverAsm.Model.Trace (Emit rowCells esCnt esBc rowCounts rowCounts_length)

@[expose] public section

/-! ## The state past the push -/

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData}

/-- **Past `KECCAK`'s push**, at the directive `iE` (the back edge `5720`, or the jump to it), the loop at `s` before it: the fixed locals
kept since the entry; the loop at `s'` with `s`'s `Mem`, Keccak states and hints, a step from the
entry, the run's pc one more, the step `e` appended; EDI the pc, the step count's slot. -/
def KPushAt (iE : Nat) (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (e : Emit) (s : LS)
    (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + iE) ∧ KeepsSlots c m0 st.data ∧
    ∃ s' : LS, On c s' L st.data ∧ Step c s0 s' [] m0 st.data ∧ s'.mem = s.mem ∧
      s'.r = { s0.r with pc := s0.r.pc + 1 } ∧ s'.ks = s.ks ∧ s'.hk = s.hk ∧ s'.es = s0.es ++ [e] ∧
      reg st.data .rdi = BitVec.ofNat 64 s0.r.pc ∧ WordAt st.data.dmem (c.slot 1232) 8 s0.r.steps

/-- **Past `KECCAK`'s push**, at the back edge. -/
abbrev KPushPost (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (e : Emit) (s : LS) (st : MachineState) : Prop := KPushAt 5720 c k s0 L m0 e s st

/-- **`KECCAK` at its push** (past the staging), entered at `m0` in `s0`: the loop at `s` (`On`), a
step from `m0`, the fixed locals kept; the pc's `u32` at `20(%rsp)` and the step count at
`1232(%rsp)`; the run, the steps and the rows the entry's; the staged words `g i` at
`464(%rsp) + 8 i`, the first four the step `e`'s placed fills, the next fifteen its `30` counts as
`u32` pairs (the steps' `rowCounts`); `e`'s fill at `2072(%rsp)`; the bytecode count before the step
(`esBc`) at `1264(%rsp)`. -/
structure KPushRun (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (e : Emit) (g : Nat → Nat)
    (s : LS) (m : MachineData) : Prop where
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  pc : WordAt m.dmem (c.slot 20) 4 s0.r.pc
  steps : WordAt m.dmem (c.slot 1232) 8 s0.r.steps
  same : s.r = s0.r ∧ s.es = s0.es ∧ s.rh = s0.rh
  staged : ∀ i < 19, WordAt m.dmem (c.slot (464 + 8 * i)) 8 (g i)
  placed : ∀ i < 4, g i = (e.placed[i]!).toNat
  fill : WordAt m.dmem (c.slot 2072) 8 e.fill.toNat
  tab : tableOf e.ins = 5
  epc : e.pc.toNat = s0.r.pc
  efp : e.fp.toNat = s0.r.fp
  bc : WordAt m.dmem (c.slot 1264) 8 (esBc s0.es s0.r.pc)
  bcLt : esBc s0.es s0.r.pc < 2 ^ 32
  cnts : ∀ i < 30, g (4 + i / 2) / 2 ^ (32 * (i % 2)) % 2 ^ 32 =
    (rowCounts e (esCnt s0.es)).getD i 0

omit [Host] in
/-- The `Krow` table, table `5`, at `1648(%rsp)`. -/
theorem rows5 (c : Ctx) : c.rows + BitVec.ofNat 64 (32 * 5) = c.slot 1648 :=
  E3.rows_slot c 5

/-- **The push into the last chunk** (`6596`): the `Krow` table's `n` rows not a multiple of
`CHUNK`, R14 its chunks' pointer, RBX their count, at `KPushRun`: the row of the step `e` pushed in
place (`KPushAt`). -/
theorem push_inChunkK {iE : Nat} (hE : RowEnd iE) (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {e : Emit}
    {g : Nat → Nat} {s : LS} {m : MachineData} (hb : KPushRun c s0 L m0 e g s m) {n : Nat}
    (hn : RowsAt m.dmem (c.slot 1648) (tableHdr s0.rh 5) n) (hmod : n % chunkRows ≠ 0)
    (h14 : reg m .r14 = (tableHdr s0.rh 5).outer.ptr)
    (hbx : reg m .rbx = BitVec.ofNat 64 (tableHdr s0.rh 5).chunks.length) :
    Eventually (step1 Host.exe) (fun st ↦ KPushAt iE c k s0 L m0 e s st ∨ AllocAbort st)
      ⟨m, Host.addrOf (k + 6596)⟩ := by
  have hon := hb.on
  have H := hon.held
  obtain ⟨hr, hes, hrh⟩ := hb.same
  rw [← hrh] at hn h14 hbx
  have hj : (5 : Nat) < 6 := by decide
  have hsz : rowBytes.getD 5 0 = 176 := rfl
  have hta : c.rows + BitVec.ofNat 64 (32 * 5) = c.slot 1648 := rows5 c
  rw [← hta] at hn
  set T := tableHdr s.rh 5 with hT
  have hl : s.rh.length = 6 := H.rows.1
  have hT3 : T = s.rh[5] := by simp [hT, tableHdr, List.getD_eq_getElem?_getD, hl]
  have hbound : 176 * n ≤ 2 ^ 64 := H.rows_le hj hn
  have hn0 := hn
  obtain ⟨hout, hn24, hlen, hch⟩ := hn
  set kk := n / chunkRows with hkk
  have hlenk : T.chunks.length = kk + 1 := by rw [hlen, hkk]; unfold chunkRows at *; omega
  have hkl : kk < T.chunks.length := by omega
  obtain ⟨hcapk, hhdrk⟩ := hch kk hkl
  set ch := T.chunks[kk] with hchdef
  have hmin : min chunkRows (n - chunkRows * kk) = n % chunkRows := by
    rw [hkk]; unfold chunkRows at *; omega
  rw [hmin] at hhdrk
  have hocap : kk + 1 ≤ T.outer.cap.toNat := hlenk ▸ hout.2.2.2
  have hoc0 : T.outer.cap ≠ 0 := fun h0 ↦ by simp [h0] at hocap
  have hcc0 : ch.cap ≠ 0 := fun h0 ↦ by simp [h0, chunkRows] at hcapk
  have hk64 : kk + 1 < 2 ^ 64 := by rw [hkk]; unfold chunkRows; omega
  have hr16 : n % chunkRows < chunkRows := Nat.mod_lt _ (by decide)
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hmod (by rw [h]; rfl)
  have hn1 : n + 1 < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : n + 1 < 176 * n) hbound
  -- The chunks' `Vec`'s block `O` and the last chunk's `C`, blocks of the loop.
  set O : Region := (T.outer.ptr, 24 * T.outer.cap.toNat) with hO
  set C : Region := (ch.ptr, 176 * ch.cap.toNat) with hC
  have hOx : O ∈ (s.rh[5]).outer.block 24 := by
    rw [← hT3]; simp only [VecHdr.block, hoc0, ite_false, hO, List.mem_singleton]
  have hCx : C ∈ (s.rh[5]).chunks.flatMap (·.block (rowBytes.getD 5 0)) := by
    rw [← hT3, hsz]
    exact List.mem_flatMap.mpr ⟨ch, List.getElem_mem hkl, by
      simp only [VecHdr.block, hcc0, ite_false, hC, List.mem_singleton]⟩
  have hOr : O ∈ rowSetBlocks s.rh := mem_rowSetBlocks hl hj (List.mem_append_left _ hOx)
  have hCr : C ∈ rowSetBlocks s.rh := mem_rowSetBlocks hl hj (List.mem_append_right _ hCx)
  have hrpw : (rowSetBlocks s.rh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
    H.disj.2.sublist (E3.rowSet_sublist c s)
  have hOC : Apart O.1 O.2 C.1 C.2 := rowSet_apart hl hrpw hj hj hOx (.inr hCx)
  have hfixB : ∀ {bl : Region}, bl ∈ rowSetBlocks s.rh → ∀ r ∈ c.fixedRegs,
      Apart bl.1 bl.2 r.1 r.2 := by
    intro bl hbl r hr'
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr' bl (LS.mem_blocks.2.2.2.1 hbl)).symm
  have hliveO := H.live O (LS.mem_blocks.2.2.2.1 hOr)
  have hliveC := H.live C (LS.mem_blocks.2.2.2.1 hCr)
  have hleO : 24 * kk + 24 ≤ O.2 := by simp only [hO]; omega
  have hleC : 176 * (n % chunkRows) + 176 ≤ C.2 := by simp only [hC]; rw [hcapk]; omega
  set hdr := T.outer.ptr + BitVec.ofNat 64 (24 * kk) with hhdr
  set row := ch.ptr + BitVec.ofNat 64 (176 * (n % chunkRows)) with hrow
  have hnwH : NoWrap hdr 24 := E3.sub_noWrap hliveO.2.2 hleO (by decide)
  have hnwR : NoWrap row 176 := E3.sub_noWrap hliveC.2.2 hleC (by decide)
  have hHR : Apart hdr 24 row 176 := E3.sub_apart hliveO.2.2 hleO (by decide)
    (E3.sub_apart hliveC.2.2 hleC (by decide) hOC.symm).symm
  have hcnt8 : WordAt m.dmem (c.slot 1672) 8 n := by
    rw [show (1672 : Nat) = 1648 + 24 from rfl, c.slot_shift, ← hta]; exact hn24
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hr ▸ H.fp
  refine krowWalk hE hpl hon (FrameAt.of_on hon) hon.df hk64 hn1 hr16 hnwH
    (E3.sub_mapped hliveO.2.1 hleO)
    (fun r hr' ↦ E3.sub_apart hliveO.2.2 hleO (by decide) (hfixB hOr r hr'))
    hnwR (E3.sub_mapped hliveC.2.1 hleC)
    (fun r hr' ↦ E3.sub_apart hliveC.2.2 hleC (by decide) (hfixB hCr r hr')) hHR
    (by rw [← hcapk]; exact hhdrk.1) hhdrk.2.1 hhdrk.2.2.1 hcnt8 hb.pc hfpW hb.fill hb.bc hb.bcLt hb.staged h14
    (by rw [← hlenk]; exact hbx)
    fun st3 hpc3 hrsp3 hdf3 hk3 hsame hcntW hclenW hrows hfW hpcW hfpW' hbrW hrdi _ ↦ ?_
  -- The push, in place.
  have hnwF : NoWrap (c.R - 8#64) frameBytes := hon.frame_noWrap
  have hF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hrows' : c.rows = c.R - 8#64 + BitVec.ofNat 64 1496 :=
    E4.Deref.Tail.R_add c.R 1496 1488 rfl
  have hA1 : c.rows + BitVec.ofNat 64 (32 * 5) + 24#64 = c.slot 1672 := by
    rw [hta, show (1672 : Nat) = 1648 + 24 from rfl, c.slot_shift]
  have hA1r : c.slot 1672 = c.rows + BitVec.ofNat 64 (32 * 5 + 24) := by
    simp only [Ctx.rows, Ctx.slot, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hra : rowAddr T (rowBytes.getD 5 0) n = row := by
    rw [hsz]
    show (T.chunks.getD (n / chunkRows) ⟨0, 0⟩).ptr + BitVec.ofNat 64 (176 * (n % chunkRows)) = row
    rw [← hkk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  have hW : ∀ p, InRange (c.slot 1672) 8 p ∨ InRange (hdr + 16#64) 8 p ∨ InRange row 176 p →
      RowW c s p := by
    intro p hw
    rcases hw with h | h | h
    · rw [hA1r] at h
      exact .inl (Hints.inRange_sub (o := 32 * 5 + 24) (N := 8) (M := 192) (by omega) h)
    · exact .inr ⟨O, hOr, Hints.inRange_sub (o := 24 * kk) (N := 24) hleO
        (Hints.inRange_sub (o := 16) (N := 8) (M := 24) (by decide) h)⟩
    · exact .inr ⟨C, hCr, Hints.inRange_sub (o := 176 * (n % chunkRows)) (N := 176) hleC h⟩
  have hs3 : SameOutside m.dmem st3.data.dmem
      (fun p ↦ InRange (c.slot 1672) 8 p ∨ InRange (hdr + 16#64) 8 p ∨ InRange row 176 p) :=
    fun p hp ↦ hsame p (fun h ↦ hp (.inl h)) (fun h ↦ hp (.inr (.inl h)))
      (fun h ↦ hp (.inr (.inr h)))
  have hreg : ∀ p, InRange (c.slot 1672) 8 p ∨ InRange (hdr + 16#64) 8 p ∨ InRange row 176 p →
      InRegions (s.regions c) p := by
    intro p hw
    rcases hW p hw with hp | ⟨b, hb', hpb⟩
    · exact ⟨_, List.mem_append_left _ List.mem_cons_self, (rows_frame (c := c) hnwF hp).1⟩
    · exact ⟨b, List.mem_append_right _ (LS.mem_blocks.2.2.2.1 hb'), hpb⟩
  have hRB : ∀ bl ∈ rowSetBlocks s.rh, Apart c.rows 192 bl.1 bl.2 := fun bl hbl ↦ by
    rw [hrows']; exact E3.sub_apart hnwF (by decide) (by decide) (hfixB hbl _ hF).symm
  have hdisj : Disjoint ((c.rows, 192) :: rowSetBlocks s.rh) := by
    refine ⟨fun r hr' ↦ ?_, List.Pairwise.cons hRB hrpw⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · show NoWrap c.rows 192
      rw [hrows']; exact E3.sub_noWrap hnwF (by decide) (by decide)
    · exact H.disj.1 r ((E3.rowSet_sublist c s).subset hr')
  have hmapR3 : Mapped st3.data.dmem row 176 := fun i hi ↦
    hk3 _ (E3.sub_mapped hliveC.2.1 hleC i hi)
  have hfs := krow_fields (d := st3.data.dmem) (cs := rowCounts e (esCnt s0.es))
    (br := esBc s0.es e.pc.toNat) hb.tab (by rw [rowCounts_length, countsOf_tab5 hb.tab])
    (fun i hi ↦ by rw [← hb.placed i hi]; exact hrows i (by omega))
    (fun i hi ↦ by rw [← hb.cnts i hi]; exact krow_count (hrows (4 + i / 2) (by omega))) hfW
    (by rw [hb.epc]; exact hpcW) (by rw [hb.efp]; exact hfpW') (by rw [hb.epc]; exact hbrW)
  have hrp : RowPushed m.dmem st3.data.dmem c.rows s.rh s.rh 5
      (rowFields e (rowCounts e (esCnt s0.es)) (esBc s0.es e.pc.toNat)) :=
    RowPushed.of_inChunk H.rows hj hn0 hmod hdisj
      (by rw [hA1]; exact hcntW) hclenW (by rw [hra]; exact hfs)
      fun p h1 h2 h3 ↦ hsame p (by rw [← hA1]; exact h1) h2 (fun h ↦ h3 (by rw [hra, hsz]; exact h))
  have hrps : RowsPushed m.dmem st3.data.dmem c.rows s.rh s.rh (esCnt s.es) (esBc s.es) e := by
    show RowPushed _ _ _ _ _ (tableOf e.ins) _
    rw [hb.tab, hes]; exact hrp
  have hon3 := hon.of_rows hrsp3 hdf3 hk3 hs3 (fun p hw ↦ .inr (hW p hw)) hrps rfl H.rowsForm
  have hst3 : Step c s { s with es := s.es ++ [e], rh := s.rh } [] m st3.data :=
    Step.of_rows hon hk3 hs3 hreg rfl
  have hslot : ∀ p, slotBytes c p → st3.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hs3 p fun hw ↦ (H.rowW_off (hW p hw)).2.2.2.2.2.2.2.1 hp
  refine .done _ (.inl ⟨hpc3, fun p hp ↦ (hslot p hp).trans (hb.keeps p hp),
    _, hon3.withPc (s0.r.pc + 1), Step.trans h0 hon hb.step (hst3.withR _), rfl, by rw [hr], rfl, rfl,
    by rw [hes], hrdi,
    wordAt_keep hb.steps fun p hp ↦ hs3 p fun hw ↦
      H.rowW_not_slot (o := 1232) (n := 8) (by decide) (by decide) (by decide) (hW p hw) hp⟩)

end

#guard_axioms push_inChunkK

end ProverX64V3Clmul.Execute.WalkMem.E5.Row
