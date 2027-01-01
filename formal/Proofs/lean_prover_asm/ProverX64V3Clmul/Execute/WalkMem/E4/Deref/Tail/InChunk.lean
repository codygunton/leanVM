module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.RowWalk
public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the row pushed into the last chunk

From `5330` (the `Drow` table's `n` rows not a multiple of `CHUNK`: the last chunk has room), the
row's walks (`rowWalk`) push the step's row in place (`RowPushed.of_inChunk`, `On.of_rows`) and
reach the back edge `5720` (`push_inChunk`, `TailPost`). The last chunk is never full there
(`n % CHUNK < CHUNK`), so `grow_one<Drow>` (5339) is excluded.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3
open ProverAsm.Model.Execute (emitOf)
open LeanVM.Semantics (DerefMode)

@[expose] public section

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 m : MachineData}

omit [Host] in
/-- **The step's row's fields**: a `DEREF`'s emit has the instruction's kind, the pc and `fp`. -/
theorem emit_deref {o1 o2 o3 : Nat} {mode : DerefMode}
    (hins : OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc))
    (hpc : s0.r.pc < 2 ^ 32) (hfp : s0.r.fp < 2 ^ 32) :
    (∃ a b c' d', (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)).ins = .deref a b c' d') ∧
      (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)).pc.toNat = s0.r.pc ∧
      (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)).fp.toNat = s0.r.fp := by
  refine ⟨?_, ?_, ?_⟩
  · revert hins
    simp only [emitOf]
    cases ProverAsm.Model.Trace.insAt c.prog s0.r.pc <;> simp [OpIns]
  · simp only [emitOf]; exact Nat.mod_eq_of_lt hpc
  · simp only [emitOf]; exact Nat.mod_eq_of_lt hfp

/-- **A region apart from the frame** has no byte at `R` or above. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.not_above {L : Nat} {s : LS} (h : On c s L m)
    {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (hap : Apart a n (c.R - 8#64) frameBytes)
    {p : BitVec 64} (hp : InRange a n p) : ¬ InRange c.R walkFrame p := fun hR ↦
  not_inRange_of_apart hap hnw h.frame_noWrap hp (h.above_R hR).1

/-- **A step's row of three counts** (its table's rows `24` bytes): the pc, `fp`, the counts, the
bytecode count, as `u32`s. -/
def RowOf3 (e : ProverAsm.Model.Trace.Emit) : Prop :=
  countsOf e.ins = 3 ∧ ∀ (cs : List Nat) br, cs.length = 3 → rowFields e cs br =
    [(0, 4, e.pc.toNat), (4, 4, e.fp.toNat), (8, 4, cs.getD 0 0), (12, 4, cs.getD 1 0),
      (16, 4, cs.getD 2 0), (20, 4, br)]

/-- **The push into the last chunk** (`D.i0`, `RowWalksAt D`): the table `D.j`'s `n` rows (24
bytes each) not a multiple of `CHUNK`, `D.rP` its chunks' pointer, RBX their count, the loop at `s'`
(`PushRun`): the row of the step `e` (on that table, `RowOf3`, its counts from the sources
`D.CountsAt`, the steps' `rowCounts` and `esBc`) pushed in place; `D.iE` (`PushOut`). -/
theorem push_inChunkG {D : PushCode} (hW : RowWalksAt D) (hj : D.j < 6)
    (hsz : rowBytes.getD D.j 0 = 24) (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    {s' : LS} (hb : PushRun c s0 L m0 s' m) {n : Nat}
    (hn : RowsAt m.dmem (c.slot D.t) (tableHdr s0.rh D.j) n) (hmod : n % chunkRows ≠ 0)
    (h13 : reg m D.rP = (tableHdr s0.rh D.j).outer.ptr)
    (hbx : reg m .rbx = BitVec.ofNat 64 (tableHdr s0.rh D.j).chunks.length)
    {e : ProverAsm.Model.Trace.Emit} (htab : tableOf e.ins = D.j) (he3 : RowOf3 e)
    (hepc : e.pc.toNat = s0.r.pc) (hefp : e.fp.toNat = s0.r.fp) {u0 u1 u2 ub : Nat}
    (hC : D.CountsAt c m u0 u1 u2 ub) (hcsE : [u0, u1, u2] = rowCounts e (esCnt s0.es))
    (hbrE : ub = esBc s0.es e.pc.toNat) :
    Eventually (step1 Host.exe) (fun st ↦ PushOut c k D s0 L m0 m e s'.mem st ∨ AllocAbort st)
      ⟨m, Host.addrOf (k + D.i0)⟩ := by
  have hon := hb.on
  have H := hon.held
  obtain ⟨hr, hks, hes, hrh, hhk⟩ := hb.same
  rw [← hrh] at hn h13 hbx
  have hta : c.rows + BitVec.ofNat 64 (32 * D.j) = c.slot D.t := rows_slot c D.j
  rw [← hta] at hn
  set T := tableHdr s'.rh D.j with hT
  have hl : s'.rh.length = 6 := H.rows.1
  have hT3 : T = s'.rh[D.j] := by simp [hT, tableHdr, List.getD_eq_getElem?_getD, hl, hj]
  have hbound : 24 * n ≤ 2 ^ 64 := hsz ▸ H.rows_le hj hn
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
  have hn1 : n + 1 < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : n + 1 < 24 * n) hbound
  -- The chunks' `Vec`'s block `O` and the last chunk's `C`, blocks of the loop.
  set O : Region := (T.outer.ptr, 24 * T.outer.cap.toNat) with hO
  set C : Region := (ch.ptr, 24 * ch.cap.toNat) with hCd
  have hOx : O ∈ (s'.rh[D.j]).outer.block 24 := by
    rw [← hT3]; simp only [VecHdr.block, hoc0, ite_false, hO, List.mem_singleton]
  have hCx : C ∈ (s'.rh[D.j]).chunks.flatMap (·.block (rowBytes.getD D.j 0)) := by
    rw [← hT3, hsz]
    exact List.mem_flatMap.mpr ⟨ch, List.getElem_mem hkl, by
      simp only [VecHdr.block, hcc0, ite_false, hCd, List.mem_singleton]⟩
  have hOr : O ∈ rowSetBlocks s'.rh :=
    mem_rowSetBlocks hl hj (List.mem_append_left _ hOx)
  have hCr : C ∈ rowSetBlocks s'.rh :=
    mem_rowSetBlocks hl hj (List.mem_append_right _ hCx)
  have hrpw : (rowSetBlocks s'.rh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
    H.disj.2.sublist (rowSet_sublist c s')
  have hOC : Apart O.1 O.2 C.1 C.2 :=
    rowSet_apart hl hrpw hj hj hOx (.inr hCx)
  have hfixB : ∀ {bl : Region}, bl ∈ rowSetBlocks s'.rh → ∀ r ∈ c.fixedRegs,
      Apart bl.1 bl.2 r.1 r.2 := by
    intro bl hbl r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr bl (LS.mem_blocks.2.2.2.1 hbl)).symm
  have hliveO := H.live O (LS.mem_blocks.2.2.2.1 hOr)
  have hliveC := H.live C (LS.mem_blocks.2.2.2.1 hCr)
  have hleO : 24 * kk + 24 ≤ O.2 := by simp only [hO]; omega
  have hleC : 24 * (n % chunkRows) + 24 ≤ C.2 := by simp only [hCd]; rw [hcapk]; omega
  set hdr := T.outer.ptr + BitVec.ofNat 64 (24 * kk) with hhdr
  set row := ch.ptr + BitVec.ofNat 64 (24 * (n % chunkRows)) with hrow
  have hnwH : NoWrap hdr 24 := sub_noWrap hliveO.2.2 hleO (by decide)
  have hnwR : NoWrap row 24 := sub_noWrap hliveC.2.2 hleC (by decide)
  have hHR : Apart hdr 24 row 24 := sub_apart hliveO.2.2 hleO (by decide)
    (sub_apart hliveC.2.2 hleC (by decide) hOC.symm).symm
  have hcnt8 : WordAt m.dmem (c.slot (D.t + 24)) 8 n := by
    rw [c.slot_shift, ← hta]; exact hn24
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hr ▸ H.fp
  refine rowWalk hW hj hpl hon (FrameAt.of_on hon) hon.df hk64 hn1 hr16 hnwH
    (sub_mapped hliveO.2.1 hleO) (fun r hr ↦ sub_apart hliveO.2.2 hleO (by decide) (hfixB hOr r hr))
    hnwR (sub_mapped hliveC.2.1 hleC)
    (fun r hr ↦ sub_apart hliveC.2.2 hleC (by decide) (hfixB hCr r hr)) hHR
    (by rw [← hcapk]; exact hhdrk.1) hhdrk.2.1 hhdrk.2.2.1 hcnt8 hb.pc hfpW h13
    (by rw [← hlenk]; exact hbx) he3.2 hepc hefp hC
    fun st3 hpc3 hrsp3 hdf3 hk3 hsame hcntW hclenW hfs hrdi hK3 ↦ ?_
  -- The push, in place.
  have hnwF : NoWrap (c.R - 8#64) frameBytes := hon.frame_noWrap
  have hF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hrows : c.rows = c.R - 8#64 + BitVec.ofNat 64 1496 := R_add c.R 1496 1488 rfl
  have hA1 : c.rows + BitVec.ofNat 64 (32 * D.j) + 24#64 = c.slot (D.t + 24) := by
    rw [hta, c.slot_shift]
  have hA1r : c.slot (D.t + 24) = c.rows + BitVec.ofNat 64 (32 * D.j + 24) := by
    simp only [PushCode.t, Ctx.rows, Ctx.slot, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  have hra : rowAddr T (rowBytes.getD D.j 0) n = row := by
    rw [hsz]
    show (T.chunks.getD (n / chunkRows) ⟨0, 0⟩).ptr + BitVec.ofNat 64 (24 * (n % chunkRows)) = row
    rw [← hkk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  -- A byte the leaf wrote is the `RowSet`'s or a block's (`RowW`).
  have hW : ∀ p, InRange (c.slot (D.t + 24)) 8 p ∨ InRange (hdr + 16#64) 8 p ∨ InRange row 24 p →
      RowW c s' p := by
    intro p hw
    rcases hw with h | h | h
    · rw [hA1r] at h
      exact .inl (Hints.inRange_sub (o := 32 * D.j + 24) (N := 8) (M := 192) (by omega) h)
    · exact .inr ⟨O, hOr, Hints.inRange_sub (o := 24 * kk) (N := 24) hleO
        (Hints.inRange_sub (o := 16) (N := 8) (M := 24) (by decide) h)⟩
    · exact .inr ⟨C, hCr, Hints.inRange_sub (o := 24 * (n % chunkRows)) (N := 24) hleC h⟩
  have hs3 : SameOutside m.dmem st3.data.dmem
      (fun p ↦ InRange (c.slot (D.t + 24)) 8 p ∨ InRange (hdr + 16#64) 8 p ∨ InRange row 24 p) :=
    fun p hp ↦ hsame p (fun h ↦ hp (.inl h)) (fun h ↦ hp (.inr (.inl h)))
      (fun h ↦ hp (.inr (.inr h)))
  have hreg : ∀ p, InRange (c.slot (D.t + 24)) 8 p ∨ InRange (hdr + 16#64) 8 p ∨ InRange row 24 p →
      InRegions (s'.regions c) p := by
    intro p hw
    rcases hW p hw with hp | ⟨b, hb, hpb⟩
    · exact ⟨_, List.mem_append_left _ List.mem_cons_self, (rows_frame (c := c) hnwF hp).1⟩
    · exact ⟨b, List.mem_append_right _ (LS.mem_blocks.2.2.2.1 hb), hpb⟩
  have hRB : ∀ bl ∈ rowSetBlocks s'.rh, Apart c.rows 192 bl.1 bl.2 := fun bl hbl ↦ by
    rw [hrows]; exact sub_apart hnwF (by decide) (by decide) (hfixB hbl _ hF).symm
  have hdisj : Disjoint ((c.rows, 192) :: rowSetBlocks s'.rh) := by
    refine ⟨fun r hr ↦ ?_, List.Pairwise.cons hRB hrpw⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · show NoWrap c.rows 192
      rw [hrows]; exact sub_noWrap hnwF (by decide) (by decide)
    · exact H.disj.1 r ((rowSet_sublist c s').subset hr)
  have hrp : RowPushed m.dmem st3.data.dmem c.rows s'.rh s'.rh D.j (rowFields e [u0, u1, u2] ub) :=
    RowPushed.of_inChunk H.rows hj hn0 hmod hdisj
      (by rw [hA1]; exact hcntW) hclenW (by rw [hra]; exact hfs)
      fun p h1 h2 h3 ↦ hsame p (by rw [← hA1]; exact h1) h2 (fun h ↦ h3 (by rw [hra, hsz]; exact h))
  have hrps : RowsPushed m.dmem st3.data.dmem c.rows s'.rh s'.rh (esCnt s'.es) (esBc s'.es) e := by
    unfold RowsPushed
    rw [hes, ← hcsE, ← hbrE, htab]
    exact hrp
  have hon3 := hon.of_rows hrsp3 hdf3 hk3 hs3 (fun p hw ↦ .inr (hW p hw)) hrps rfl H.rowsForm
  have hst3 : Step c s' { s' with es := s'.es ++ [e], rh := s'.rh } [] m st3.data :=
    Step.of_rows hon hk3 hs3 hreg rfl
  have hslot : ∀ p, slotBytes c p → st3.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hs3 p fun hw ↦ (H.rowW_off (hW p hw)).2.2.2.2.2.2.2.1 hp
  -- The frame above `R`: off the table, the leaf wrote none of it.
  have hfk3 : FrameKept c D.j m st3.data := fun p hp ht ↦ hs3 p fun hw ↦ by
    rcases hw with h | h | h
    · exact ht (Hints.inRange_sub (o := 24) (N := 8) (M := 32) (by decide) (by rw [hA1]; exact h))
    · exact hon.not_above hnwH (sub_apart hliveO.2.2 hleO (by decide) (hfixB hOr _ hF))
        (Hints.inRange_sub (o := 16) (N := 8) (M := 24) (by decide) h) hp
    · exact hon.not_above hnwR (sub_apart hliveC.2.2 hleC (by decide) (hfixB hCr _ hF)) h hp
  refine .done _ (.inl ⟨hpc3, fun p hp ↦ (hslot p hp).trans (hb.keeps p hp), hfk3, hK3,
    { s' with es := s'.es ++ [e], rh := s'.rh }, hon3, Step.trans h0 hon hb.step hst3,
    rfl, hr, hks, by rw [hes], hhk, hrdi,
    wordAt_keep hb.steps fun p hp ↦ hs3 p fun hw ↦
      H.rowW_not_slot (o := 1232) (n := 8) (by decide) (by decide) (by decide) (hW p hw) hp,
    fun n' hn' ↦ by
      obtain rfl : n' = n := wordAt_unique (d := m.dmem) hn' hn24
      refine ⟨by rw [hA1]; exact hcntW, ?_⟩
      rw [← hcsE, ← hbrE]
      show ∀ f ∈ _, WordAt _ (rowAddr T _ _ + _) _ _
      rw [hra]
      exact hfs⟩)

omit [Host] in
/-- `Deref`'s step: its row's three counts, on the `Drow` table (`3`). -/
theorem emit_deref3 {o1 o2 o3 : Nat} {mode : DerefMode}
    (hins : OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc)) :
    tableOf (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)).ins = 3 ∧
      RowOf3 (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) := by
  obtain ⟨a, b, c', d', hI⟩ : ∃ a b c' d', (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)).ins =
      .deref a b c' d' := by
    revert hins
    simp only [emitOf]
    cases ProverAsm.Model.Trace.insAt c.prog s0.r.pc <;> simp [OpIns]
  refine ⟨by rw [hI]; rfl, by rw [hI]; rfl, fun cs br hcs ↦ ?_⟩
  simp only [rowFields, hI]
  match cs, hcs with
  | [x, y, z], _ => rfl

omit [Host] in
/-- `Deref`'s row's counts' frame word, `720(%rsp)`, lies below the `RowSet`. -/
theorem derefPush_low : derefPush.Low := ⟨by decide, fun o h ↦ by simp [derefPush] at h⟩

/-- **`Deref`'s cut at its push**, from the bumps. -/
theorem Bumped.pushRun {x : ProverAsm.Model.Execute.Mem ProverAsm.Model.Hints.GPow} {s' : LS}
    (hb : Bumped c s0 L m0 x s' m) : PushRun c s0 L m0 s' m :=
  ⟨hb.run.on, hb.run.step, hb.run.keeps, hb.run.iter.1, hb.run.iter.2.2.2.1, hb.same⟩

/-- **The push into the last chunk** (`5330`): the `Drow` table's `n` rows not a multiple of
`CHUNK`, R13 its chunks' pointer, RBX their count, the loop after the bumps (`Bumped`): the row
pushed in place; the back edge `5720` (`TailPost`). `push_inChunkG` of `derefPush`. -/
theorem push_inChunk (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {s s' : LS}
    {a2 a3 : Nat} (hb : Bumped c s0 L m0 (derefBumps s.mem a2 a3) s' m) {n : Nat}
    (hn : RowsAt m.dmem (c.slot 1584) (tableHdr s0.rh 3) n) (hmod : n % chunkRows ≠ 0)
    (h13 : reg m .r13 = (tableHdr s0.rh 3).outer.ptr)
    (hbx : reg m .rbx = BitVec.ofNat 64 (tableHdr s0.rh 3).chunks.length)
    {o1 o2 o3 : Nat} {mode : DerefMode}
    (hins : OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc))
    {u0 u1 u2 ub : Nat} (hC : derefPush.CountsAt c m u0 u1 u2 ub)
    (hcsE : [u0, u1, u2] = rowCounts (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) (esCnt s0.es))
    (hbrE : ub = esBc s0.es s0.r.pc) :
    Eventually (step1 Host.exe) (fun st ↦
      TailPost c k s0 L m0 (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) a2 a3 s st ∨
        AllocAbort st) ⟨m, Host.addrOf (k + 5330)⟩ := by
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hb.same.1 ▸ hb.run.on.held.fp
  obtain ⟨-, hepc, hefp⟩ := emit_deref (c := c) (s0 := s0) hins (E1.wordAt_lt hb.run.iter.1)
    (E1.wordAt_lt hfpW)
  obtain ⟨htab, he3⟩ := emit_deref3 (c := c) (s0 := s0) hins
  refine (push_inChunkG rowWalks_deref (by decide) rfl hpl h0 hb.pushRun hn hmod h13 hbx htab he3
    hepc hefp hC hcsE (by rw [hepc]; exact hbrE)).mono fun st ↦ Or.imp_left fun h ↦ ?_
  have H := h.post rfl
  rwa [hb.mem] at H

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
