module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.RowWalk

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the row pushed into the last chunk

From `5330` (the `Drow` table's `n` rows not a multiple of `CHUNK`: the last chunk has room), the
row's walks (`rowWalk`) push the step's row in place (`RowPushed.of_inChunk`, `On.of_rows`) and
reach the back edge `5720` (`push_inChunk`, `TailPost`). The last chunk is never full there
(`n % CHUNK < CHUNK`), so `grow_one<Drow>` (5339) is excluded.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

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

/-- **The push into the last chunk** (`5330`): the `Drow` table's `n` rows not a multiple of
`CHUNK`, R13 its chunks' pointer, RBX their count, the loop after the bumps (`Bumped`): the row
pushed in place; the back edge `5720` (`TailPost`). -/
theorem push_inChunk (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0) {s s' : LS}
    {a2 a3 : Nat} (hb : Bumped c s0 L m0 (derefBumps s.mem a2 a3) s' m) {n : Nat}
    (hn : RowsAt m.dmem (c.slot 1584) (tableHdr s0.rh 3) n) (hmod : n % chunkRows ≠ 0)
    (h13 : reg m .r13 = (tableHdr s0.rh 3).outer.ptr)
    (hbx : reg m .rbx = BitVec.ofNat 64 (tableHdr s0.rh 3).chunks.length)
    {o1 o2 o3 : Nat} {mode : DerefMode}
    (hins : OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc)) :
    Eventually (step1 Host.exe) (fun st ↦
      TailPost c k s0 L m0 (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) a2 a3 s st ∨
        AtStop st) ⟨m, Host.addrOf (k + 5330)⟩ := by
  set e := emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode) with he
  have hon := hb.run.on
  have H := hon.held
  have hit := hb.run.iter
  obtain ⟨hr, hks, hes, hrh, -⟩ := hb.same
  rw [← hrh] at hn h13 hbx
  set T := tableHdr s'.rh 3 with hT
  have hl : s'.rh.length = 6 := H.rows.1
  have hT3 : T = s'.rh[3] := by simp [hT, tableHdr, List.getD_eq_getElem?_getD, hl]
  have hbound : 24 * n ≤ 2 ^ 64 := H.rows_le (j := 3) (by decide) hn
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
  set C : Region := (ch.ptr, 24 * ch.cap.toNat) with hC
  have hOx : O ∈ (s'.rh[3]).outer.block 24 := by
    rw [← hT3]; simp only [VecHdr.block, hoc0, ite_false, hO, List.mem_singleton]
  have hCx : C ∈ (s'.rh[3]).chunks.flatMap (·.block (rowBytes.getD 3 0)) := by
    rw [← hT3]
    exact List.mem_flatMap.mpr ⟨ch, List.getElem_mem hkl, by
      simp only [VecHdr.block, hcc0, ite_false, hC, List.mem_singleton]; rfl⟩
  have hOr : O ∈ rowSetBlocks s'.rh :=
    mem_rowSetBlocks hl (j := 3) (by decide) (List.mem_append_left _ hOx)
  have hCr : C ∈ rowSetBlocks s'.rh :=
    mem_rowSetBlocks hl (j := 3) (by decide) (List.mem_append_right _ hCx)
  have hrpw : (rowSetBlocks s'.rh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
    H.disj.2.sublist (rowSetBlocks_sublist s')
  have hOC : Apart O.1 O.2 C.1 C.2 :=
    rowSet_apart hl hrpw (i := 3) (j := 3) (by decide) (by decide) hOx (.inr hCx)
  have hfixB : ∀ {bl : Region}, bl ∈ rowSetBlocks s'.rh → ∀ r ∈ c.fixedRegs,
      Apart bl.1 bl.2 r.1 r.2 := by
    intro bl hbl r hr
    have hp := H.disj.2
    unfold LS.regions at hp
    exact ((List.pairwise_append.mp hp).2.2 r hr bl (LS.mem_blocks.2.2.2.1 hbl)).symm
  have hliveO := H.live O (LS.mem_blocks.2.2.2.1 hOr)
  have hliveC := H.live C (LS.mem_blocks.2.2.2.1 hCr)
  have hleO : 24 * kk + 24 ≤ O.2 := by simp only [hO]; omega
  have hleC : 24 * (n % chunkRows) + 24 ≤ C.2 := by simp only [hC]; rw [hcapk]; omega
  set hdr := T.outer.ptr + BitVec.ofNat 64 (24 * kk) with hhdr
  set row := ch.ptr + BitVec.ofNat 64 (24 * (n % chunkRows)) with hrow
  have hnwH : NoWrap hdr 24 := sub_noWrap hliveO.2.2 hleO (by decide)
  have hnwR : NoWrap row 24 := sub_noWrap hliveC.2.2 hleC (by decide)
  have hHR : Apart hdr 24 row 24 := sub_apart hliveO.2.2 hleO (by decide)
    (sub_apart hliveC.2.2 hleC (by decide) hOC.symm).symm
  have hcnt8 : WordAt m.dmem (c.slot 1608) 8 n := by
    rw [show (1608 : Nat) = 1584 + 24 from rfl, c.slot_shift]; exact hn24
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hr ▸ H.fp
  obtain ⟨hEins, hepc, hefp⟩ := emit_deref (c := c) (s0 := s0) hins (E1.wordAt_lt hit.1)
    (E1.wordAt_lt hfpW)
  refine rowWalk hpl hon (FrameAt.of_on hon) hon.df hk64 hn1 hr16 hnwH
    (sub_mapped hliveO.2.1 hleO) (fun r hr ↦ sub_apart hliveO.2.2 hleO (by decide) (hfixB hOr r hr))
    hnwR (sub_mapped hliveC.2.1 hleC)
    (fun r hr ↦ sub_apart hliveC.2.2 hleC (by decide) (hfixB hCr r hr)) hHR
    (by rw [← hcapk]; exact hhdrk.1) hhdrk.2.1 hhdrk.2.2.1 hcnt8 hit.1 hfpW h13
    (by rw [← hlenk]; exact hbx) hEins hepc hefp
    fun st3 hpc3 hrsp3 hdf3 hk3 hsame hcntW hclenW ⟨cs, br, hcs, hfs⟩ hrdi ↦ ?_
  -- The push, in place.
  have hnwF : NoWrap (c.R - 8#64) frameBytes := hon.frame_noWrap
  have hF : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hrows : c.rows = c.R - 8#64 + BitVec.ofNat 64 1496 := R_add c.R 1496 1488 rfl
  have hrows96 : c.rows + BitVec.ofNat 64 (32 * 3) = c.slot 1584 := by
    simp only [Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl
  have hA1 : c.rows + BitVec.ofNat 64 (32 * 3) + 24#64 = c.slot 1608 := by
    rw [hrows96, show (1608 : Nat) = 1584 + 24 from rfl, c.slot_shift]
  have hA1r : c.slot 1608 = c.rows + BitVec.ofNat 64 120 := by
    simp only [Ctx.rows, Ctx.slot, BitVec.add_assoc]; rfl
  have hra : rowAddr T (rowBytes.getD 3 0) n = row := by
    show (T.chunks.getD (n / chunkRows) ⟨0, 0⟩).ptr + BitVec.ofNat 64 (24 * (n % chunkRows)) = row
    rw [← hkk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl, Option.getD_some]
  -- A byte the leaf wrote is the `RowSet`'s or a block's (`RowW`).
  have hW : ∀ p, InRange (c.slot 1608) 8 p ∨ InRange (hdr + 16#64) 8 p ∨ InRange row 24 p →
      RowW c s' p := by
    intro p hw
    rcases hw with h | h | h
    · rw [hA1r] at h
      exact .inl (Hints.inRange_sub (o := 120) (N := 8) (M := 192) (by decide) h)
    · exact .inr ⟨O, hOr, Hints.inRange_sub (o := 24 * kk) (N := 24) hleO
        (Hints.inRange_sub (o := 16) (N := 8) (M := 24) (by decide) h)⟩
    · exact .inr ⟨C, hCr, Hints.inRange_sub (o := 24 * (n % chunkRows)) (N := 24) hleC h⟩
  have hs3 : SameOutside m.dmem st3.data.dmem
      (fun p ↦ InRange (c.slot 1608) 8 p ∨ InRange (hdr + 16#64) 8 p ∨ InRange row 24 p) :=
    fun p hp ↦ hsame p (fun h ↦ hp (.inl h)) (fun h ↦ hp (.inr (.inl h)))
      (fun h ↦ hp (.inr (.inr h)))
  have hreg : ∀ p, InRange (c.slot 1608) 8 p ∨ InRange (hdr + 16#64) 8 p ∨ InRange row 24 p →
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
    · exact H.disj.1 r ((rowSetBlocks_sublist s').subset hr)
  have hrp : RowPushed m.dmem st3.data.dmem c.rows s'.rh s'.rh 3 (rowFields e cs br) :=
    RowPushed.of_inChunk H.rows (by decide) (by rw [hrows96]; exact hn0) hmod hdisj
      (by rw [hA1]; exact hcntW) hclenW (by rw [hra]; exact hfs)
      fun p h1 h2 h3 ↦ hsame p (by rw [← hA1]; exact h1) h2 (fun h ↦ h3 (by rw [hra]; exact h))
  have hrps : RowsPushed m.dmem st3.data.dmem c.rows s'.rh s'.rh e :=
    ⟨cs, br, by obtain ⟨_, _, _, _, hI⟩ := hEins; rw [hI]; exact hcs, by
      obtain ⟨_, _, _, _, hI⟩ := hEins; rw [hI]; exact hrp⟩
  have hon3 := hon.of_rows hrsp3 hdf3 hk3 hs3 (fun p hw ↦ .inr (hW p hw)) hrps rfl
  have hst3 : Step c s' { s' with es := s'.es ++ [e], rh := s'.rh } [] m st3.data :=
    Step.of_rows hon hk3 hs3 hreg rfl
  have hslot : ∀ p, slotBytes c p → st3.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    hs3 p fun hw ↦ (H.rowW_off (hW p hw)).2.2.2.2.2.2.2.1 hp
  refine .done _ (.inl ⟨hpc3, fun p hp ↦ (hslot p hp).trans (hb.run.keeps p hp),
    { s' with es := s'.es ++ [e], rh := s'.rh, r := { s'.r with pc := s0.r.pc + 1 } },
    hon3.withPc (s0.r.pc + 1),
    (Step.trans h0 hon hb.run.step hst3).withR { s'.r with pc := s0.r.pc + 1 },
    hb.mem, by rw [hr], hks, by rw [hes], hrdi,
    wordAt_keep hit.2.2.2.1 fun p hp ↦ hs3 p fun hw ↦
      H.rowW_not_slot (o := 1232) (n := 8) (by decide) (by decide) (by decide) (hW p hw) hp⟩)

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
