module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Bumps
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: `bump` on an own cell

`ac` the segment's own (`s.own ac`), its page below the pages' count:

- `entry_page`: the entry to `pageCut` (9278), `ensure`'s `used` written;
- `page_cell`: `pageCut` to `cellCut` (9282), the page's pointer and the cell's address;
- `cell_tag`: `cellCut` to the table's drain (`tagCut`), the cell's count, `counts` and `nbump`
  raised: `bump(ac)` done (`bump_own_eq`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads low32_ofNat shr16 add1_64 ult64 eq64
  ult32 eq32)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (toNat_ofNat_lt)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## The values -/

theorem mul8_ofNat (j : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, Sym.low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  omega

theorem mul1_ofNat (j : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 j := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, Sym.low, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
    BitVec.toNat_ofNat]
  omega

variable [Kraken.Labels]

/-- `used = max(used, ac + 1)`, as `cmova` forms it. -/
theorem usedS_eval {env : Env} {u ac : Nat} (h30 : env.vars 30 = BitVec.ofNat 64 ac)
    (hu : (Sym.load 1 248 8).eval env = BitVec.ofNat 64 u) (hul : u < 2 ^ 64)
    (hac : ac + 1 < 2 ^ 64) : usedS.eval env = BitVec.ofNat 64 (max u (ac + 1)) := by
  have h1 : ac1S.eval env = BitVec.ofNat 64 (ac + 1) := by
    simp only [ac1S, acS, Sym.eval, h30]; exact add1_64 ac
  have hu' : env.load 1 248 8 = BitVec.ofNat 64 u := hu
  simp only [usedS, Sym.eval, SBool.eval, h1, hu', ult64 hac hul, eq64 hac hul]
  split
  · next hc =>
    simp at hc
    rw [Nat.max_eq_right (by omega)]
  · next hc =>
    simp at hc
    rw [Nat.max_eq_left (by omega)]

/-- The page table's slot of `ac`'s page. -/
theorem slot_eval {env : Env} {pgt : BitVec 64} {ac : Nat}
    (h30 : env.vars 30 = BitVec.ofNat 64 ac) (hac : ac < 2 ^ 32)
    (hp : (Sym.load 1 72 8).eval env = BitVec.ofNat 64 pgt.toNat) :
    slotAddr.eval env = pgt + BitVec.ofNat 64 (8 * (ac / pageCells)) := by
  simp only [slotAddr, ptS, pageIdx, acS, eval_mkAdd64, eval_mkBin, Sym.eval, h30]
  rw [show (Sym.load 1 72 8).eval env = env.load 1 72 8 from rfl] at hp
  rw [hp, BitVec.ofNat_toNat, BitVec.setWidth_eq, shr16 hac, mul8_ofNat]

/-- The cell's offset in its page, `32 (ac mod 2^16)`. -/
theorem cellOff_eval {env : Env} {ac : Nat} (h30 : env.vars 30 = BitVec.ofNat 64 ac) :
    cellOffS.eval env = BitVec.ofNat 64 (cellBytes * (ac % pageCells)) := by
  have hx : ac % 2 ^ 64 % 65536 = ac % 65536 := by omega
  have e1 : (Sym.un (.bytes 0 2) .W64 acS).eval env = BitVec.ofNat 64 (ac % 65536) := by
    simp only [acS, Sym.eval, h30, UnOp.apply, Sym.bytesOf, BitVec.toNat_ofNat]
    norm_num
  have e2 : (Sym.un (.zext .W16) .W32 (.un (.bytes 0 2) .W64 acS)).eval env =
      BitVec.ofNat 64 (ac % 65536) := by
    rw [Sym.eval, e1]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [cellOffS, Sym.eval, e2]
  apply BitVec.eq_of_toNat_eq
  have hm : ac % 65536 < 65536 := Nat.mod_lt _ (by decide)
  simp only [Sym.eval, BinOp.apply, ext, Sym.low, Width.bits, shiftCount, shiftMask,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    cellBytes, pageCells]
  norm_num
  omega

/-- The own cell's address. -/
theorem cellAddr_eval {env : Env} {pg : Nat → BitVec 64} {ac : Nat} {x : Sym}
    (h30 : env.vars 30 = BitVec.ofNat 64 ac) (hx : x.eval env = pg (ac / pageCells)) :
    (cellAddrS x).eval env = cellAddr pg ac := by
  simp only [cellAddrS, eval_mkAdd64, eval_mkBin, Sym.eval, hx, cellOff_eval h30, mul1_ofNat]
  rfl

end

/-! ## The edges -/

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **The entry to `pageCut`** (`ac` own, its page in range): `ensure`'s `used`. -/
theorem entry_page (P : r.Pre) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k entry r.qE g st) (hm : Match (entry.envAt k g st.data) wEntry.S2 st'.data)
    (hpc : st'.pc = Host.addrOf (k + pageCut.i)) (hown : r.s.own r.ac = true)
    (hpg : r.ac / pageCells < r.c.n) :
    r.At k pageCut r.qPage (gOf σPage (entry.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, σc, hc, tbc, hS, -⟩ := hA.p
  have hrs : entry.rs = rs0 ++ [] := rfl
  obtain ⟨h0, h1, h2, -, hvars⟩ := env_gh (k := k) hrs hg (d := st.data)
  have H := hS.step.held
  have L : SegLoads (entry.envAt k g st.data) hc r.s r.c.pgt r.c.n := loads hrs hg H
  have hacl := ac_lt P
  have h30 : (entry.envAt k g st.data).vars 30 = BitVec.ofNat 64 r.ac := (hvars 30).trans hg.ac
  obtain ⟨hok, hcov⟩ := ok_entryPage
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  have hu : WordAt st'.data.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (r.ac + 1)) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 248) (n := 8) (by decide) (v := usedS)
      (fun i hi ↦ by rw [mem_entryPage]; exact findWrite_head hi)
      (usedS_eval h30 L.used L.lt.2.2.2.2.2.1 (by omega))
      (by have := L.lt.2.2.2.2.2.1; simp only [Nat.max_def]; split <;> omega) (by decide)
  have hw : SameOutside st.data.dmem st'.data.dmem (InRange (r.c.sa + 248#64) 8) :=
    hso.mono fun a ha ↦ inLim_one (j := 1) (lo := 248) (hi := 256) h1 hnwS (by decide) ha
  have hSeg : r.Seg σc hc r.s1 tbc st'.data :=
    leaf_seg (sc' := r.s1) P hrs (rsp_cuts _ (by simp [cuts])) hA hS hm hok (by decide)
      (fun a ⟨q, hq, _⟩ ↦ by simp at hq) rfl rfl (H.ensure hk (fun p _ hp ↦ hw p hp) hu)
  -- The page's slot.
  have hslot : gOf σPage (entry.envAt k g st.data) 21 =
      r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / pageCells)) := slot_eval h30 hacl L.pgt
  set g' := gOf σPage (entry.envAt k g st.data) with hg'
  have hg2 : r.Gh g' := gh_of (k := k) (A := entry) (d := st.data) (by decide) hg
  have H' := hSeg.step.held
  have hx : (r.c.pgt, 8 * r.c.n) ∈ segRegions r.c.sa r.c.ga r.c.pgt r.c.n r.c.pg r.h r.c.gh
      r.s.mem.g := by simp [segRegions]
  have hnwP : NoWrap r.c.pgt (8 * r.c.n) := P.on.held.disj.1 _ hx
  have hle : 8 * (r.ac / pageCells) + 8 ≤ 8 * r.c.n := by omega
  have hin : ∀ i < 8, InRange r.c.pgt (8 * r.c.n)
      (r.c.pgt + BitVec.ofNat 64 (8 * (r.ac / pageCells)) + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_off0 (by omega)
  refine next hA hm hpc hok hcov (by decide) (by decide) ?_ ?_ rfl
    ⟨hown, hpg, ⟨σc, hc, tbc, hSeg, trivial⟩, hslot⟩
  · -- the page's slot, read-only, the page table's
    refine fresh2_at (more := []) (j := 21) (len := 8) rfl (by decide) hg2 ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by decide) h) (fun q hq ↦ by cases hq) ?_ (fun h ↦ absurd h (by decide))
    · rw [hslot]; intro i hi
      have := H'.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (8 * (r.ac / pageCells) + i) (by omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [hslot]; exact (nw_sub hnwP hle (by decide)).1
    · rw [hslot]; exact apart_sub hnwP hle (by decide) (Hints.apart_symm (P.fr.seg _ hx))
    · rw [hslot]
      exact apart_sub hnwP hle (by decide)
        (Hints.apart_symm ((List.pairwise_cons.mp P.on.held.disj.2).1 (r.c.pgt, 8 * r.c.n)
          (List.mem_cons_of_mem _ List.mem_cons_self)))
    · intro _ i hi; rw [hslot]; exact not_O_pgt P (hin i hi)
  · intro q hq
    simp only [pageCut, mkCut, List.mem_singleton] at hq
    subst hq
    have hreg := regions_gh (k := k) (B := pageCut) (more := [(21, 8)]) rfl hg2 (d := st'.data)
    have L' : SegLoads (pageCut.envAt k g' st'.data) hc r.s1 r.c.pgt r.c.n :=
      loads (more := [(21, 8)]) rfl hg2 H'
    have h30' : (pageCut.envAt k g' st'.data).vars 30 = BitVec.ofNat 64 r.ac := hg2.ac
    show slotAddr.eval _ = (pageCut.envAt k g' st'.data).base 3 + BitVec.ofInt 64 0
    rw [slot_eval (env := pageCut.envAt k g' st'.data) h30' hacl L'.pgt,
      Env.base_eq (by rw [hreg]; rfl), ← hslot, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]

/-- **`pageCut` to `cellCut`**: the page's pointer (the slot's word), the cell's address. -/
theorem page_cell (P : r.Pre) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k pageCut r.qPage g st) (hm : Match (pageCut.envAt k g st.data) wPage.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + cellCut.i)) :
    r.At k cellCut r.qCell (gOf σCell (pageCut.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hown, hpg, ⟨σc, hc, tbc, hS, -⟩, hslot⟩ := hA.p
  have hrs : pageCut.rs = rs0 ++ [(21, 8)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨hok, hcov⟩ := ok_pageCell
  obtain ⟨hSeg, he⟩ := leaf_seg0 P hrs (rsp_cuts _ (by simp [cuts])) hA hS hm hok
  have H := hS.step.held
  have hacl := ac_lt P
  have h30 : (pageCut.envAt k g st.data).vars 30 = BitVec.ofNat 64 r.ac := hg.ac
  -- The page's pointer, the slot's word.
  have hpw := H.page _ hpg
  have h31 : gOf σCell (pageCut.envAt k g st.data) 31 = r.c.pg (r.ac / pageCells) := by
    show (Sym.load 3 0 8).eval (pageCut.envAt k g st.data) = _
    rw [Reads.load_of (v := (r.c.pg (r.ac / pageCells)).toNat) (Env.base_eq (by rw [hreg]; rfl))
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hslot]; exact hpw),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h22 : gOf σCell (pageCut.envAt k g st.data) 22 = cellAddr r.c.pg r.ac :=
    cellAddr_eval (x := .load 3 0 8) h30 h31
  set g' := gOf σCell (pageCut.envAt k g st.data) with hg'
  have hg2 : r.Gh g' := gh_of (k := k) (A := pageCut) (d := st.data) (by decide) hg
  have H' := hSeg.step.held
  have hacn : r.ac < pageCells * r.c.n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)] at hpg; rw [Nat.mul_comm]; exact hpg
  obtain ⟨-, -, hj⟩ := cellAddr_toNat H hacn
  have hpr : (r.c.pg (r.ac / pageCells), cellBytes * pageCells) ∈ pageRegs r.c.pg r.c.n :=
    List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
  have hpm := page_mem (sa := r.c.sa) (ga := r.c.ga) (pgt := r.c.pgt) (pg := r.c.pg) (h := hc)
    (gh := r.c.gh) hj r.s1.mem.g
  have hnwP := H.disj.1 _ hpm
  have hm32 := Nat.mod_lt r.ac (show 0 < pageCells by decide)
  have hle : cellBytes * (r.ac % pageCells) + cellBytes ≤ cellBytes * pageCells := by
    unfold cellBytes; omega
  have hcell : cellAddr r.c.pg r.ac =
      r.c.pg (r.ac / pageCells) + BitVec.ofNat 64 (cellBytes * (r.ac % pageCells)) := rfl
  have hpm0 := page_mem (sa := r.c.sa) (ga := r.c.ga) (pgt := r.c.pgt) (pg := r.c.pg) (h := r.h)
    (gh := r.c.gh) hj r.s.mem.g
  refine next hA hm hpc hok hcov (by decide) (by decide) ?_ ?_ rfl
    ⟨hown, hpg, ⟨σc, hc, tbc, hSeg, trivial⟩, h31, h22⟩
  · -- the own cell, born
    refine fresh2_at (more := []) (j := 22) (len := 32) rfl (by decide) hg2 ?_ ?_ ?_ ?_ ?_
      (fun q hq ↦ by cases hq) (fun h ↦ absurd (by decide) h) ?_
    · rw [h22, hcell]; intro i hi
      have := H'.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩))))
        (cellBytes * (r.ac % pageCells) + i) (by unfold cellBytes at *; omega)
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [h22, hcell]; exact (nw_sub hnwP hle (by decide)).1
    · rw [h22, hcell]
      exact apart_sub hnwP hle (by decide) (Hints.apart_symm ((Seg.frameOk P hS).1.seg _ hpm))
    · rw [h22, hcell]
      exact apart_sub hnwP hle (by decide)
        (Hints.apart_symm ((List.pairwise_cons.mp H.disj.2).1 _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hpr))))))
    · intro _; rw [h22, hcell]
      exact apart_sub hnwP hle (by decide) (apart_got hnwP (by unfold cellBytes pageCells; omega)
        (H.got _ hpm) (got_facts P).2.1)
    · intro _ i hi
      refine .inl (.inl (.inr (.inr (.inr (.inl ⟨r.ac, hacn, hown, ?_⟩)))))
      rw [h22]; exact inRange_off0 hi
  · intro q hq
    simp only [cellCut, mkCut, List.mem_singleton] at hq
    subst hq
    have hreg' := regions_gh (k := k) (B := cellCut) (more := [(22, 32)]) rfl hg2 (d := st'.data)
    show (cellAddrS pageS).eval _ = (cellCut.envAt k g' st'.data).base 3 + BitVec.ofInt 64 0
    rw [cellAddr_eval (env := cellCut.envAt k g' st'.data) (pg := r.c.pg) (x := pageS) hg2.ac h31,
      Env.base_eq (by rw [hreg']; rfl), ← h22, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]

/-- **`cellCut` to the op's table's drain**: the cell's count, `counts` and `nbump` raised,
`bump(ac)` done (`bump_own_eq`). -/
theorem cell_tag (P : r.Pre) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k cellCut r.qCell g st) (hm : Match (cellCut.envAt k g st.data) wCell.S0 st'.data)
    (hpc : st'.pc = Host.addrOf (k + (tagCut r.T).i)) :
    r.At k (tagCut r.T) r.qTag (gOf [] (cellCut.envAt k g st.data)) st' := by
  obtain ⟨hg, hdf, hown, hpg, ⟨σc, hc, tbc, hS, -⟩, -, h22⟩ := hA.p
  have hrs : cellCut.rs = rs0 ++ [(22, 32)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have h3 : (cellCut.envAt k g st.data).regions[3]? = some (cellAddr r.c.pg r.ac, 32) := by
    rw [hreg, ← h22]; rfl
  have hT : r.T ∈ [mulT, xorT] := by unfold RC.T tblOf; split <;> simp
  obtain ⟨hok, hcov⟩ := ok_cellTag r.T hT
  have H := hS.step.held
  have L : SegLoads (cellCut.envAt k g st.data) hc r.s1 r.c.pgt r.c.n := loads hrs hg H
  have hacn : r.ac < pageCells * r.c.n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)] at hpg; rw [Nat.mul_comm]; exact hpg
  have hcell : CellAt st.data.dmem (cellAddr r.c.pg r.ac) (r.s1.mem.cells r.ac) :=
    H.cells r.ac hacn (by simp only [segReads, Bool.or_eq_true]; exact .inl hown)
  have hfit : (r.s.mem.cells r.ac).count + 1 < 2 ^ 32 := by
    have := P.pre.fit r.ac
    simp only [SegMem.slot, hown, ↓reduceIte] at this
    exact this
  have hload : (Sym.load 3 24 4).eval (cellCut.envAt k g st.data) =
      BitVec.ofNat 64 (r.s.mem.cells r.ac).count :=
    Reads.load_of (Env.base_eq h3) hcell.count
  have hnb2 : r.s1.seg.nbump = 2 := P.pre.nbump
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  have hnw3 : NoWrap (cellAddr r.c.pg r.ac) 32 := hA.wf.noWrap 3 _ _ h3
  have wCnt : WordAt st'.data.dmem (cellAddr r.c.pg r.ac + BitVec.ofNat 64 24) 4
      ((r.s1.mem.cells r.ac).count + 1) :=
    Pool.Fixups.wordAt_of_write hm h3 (r := 3) (off := 24) (n := 4) (by decide) (v := cntS)
      (fun i hi ↦ by rw [mem_cell]; revert i; decide) (cntS_eval hload hfit)
      (by show (r.s.mem.cells r.ac).count + 1 < 256 ^ 4; omega) (by decide)
  have wCts : WordAt st'.data.dmem (r.c.sa + BitVec.ofNat 64 260) 4
      (max r.s1.seg.counts ((r.s1.mem.cells r.ac).count + 1)) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 260) (n := 4) (by decide)
      (v := .un .trunc .W32 countsS) (fun i hi ↦ by rw [mem_cell]; revert i; decide)
      (countsS_eval hload L.counts hfit L.lt.2.2.2.2.2.2.1)
      (by have := L.lt.2.2.2.2.2.2.1
          show max r.s1.seg.counts ((r.s.mem.cells r.ac).count + 1) < 256 ^ 4
          simp only [Nat.max_def]; split <;> omega) (by decide)
  have wNb : WordAt st'.data.dmem (r.c.sa + BitVec.ofNat 64 265) 1 (r.s1.seg.nbump + 1) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 265) (n := 1) (by decide) (v := nbumpW.v)
      (fun i hi ↦ by rw [mem_cell]; revert i; decide) (nbumpS_eval L.nbump (by rw [hnb2]; decide))
      (by rw [hnb2]; decide) (by decide)
  have hF := (Seg.frameOk P hS).1
  have e : r.sB = { r.s1 with
      mem := r.s1.mem.setCell r.ac
        { r.s1.mem.cells r.ac with count := (r.s1.mem.cells r.ac).count + 1 }
      seg.counts := max r.s1.seg.counts ((r.s1.mem.cells r.ac).count + 1)
      seg.nbump := r.s1.seg.nbump + 1 } := by
    rw [RC.sB, SegMem.bump_own_eq _ _ hown]; rfl
  have hH : SegHeld σc st'.data.dmem r.c.sa hc r.sB r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc := by
    rw [e]
    refine H.bumpOwn hk hown hacn (fun p hf hn1 hn2 hn3 ↦ hso p fun hin ↦ ?_) wCnt wCts wNb
    obtain ⟨q, hq, hin⟩ := inLim_range hin
    simp only [limCell, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [Env.base_eq h0] at hin
      exact foot_not_frame H hF hf (inRange_of_off hF.noWrap (o := 40) (k := 8)
        (by show 40 + 8 ≤ frameRegBytes; decide) hin)
    · rw [Env.base_eq h1] at hin; exact hn2 hin
    · rw [Env.base_eq h1] at hin; exact hn3 hin
    · rw [Env.base_eq h3] at hin; exact hn1 hin
  have hSeg : r.Seg σc hc r.sB tbc st'.data :=
    leaf_seg (sc' := r.sB) P hrs (rsp_cuts _ (by simp [cuts])) hA hS hm hok (by decide)
      (fun a ha ↦ by
        obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
        have hq' : q = (3, 24, 28) := by simpa [limCell] using hq
        subst hq'
        rw [h3] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at hlo hhi
        refine .inr (.inr ⟨r.ac, hacn, hown, (inRange_toNat hnw3).2
          ⟨by omega, by show a.toNat < _ + cellBytes; unfold cellBytes; omega⟩⟩))
      (by rw [e]) (by rw [e]; rfl) hH
  refine next hA hm hpc hok hcov (by decide) (by decide) (fresh2_none (by simp [tagCut, mkCut, rs0]))
    (fun q hq ↦ by simp [tagCut, mkCut] at hq) rfl ⟨σc, hc, tbc, hSeg, trivial⟩

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
