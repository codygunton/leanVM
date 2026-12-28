module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Entry

/-!
# An opcode handler's row piece (x86-64): `bump(c)` on an own cell

- `page_cell`: from the page's slot, the page's pointer and the cell's address;
- `cell_tag`: the cell's count, `counts` and `nbump` raised, `bump(c)` done (`sB_own`), RSP's
  pending counts' length in ghost 40.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open Bump

public section

/-- **The own cell's address** from its page's pointer and its offset. -/
theorem cellAddrOf_eval [Kraken.Labels] {coff : Sym} (hco : CellOff coff) {env : Env}
    {pg : Nat → BitVec 64} {c : Nat} {x : Sym} (h30 : env.vars 30 = BitVec.ofNat 64 c)
    (hx : x.eval env = pg (c / pageCells)) : (cellAddrOf coff x).eval env = cellAddr pg c := by
  simp only [cellAddrOf, eval_mkAdd64, eval_mkBin]
  rw [hx, hco _ c h30]
  exact congrArg _ (mul1_ofNat _)

variable [Host] {k : Nat} {r : RC} {c : Nat}

namespace RC

/-- **The page's cut to the cell's**: the page's pointer (the slot's word), the cell's address. -/
theorem page_cell (B : r.BLoc c) {coff : Sym} (hco : CellOff coff)
    {D : List (Nat × Nat × Nat)} {ip ic : Nat} {regs regs' : List (Reg64 × Sym)}
    {ws ws' : List Write} {pidx : Sym} (hrspA : (pageOf D ip regs ws pidx).S.reg .rsp = some (.ptr 0 8))
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k (pageOf D ip regs ws pidx) (r.qPage c) g st) {S : SState}
    (hm : Match ((pageOf D ip regs ws pidx).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + ic))
    (hok : EdgeChk (σCellOf coff) (pageOf D ip regs ws pidx) (cellOf D ic regs' ws' coff) 3 S [] =
      true) :
    r.At k (cellOf D ic regs' ws' coff) (r.qCell c)
      (gOf (σCellOf coff) ((pageOf D ip regs ws pidx).envAt k g st.data)) st' := by
  have P := B.pre
  simp only [EdgeChk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
  set A := pageOf D ip regs ws pidx with hAdef
  obtain ⟨hg, -, h30g, hown, hpg, ⟨σc, hc, tbc, hS, -⟩, hslot⟩ := hA.p
  have hrs : A.rs = rs0 ++ [(21, 8)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨hSeg, -⟩ := leaf_seg0 P hrs hrspA hA hS hm hok
  have H := hS.step.held
  have h30 : (A.envAt k g st.data).vars 30 = BitVec.ofNat 64 c := h30g
  -- The page's pointer, the slot's word.
  have hpw := H.page _ hpg
  have h31 : gOf (σCellOf coff) (A.envAt k g st.data) 31 = r.c.pg (c / pageCells) := by
    show (Sym.load 3 0 8).eval (A.envAt k g st.data) = _
    rw [Arith.Reads.load_of (v := (r.c.pg (c / pageCells)).toNat) (Env.base_eq (by rw [hreg]; rfl))
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hslot]; exact hpw),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h22 : gOf (σCellOf coff) (A.envAt k g st.data) 22 = cellAddr r.c.pg c :=
    cellAddrOf_eval (x := .load 3 0 8) hco h30 h31
  set g' := gOf (σCellOf coff) (A.envAt k g st.data) with hg'
  have hg2 : r.Gh g' := gh_of (k := k) (A := A) (d := st.data) (σ := σCellOf coff) (by rfl) hg
  have h30' : g' 30 = BitVec.ofNat 64 c :=
    (Arith.Reads.RC.gOf_keep (σ := σCellOf coff) (j := 30) (by rfl)).trans h30
  have H' := hSeg.step.held
  have hacn : c < pageCells * r.c.n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)] at hpg; rw [Nat.mul_comm]; exact hpg
  obtain ⟨-, -, hj⟩ := cellAddr_toNat H hacn
  have hpr : (r.c.pg (c / pageCells), cellBytes * pageCells) ∈ pageRegs r.c.pg r.c.n :=
    List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
  have hpm := page_mem (sa := r.c.sa) (ga := r.c.ga) (pgt := r.c.pgt) (pg := r.c.pg) (h := hc)
    (gh := r.c.gh) hj (s1 r.s c).mem.g
  have hnwP := H.disj.1 _ hpm
  have hm32 := Nat.mod_lt c (show 0 < pageCells by decide)
  have hle : cellBytes * (c % pageCells) + cellBytes ≤ cellBytes * pageCells := by
    unfold cellBytes; omega
  have hcell : cellAddr r.c.pg c =
      r.c.pg (c / pageCells) + BitVec.ofNat 64 (cellBytes * (c % pageCells)) := rfl
  refine next (B := cellOf D ic regs' ws' coff) (Q' := r.qCell c) hA hm hpc hok hcov hhi (by rfl)
    ?_ ?_ (by rfl)
    ⟨h30', hown, hpg, ⟨σc, hc, tbc, hSeg, trivial⟩, h31, h22⟩
  · -- the own cell, born
    refine fresh2_at (more := []) (j := 22) (len := 32) (by rfl) (by show 2 ∈ [2]; decide) hg2
      ?_ ?_
      ?_ ?_ ?_ (fun q hq ↦ by cases hq) (fun h ↦ absurd (by show 3 + 0 ∈ [3]; decide) h) ?_
    · rw [h22, hcell]; intro i hi
      have := H'.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩))))
        (cellBytes * (c % pageCells) + i) (by unfold cellBytes at *; omega)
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
      refine .inl (.inl (.inr (.inr (.inr (.inl ⟨c, hacn, hown, ?_⟩)))))
      rw [h22]; exact inRange_off0 hi
  · intro q hq
    simp only [cellOf, mkCut, List.mem_singleton] at hq
    subst hq
    have hreg' := regions_gh (k := k) (B := cellOf D ic regs' ws' coff) (more := [(22, 32)]) rfl
      hg2 (d := st'.data)
    show (cellAddrOf coff (.var 31)).eval _ =
      ((cellOf D ic regs' ws' coff).envAt k g' st'.data).base 3 + BitVec.ofInt 64 0
    rw [cellAddrOf_eval (env := (cellOf D ic regs' ws' coff).envAt k g' st'.data) (pg := r.c.pg)
      (x := .var 31) hco h30' h31, Env.base_eq (by rw [hreg']; rfl), ← h22,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **The cell's cut to `bump(c)`'s end**: the cell's count, `counts` and `nbump` raised,
`bump(c)` done (`sB_own`); ghost 40 the pending counts' length, the segment's word at `64`, ghost
90 the cell's count before. The code spills the count to the frame's `o` (region 0's, `32(%rsp)` by default). -/
theorem cell_tag (B : r.BLoc c) {D : List (Nat × Nat × Nat)} {ic it : Nat}
    {regs regt : List (Reg64 × Sym)} {ws wst : List Write} {coff : Sym} {o : Nat}
    (hrspA : (cellOf D ic regs ws coff).S.reg .rsp = some (.ptr 0 8))
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : r.At k (cellOf D ic regs ws coff) (r.qCell c) g st) {S : SState}
    (hm : Match ((cellOf D ic regs ws coff).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + it))
    (hok : EdgeChk σCnt (cellOf D ic regs ws coff) (tagOf D it regt wst) 3 S
      (limCellAt o) = true)
    {vc vt : Sym} (hwc : ∀ i < 4, findWrite 3 (24 + i) S.mem = some (vc, i))
    (hwt : ∀ i < 4, findWrite 1 (260 + i) S.mem = some (vt, i))
    (hwn : ∀ i < 1, findWrite 1 (265 + i) S.mem = some (nbumpW.v, i))
    (ho : o + 8 ≤ 1160 := by decide)
    (hvc : CntOk vc :=
      by exact ProverX64V3Clmul.Execute.SegWalk.RowKit.cntS_ok)
    (hvt : CountsOk vt :=
      by exact ProverX64V3Clmul.Execute.SegWalk.RowKit.countsS_ok) :
    r.At k (tagOf D it regt wst) (r.qTag c)
      (gOf σCnt ((cellOf D ic regs ws coff).envAt k g st.data)) st' := by
  have P := B.pre
  simp only [EdgeChk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
  set A := cellOf D ic regs ws coff with hAdef
  obtain ⟨hg, -, -, hown, hpg, ⟨σc, hc, tbc, hS, -⟩, -, h22⟩ := hA.p
  have hrs : A.rs = rs0 ++ [(22, 32)] := rfl
  have hreg := regions_gh (k := k) hrs hg (d := st.data)
  obtain ⟨h0, h1, -, -, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have h3 : (A.envAt k g st.data).regions[3]? = some (cellAddr r.c.pg c, 32) := by
    rw [hreg, ← h22]; rfl
  have H := hS.step.held
  have L : SegLoads (A.envAt k g st.data) hc (s1 r.s c) r.c.pgt r.c.n := loads hrs hg H
  have hacn : c < pageCells * r.c.n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)] at hpg; rw [Nat.mul_comm]; exact hpg
  have hcell : CellAt st.data.dmem (cellAddr r.c.pg c) ((s1 r.s c).mem.cells c) :=
    H.cells c hacn (by simp only [segReads, Bool.or_eq_true]; exact .inl hown)
  have hfit : (r.s.mem.cells c).count + 1 < 2 ^ 32 := by
    have := B.fit
    simp only [SegMem.slot, hown, ↓reduceIte] at this
    exact this
  have hload : (Sym.load 3 24 4).eval (A.envAt k g st.data) =
      BitVec.ofNat 64 (r.s.mem.cells c).count :=
    Arith.Reads.load_of (Env.base_eq h3) hcell.count
  have hnb : (s1 r.s c).seg.nbump + 1 < 2 ^ 8 := B.nbump
  obtain ⟨hk, hso⟩ := leaf_same hA hm hok
  have hnw3 : NoWrap (cellAddr r.c.pg c) 32 := hA.wf.noWrap 3 _ _ h3
  have wCnt : WordAt st'.data.dmem (cellAddr r.c.pg c + BitVec.ofNat 64 24) 4
      (((s1 r.s c).mem.cells c).count + 1) :=
    Pool.Fixups.wordAt_of_write hm h3 (r := 3) (off := 24) (n := 4) (by decide) (v := vc)
      hwc (hvc _ _ hload hfit)
      (by show (r.s.mem.cells c).count + 1 < 256 ^ 4; omega) (by decide)
  have wCts : WordAt st'.data.dmem (r.c.sa + BitVec.ofNat 64 260) 4
      (max (s1 r.s c).seg.counts (((s1 r.s c).mem.cells c).count + 1)) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 260) (n := 4) (by decide)
      (v := vt) hwt
      (hvt _ _ _ hload L.counts hfit L.lt.2.2.2.2.2.2.1)
      (by have := L.lt.2.2.2.2.2.2.1
          show max (s1 r.s c).seg.counts ((r.s.mem.cells c).count + 1) < 256 ^ 4
          simp only [Nat.max_def]; split <;> omega) (by decide)
  have wNb : WordAt st'.data.dmem (r.c.sa + BitVec.ofNat 64 265) 1 ((s1 r.s c).seg.nbump + 1) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 265) (n := 1) (by decide) (v := nbumpW.v)
      hwn (nbumpS_eval L.nbump hnb) (by show _ < 256 ^ 1; omega) (by decide)
  have hF := (Seg.frameOk P hS).1
  have hH : SegHeld σc st'.data.dmem r.c.sa hc (sB r.s c) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh
      tbc := by
    rw [sB_own r.s hown]
    refine H.bumpOwn hk hown hacn (fun p hf hn1 hn2 hn3 ↦ hso p fun hin ↦ ?_) wCnt wCts wNb
    obtain ⟨q, hq, hin⟩ := inLim_range hin
    simp only [limCellAt, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [Env.base_eq h0, show o + 8 - o = 8 by omega] at hin
      exact foot_not_frame H hF hf (inRange_of_off hF.noWrap (o := o) (k := 8)
        (by show o + 8 ≤ frameRegBytes; unfold frameRegBytes; omega) hin)
    · rw [Env.base_eq h1] at hin; exact hn2 hin
    · rw [Env.base_eq h1] at hin; exact hn3 hin
    · rw [Env.base_eq h3] at hin; exact hn1 hin
  have hSeg : r.Seg σc hc (sB r.s c) tbc st'.data :=
    leaf_seg (sc' := sB r.s c) P hrs hrspA hA hS hm hok (limOk_cellAt ho)
      (fun a ha ↦ by
        obtain ⟨q, hq, b, sz, hb, hlo, hhi⟩ := ha
        have hq' : q = (3, 24, 28) := by simpa [limCellAt] using hq
        subst hq'
        rw [h3] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        dsimp only at hlo hhi
        refine .inr (.inr ⟨c, hacn, hown, (inRange_toNat hnw3).2
          ⟨by omega, by show a.toNat < _ + cellBytes; unfold cellBytes; omega⟩⟩))
      (by rw [sB_own r.s hown]) (by rw [sB_own r.s hown]; rfl) hH
  have h40 : gOf σCnt (A.envAt k g st.data) 40 =
      BitVec.ofNat 64 (sB r.s c).seg.pending.size := by
    show (Sym.load 1 64 8).eval (A.envAt k g st.data) = _
    rw [L.plen, sB_pending_own r.s hown]
    rfl
  have h90 : r.CntG c (gOf σCnt (A.envAt k g st.data)) := by
    show (Sym.load 3 24 4).eval (A.envAt k g st.data) = _
    rw [hload]
    simp only [SegMem.slot, hown, ↓reduceIte]
  refine next (B := tagOf D it regt wst) (Q' := r.qTag c) hA hm hpc hok hcov hhi (by decide)
    (fresh2_none (by simp [tagOf, mkCut, rs0])) (fun q hq ↦ by simp [tagOf, mkCut] at hq) (by rfl)
    ⟨⟨h40, h90⟩, σc, hc, tbc, hSeg, trivial⟩

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
