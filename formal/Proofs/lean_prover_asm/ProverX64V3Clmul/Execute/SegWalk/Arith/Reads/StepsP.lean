module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Born
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.Cert

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `reads`: an own cell's address

From `P1` (`P2`), the page table's slot of the cell's page (region 3), to `C1o` (`C2o`): the
cell's address (`cellS`), its page's pointer plus its offset, the cell born as region 4.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

namespace RC

/-- A cell below `2^32`, as R12D holds it. -/
theorem aa_lt (P : r.Pre) : r.aa < 2 ^ 32 := by
  rw [← P.pre.r12]
  exact BitVec.isLt _

theorem ab_lt (P : r.Pre) : r.ab < 2 ^ 32 := by
  rw [← P.pre.rbp]
  exact BitVec.isLt _

/-- **From the page table's slot to the own cell**: at `A` (`P1`, `P2`), the machine on its
segment as `t.ensure c`, `c` own with its page in range, the slot (region 3, ghost 60), the
walk's leaf writing nothing: at `B` (`C1o`, `C2o`) the cell's address in the ghost 63, region 4. -/
theorem own_cell (H : r.Hyp ρ k) {A B : Cut2} {t : SegMem GPow} {c v u : Nat}
    {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : r.At k A (r.QP t c u) g st) (hArs : A.rs = rsFS ++ [(60, 8)]) (hAb : A.born = [])
    (hAd : A.dirty = dirtyRs)
    (hBrs : B.rs = rsFS ++ [(60, 8), (63, 32)]) (hBb : B.bounds = bds) (hBborn : B.born = [4])
    (hBal : B.aliases = (slotA v, 3, 0) :: cellAl v)
    (hown0 : t.seg.own = r.s.seg.own) (hv : g v = BitVec.ofNat 64 c) (hc32 : c < 2 ^ 32)
    (hu : u ≠ 63) (hv63 : v ≠ 63) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 [(63, cellS v)] A B 4 S A.dirty = true)
    (hcov : dirtyRs.all (covered [(63, cellS v)] [] A B) = true)
    (hnw0 : writesWithin S [] = true) (hrsp : S.reg .rsp = some (.ptr 0 8)) :
    r.At k B (r.QCo t c u) (gOf [(63, cellS v)] (A.envAt k g st.data)) st1 := by
  have P := H.pre
  obtain ⟨hg, hdf, hS, ho, hpn, h40, h41, hu', h60⟩ := hA.p
  obtain ⟨hownS, σc, hc, tbc, hs, -⟩ := hS
  have hsame := same_nw hA hm hnw0
  have hs1 := hs.of_same hsame
  have Hd := hs.held
  have hσ : ghKeys.all (fun j ↦ [(63, cellS v)].lookup j == none) = true := by
    simp [ghKeys, List.lookup]
  set g' := gOf [(63, cellS v)] (A.envAt k g st.data) with hg'def
  have hg' : Gh r.c r.isXor r.aa r.ab r.ac g' := gh_of (k := k) (A := A) (d := st.data) hσ hg
  have hkeep : ∀ j, j ≠ 63 → g' j = g j := fun j hj ↦ gOf_keep (by simp [hj])
  -- The page's pointer, from the slot.
  have hpage : WordAt st.data.dmem (r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells))) 8
      (r.c.pg (c / pageCells)).toNat := Hd.page _ hpn
  have hl3 : ∀ {B' : Cut2} {more : List (Nat × Nat)} {g0 : Nat → BitVec 64} {d : MachineData},
      B'.rs = rsFS ++ (60, 8) :: more → Gh r.c r.isXor r.aa r.ab r.ac g0 →
      g0 60 = r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells)) →
      (∀ q, d.dmem.get? q = st.data.dmem.get? q) →
      (Sym.load 3 0 8).eval (B'.envAt k g0 d) = r.c.pg (c / pageCells) := by
    intro B' more g0 d hrs hg0 h60' hd
    have hb3 : (B'.envAt k g0 d).base 3 = r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells)) := by
      rw [Env.base_eq (n := 8) (by rw [regions_gh (k := k) hrs hg0]; rfl), h60']
    rw [load_of hb3 (by
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hpage.of_agree fun i _ ↦ hd _)]
    simp
  have h63 : g' 63 = cellAddr r.c.pg c :=
    cellS_eval (env := A.envAt k g st.data) hv (hl3 hArs hg h60 fun _ ↦ rfl)
  have hcn : c < pageCells * r.c.n := by
    rw [Nat.mul_comm]; exact (Nat.div_lt_iff_lt_mul (by decide)).1 hpn
  obtain ⟨ec, nc, -⟩ := cellAddr_toNat Hd hcn
  have hmod := Nat.mod_lt c (show 0 < pageCells by decide)
  have hnwc : NoWrap (cellAddr r.c.pg c) cellBytes := by
    unfold NoWrap; rw [ec]; unfold cellBytes pageCells at *; omega
  have hr1 : rspOf st1.data = r.c.R := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [(base_fs (k := k) (B := A) hArs).1, hg.base]
    exact BitVec.sub_add_cancel _ _
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hpgR : (r.c.pg (c / pageCells), cellBytes * pageCells) ∈ pageRegs r.c.pg r.c.n ++ hc.blocks :=
    List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 hpn, rfl⟩)
  have hnwP : NoWrap (r.c.pg (c / pageCells)) (cellBytes * pageCells) :=
    Hd.disj.1 _ (page_mem hpn _)
  have hcsub : ∀ q, InRange (cellAddr r.c.pg c) cellBytes q →
      InRange (r.c.pg (c / pageCells)) (cellBytes * pageCells) q := fun q hq ↦
    inRange_of_off hnwP (o := cellBytes * (c % pageCells)) (k := cellBytes)
      (by unfold cellBytes pageCells at *; omega) hq
  refine next P hA hm hpc hok hcov (by rw [hAd, hAb]; rfl) hBrs hBb hσ ?_ ?_ ?_
  · -- The cell, born.
    refine fresh_born P hBrs (by rw [hBrs]; rfl) (by rw [hBborn]; simp) hg' hs1 hr1 hdf1
      (b := g' 63) (n := 32) (by simp [Cut.regions, hBrs, rsFS, hg'def]) (by decide) hpgR
      (by rw [h63]; exact hcsub) (by rw [h63]; exact hnwc) (fun i hi ↦ by
        rw [hsame, h63]
        have hm' := Hd.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_range.2 hpn, rfl⟩))))
          (cellBytes * (c % pageCells) + i) (by unfold cellBytes pageCells at *; omega)
        rwa [cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add])
      (fun i hi ↦ .inl (out_cell (by rwa [SegMem.own, ← hown0]) hcn (by
        rw [h63]; exact inRange_off0 hi))) fun q b2 n2 h3 h4 hb2 ↦ ?_
    obtain rfl : q = 3 := by omega
    simp only [Cut.regions, hBrs, rsFS, List.cons_append, List.nil_append, List.map_cons,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [← hg'def, hkeep 60 (by decide), h60, h63]
    -- The slot in the page table, the cell in a page: apart.
    have hT : NoWrap r.c.pgt (8 * r.c.n) := Hd.disj.1 (r.c.pgt, 8 * r.c.n) (by simp [segRegions])
    have hap : Apart r.c.pgt (8 * r.c.n) (r.c.pg (c / pageCells)) (cellBytes * pageCells) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp Hd.disj.2).2).2).1 _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨_, List.mem_range.2 hpn, rfl⟩)))
    have hsl : ∀ q, InRange (r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells))) 8 q →
        InRange r.c.pgt (8 * r.c.n) q := fun q hq ↦
      inRange_of_off hT (o := 8 * (c / pageCells)) (k := 8) (by omega) hq
    have hnws : NoWrap (r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells))) 8 := by
      have := hpage.1
      unfold NoWrap at hT ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (c / pageCells) < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    exact apart_of_bytes (x := (_, 32)) (b := (_, 8)) hnwc hnws (by show 0 < 32; decide) (by show 0 < 8; decide)
      fun q h1 h2 ↦ ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hT hnwP hap (hsl q h2)
        (hcsub q h1)
  · -- The aliases: the slot, the cell.
    rw [← hg'def]
    have hv' : g' v = BitVec.ofNat 64 c := (hkeep v hv63).trans hv
    have hb3 : (B.envAt k g' st1.data).base 3 = g' 60 :=
      Env.base_eq (n := 8) (by rw [regions_gh (k := k) hBrs hg']; rfl)
    have hb4 : (B.envAt k g' st1.data).base 4 = g' 63 :=
      Env.base_eq (n := 32) (by rw [regions_gh (k := k) hBrs hg']; rfl)
    have h60' : g' 60 = r.c.pgt + BitVec.ofNat 64 (8 * (c / pageCells)) :=
      (hkeep 60 (by decide)).trans h60
    have hl3' := hl3 (B' := B) (more := [(63, 32)]) hBrs hg' h60' hsame
    have L := segLoads (env := B.envAt k g' st1.data) hs1.held
      (Env.base_eq (n := 272) (by rw [regions_gh (k := k) hBrs hg']; rfl))
    intro q hq
    rw [hBal] at hq
    simp only [cellAl, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> dsimp only <;>
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [hb3, h60']
      exact slotA_eval hv' L.pgt hc32
    · rw [hb4, h63, eval_mkAdd64, hl3', offS_eval hv']
      rfl
    · rw [hb4, h63, eval_mkAdd64, eval_mkBin, hl3', offS_eval hv']
      simp [cellAddr, BinOp.apply, ext, low, Sym.eval]
  · rw [← hg'def]
    exact ⟨⟨⟨hownS, σc, hc, tbc, hs1, trivial⟩, ho, hpn, (hkeep 40 (by decide)).trans h40,
      (hkeep 41 (by decide)).trans h41, (hkeep u hu).trans hu', (hkeep 60 (by decide)).trans h60⟩,
      h63⟩

theorem from_P1 (H : r.Hyp ρ k) (hC1o : r.From ρ k C1o r.qC1o) : r.From ρ k P1 r.qP1 := by
  intro g st hA
  refine At2.walkE H.ok H.placed hA (H.cut_slot hA rfl hA.p.2.2) wP1 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hv : g 56 = BitVec.ofNat 64 r.aa := hA.p.1.aa
  exact hC1o _ _ (own_cell H hA rfl rfl rfl rfl rfl rfl rfl rfl hv (aa_lt H.pre) (by decide)
    (by decide) hm hpc ok_P1_C1o.1 ok_P1_C1o.2 nw_reads.1 rsp_P.1)

theorem from_P2 (H : r.Hyp ρ k) (hC2o : r.From ρ k C2o r.qC2o) : r.From ρ k P2 r.qP2 := by
  intro g st hA
  refine At2.walkE H.ok H.placed hA (H.cut_slot hA rfl hA.p.2.2.1) wP2 ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  obtain ⟨hQ, hLa⟩ := hA.p.2.2
  have hv : g 57 = BitVec.ofNat 64 r.ab := hA.p.1.ab
  have hA' : r.At k P2 (r.QP r.s2 r.ab 45) g st := { hA with p := ⟨hA.p.1, hA.p.2.1, hQ⟩ }
  have ho : r.s2.seg.own = r.s.seg.own := by unfold RC.s2; exact own_read r.s r.aa
  have hB := own_cell (A := P2) (B := C2o) (t := r.s2) (c := r.ab) (v := 57) (u := 45) H hA' rfl rfl rfl rfl rfl rfl rfl ho hv (ab_lt H.pre)
    (by decide) (by decide) hm hpc ok_P2_C2o.1 ok_P2_C2o.2 nw_reads.2.2.2.1 rsp_P.2
  refine hC2o _ _ { hB with p := ⟨hB.p.1, hB.p.2.1, hB.p.2.2, ?_⟩ }
  exact laK_keep ⟨gOf_keep rfl, gOf_keep rfl, gOf_keep rfl, gOf_keep rfl⟩ hLa

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Reads
