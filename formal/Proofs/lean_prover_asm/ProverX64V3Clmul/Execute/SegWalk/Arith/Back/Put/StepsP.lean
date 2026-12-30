module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsO
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Cert

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: an own cell's place

`pgSlot_cell`: from the page table's slot, the page's pointer loaded, the cell at
`cellAddr pg t` (`cell`, its 32 bytes born: an own cell is the callees' outer memory).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH nw_sub apart_sub')
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx Gh Stepped s0 s1 cx base_rs
  regions_rs)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 setSlot_g
  setSlot_ownR s1_slot s1_seg_own put_s3 wordAt_of_bytes toBitVec_eq_ofNat word_eq load_word
  cellAt_written linked_eval events_block stepped_withQ stepped_same blocks_out out_pgt
  stepped_setSlot)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-- **An own cell's place**: from the page's slot, the cell in its page. -/
theorem pgSlot_cell (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hp : Placed code k) (H : PPre X) (htLt : X.t < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) pgSlot (BP X) g st) :
    Eventually ρ.tr (AtB k X cell (BC X)) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨σ2, h2, tb2, hs, hown, hpg, h36, h37, hfl⟩ := hst
  set E := pgSlot.envAt k g st.data with hE
  have hH := hs.held
  have hpn : X.t < pageCells * X.c.n := by
    rw [Nat.div_lt_iff_lt_mul (by decide)] at hpg; rwa [Nat.mul_comm]
  have hown0 : (s0 X).own X.t = true := hown
  obtain ⟨hslotW, hcell, hs1⟩ := Arith.slot_own hH hown0 hpg
  -- The page table's slot: region 2, its address the alias's.
  have hb2 : E.base 2 = X.c.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells)) := by
    have ha := hA.m.aliases slotSym 2 0 rfl
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at ha
    rw [← ha]
    show (mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))).eval E = _
    rw [eval_mkAdd64, eval_mkBin, show (Sym.var 45).eval E = g 45 from rfl, hg.pgt]
    congr 1
    rw [show (Sym.var 37).eval E = g 37 from rfl, h37]
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    have : X.t / 65536 < 2 ^ 16 := by omega
    rw [show pageCells = 65536 from rfl]
    omega
  have h21 : g 21 = X.c.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells)) := (Arith.Put.base2 (k := k) (B := pgSlot) (j := 21) (n := 8) (d := st.data) rfl).symm.trans hb2
  refine At2.walkE hR hp hA (Arith.Put.cut_pg_of hR hI rfl hg hpg h21 (by decide) _) wP ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hload : (Sym.load 2 0 8).eval E = X.c.pg (X.t / pageCells) := by
    show E.load 2 0 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb2, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero, show E.mem0 = st.data.dmem from rfl, hslotW.2]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  set g' := gOf (σP wP.S0) E with hg'def
  have hv : GOk (σP wP.S0) [] E g' := fun _ _ ↦ rfl
  have hg' : Gh X g' := Gh.of_gok hg hv (keys_ok (ks := [22]) rfl (by decide))
  have h22 : g' 22 = cellAddr X.c.pg X.t := by
    show (Arith.Put.rg wP.S0 .rax).eval E = _
    rw [ok_P_rax]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show E.load 2 0 8 = X.c.pg (X.t / pageCells) from hload,
      show E.vars 36 = g 36 from rfl, h36]
    rfl
  have h34 : g' 34 = g 34 := rfl
  have hsame : ∀ p, st'.data.dmem.get? p = st.data.dmem.get? p := fun p ↦
    hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_PC.1) p fun ⟨_, hq, _⟩ ↦ by cases hq
  -- The cell, in its page.
  obtain ⟨-, hpnw, hj⟩ := cellAddr_toNat hH hpn
  have hpage : (X.c.pg (X.t / pageCells), cellBytes * pageCells) ∈ pageRegs X.c.pg X.c.n :=
    List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
  have hmP : (X.c.pg (X.t / pageCells), cellBytes * pageCells) ∈
      segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg h2 X.c.gh (s0 X).mem.g := page_mem hj _
  have hnwP : NoWrap (X.c.pg (X.t / pageCells)) (cellBytes * pageCells) := hH.disj.1 _ hmP
  have hle : cellBytes * (X.t % pageCells) + 32 ≤ cellBytes * pageCells := by
    have := Nat.mod_lt X.t (show 0 < pageCells by decide); unfold cellBytes; omega
  have hF3 := (FrameOk.of_step H.on H.frame H.lk hs).1
  have hregB : (cell.envAt k g' st'.data).regions =
      [(X.c.R - 8#64, 2808), (X.c.sa, 272), (cellAddr X.c.pg X.t, 32)] := by
    rw [regions_rs (k := k) (B := cell) (rest := [(22, 32)]) rfl, hg'.base, hg'.sa]
    simp only [List.map_cons, List.map_nil, h22]
  have hfr : Fresh2 X.m st'.data (Out (pctx X)) cell g' 2 := by
    intro r hr b n hb
    have hb' : (cell.envAt k g' st'.data).regions[r]? = some (b, n) := hb
    rw [hregB] at hb'
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hb').1
    obtain rfl : r = 2 := by omega
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨fun i hi ↦ ?_, nw_sub hnwP hle (by decide), fun r2 b2 n2 hne hb2 _ ↦ ?_,
      fun h ↦ absurd (show 2 ∈ cell.born by decide) h, fun _ i hi ↦ ?_⟩
    · rw [hsame, show cellAddr X.c.pg X.t = X.c.pg (X.t / pageCells) +
        BitVec.ofNat 64 (cellBytes * (X.t % pageCells)) from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      exact hH.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ hpage))) (cellBytes * (X.t % pageCells) + i) (by dsimp only; omega)
    · have hb2' : (cell.envAt k g' st'.data).regions[r2]? = some (b2, n2) := hb2
      rw [hregB] at hb2'
      have hr23 : r2 < 3 := (List.getElem?_eq_some_iff.mp hb2').1
      match r2, hr23 with
      | 0, _ =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact apart_sub' hnwP hle (by decide)
          (ProverX64V3Clmul.KeccakGkr.apart_symm (hF3.seg _ hmP))
      | 1, _ =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb2'
        obtain ⟨rfl, rfl⟩ := hb2'
        exact apart_sub' hnwP hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm
          ((List.pairwise_cons.1 hH.disj.2).1 _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpage))))))
      | 2, _ => exact absurd rfl hne
    · exact .inl (.inr (.inr (.inr (.inl ⟨X.t, hpn, hown, inRange_off0 hi⟩))))
  have hs' : (s1 X) = s0 X := hs1
  refine .done _ ⟨g', hA.next (B := cell) (σ := σP wP.S0) (p := 2) (lim := []) hm hpc ok_PC.1
    hfr (fun q hq ↦ by cases hq)
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := cell) (rest := [(22, 32)]) rfl).1]; exact hg'.base))
    (hcov_of (B := cell) (rest := [(21, 8)]) rfl hg hv hA.wf ok_PC.2
      fun q hq ↦ .inl (by rwa [List.append_nil] at hq))
    ⟨hg', hm.df.trans hdf, σ2, h2, tb2, by rw [hs']; exact hs.of_same hsame, ?_, ?_, ?_⟩⟩
  · rw [show gOf (σP wP.S0) (pgSlot.envAt k g st.data) 22 = _ from h22]
    exact CellAt.agree hcell (AgreeAt.of_inRange fun p _ ↦ hsame p)
  · exact .inl ⟨hown, h22, hpn⟩
  · show (g' 34).setWidth 8 = _
    rw [h34]; exact hfl

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
