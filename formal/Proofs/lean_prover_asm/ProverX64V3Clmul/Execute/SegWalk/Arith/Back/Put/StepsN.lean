module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsE
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the own test

From `ens`, the walk `wN` tests `t` against the own ranges and the page table's bound:

- `own_false`, `own_true1`, `own_true2`: the model's `own` from the tests' outcomes;
- `ens_pgSlot`: an own cell, its page one of the `n`: the page table's slot (`pgSlot`);
- `ens_panic`: the page past the table, the bounds panic, a stop entry.

`Segment::over`'s call (any other cell) is `ens_over` (`StepsO`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH not_out below_of_window nw_sub
  apart_sub' not_out_sub)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx Gh Stepped WP s0 base_rs
  regions_rs cut_rsp lim0_in hframe)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 setSlot_g
  setSlot_ownR s1_slot s1_seg_own put_s3 wordAt_of_bytes toBitVec_eq_ofNat word_eq load_word
  cellAt_written linked_eval events_block stepped_withQ stepped_same blocks_out out_pgt
  stepped_setSlot)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)

public section




variable [Host] {k : Nat} {X : PCtx}

/-- The numbers the own test reads: the own ranges' ends below `2^32`, `n` below `2^64`. -/
theorem nums (H : PPre X) :
    X.s.seg.own.1.1 < 2 ^ 32 ∧ X.s.seg.own.1.2 < 2 ^ 32 ∧ X.s.seg.own.2.1 < 2 ^ 32 ∧
      X.s.seg.own.2.2 < 2 ^ 32 ∧ X.c.n < 2 ^ 64 := by
  have hS := H.on.held.full
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := FrameAddress.wordAt_lt hS.seg.own.1; simpa using this
  · have := FrameAddress.wordAt_lt hS.seg.own.2.1; simpa using this
  · have := FrameAddress.wordAt_lt hS.seg.own.2.2.1; simpa using this
  · have := FrameAddress.wordAt_lt hS.seg.own.2.2.2; simpa using this
  · have := FrameAddress.wordAt_lt hS.pages.2; simpa using this



/-- **The bounds panic**: from a leaf at 9665 with RSP `R`, a stop entry. -/
theorem ens_panic (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) ens (BN X) g st) {S : SState} {st' : MachineState}
    (hm : Match (ens.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + 9665))
    (hrsp : S.reg .rsp = some (.ptr 0 8)) : Eventually (step1 Host.exe) AtStop st' := by
  obtain ⟨d, pc⟩ := st'
  dsimp only at hpc hm
  subst hpc
  obtain ⟨hg, -, -⟩ := hA.p
  have hreg := regions_rs (k := k) (B := ens) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have h0 : (ens.envAt k g st.data).regions[0]? = some (X.c.R - 8#64, 2808) := by rw [hreg]; rfl
  have hr : rspOf d = X.c.R := by
    show d.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (ens.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq h0]
    exact BitVec.sub_add_cancel _ _
  refine stop898 hp (fun i hi ↦ ?_) ?_
  · rw [hr]
    exact hm.kept_ro hA.wf _ (hA.wf.mapped 0 _ _ h0 i (by omega))
  · have := hA.wf.noWrap 0 _ _ h0
    rw [hr]; unfold NoWrap; omega

/-- **An own cell, its page one of the `n`**: the leaf at 8839 is at `pgSlot`. -/
theorem ens_pgSlot (H : PPre X) (htLt : X.t < 2 ^ 32) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) ens (BN X) g st) {S : SState} {st' : MachineState}
    (hm : Match (ens.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + pgSlot.i))
    (hok : edgeOk2 (σN S) ens pgSlot 2 S limF = true)
    (hcv : (ens.dirty ++ limF).all (covered (σN S) [] ens pgSlot) = true)
    (hrax : Arith.Put.rg S .rax = offB) (hrcx : Arith.Put.rg S .rcx = idxB)
    (hown : X.s.own X.t = true) (hpg : X.t / pageCells < X.c.n)
    (hfl : ((wv S 0 152).eval (ens.envAt k g st.data)).setWidth 8 = 0#8) :
    AtB k X pgSlot (BP X) st' := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have h49 : g 49 = BitVec.ofNat 64 X.t := by obtain ⟨_, _, _, _, h⟩ := hst; exact h
  set E := ens.envAt k g st.data with hE
  set g' := gOf (σN S) E with hg'def
  have hv : GOk (σN S) [] E g' := fun _ _ ↦ rfl
  have hg' : Gh X g' := Gh.of_gok hg hv (keys_ok (ks := [21, 34, 36, 37]) rfl (by decide))
  have hidx : g' 37 = BitVec.ofNat 64 (X.t / 65536) := by
    show (Arith.Put.rg S .rcx).eval E = _
    rw [hrcx]; exact idxB_eval h49 htLt
  have hoff : g' 36 = BitVec.ofNat 64 (cellBytes * (X.t % pageCells)) := by
    show (Arith.Put.rg S .rax).eval E = _
    rw [hrax]; exact offB_eval h49 (by omega)
  -- The page table's slot.
  have hslot : g' 21 = X.c.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells)) := by
    show (mkAdd64 (.var 45) (mkBin .mul .W64 (Arith.Put.rg S .rcx) (.lit 8))).eval E = _
    rw [eval_mkAdd64, eval_mkBin, show (Sym.var 45).eval E = g 45 from rfl, hg.pgt]
    congr 1
    rw [show (Arith.Put.rg S .rcx).eval E = g' 37 from rfl, hidx]
    apply BitVec.eq_of_toNat_eq
    simp only [Sym.eval, BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    have : X.t / 65536 < 2 ^ 16 := by omega
    rw [show pageCells = 65536 from rfl]
    omega
  obtain ⟨σ2, h2, tb2, hs, -⟩ := id hst
  have hH2 := hs.held
  have hmP : (X.c.pgt, 8 * X.c.n) ∈ segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg h2 X.c.gh
      (s0 X).mem.g := by simp [segRegions]
  have hnwP : NoWrap X.c.pgt (8 * X.c.n) := hH2.disj.1 _ hmP
  have hle : 8 * (X.t / pageCells) + 8 ≤ 8 * X.c.n := by omega
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hmap : Mapped st'.data.dmem (X.c.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells))) 8 :=
    fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hk _ (hH2.mapped (X.c.pgt, 8 * X.c.n) (by simp) (8 * (X.t / pageCells) + i)
        (by omega))
  have hmP0 : (X.c.pgt, 8 * X.c.n) ∈ segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg X.h1 X.c.gh
      X.s.mem.g := by simp [segRegions]
  have hregB : (pgSlot.envAt k g' st'.data).regions = [(X.c.R - 8#64, 2808), (X.c.sa, 272),
      (X.c.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells)), 8)] := by
    rw [regions_rs (k := k) (B := pgSlot) (rest := [(21, 8)]) rfl, hg'.base, hg'.sa]
    simp only [List.map_cons, List.map_nil, hslot]
  -- The page table's slot, new at the edge.
  have hfr : Fresh2 X.m st'.data (Out (pctx X)) pgSlot g' 2 := by
    intro r hr b n hb
    have hb' : (pgSlot.envAt k g' st'.data).regions[r]? = some (b, n) := hb
    rw [hregB] at hb'
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hb').1
    obtain rfl : r = 2 := by omega
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    refine ⟨hmap, nw_sub hnwP hle (by decide), fun r2 b2 n2 hne hb2 _ ↦ ?_,
      fun _ ↦ not_out_sub hle (out_pgt H), fun h ↦ by cases h⟩
    have hb2' : (pgSlot.envAt k g' st'.data).regions[r2]? = some (b2, n2) := hb2
    rw [hregB] at hb2'
    have hr23 : r2 < 3 := (List.getElem?_eq_some_iff.mp hb2').1
    match r2, hr23 with
    | 0, _ =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      exact apart_sub' hnwP hle (by decide)
        (ProverX64V3Clmul.KeccakGkr.apart_symm (H.frame.seg _ hmP0))
    | 1, _ =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb2'
      obtain ⟨rfl, rfl⟩ := hb2'
      exact apart_sub' hnwP hle (by decide) (ProverX64V3Clmul.KeccakGkr.apart_symm
        ((List.pairwise_cons.1 H.on.held.disj.2).1 (X.c.pgt, 8 * X.c.n) (by simp)))
    | 2, _ => exact absurd rfl hne
  -- The slot's address is the page table's, plus `8 (t >> 16)`.
  have hal : ∀ q ∈ pgSlot.aliases, q.1.eval (pgSlot.envAt k g' st'.data) =
      (pgSlot.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro q hq
    simp only [pgSlot, mkCut, List.mem_singleton] at hq
    subst hq
    show slotSym.eval _ = _ + BitVec.ofInt 64 0
    rw [Env.base_eq (by rw [hregB]; rfl), show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      ← hslot]
    show (mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))).eval _ =
      (mkAdd64 (.var 45) (mkBin .mul .W64 (Arith.Put.rg S .rcx) (.lit 8))).eval E
    rw [eval_mkAdd64, eval_mkAdd64, eval_mkBin, eval_mkBin]
    rfl
  -- The walk wrote the not-own flag.
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim hok)
  have hreg := regions_rs (k := k) (B := ens) (rest := []) rfl (g := g) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have hstep : Stepped X bFr (s0 X) (fun _ ↦ True) st'.data := by
    refine stepped_frame H (stepped_withQ hst fun _ _ ↦ trivial)
      (cut_rsp (B := ens) (rest := []) rfl rfl hA hg) (hm.kept_ro hA.wf) hW (fun p hp ↦ ?_) rfl
    obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hp
    simp only [limF, List.mem_singleton] at hq
    subst hq
    rw [hreg] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    dsimp only at h1 h2
    obtain ⟨hr, hf⟩ := lim0_in H (lo := 152) (hi := 160) (by decide) (by decide) h1 (by omega)
    exact ⟨hf, .inr (.inr ⟨(144, 8), by simp [bFr], hr⟩)⟩
  refine ⟨g', hA.next (B := pgSlot) (σ := σN S) (p := 2) (lim := limF) hm hpc hok hfr hal
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := pgSlot) (rest := [(21, 8)]) rfl).1]; exact hg'.base))
    (hcov_of (B := pgSlot) (rest := []) rfl hg hv hA.wf hcv fun q hq ↦ .inl hq)
    ⟨hg', hm.df.trans hdf, stepped_withQ hstep fun _ _ ↦ ⟨hown, hpg, hoff, hidx, ?_⟩⟩⟩
  show ((wv S 0 152).eval E).setWidth 8 = _
  rw [hfl, hown]
  rfl

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
