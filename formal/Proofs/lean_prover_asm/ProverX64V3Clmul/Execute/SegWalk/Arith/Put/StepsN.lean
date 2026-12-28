module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Cert


/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: from the entry to the slot's cell
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-- **`ensure(c)`**: from the entry to `ens`, `used` stored. -/
theorem entry_ens (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hp : Placed code k) (H : PPre X) (ht : X.t = X.ac) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH entry (PE X) g st) :
    Eventually ρ.tr (AtP k X ens (PN X)) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  refine At2.walkE hR hp hA (cut0 hR hI rfl hA.p.1 _) wE ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hreg : (entry.envAt k g st.data).regions = [(X.c.R - 8#64, 2808), (X.c.sa, 272)] := by
    rw [regions_rs (k := k) (B := entry) (rest := []) rfl, hg.base, hg.sa]; rfl
  have hg' : Gh X (gOf (σE wE.S0) (entry.envAt k g st.data)) :=
    hg.over (lookup_none (ks := [47]) rfl (by simp [keptGh]))
  have hB0 := hA.next (B := ens) (P' := fun _ _ ↦ True) (H' := NoH) hm hpc ok_EN.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := ens) (rest := []) rfl).1]; exact hg'.base))
    (fun a ha ↦ .inl (covered_all (σ := σE wE.S0) (ex := []) (fun _ _ ↦ rfl) ok_EN.2
      (ha.elim id False.elim))) trivial
  -- The ghosts the walk read: `c`, `used`.
  have hac : X.t < 2 ^ 28 := ht ▸ H.mid.acLt
  have hu : X.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have h47 : (ens.envAt k (gOf (σE wE.S0) (entry.envAt k g st.data)) st'.data).vars 47 =
      BitVec.ofNat 64 (max X.s.seg.used (X.t + 1)) := by
    show (sv (σE wE.S0) 47).eval (entry.envAt k g st.data) = _
    rw [ok_E_used]
    exact usedSym_eval hg.t hg.used (by omega) hu
  have hused : WordAt st'.data.dmem (X.c.sa + 248#64) 8 (max X.s.seg.used (X.t + 1)) := by
    have hmem : (⟨1, 248, 8, .var 47⟩ : Write) ∈ ens.words := by simp [ens, mkCut, usedW]
    have hx : ((Sym.var 47).eval (ens.envAt k (gOf (σE wE.S0) (entry.envAt k g st.data))
        st'.data)).toNat = max X.s.seg.used (X.t + 1) := by
      rw [Sym.eval, h47]; exact FrameAddress.toNat_ofNat_lt (by omega)
    have := cut_word hB0 hmem hx (by show _ < 2 ^ (8 * 8); omega)
    rwa [(base_rs (k := k) (B := ens) (rest := []) rfl).2, hg'.sa] at this
  -- The walk wrote `used` and the value's copies.
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_EN.1)
  have hY : ∀ p, (∃ q ∈ limE, ∃ b sz, (entry.envAt k g st.data).regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      ((InRange (X.c.sa + 248#64) 8 p ∧ InRange X.c.sa segBytes p) ∨
        InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p) ∧
        (InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p → WP X putFr p) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [hreg] at hb
    simp only [limE, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
    · obtain ⟨hr, hf⟩ := lim0_in H (lo := 40) (hi := 56) (by decide) (by decide) h1 h2
      exact ⟨.inr hf, fun _ ↦ .inr (.inr ⟨(32, 16), by simp [putFr], hr⟩)⟩
    · obtain ⟨hr, hf⟩ := lim0_in H (lo := 2056) (hi := 2080) (by decide) (by decide) h1 h2
      exact ⟨.inr hf, fun _ ↦ .inr (.inr ⟨(2048, 24), by simp [putFr], hr⟩)⟩
    · obtain ⟨hr, hs⟩ := lim1_in H (lo := 248) (hi := 256) (by decide) h1 h2
      refine ⟨.inl ⟨hr, hs⟩, fun hf ↦ absurd hs ?_⟩
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap
        (H.on.held.disj.1 _ List.mem_cons_self) (H.frame.seg _ List.mem_cons_self) hf
  have hstep : Stepped X putFr (s0 X) (fun _ ↦ True) st'.data := by
    refine stepped_write H hst (cut_rsp (B := entry) (rest := []) rfl rfl hA hg) (hm.kept_ro hA.wf) hW
      (fun p hp ↦ ?_) (fun σ2 h2 tb2 hs _ ↦ ⟨?_, trivial⟩) rfl rfl
    · obtain ⟨h1, h2⟩ := hY p hp
      exact ⟨h1.imp_left (·.2), h2⟩
    · refine hs.held.ensure (hm.kept_ro hA.wf) (fun p hf hn ↦ hW p fun hy ↦ ?_) hused
      rcases (hY p hy).1 with h | h
      · exact hn h.1
      · exact frame_not_foot H hs h hf
  exact .done _ ⟨_, at2_withP hB0 ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **To the page's slot**: a leaf of `wN` at `pgSlot`, an own cell, its page one of the `n`. -/
theorem pg_leaf (H : PPre X) (ht : X.t = X.ac) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH ens (PN X) g st) {S : SState}
    (hok : edgeOk2 (σN S) ens pgSlot 2 S [] = true ∧
      ens.dirty.all (covered (σN S) [] ens pgSlot) = true)
    (hrax : rg S .rax = offSym) (hrcx : rg S .rcx = idxSym) (hown : X.s.own X.t = true)
    (hidx : X.t / 65536 < X.c.n)
    (hfl : ((rg S .rbp).eval (ens.envAt k g st.data)).setWidth 8 = 0#8)
    {st' : MachineState} (hm : Match (ens.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 9204)) : AtP k X pgSlot (PP X) st' := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hc : X.t < 2 ^ 28 := ht ▸ H.mid.acLt
  have h33 : (ens.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  have hg' : Gh X (gOf (σN S) (ens.envAt k g st.data)) :=
    hg.over (lookup_none (ks := [21, 34, 36, 37]) rfl (by simp [keptGh]))
  have hq : X.t / 65536 < 2 ^ 32 := by omega
  -- `8 · q` as the code computes it.
  have hmul : BinOp.apply .mul .W64 (BitVec.ofNat 64 (X.t / 65536)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 * (X.t / 65536)) := by
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  have h37 : gOf (σN S) (ens.envAt k g st.data) 37 = BitVec.ofNat 64 (X.t / 65536) := by
    show (rg S .rcx).eval _ = _
    rw [hrcx]
    exact pageIdx_eval h33 (by omega)
  have h36 : gOf (σN S) (ens.envAt k g st.data) 36 = BitVec.ofNat 64 (32 * (X.t % 65536)) := by
    show (rg S .rax).eval _ = _
    rw [hrax]
    exact cellOff_eval h33 (by omega)
  have h21 : gOf (σN S) (ens.envAt k g st.data) 21 =
      X.c.pgt + BitVec.ofNat 64 (8 * (X.t / 65536)) := by
    show (mkAdd64 (.var 45) (mkBin .mul .W64 (rg S .rcx) (.lit 8))).eval _ = _
    rw [eval_mkAdd64, eval_mkBin, hrcx, pageIdx_eval h33 (by omega)]
    show g 45 + BinOp.apply .mul .W64 (BitVec.ofNat 64 (X.t / 65536)) (BitVec.ofNat 64 8) = _
    rw [hg.pgt, hmul]
  -- The page table's slot: in the page table's region.
  have hmemP : (X.c.pgt, 8 * X.c.n) ∈
      segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg X.h1 X.c.gh X.s.mem.g := by
    simp [segRegions]
  have hnwP : NoWrap X.c.pgt (8 * X.c.n) := H.on.held.disj.1 _ hmemP
  have hoff : 8 * (X.t / 65536) + 8 ≤ 8 * X.c.n := by omega
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept X.m.dmem st'.data.dmem := hA.kept.trans hk
  have hmapP : Mapped X.m.dmem X.c.pgt (8 * X.c.n) := H.on.held.mapped (X.c.pgt, 8 * X.c.n) (by simp)
  have hfr : Fresh2 X.m st'.data (Out (pctx X)) pgSlot (gOf (σN S) (ens.envAt k g st.data)) 2 := by
    refine fresh3 (B := pgSlot) (j := 21) (n := 8) rfl hg' ?_ ?_ ?_ ?_ ?_
      (fun h ↦ absurd h (by simp [pgSlot, mkCut]))
    all_goals rw [h21]
    · exact fun i hi ↦ hk0 _ (mapped_sub hmapP hoff i hi)
    · exact noWrap_sub hnwP hoff (by decide)
    · exact apart_sub hnwP hoff (by decide) (apart_symm (H.frame.seg _ hmemP))
    · exact apart_sub hnwP hoff (by decide)
        (apart_symm ((List.pairwise_cons.1 H.on.held.disj.2).1 (X.c.pgt, 8 * X.c.n) (by simp)))
    · intro _ i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact out_pgt H _ (by omega)
  have hsame := same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok.1)
  have hstep : Stepped X putFr (s0 X) (fun _ ↦ X.s.own X.t = true ∧ X.t / pageCells < X.c.n ∧
      gOf (σN S) (ens.envAt k g st.data) 21 = X.c.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells)) ∧
      gOf (σN S) (ens.envAt k g st.data) 36 = BitVec.ofNat 64 (cellBytes * (X.t % pageCells)) ∧
      gOf (σN S) (ens.envAt k g st.data) 37 = BitVec.ofNat 64 (X.t / pageCells) ∧
      Flag X (gOf (σN S) (ens.envAt k g st.data))) st'.data :=
    stepped_keep H hst (cut_rsp (B := ens) (rest := []) rfl rfl hA hg) hk hsame rfl
      fun _ _ ↦ ⟨hown, hidx, h21, h36, h37, by unfold Flag; simp only [hown, ↓reduceIte]; exact hfl⟩
  refine ⟨_, hA.next (B := pgSlot) (P' := PP X) (H' := NoH) hm hpc hok.1 hfr ?_
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := pgSlot) (rest := [(21, 8)]) rfl).1]; exact hg'.base))
    (fun a ha ↦ .inl (covered_all (σ := σN S) (ex := []) (fun _ _ ↦ rfl) hok.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
  -- The slot's alias: the page table plus `8 ·` the page's index.
  intro q hq'
  simp only [pgSlot, mkCut, List.mem_singleton] at hq'
  subst hq'
  show slotSym.eval _ = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := pgSlot) (j := 21) (n := 8) rfl, h21,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  show (mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))).eval _ = _
  rw [eval_mkAdd64, eval_mkBin]
  show gOf (σN S) (ens.envAt k g st.data) 45 +
    BinOp.apply .mul .W64 (gOf (σN S) (ens.envAt k g st.data) 37) (BitVec.ofNat 64 8) = _
  rw [hg'.pgt, h37, hmul]

/-- **An own cell's place**: from the page's slot, the cell in its page. -/
theorem pgSlot_cell (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hp : Placed code k) (H : PPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH pgSlot (PP X) g st) :
    Eventually ρ.tr (AtP k X cell (PC X)) st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hidx, h21, h36, -, hflag⟩ := hA.p
  refine At2.walkE hR hp hA (cut_pg hR hI rfl hA.p) wP ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hown0 : (s0 X).own X.t = true := hown
  -- The cell, in its page.
  obtain ⟨hpgW, hcellA, hs1⟩ := slot_own hs.held hown0 hidx
  have hlt : X.t < pageCells * X.c.n := by
    have := hidx
    rw [Nat.div_lt_iff_lt_mul (by decide)] at this
    rwa [Nat.mul_comm]
  have hg' : Gh X (gOf (σP wP.S0) (pgSlot.envAt k g st.data)) :=
    hg.over (lookup_none (ks := [22]) rfl (by simp [keptGh]))
  have h22 : gOf (σP wP.S0) (pgSlot.envAt k g st.data) 22 = cellAddr X.c.pg X.t := by
    show (rg wP.S0 .rax).eval _ = _
    rw [ok_P_rax]
    show BinOp.apply .add .W64 ((pgSlot.envAt k g st.data).load 2 0 8) (g 36) = _
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, base2 (k := k) (B := pgSlot) (j := 21) (n := 8) rfl,
      h21, h36, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    show BitVec.ofNat 64 (wordOf st.data.dmem _ 8) + _ = _
    rw [hpgW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept X.m.dmem st'.data.dmem := hA.kept.trans hk
  have hsame := same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim ok_PC.1)
  -- The page, a region of the machine at the entry.
  have hj : X.t / pageCells < X.c.n := hidx
  have hmemP := page_mem (pg := X.c.pg) (sa := X.c.sa) (ga := X.c.ga) (pgt := X.c.pgt) (h := X.h1) (gh := X.c.gh)
    hj X.s.mem.g
  have hnwP := H.on.held.disj.1 _ hmemP
  have hoff : cellBytes * (X.t % pageCells) + 32 ≤ cellBytes * pageCells := by
    show 32 * (X.t % 65536) + 32 ≤ 32 * 65536
    have := Nat.mod_lt X.t (show 0 < 65536 by decide)
    omega
  have hpR : (X.c.pg (X.t / pageCells), cellBytes * pageCells) ∈ pageRegs X.c.pg X.c.n :=
    List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
  have hmapP : Mapped X.m.dmem (X.c.pg (X.t / pageCells)) (cellBytes * pageCells) :=
    H.on.held.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hpR)))
  have hfr : Fresh2 X.m st'.data (Out (pctx X)) cell (gOf (σP wP.S0) (pgSlot.envAt k g st.data))
      2 := by
    refine fresh3 (B := cell) (j := 22) (n := 32) rfl hg' ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by decide) h) ?_
    all_goals rw [h22]
    · exact fun i hi ↦ hk0 _ (mapped_sub hmapP hoff i hi)
    · exact noWrap_sub hnwP hoff (by decide)
    · exact apart_sub hnwP hoff (by decide) (apart_symm (H.frame.seg _ hmemP))
    · exact apart_sub hnwP hoff (by decide)
        (apart_symm ((List.pairwise_cons.1 H.on.held.disj.2).1 _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hpR))))))
    · exact fun _ i hi ↦ .inl (.inr (.inr (.inr (.inl ⟨X.t, hlt, hown, inRange_add hi⟩))))
  have hcell' : CellAt st'.data.dmem (cellAddr X.c.pg X.t) (cx X) :=
    CellAt.agree hcellA fun i _ ↦ hsame _
  have hstep : Stepped X putFr (s1 X) (fun h2 ↦
      CellAt st'.data.dmem (gOf (σP wP.S0) (pgSlot.envAt k g st.data) 22) (cx X) ∧
      SlotPlace X h2 (gOf (σP wP.S0) (pgSlot.envAt k g st.data) 22) ∧
      Flag X (gOf (σP wP.S0) (pgSlot.envAt k g st.data))) st'.data := by
    have e1 : s1 X = s0 X := hs1
    rw [e1]
    exact stepped_keep H (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (cut_rsp (B := pgSlot) (rest := [(21, 8)]) rfl rfl hA hg) hk hsame rfl
      fun _ _ ↦ ⟨by rw [h22]; exact hcell', .inl ⟨hown, h22, hlt⟩, hflag⟩
  exact .done _ ⟨_, hA.next (B := cell) (P' := PC X) (H' := NoH) hm hpc ok_PC.1 hfr
    (fun q hq ↦ by cases hq)
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := cell) (rest := [(22, 32)]) rfl).1]; exact hg'.base))
    (fun a ha ↦ .inl (covered_all (σ := σP wP.S0) (ex := []) (fun _ _ ↦ rfl) ok_PC.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
