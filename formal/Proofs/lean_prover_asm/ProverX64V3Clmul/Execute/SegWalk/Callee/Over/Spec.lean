module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Insert
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Glue
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees

/-!
# `Segment::over` (x86-64): its contract

- `SegOn.overFix`: on a segment's machine, what `over` reads (`Fix`).
- `over_hit`, `over_miss`: the model's step, a cell in the overlay or entered.
- `over_for`: the contract, its stops those of the overlay's `reserve_rehash`; `over_E`: `OverE`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.SegmentOver
open ProverX64V3Clmul.Execute.SegRun.Args (cellTableBlock)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open ProverAsm.Model.Segments (Segment SegMem foldHash)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)

public section

section fixed

variable [Host] {E : RunCfg} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {m : MachineData}

omit [Host] in
/-- A part of a region that does not wrap. -/
theorem part_nw {b : BitVec 64} {N o k : Nat} (hnw : NoWrap b N) (hk : o + k ≤ N) (h0 : 0 < k) :
    NoWrap (b + BitVec.ofNat 64 o) k := by
  unfold NoWrap at hnw ⊢
  rw [toNat_add_of_lt (by omega)]; omega

/-- **What `over` reads on a segment's machine.** -/
theorem SegOn.overFix (O : SegOn E.rt (S + 176) σ sa h s pg pgt ga n gh tb m)
    (hal : (rspOf m).toNat % 16 = 8) (hE : E.Ok)
    (hin : SegIn E (S + 176) sa h s pg pgt ga n gh m) {g : OverG}
    (h0 : OH (ctx E S sa h s pg pgt ga n gh tb m) σ m.dmem h.x.overCtrl g s.seg.overlay) (hg : segO g = h.x.over) {x : Nat}
    (hx : x < 2 ^ 32) :
    Fix (ctx E S sa h s pg pgt ga n gh tb m) m σ h.x.overCtrl g s x h.x.seedCtrl h.x.seeds pg pgt n := by
  have H := O.held
  have hF := H.full
  have hdisj := H.disj
  have hS := O.rt.1.1
  obtain ⟨e1, e2⟩ := stk_eq hS
  have hstk : (ctx E S sa h s pg pgt ga n gh tb m).stk =
      (rspOf m - BitVec.ofNat 64 (S + 176), S + 176 + 8) := Prod.ext e2 rfl
  have hstn := stack_noWrap O.rt.1
  -- The regions `over` reads.
  have hreg : ∀ r ∈ ((ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ overBefore h) ++
      (overAfter h ++ gh.blocks s.mem.g), r ∈ segRegions sa ga pgt n pg h gh s.mem.g := fun r hr ↦ rest_sub hr
  have part : ∀ {r : Region} {o k : Nat}, r ∈ ((ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++
      overBefore h) ++ (overAfter h ++ gh.blocks s.mem.g) → o + k ≤ r.2 → 0 < k →
      NoWrap (r.1 + BitVec.ofNat 64 o) k ∧ ∀ p, InRange (r.1 + BitVec.ofNat 64 o) k p →
        XB h s pg pgt ga n gh tb p := fun {r o k} hr hk hk0 ↦
    have hnw := hdisj.1 r (hreg r hr)
    ⟨part_nw hnw hk hk0, fun p hp ↦ .inl ⟨r, hr, inRange_part hnw hk hp⟩⟩
  -- The seeds' block.
  have hseed : h.x.seeds.mask ≠ 0 → cellTableBlock h.x.seedCtrl h.x.seeds.mask ∈
      ((ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ overBefore h) ++
        (overAfter h ++ gh.blocks s.mem.g) := fun hm ↦ by
    simp [overBefore, seedBlock, hm]
  obtain ⟨hzb, ⟨hzn, -, -⟩, -⟩ := O.pools.2
  obtain ⟨hpb, hpa, ⟨hpn, -, -⟩, -⟩ := O.pools.1 SegWalk.overPoolLabel (by simp)
  have hob : ob h.x.overCtrl g = overBlock h := by rw [ob, show g.mask = h.x.over.mask by rw [← hg]; rfl]
  have hthaw : (ctx E S sa h s pg pgt ga n gh tb m).Thaws σ (ob h.x.overCtrl g) m := by
    have hT := SegOn.thaw hin.frozen O (X := fun q ↦ InRange sa segBytes q ∨ InRegions (overBlock h) q) fun q hq ↦
      hq.imp id fun ⟨b, hb, hq⟩ ↦ ⟨b, by rw [blocks_over]; simp [hb], hq⟩
    have hsub : ∀ p, (ctx E S sa h s pg pgt ga n gh tb m).May σ (ob h.x.overCtrl g) m p →
        CallW σ (S + 176) m (fun q ↦ InRange sa segBytes q ∨ InRegions (overBlock h) q) p := by
      have hnwS : NoWrap sa segBytes := hdisj.1 _ List.mem_cons_self
      rintro p (hp | (hp | hp | hp) | hp | hp)
      · exact .inl hp
      · rw [hstk] at hp; exact .inr (.inl hp)
      · exact .inr (.inr (.inl (.inl (inRange_of_off (o := 120) (k := 32) hnwS (by decide) hp))))
      · exact .inr (.inr (.inl (.inl (inRange_of_off (o := 264) (k := 1) hnwS (by decide) hp))))
      · exact .inr (.inr (.inl (.inr (hob ▸ hp))))
      · exact .inr (.inr (.inr hp))
    exact fun d hd q hq ↦ hT d (hd.mono hsub) q (hsub q hq)
  -- The seeds' block is live, none of the overlay's.
  have hsl : h.x.seeds.mask ≠ 0 → cellTableBlock h.x.seedCtrl h.x.seeds.mask ∈ σ.live ∧
      cellTableBlock h.x.seedCtrl h.x.seeds.mask ∉ ob h.x.overCtrl g := fun hm ↦ by
    have hbB : cellTableBlock h.x.seedCtrl h.x.seeds.mask ∈ overBefore h := by simp [overBefore, seedBlock, hm]
    have hbh : cellTableBlock h.x.seedCtrl h.x.seeds.mask ∈ h.blocks := by rw [blocks_over]; simp [hbB]
    refine ⟨(H.live _ hbh).1, fun hxo ↦ ?_⟩
    have := apart_self_pos (H.rest_apart (blocks_over h) _ (by simp [hbB]) _ (hob ▸ hxo))
    have := H.pos _ hbh
    omega
  have hro : ∀ {r : Region}, r ∈ walkRo → ∀ d q, InRange r.1 r.2 q → E.Rd d q := fun hr d q hq ↦ hin.pools d q ⟨_, hr, hq⟩
  refine ⟨SegOn.overGeo O hE hin, h0, hthaw, by show (rspOf m - BitVec.ofNat 64 176).toNat % 16 = 8; omega, hx,
    fun p hp ↦ ?_, hF.seg.next.1, hF.seg.next.2, (Scalars.of_full hF).parLo, hF.seg.abandoned, hF.pages.1,
    hF.pages.2, H.pageCount, hF.seg.seeds, hF.seedsGen, fun pos hpos ↦ ?_, fun i hi hf ↦ ?_, fun i hi ↦ ?_,
    fun hpn hnx hfo ↦ ?_, ⟨?_, hzn, fun p hp ↦ ⟨.inr (.inr (.inr (.inr hp))),
      .inl fun d ↦ hro (r := (addrOf SegWalk.unwrittenLabel, 32)) (by simp [walkRo, segPoolRegions, poolRegions]) d p hp⟩⟩,
    ⟨?_, hpa, hpn, fun p hp ↦ ⟨.inr (.inr (.inr (.inl hp))),
      fun d ↦ hro (r := (addrOf SegWalk.overPoolLabel, 16)) (by simp [walkRo, segPoolRegions, poolRegions]) d p hp⟩⟩⟩
  · obtain ⟨-, -, r, hrn, hpr, hrs, hrr⟩ := xb_facts O hp
    refine ⟨fun h' ↦ ?_, fun h' ↦ ?_⟩
    · rw [hstk] at h'
      exact not_inRange_of_apart' hrn hstn hrs hpr h'
    · exact not_inRange_of_apart' hrn (hdisj.1 (sa, segBytes) List.mem_cons_self) (hrr _ List.mem_cons_self) hpr h'
  · -- A group of the seeds.
    by_cases hm : h.x.seeds.mask = 0
    · obtain rfl : pos = 0 := by omega
      have hce : h.x.seedCtrl ∈ emptyCtrls h := by simp [emptyCtrls, hm]
      rw [show h.x.seedCtrl + BitVec.ofNat 64 0 = h.x.seedCtrl from BitVec.add_zero _]
      exact ⟨(H.empty _ hce).1, fun p hp ↦ ⟨.inr (.inr (.inl ⟨_, hce, hp⟩)), .inl fun d ↦ hin.empty _ hce d p hp⟩⟩
    · have := part (o := 40 * (h.x.seeds.mask + 1) + pos) (k := 16) (hseed hm)
        (by simp only [cellTableBlock]; omega) (by decide)
      have e : (cellTableBlock h.x.seedCtrl h.x.seeds.mask).1 + BitVec.ofNat 64 (40 * (h.x.seeds.mask + 1) + pos) =
          h.x.seedCtrl + BitVec.ofNat 64 pos := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        simp only [cellTableBlock]
        rw [BitVec.sub_add_cancel]
      rw [e] at this
      refine ⟨this.1, fun p hp ↦ ⟨this.2 p hp, .inr ⟨_, (hsl hm).1, (hsl hm).2, ?_⟩⟩⟩
      exact inRange_part (o := 40 * (h.x.seeds.mask + 1) + pos) (k := 16) (hdisj.1 _ (hreg _ (hseed hm)))
        (by simp only [cellTableBlock]; omega) (e.symm ▸ hp)
  · -- A full bucket of the seeds.
    have hm : h.x.seeds.mask ≠ 0 := fun hm ↦ by
      obtain ⟨gb, -, hgm, -, hgc, -, -, _, hr, -⟩ := hF.seedsGen
      have := (hr.empty (hgm.trans hm)).2.2 i (by omega)
      rw [← hgc, this] at hf
      exact absurd hf (by decide)
    have := part (o := 40 * (h.x.seeds.mask + 1) - 40 * (i + 1)) (k := 40) (hseed hm)
      (by simp only [cellTableBlock]; omega) (by decide)
    have e : (cellTableBlock h.x.seedCtrl h.x.seeds.mask).1 +
        BitVec.ofNat 64 (40 * (h.x.seeds.mask + 1) - 40 * (i + 1)) = seedBucket h.x.seedCtrl i :=
      (sub_eq_base_add h.x.seedCtrl (by omega)).symm
    rw [e] at this
    refine ⟨this.1, fun p hp ↦ ⟨this.2 p hp, .inr ⟨_, (hsl hm).1, (hsl hm).2, ?_⟩⟩⟩
    exact inRange_part (o := 40 * (h.x.seeds.mask + 1) - 40 * (i + 1)) (k := 40) (hdisj.1 _ (hreg _ (hseed hm)))
      (by simp only [cellTableBlock]; omega) (e.symm ▸ hp)
  · have := part (r := (pgt, 8 * n)) (o := 8 * i) (k := 8) (by simp) (by dsimp only; omega) (by decide)
    exact ⟨H.page i hi, this.1, fun p hp ↦ ⟨this.2 p hp, .inl fun d ↦ hin.pgt d p
      (inRange_part (o := 8 * i) (k := 8) (hdisj.1 (pgt, 8 * n) (hreg _ (by simp))) (by show 8 * i + 8 ≤ 8 * n; omega) hp)⟩⟩
  · have hk : x < pageCells * n := by unfold pageCells; omega
    have hr : segReads s.seg x = true := by
      have hfo' : segForeign s.seg x = false := hfo
      simp [segReads, hnx, hfo']
    have := part (r := (pg (x / 65536), cellBytes * pageCells)) (o := 32 * (x % 65536)) (k := 32) ?_
      (by dsimp only; unfold cellBytes pageCells; omega) (by decide)
    · exact ⟨H.cells x hk hr, this.1, fun p hp ↦ ⟨this.2 p hp, .inl fun d ↦ hin.cells x hk hr d p hp⟩⟩
    have : (pg (x / 65536), cellBytes * pageCells) ∈ pageRegs pg n :=
      List.mem_map.2 ⟨_, List.mem_range.2 hpn, rfl⟩
    simp [this]
  · -- `Cell::UNWRITTEN`: zeros.
    have z : ∀ o k, o + k ≤ 32 → WordAt m.dmem (addrOf SegWalk.unwrittenLabel + BitVec.ofNat 64 o) k 0 :=
      fun o k ho ↦ wordAt_of_digits (Nat.pow_pos (by decide)) fun i hi ↦ by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, hzb (o + i) (by simp; omega),
          List.getElem_replicate, Nat.zero_div]
        rfl
    have z0 : WordAt m.dmem (addrOf SegWalk.unwrittenLabel) 8 0 := by
      have := z 0 8 (by decide)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    exact ⟨z0, z 8 8 (by decide), z 16 8 (by decide), z 24 4 (by decide), z 28 1 (by decide)⟩
  · have key : ∀ i < 8, ∀ hi : 8 + i < SegWalk.poolBytes.length,
        SegWalk.poolBytes[8 + i] = UInt8.ofNat (18446744073709551615 / 256 ^ i) := by decide +kernel
    exact wordAt_of_digits (by decide) fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine (hpb (8 + i) (by simp [SegWalk.poolBytes]; omega)).trans ?_
      exact congrArg some (key i hi _)

end fixed

/-! ## The model's step -/

section model

variable {s : SegMem GPow} {x : Nat}

theorem over_hit {o : OverV} (ho : s.seg.overlay x = some o) :
    s.over x = (o.cell, setOverS s s.seg.overlay s.seg.overlayKeys (s.seg.abandoned || s.foreign x)) := by
  unfold SegMem.over
  cases hf : s.foreign x
  · simp only [Bool.false_eq_true, ↓reduceIte, ho, Bool.or_false]; rfl
  · have : s.abandon.seg.overlay x = some o := ho
    simp only [↓reduceIte, this, Bool.or_true]; rfl

theorem over_miss (ho : s.seg.overlay x = none) :
    s.over x = (s.fresh x, setOverS s (ProverAsm.Model.Segments.setAt s.seg.overlay x (some (ent (s.fresh x))))
      (s.seg.overlayKeys ++ [x]) (s.seg.abandoned || s.foreign x)) := by
  unfold SegMem.over
  cases hf : s.foreign x
  · simp only [Bool.false_eq_true, ↓reduceIte, ho, Bool.or_false]; rfl
  · have h1 : s.abandon.seg.overlay x = none := ho
    simp only [↓reduceIte, h1, Bool.or_true]; rfl

end model

variable [Host] {k : Nat} {S : Nat}

/-- **`Segment::over` meets its contract**, from its `reserve_rehash`'s, whose stops are its own. -/
theorem over_for {E : RunCfg} (hE : E.Ok) {Stp : MachineState → Prop} (hp : Placed code k) (hrh : OverRehashFor E Stp (2 ^ 32) S) :
    ∀ σ h (s : SegMem GPow) pg pgt ga n gh tb (m : MachineData),
      SegCallPre E.rt (S + 176) σ (reg m .rdi) h s pg pgt ga n gh tb m ∧ SegIn E (S + 176) (reg m .rdi) h s pg pgt ga n gh m →
      Eventually E.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ (let r := s.over (u32Arg m .rsi)
        SegCallPost E.rt (S + 176) σ (reg m .rdi) h s pg pgt ga n gh tb r.2 (fun _ ↦ False)
          (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
            h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
            CellAt m'.dmem (reg m' .rax) r.1) m st.data)) ∨ Stp st) ⟨m, Kraken.label! overLabel⟩ := by
  intro σ h s pg pgt ga n gh tb m ⟨hpre, hin⟩
  have O : SegOn E.rt (S + 176) σ (reg m .rdi) h s pg pgt ga n gh tb m := hpre.toSegOn
  obtain ⟨g, h0, hg⟩ := SegOn.overHeld O hin
  set x := u32Arg m .rsi with hxd
  have hxe : (reg m .rsi).toNat % 2 ^ 32 = x := by
    rw [hxd, u32Arg, BitVec.toNat_setWidth]
  have hx : x < 2 ^ 32 := hxe ▸ Nat.mod_lt _ (by decide)
  have Φ := SegOn.overFix O hpre.align hE hin h0 hg hx
  have hS := O.rt.1.1
  have hrsp : rspOf m = (ctx E S (reg m .rdi) h s pg pgt ga n gh tb m).F + 176#64 := by
    show rspOf m = rspOf m - BitVec.ofNat 64 176 + 176#64
    rw [show (176#64 : BitVec 64) = BitVec.ofNat 64 176 from rfl, BitVec.sub_add_cancel]
  rw [show Kraken.label! overLabel = Host.addrOf k from by
    have := hp.label (j := 0) (l := overLabel) rfl
    rwa [Nat.add_zero] at this]
  refine (entry_stage hE hp Φ hrsp rfl O.df.df hxe).bindR fun st1 ⟨hpc1, R1, B1, hA1, hr8, hrdx⟩ ↦ ?_
  refine (probe_stage hE hp Φ hA1 hpc1 hr8 hrdx).bindR fun st2 h2 ↦ ?_
  rcases h2 with ⟨i, hf, hpc2, hs2, hrax2⟩ | ⟨hf, hpc2, hs2⟩
  · -- In the overlay.
    obtain ⟨p, hpm, j, hj, hh, hi⟩ :=
      ProverAsm.Model.Segments.RawTable.probe_some (segO g) x _ _ _ _ Nat.and_le_right hf
    have hfull : ((segO g).ctrl i).toNat < 0x80 := by
      simp only [ProverAsm.Model.Segments.RawTable.hit, Bool.and_eq_true, beq_iff_eq] at hh
      rw [hi]
      exact hA1.fullOf p hpm j hj (by rw [hh.1]; exact ProverAsm.Model.Segments.RawTable.h2_lt x)
    have him : i ≤ (segO g).mask := hi ▸ Nat.and_le_right
    have hrep := h0.tab.overlay.rep
    obtain ⟨hkey, hval⟩ := ProverAsm.Model.Segments.RawTable.find_some hrep hf
    have R2 := R1.same (m' := st2.data) Φ.G Φ.h0 hs2.1
    have hrax2' : reg st2.data .rax = (0 - BitVec.ofNat 64 (48 * i)) + h.x.overCtrl := by
      rw [hrax2, hA1.rax]
    refine (exit_stage hE hp Φ R2 hrsp (hs2.2.1.trans B1.fr.rsp) (hs2.2.2.2.2.2.2.trans B1.fr.df)
      (hs2.1 ▸ B1.fr.sv) hrax2' hpc2).monoR fun st3 ⟨hpc3, hrsp3, hd3, hdf3, hsv3, hrax3⟩ ↦ .inl ⟨hpc3, hrsp3, ?_⟩
    have R3 := R2.same (m' := st3.data) Φ.G Φ.h0 hd3
    show SegCallPost E.rt (S + 176) σ (reg m .rdi) h s pg pgt ga n gh tb (s.over x).2 _ _ m st3.data
    rw [over_hit hval]
    refine over_post O hE hin h0 hg R3.step R3.held R3.emp hsv3 hdf3 R3.ab ⟨i, him, hfull, hkey, hrax3, ?_⟩
    rw [hrax3]
    exact (R3.held.tab.overlay.full i him hfull).2.1
  · -- Entered.
    have hno : s.seg.overlay x = none := by
      rcases hv : s.seg.overlay x with _ | v
      · rfl
      · obtain ⟨i, hi, -⟩ := ProverAsm.Model.Segments.RawTable.find_of_mem h0.tab.overlay.rep hv
        rw [hf] at hi; cases hi
    refine (miss_stage (c := ctx E S (reg m .rdi) h s pg pgt ga n gh tb m) hE hp hrh Φ (R1.same Φ.G Φ.h0 hs2.1) (B1.same hs2 (by decide)) hpc2).bindR fun st3 h3 ↦ ?_
    rcases h3 with h3 | h3
    swap
    · exact .done _ (.inr h3)
    refine (fresh_stage hE hp Φ h3).bindR fun st4 h4 ↦ ?_
    refine (insert_stage hE hp Φ hno h4).bindR fun st5 ⟨σ', ctrl, g', I, R5, hI, hrsp5, hdf5, hsv5, hC5, hrax5, hpc5⟩ ↦ ?_
    refine (exit_stage hE hp Φ R5 hrsp hrsp5 hdf5 hsv5 hrax5 hpc5).monoR
      fun st6 ⟨hpc6, hrsp6, hd6, hdf6, hsv6, hrax6⟩ ↦ .inl ⟨hpc6, hrsp6, ?_⟩
    have R6 := R5.same (m' := st6.data) Φ.G Φ.h0 hd6
    show SegCallPost E.rt (S + 176) σ (reg m .rdi) h s pg pgt ga n gh tb (s.over x).2 _ _ m st6.data
    rw [over_miss hno]
    refine over_post O hE hin h0 hg R6.step R6.held R6.emp hsv6 hdf6 R6.ab ⟨I, hI, ?_, ?_, hrax6, ?_⟩
    · show ((g'.setSlot I x (ent (s.fresh x)) (HashTable.h2 (foldHash x))).ctrl I).toNat < 0x80
      rw [ProverX64V3Clmul.Execute.Links.setSlot_ctrl_self]
      exact HashTable.RawTable.h2_lt (ProverAsm.Model.Segments.RawTable.foldHash_lt _)
    · show (if I = I then x else g'.key I) = x
      exact ite_eq_left rfl
    · rw [hrax6, hd6]; exact hC5

/-- **`Segment::over` meets `OverE`**, its stops the run's (`RunCfg.Stp`). -/
theorem over_E {E : RunCfg} (hE : E.Ok) (hp : Placed code k) (hrh : OverRehashFor E E.Stp (2 ^ 32) S) : OverE E E.rt (S + 176) := fun σ h s pg pgt ga n gh tb m hm ↦
  over_for hE hp hrh σ h s pg pgt ga n gh tb m hm

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
