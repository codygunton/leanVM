module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Call
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Own
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `row`: `bump` on another cell

`ac` not the segment's own:

- `entry_over`: the entry's call of `Segment::over(self, ac)` (`OverSpec`), to `overRet` (9352)
  with the overlay cell in its bucket (`sO`, `x0`), or a stop entry in `over`;
- `over_cell_in`: a full overlay bucket's cell lies in the overlay's block.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

theorem over_segOwn {T : Type} (s : SegMem T) (c : Nat) : (s.over c).2.seg.own = s.seg.own := by
  unfold SegMem.over
  cases s.foreign c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split <;> rfl

theorem over_g {T : Type} (s : SegMem T) (c : Nat) : (s.over c).2.mem = s.mem := by
  unfold SegMem.over
  cases s.foreign c <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    split <;> rfl

variable [Kraken.Labels] {σ : RtState} {d : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **A full overlay bucket's cell lies in the overlay's block**: bucket `i`'s cell (its `8` to
`40`) at `o` of a block of the tables. -/
theorem over_cell_in (H : SegHeld σ d sa h s pg pgt ga n gh tb) {i : Nat}
    (hi : i ≤ h.x.over.mask) (hf : (h.x.over.ctrl i).toNat < 0x80) :
    ∃ b ∈ h.blocks, ∃ o, o + 32 ≤ b.2 ∧ bucketAt h.x.overCtrl i + 8#64 = b.1 + BitVec.ofNat 64 o := by
  obtain ⟨g, -, hgm, -, hgc, -, -, mp, hrep, -⟩ := H.full.overGen
  have hm0 : h.x.over.mask ≠ 0 := fun h0 ↦ by
    have e := (hrep.empty (by rw [hgm]; exact h0)).2.2 i (by omega)
    rw [hgc] at e
    rw [e] at hf
    exact absurd hf (by decide)
  have hblk := block_of_dvd (ctrl := h.x.overCtrl) (show 48 % 16 = 0 by decide) hm0
  have hqB : (h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)),
      48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16) ∈ h.blocks := by
    rw [blocks_over h]
    show _ ∈ overBefore h ++ HashTable.block 48 h.x.overCtrl h.x.over.mask ++ overAfter h
    rw [hblk]
    simp
  exact ⟨_, hqB, 48 * (h.x.over.mask - i) + 8, by dsimp only; omega, bucket_off hi 8⟩

end

public section

variable [Host] {k : Nat} {r : RC}

namespace RC

/-- **A cell of a block of the tables at a cut** (32 bytes at `o` of the block): `Fresh2` for a
cut's one new region holding it, born. -/
theorem fresh2_blockCell (P : r.Pre) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} {d : MachineData} (hS : r.Seg σc hc sc tbc d) {B : Cut2}
    {more : List (Nat × Nat)} {j len : Nat} (hlen : 0 < len)
    (hrs : B.rs = rs0 ++ more ++ [(j, len)]) (h2ro : 2 ∈ B.ro)
    (hborn : (3 + more.length) ∈ B.born) {g' : Nat → BitVec 64} (hg : r.Gh g')
    (hM : ∀ q ∈ more, Apart (g' j) len (g' q.1) q.2)
    {blk : Region} (hblk : blk ∈ hc.blocks) {o : Nat} (ho : o + len ≤ blk.2)
    (hj : g' j = blk.1 + BitVec.ofNat 64 o) :
    Fresh2 r.m d r.O B g' (3 + more.length) := by
  have H := hS.step.held
  have hF := (Seg.frameOk P hS).1
  have hmb := mem_segRegions (sa := r.c.sa) (ga := r.c.ga) (pgt := r.c.pgt) (n := r.c.n)
    (pg := r.c.pg) (gh := r.c.gh) (t := sc.mem.g) hblk
  have hnwB : NoWrap blk.1 blk.2 := H.disj.1 _ hmb
  have hin : ∀ i < len, InRange blk.1 blk.2 (g' j + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [hj, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_off0 (by omega)
  refine fresh2_at hrs h2ro hg (fun i hi ↦ mapped_byte (H.live blk hblk).2.1 (hin i hi))
    (by rw [hj]; exact (nw_sub hnwB ho hlen).1)
    (by rw [hj]; exact apart_sub hnwB ho hlen (Hints.apart_symm (hF.seg blk hmb)))
    (by rw [hj]; exact apart_sub hnwB ho hlen (Hints.apart_symm
      ((List.pairwise_cons.1 H.disj.2).1 blk (by simp [hblk]))))
    (fun _ ↦ by rw [hj]; exact apart_sub hnwB ho hlen (apart_got hnwB (by
      have := H.pos blk hblk; omega) (H.got _ hmb) (got_facts P).2.1))
    hM (fun h ↦ absurd hborn h) fun _ i hi ↦ ?_
  rcases hS.blocks_out ⟨blk, hblk, hin i hi⟩ with h | h
  · exact .inl h
  · exact .inr (Option.isNone_iff_eq_none.1 h)

/-- **`ensure(ac)` and a return slot**: memory changed only in the return slot at `R - 8` and in
`used`'s word, which holds the new `used`: the machine `ensure ac`. -/
theorem held_used (P : r.Pre) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} {d d' : MachineData} (hS : r.Seg σc hc sc tbc d)
    (hk : Kept d.dmem d'.dmem)
    (hw : SameOutside d.dmem d'.dmem fun a ↦ InRange (r.c.R - 8#64) 8 a ∨
      InRange (r.c.sa + 248#64) 8 a)
    (hu : WordAt d'.dmem (r.c.sa + 248#64) 8 (max sc.seg.used (r.ac + 1))) :
    SegHeld σc d'.dmem r.c.sa hc (sc.ensure r.ac) r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc := by
  have H := hS.step.held
  have hF := (Seg.frameOk P hS).1
  have hslot : ∀ a, InRange (r.c.R - 8#64) 8 a → InRange (frameReg r.c.R).1 (frameReg r.c.R).2 a :=
    fun a ha ↦ inRange_of_off hF.noWrap (o := 0) (k := 8)
      (by show 0 + 8 ≤ frameRegBytes; decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact ha)
  obtain ⟨hk1, hk2⟩ := patch_kept (a := r.c.R - 8#64) (n := 8) hk
  have H1 := H.ensure hk1 (fun a _ ha ↦ by
      by_cases h : InRange (r.c.R - 8#64) 8 a
      · exact patch_in h
      · rw [patch_out h]; exact hw a fun h' ↦ h'.elim h ha)
    (hu.of_agree fun i hi ↦ patch_out fun h ↦ by
      have hF' := foot_not_frame H hF (p := r.c.sa + 248#64 + BitVec.ofNat 64 i)
        (.inl ⟨_, List.mem_cons_self, inRange_of_off (H.disj.1 _ List.mem_cons_self)
          (o := 248) (k := 8) (by show 248 + 8 ≤ segBytes; decide) (inRange_off0 hi)⟩) (hslot _ h)
      exact hF')
  refine H1.agree hk2 fun a ha ↦ ?_
  by_cases h : InRange (r.c.R - 8#64) 8 a
  · exfalso
    have hF1 := (Seg.frameOk P hS).1
    exact foot_not_frame H hF1 ha (hslot _ h)
  · exact (patch_out h).symm

/-- **The entry's call of `Segment::over(self, ac)`**, `ac` not own: to `overRet` with the
overlay cell in its bucket, or a stop entry in `over`. -/
theorem entry_over (P : r.Pre) (hO : OverSpec r.c.rt r.c.S) {g : Nat → BitVec 64}
    {st st1 : MachineState} (hA : r.At k entry r.qE g st) {S : SState}
    (hS0 : S = wEntry.S0 ∨ S = wEntry.S1) (hm : Match (entry.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (entry.envAt k g st.data) k st1 (.call overLabel 9352))
    (hown : r.s.own r.ac = false) :
    Eventually (step1 Host.exe) (fun st2 ↦
      r.At k overRet r.qOver (gC [] [(.rax, 23)] [] (entry.envAt k g st.data) st2.data) st2 ∨
        AtStop st2) st1 := by
  obtain ⟨hg, hdf, σc, hc, tbc, hS, -⟩ := hA.p
  have hrs : entry.rs = rs0 ++ [] := rfl
  set E := entry.envAt k g st.data with hE
  obtain ⟨h0, h1, -, -, hvars⟩ := env_gh (k := k) hrs hg (d := st.data)
  have H := hS.step.held
  have L : SegLoads E hc r.s r.c.pgt r.c.n := loads hrs hg H
  have hacl := ac_lt P
  have h30 : E.vars 30 = BitVec.ofNat 64 r.ac := (hvars 30).trans hg.ac
  have hok : overLeafOk S = true := by
    rcases hS0 with rfl | rfl
    · exact ok_entryOver0
    · exact ok_entryOver1
  simp only [overLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hrsp1⟩, hrdi⟩, hrsi⟩ := hok
  have hmem : S.mem = [⟨0, 0, 8, .retAddr⟩, usedW] := by
    rcases hS0 with rfl | rfl
    · exact mem_entryOver0
    · exact mem_entryOver1
  have hnwS : NoWrap r.c.sa 272 := H.disj.1 _ List.mem_cons_self
  have hu : WordAt st1.data.dmem (r.c.sa + 248#64) 8 (max r.s.seg.used (r.ac + 1)) :=
    Pool.Fixups.wordAt_of_write hm h1 (r := 1) (off := 248) (n := 8) (by decide) (v := usedS)
      (fun i hi ↦ by rw [hmem]; revert i; decide)
      (usedS_eval h30 L.used L.lt.2.2.2.2.2.1 (by omega))
      (by have := L.lt.2.2.2.2.2.1; simp only [Nat.max_def]; split <;> omega) (by decide)
  have hso := hm.sameOutside_within hA.wf hwl
  have hk := hm.kept_ro hA.wf
  -- `ensure(ac)`: `used`'s word; the return slot is the frame's.
  have hH1 : SegHeld σc st1.data.dmem r.c.sa hc r.s1 r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc :=
    held_used P hS hk (hso.mono fun a ha ↦ by
      obtain ⟨q, hq, hin⟩ := inLim_range ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [Env.base_eq h0] at hin
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hin
        exact .inl hin
      · rw [Env.base_eq h1] at hin
        exact .inr hin) hu
  have hrdi1 : reg st1.data .rdi = r.c.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show E.base 1 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq h1]
    exact BitVec.add_zero _
  have hu32 : u32Arg st1.data .rsi = r.ac := by
    have e : reg st1.data .rsi = BitVec.ofNat 64 r.ac := (hm.regs .rsi _ hrsi).trans h30
    unfold u32Arg
    rw [e, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 from Nat.pow_dvd_pow 2 (by decide)),
      Nat.mod_eq_of_lt hacl]
  -- `over`'s contract at this call.
  have hspec : SpecOrStop (Kraken.label! overLabel)
      (fun m ↦ SegCallPre r.c.rt r.c.S σc r.c.sa hc r.s1 r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc m ∧
        reg m .rdi = r.c.sa ∧ u32Arg m .rsi = r.ac)
      (fun m m' ↦ SegCallPost r.c.rt r.c.S σc r.c.sa hc r.s1 r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc
        r.sO (fun _ ↦ False) (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
          h'.x.over.key i = r.ac ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
          CellAt m'.dmem (reg m' .rax) r.x0) m m') := by
    rintro m ⟨hpre, hrd, hrs'⟩
    have := hO σc hc r.s1 r.c.pg r.c.pgt r.c.ga r.c.n r.c.gh tbc m (by beta_reduce; rw [hrd]; exact hpre)
    simp only [hrd, hrs'] at this
    exact this
  refine callSeg (sc1 := r.s1) (sc' := r.sO) P hrs rfl hA hS hm hpc rfl hcall hrsp1 (by decide)
    (fun a ⟨q, hq, _⟩ ↦ by simp at hq) rfl rfl hH1 rfl (fun _ h ↦ h) hspec
    (fun h ↦ ⟨h, hrdi1, hu32⟩) (over_segOwn _ _) (fun a ha ↦ FrameAddress.inLim_of h1
      (by have := (inRange_toNat hnwS).1 ha; omega) (by have := (inRange_toNat hnwS).1 ha; omega))
    (fun j hj b n hb ↦ ?_) hcov (by decide) (by decide) rfl ?_
  · rw [regions_gh (k := k) hrs hg] at hb
    simp only [List.map_nil] at hb
    rw [List.getElem?_eq_none (by simp; omega)] at hb
    cases hb
  · intro st2 σ' h' tb' hS2 hret hdf2
    obtain ⟨i, hi, hfull, hkey, hrax, hcell⟩ := hret
    set g' := gC [] [(.rax, 23)] [] E st2.data with hg'
    have hg2 : r.Gh g' := gh_gC (by decide) hg
    have h23 : g' 23 = reg st2.data .rax := rfl
    obtain ⟨blk, hblk, o, ho, hb8⟩ := over_cell_in hS2.step.held hi hfull
    refine ⟨fresh2_blockCell (more := []) P hS2 (by decide) rfl (by decide) (by decide) hg2
      (fun q hq ↦ by cases hq) hblk ho (h23.trans (hrax.trans hb8)), fun q hq ↦ by
        simp [overRet, mkCut] at hq, hown, ⟨σ', h', tb', hS2, i, hi, hfull, hkey, ?_⟩, ?_⟩
    · rw [h23, hrax]
    · rw [h23]; exact hcell

end RC

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Row
