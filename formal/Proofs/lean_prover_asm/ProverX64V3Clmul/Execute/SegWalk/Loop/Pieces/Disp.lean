module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.DispWalk
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Top
public import ProverX64V3Clmul.Execute.Word
public import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.DispWalk
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Inv
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public meta import ProverAsm.Heavy
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s op dispatch (x86-64)

`.LBB520_806` (directive 4470) to the op's handler, `Pieces.disp` (`disp_piece`), from the walk of
`DispWalk.lean`. The code covers `max(pc + 2, fp)` in the g-power table, as `opFrom`'s `gGrow`:
`abandoned |= upto >> 6 ≥ strides.len()` (`gGrow_eq`); counts the pc (`bytecode_count[pc] += 1`,
the count before to slot `816`); loads the op and jumps through `.LJTI520_1` (`opEntry_label`).
Its two bounds' panics are ruled out by `pc < pcs` and `pc < prog.size`.

The dispatch writes the frame (slots `48` and `816`), the pc's count (in the counts' block) and the
segment's `abandoned` byte. `Held.agreeR` carries the objects across it (none reads those bytes but
the counts), `SegHeld.scalars` the segment, `SegOn.of_step` the code on it, `Step.of_writes` the
run.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.Word (add64_eval)
open ProverX64V3Clmul.Execute.SegRun (segBytes SegJtAt segJtLabel segJtTargets segJtRegions runBytes)
open ProverX64V3Clmul.Execute.WalkMem (opTag)
open ProverX64V3Clmul.Hints (inRange_off0 gpowBytes vtableLabel)
open ProverAsm.Model.Segments (SegMem SharedGPowTable)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.LoopEnv (inRegions_mono)

@[expose] public section

/-- The dispatch's extra regions: the g-power table, the pc's count, the program's words `8` and
`16`, the op, the jump table. -/
def dispEx [Kraken.Labels] (c : Ctx) (s : LS) (pc : Nat) : List Region :=
  [(c.ga, gpowBytes), (s.hc.ptr + BitVec.ofNat 64 (4 * pc), 4), (c.ph.program + 8#64, 16),
    (opAddr c pc, 48), (addrOf (segJtLabel 1), 24)]

end

public section

/-! ## The model -/

/-- **`g_grow`** gives up past the table: the segment's `abandoned` flag or-ed with `upto` not
covered. -/
theorem gGrow_eq (s : SegMem GPow) (k : Nat) :
    s.gGrow k = { s with seg.abandoned := !s.mem.g.covers k || s.seg.abandoned } := by
  unfold SegMem.gGrow
  have e : SharedGPowTable.covers s.mem.g k = s.mem.g.covers k := rfl
  rw [e]
  cases s.mem.g.covers k <;> rfl

/-! ## Regions -/

/-- Four bytes written little-endian are the word, below `2 ^ 32`. -/
theorem wordAt4_of_bytes {d : DataMem} {a x : BitVec 64} (hx : x.toNat < 2 ^ 32)
    (h : BytesAt d a ((List.range 4).map (NativeRustcX64.Sym.byteOf x))) : WordAt d a 4 x.toNat :=
  ProverAsm.Runtime.wordAt_of_digits (by simpa using hx) fun i hi ↦ by
    have := h i (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this, ProverAsm.Runtime.LibcWitness.byteOf_eq]

section
variable [Kraken.Labels] {c : Ctx} {s : LS} {d : DataMem}

omit [Kraken.Labels] in
/-- A block of the taken streams', rows' or Keccak steps' is a block of the loop's. -/
theorem LS.mem_blocks_rest {y : Region} (hy : y ∈ s.hs.block 40 ++ rowBlocks s.rs ++ s.lb) :
    y ∈ s.blocks := by
  rcases List.mem_append.mp hy with hy | hy
  · rcases List.mem_append.mp hy with hy | hy
    · exact LS.hs_blocks hy
    · exact LS.rows_blocks hy
  · exact LS.lb_blocks hy

/-- The fixed regions and the segment's machine's are apart from the loop's blocks. -/
theorem Held.cross (H : Held c s d) :
    ∀ r ∈ c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g,
      ∀ b ∈ s.blocks, Apart r.1 r.2 b.1 b.2 := by
  have hp : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) ++ s.blocks) :=
    H.disj.2
  exact (List.pairwise_append.mp hp).2.2

/-- The fixed regions are apart from the segment's machine's. -/
theorem Held.fixed_seg (H : Held c s d) : ∀ r ∈ c.fixedRegs,
    ∀ x ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g, Apart r.1 r.2 x.1 x.2 := by
  have hp : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) ++ s.blocks) :=
    H.disj.2
  exact (List.pairwise_append.mp (List.pairwise_append.mp hp).1).2.2

/-- The bytecode counts' block is apart from the loop's other blocks. -/
theorem Held.hc_apart (H : Held c s d) {b x : Region} (hb : b ∈ s.hc.block 4)
    (hx : x ∈ s.hs.block 40 ++ rowBlocks s.rs ++ s.lb) : Apart b.1 b.2 x.1 x.2 := by
  have hp : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      ((c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) ++ s.blocks) :=
    H.disj.2
  have hpb : List.Pairwise (fun a b : Region ↦ Apart a.1 a.2 b.1 b.2)
      (((s.hs.block 40 ++ s.hc.block 4) ++ rowBlocks s.rs) ++ s.lb) :=
    (List.pairwise_append.mp hp).2.1
  obtain ⟨h1, -, h14⟩ := List.pairwise_append.mp hpb
  obtain ⟨h2, -, h23⟩ := List.pairwise_append.mp h1
  obtain ⟨-, -, h12⟩ := List.pairwise_append.mp h2
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact (h12 x hx b hb).symm
    · exact h23 b (List.mem_append_right _ hb) x hx
  · exact h14 b (List.mem_append_left _ (List.mem_append_right _ hb)) x hx

/-- **A byte of a region of the loop's that `Held` reads only through its regions' facts**: one of
the shared reads' own regions, apart from the other blocks, the `Run` and the `Vec<Lanes>`'s
header, is none `Held` reads outside the frame and the counts. -/
theorem Held.not_reads_of (H : Held c s d) {x : Region} (hx : x ∈ s.regions c)
    (hown : x ∈ s.ownRegions c)
    (hblk : ∀ y ∈ s.hs.block 40 ++ rowBlocks s.rs ++ s.lb, Apart x.1 x.2 y.1 y.2)
    (hra : Apart x.1 x.2 c.ra runBytes) (hla : Apart x.1 x.2 c.la 24) {p : BitVec 64}
    (hp : InRange x.1 x.2 p) : ¬ heldReads c s d p := by
  have hnw := H.disj.1 x hx
  have hfix : ∀ y ∈ c.fixedRegs, NoWrap y.1 y.2 := fun y hy ↦
    H.disj.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  intro hr0
  unfold heldReads at hr0
  rcases hr0 with h | ⟨y, hy, h⟩ | h | h | ⟨r, hr, h⟩ | h
  · exact H.reads p ⟨x, hown, hp⟩ h
  · exact not_inRange_of_apart' hnw
      (H.disj.1 y (List.mem_append_right _ (LS.mem_blocks_rest hy))) (hblk y hy) hp h
  · exact not_inRange_of_apart' hnw (hfix (c.ra, runBytes) (by simp [Ctx.fixedRegs])) hra hp h
  · exact not_inRange_of_apart' hnw (hfix (c.la, 24) (by simp [Ctx.fixedRegs])) hla hp h
  · obtain ⟨hnwr, -, -, hap, -, -⟩ := H.jt.2 r hr
    exact not_inRange_of_apart' hnw hnwr (hap x hx).symm hp h
  · exact (H.sites.2 p h).2.1 ⟨x, hx, hp⟩

omit [Kraken.Labels] in
/-- A byte the pieces keep in the frame is the frame's. -/
theorem inFrame_of_keep (hnw : NoWrap (c.R - 8#64) frameRegBytes) {st : Bool} {p : BitVec 64}
    (hp : slotBytes c p ∨ heldFrame c p ∨ (st ∧ InRange (c.slot 1384) 8 p)) : c.inFrame p := by
  obtain ⟨r, hr, h1, h2⟩ := keep_range hnw hp
  have hle : ∀ r ∈ keepRanges st, r.1 + r.2 ≤ frameRegBytes := by cases st <;> decide
  have := hle r hr
  have hnw' := hnw
  unfold NoWrap at hnw'
  show InRange (c.R - 8#64) frameRegBytes p
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw']
  omega

variable {m : MachineData}

/-- **A byte of the frame is none of the read-only data's** the segment's calls read. -/
theorem On.frame_not_ro (h : On c s m) {p : BitVec 64} (hq : c.inFrame p) : ¬ RoByte p := by
  have O := h.on
  have hF := h.held.frame
  have hnwF : NoWrap (frameReg c.R).1 (frameReg c.R).2 := hF.noWrap
  have off : ∀ {x : Region}, NoWrap x.1 x.2 → Apart x.1 x.2 (frameReg c.R).1 (frameReg c.R).2 →
      ¬ InRange x.1 x.2 p := fun hnw hap hin ↦ not_inRange_of_apart' hnw hnwF hap hin hq
  rintro ((⟨l, hl, hin⟩ | hin) | hin | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩ | ⟨x, hx, hin⟩)
  · exact off (x := (addrOf l, 16)) (O.consts.1 l hl).2.2.1
      (hF.lookups l hl _ List.mem_cons_self) hin
  · exact off (x := (addrOf Field.Inv.frobLabel, 6144)) O.consts.2.2.1 hF.frob hin
  · exact off (x := (addrOf vtableLabel + 32#64, 8)) O.vtable.1.2 hF.vtable hin
  · refine off ?_ (hF.pools x (List.mem_append_left _ hx)) hin
    simp only [poolRegions, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact (O.pools.1 _ (by simp)).2.2.1.1
    · exact (O.pools.1 _ (by simp)).2.2.1.1
    · exact O.pools.2.2.1.1
  · exact off (O.cachePools.2.2 x hx).1.1 (hF.pools x (List.mem_append_right _ hx)) hin
  · exact off (O.segConsts.2 x hx).1.1 (hF.segConsts x hx) hin

/-- **A byte of a block of the loop's is none the segment's machine reads.** -/
theorem On.foot_not_block (h : On c s m) {b : Region} (hb : b ∈ s.blocks) {p : BitVec 64}
    (hp : Foot c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb p) (hq : InRange b.1 b.2 p) : False := by
  have H := h.held
  have O := h.on.held
  have hbR : b ∈ c.fixedRegs ++ s.blocks := List.mem_append_right _ hb
  have hnwb : NoWrap b.1 b.2 := H.disj.1 b (List.mem_append_right _ hb)
  rcases hp with ⟨r, hr, hin⟩ | (hin | ⟨x, hx, b', hb', hin⟩) | ⟨e, he, hin⟩
  · exact not_inRange_of_apart' hnwb (O.disj.1 r hr)
      (H.cross r (List.mem_append_right _ hr) b hb).symm hq hin
  · exact not_inRange_of_apart' hnwb O.table.2.1 (H.offTable b hbR).1 hq hin
  · have ht := O.table
    rw [hx] at ht
    exact not_inRange_of_apart' hnwb (ht.2.2.2.2.2.2.2.2.1.1 b' (List.mem_cons_of_mem _ hb'))
      ((H.offTable b hbR).2 x hx b' hb') hq hin
  · exact not_inRange_of_apart' hnwb (O.empty e he).1 (H.emptyOff e he b hbR).symm hq hin

end

/-! ## The jump -/

/-- **The op handlers' entries are `.LJTI520_1`'s targets.** -/
theorem opEntry_label :
    ∀ t < 6, SegmentsSegment.code[opEntry t]? = ((segJtTargets 1)[t]?).map .label := by
  heavy_decide

variable [Host] {k : Nat} {c : Ctx} {a : Start}

/-- **An op handler's entry**, the code at `k`: the table's target `t`. -/
theorem opEntry_addr (hpl : Placed code k) {t : Nat} (ht : t < 6) :
    (Kraken.label! ((segJtTargets 1)[t]'(by simp [segJtTargets]; omega))) =
      Host.addrOf (k + opEntry t) := by
  apply hpl.label
  rw [opEntry_label t ht, List.getElem?_eq_getElem]
  rfl

/-! ## The dispatch -/

/-- **The dispatch**: from `DispSt`, the op's handler's entry (`Pieces.disp`). -/
theorem disp_piece (hpl : Placed code k) {s0 : LS} {st : MachineState} (h : DispSt k c a s0 st) :
    Eventually (step1 Host.exe) (fun st ↦ OpSt k c a s0 st ∨ AtStop st) st := by
  obtain ⟨hpc, s, pass, hf, hks, hrows, hon, acc, hit, hr10⟩ := h
  have H := hon.held
  have O := hon.on
  have hregs := fold_regs _ _ _ hf
  have hown : s.mem.seg.own = a.x0.2.2.1.own := (fold_grows hf).1.trans pass.own
  have hv0 : s.r.bytecodeCount s.r.pc ≤ s0.r.steps := by
    rw [hregs.2.2.2, hregs.1]; exact pass.counts _
  have hit' : IterLocals c s.r.pc s.r.fp st.data.dmem := by rw [hregs.1, hregs.2.1]; exact hit
  have hfp32 : s.r.fp < 2 ^ 32 := hregs.2.1 ▸ pass.fpLt
  have hpcLt : s.r.pc < c.plan.prog.size := by rw [hregs.1]; exact pass.pcLtSize H.plan.nonempty
  set pc := s.r.pc with hpcd
  have hfits := H.plan.fits
  have hpc32 : pc < 2 ^ 32 := by omega
  have hlim := pass.lim
  have hmax : ProverAsm.Model.Execute.maxSteps ≤ 2 ^ 27 := by decide
  obtain ⟨v, hvd⟩ : ∃ v, s.r.bytecodeCount pc = v := ⟨_, rfl⟩
  have hv1 : v + 1 < 2 ^ 32 := by omega
  -- The counts' block, the pc's count `cw`.
  obtain ⟨hsz, hcap, hstr, hpcs, hplsz, hcnt⟩ := H.taken
  have hpcP : pc < s.pcs := by omega
  have hpcC : pc < s.hc.cap.toNat := by omega
  have hcap0 : s.hc.cap ≠ 0 := fun h0 ↦ by simp [h0] at hpcC
  set cw := s.hc.ptr + BitVec.ofNat 64 (4 * pc) with hcwd
  set b0 : Region := (s.hc.ptr, 4 * s.hc.cap.toNat) with hb0d
  have hb0 : b0 ∈ s.hc.block 4 := by
    show b0 ∈ (if s.hc.cap = 0 then [] else [(s.hc.ptr, 4 * s.hc.cap.toNat)])
    simp only [hcap0, ↓reduceIte, List.mem_singleton]
    exact hb0d
  have hb0B : b0 ∈ s.blocks := LS.hc_blocks hb0
  have hb0R : b0 ∈ s.regions c := List.mem_append_right _ hb0B
  have hnwb0 : NoWrap b0.1 b0.2 := H.disj.1 b0 hb0R
  have hnwb' : s.hc.ptr.toNat + 4 * s.hc.cap.toNat ≤ 2 ^ 64 := hnwb0
  have hcwT : cw.toNat = s.hc.ptr.toNat + 4 * pc := by
    rw [hcwd, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * pc) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hnwcw : NoWrap cw 4 := by unfold NoWrap; rw [hcwT]; omega
  have hwordIn : ∀ {i : Nat}, i < s.hc.cap.toNat → ∀ p,
      InRange (s.hc.ptr + BitVec.ofNat 64 (4 * i)) 4 p →
      InRange b0.1 b0.2 p ∧ s.hc.ptr.toNat + 4 * i ≤ p.toNat ∧ p.toNat < s.hc.ptr.toNat + 4 * i + 4 := by
    intro i hi p hp
    have e : (s.hc.ptr + BitVec.ofNat 64 (4 * i)).toNat = s.hc.ptr.toNat + 4 * i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 4 * i) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at hp
    refine ⟨?_, hp.1, hp.2⟩
    show InRange s.hc.ptr (4 * s.hc.cap.toNat) p
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwb']
    omega
  have hcwB : ∀ p, InRange cw 4 p → InRange b0.1 b0.2 p := fun p hp ↦ (hwordIn hpcC p hp).1
  have hcw0 : WordAt st.data.dmem cw 4 v := hvd ▸ hcnt pc hpcP
  have hb0own : b0 ∈ s.ownRegions c := by simp [LS.ownRegions, hb0B]
  -- The segment and its g-power table.
  have hsaS : (c.sa, segBytes) ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g :=
    List.mem_cons_self
  have hgaS : (c.ga, gpowBytes) ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hsaR : (c.sa, segBytes) ∈ s.regions c := List.mem_append_left _ (List.mem_append_right _ hsaS)
  have hnwS : NoWrap c.sa segBytes := O.held.disj.1 _ hsaS
  have hG := O.held.gpow
  -- The plan's ranges.
  have P := H.plan
  set op := c.plan.prog[pc]'hpcLt with hopd
  obtain ⟨htag, -, -⟩ := P.ops pc hpcLt
  have hqP : PlanRange c (c.ph.program + 8#64, 16) := .inr (.inl rfl)
  have hqO : PlanRange c (opAddr c pc, 48) := .inr (.inr (.inl ⟨pc, hpcLt, .inr rfl⟩))
  have hP := H.planRange_ex hqP (by simp)
  have hO := H.planRange_ex hqO (by simp)
  -- The jump table.
  have hjtR : (addrOf (segJtLabel 1), 24) ∈ segJtRegions := by simp [segJtRegions, segJtTargets]
  obtain ⟨hjnw, -, -, hjap, -, -⟩ := H.jt.2 _ hjtR
  have hjmap : Mapped st.data.dmem (addrOf (segJtLabel 1)) 24 := by
    intro j hj
    obtain ⟨w, hw, -⟩ := H.jt.1 1 (by decide) (j / 4)
      (by simp only [segJtTargets, List.length_map, List.length_cons, List.length_nil]; omega)
    have := hw.1 (j % 4) (Nat.mod_lt _ (by decide))
    rwa [← add_ofNat_add, show 4 * (j / 4) + j % 4 = j by omega] at this
  -- The extra regions apart from the loop's and from the count's word.
  have hloop : ∀ r ∈ c.loopRegs, r ∈ c.fixedRegs ∨ r = (c.sa, segBytes) := fun r hr ↦ by
    simpa [Ctx.loopRegs] using hr
  have hgaL : ∀ r ∈ c.loopRegs, Apart c.ga gpowBytes r.1 r.2 := fun r hr ↦ by
    rcases hloop r hr with hr | rfl
    · exact (H.fixed_seg r hr _ hgaS).symm
    · exact ((List.pairwise_cons.mp O.held.disj.2).1 (c.ga, gpowBytes) (by simp)).symm
  have hcwOff : ∀ {x : Region}, NoWrap x.1 x.2 → 0 < x.2 → (∀ q, InRange b0.1 b0.2 q → ¬ InRange x.1 x.2 q) →
      Apart cw 4 x.1 x.2 := fun hnw hx0 hoff ↦
    LoopEnv.apart_of_forall hnwcw hnw (by decide) hx0 fun j hj hin ↦
      hoff _ (hcwB _ (inRange_off0 hj)) hin
  have hcrossOff : ∀ {x : Region}, x ∈ c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g →
      ∀ q, InRange b0.1 b0.2 q → ¬ InRange x.1 x.2 q := fun hx q hb hin ↦
    not_inRange_of_apart' (H.disj.1 _ (List.mem_append_left _ hx)) hnwb0 (H.cross _ hx b0 hb0B) hin hb
  have hcwL : ∀ r ∈ c.loopRegs, Apart cw 4 r.1 r.2 := fun r hr ↦ by
    have hpos := c.loopRegs_pos r hr
    rcases hloop r hr with hr' | rfl
    · exact hcwOff (H.disj.1 _ (List.mem_append_left _ (List.mem_append_left _ hr'))) hpos
        (hcrossOff (List.mem_append_left _ hr'))
    · exact hcwOff hnwS hpos (hcrossOff (List.mem_append_right _ hsaS))
  have hreadsOff : ∀ {x : Region}, NoWrap x.1 x.2 → 0 < x.2 →
      (∀ j < x.2, c.K.reads (x.1 + BitVec.ofNat 64 j)) → Apart cw 4 x.1 x.2 := fun hnw hx0 hr ↦
    (LoopEnv.apart_of_forall hnw hnwcw hx0 (by decide) fun j hj hin ↦
      H.reads _ ⟨b0, hb0own, hcwB _ hin⟩ (hr j hj)).symm
  have hcwX : ∀ x ∈ [(c.ga, gpowBytes), (c.ph.program + 8#64, 16), (opAddr c pc, 48),
      (addrOf (segJtLabel 1), 24)], Apart cw 4 x.1 x.2 := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hcwOff (O.held.disj.1 _ hgaS) (by simp) (hcrossOff (List.mem_append_right _ hgaS))
    · exact hreadsOff hP.2.1 (by simp) (H.planReads _ hqP).2
    · exact hreadsOff hO.2.1 (by simp) (H.planReads _ hqO).2
    · exact hcwOff hjnw (by simp) fun q hb hin ↦
        not_inRange_of_apart' hjnw hnwb0 (hjap b0 hb0R) hin hb
  -- The environment.
  set env := c.env st.data (dispEx c s pc) [5, 7, 8, 9] 0 with henv
  have hb0e : env.base 0 = c.R - 8#64 := c.env_base c.loopRegs_frame
  have hr0 : env.regions[0]? = some (c.R - 8#64, frameRegBytes) := LoopEnv.env_fixed c.loopRegs_frame
  have hr4 : env.regions[4]? = some (c.sa, segBytes) := LoopEnv.env_fixed (j := 4) rfl
  have hb4 : env.base 4 = c.sa := c.env_base (j := 4) rfl
  have hr6 : env.regions[6]? = some (cw, 4) := by
    show (c.loopRegs ++ dispEx c s pc)[6]? = some (cw, 4)
    rfl
  have hb5 : env.base 5 = c.ga := c.env_base_ex (m := st.data) (ro := [5, 7, 8, 9]) (ret := 0)
    (n := 5) (j := 0) (r := (c.ga, gpowBytes)) rfl
  have hb6 : env.base 6 = cw := c.env_base_ex (m := st.data) (ro := [5, 7, 8, 9]) (ret := 0)
    (n := 6) (j := 1) (r := (cw, 4)) rfl
  have hb7 : env.base 7 = c.ph.program + 8#64 := c.env_base_ex (m := st.data) (ro := [5, 7, 8, 9])
    (ret := 0) (n := 7) (j := 2) (r := (c.ph.program + 8#64, 16)) rfl
  have hb8 : env.base 8 = opAddr c pc := c.env_base_ex (m := st.data) (ro := [5, 7, 8, 9])
    (ret := 0) (n := 8) (j := 3) (r := (opAddr c pc, 48)) rfl
  have hb9 : env.base 9 = addrOf (segJtLabel 1) := c.env_base_ex (m := st.data)
    (ro := [5, 7, 8, 9]) (ret := 0) (n := 9) (j := 4) (r := (addrOf (segJtLabel 1), 24)) rfl
  have hwf : env.WFRo := by
    refine hon.env_wf (fun e he ↦ ?_) (fun e he r hr ↦ ?_) (fun j j' e e' hne hro hj hj' ↦ ?_)
    · simp only [dispEx, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact ⟨O.held.mapped _ (List.mem_cons_of_mem _ List.mem_cons_self), O.held.disj.1 _ hgaS⟩
      · exact ⟨hcw0.1, hnwcw⟩
      · exact ⟨hP.1, hP.2.1⟩
      · exact ⟨hO.1, hO.2.1⟩
      · exact ⟨hjmap, hjnw⟩
    · simp only [dispEx, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact hgaL r hr
      · exact hcwL r hr
      · exact hP.2.2 r hr
      · exact hO.2.2 r hr
      · exact hjap r ((c.loopRegs_sublist s).subset hr)
    · have hlt : ∀ {i : Nat} {x : Region}, (dispEx c s pc)[i]? = some x → i < 5 := fun h ↦ by
        have := (List.getElem?_eq_some_iff.mp h).1; simpa [dispEx] using this
      have hj5 := hlt hj
      have hj5' := hlt hj'
      have h1 : ∀ {x : Region}, (dispEx c s pc)[1]? = some x → x = (cw, 4) :=
        fun hx ↦ Option.some.inj (hx.symm.trans rfl)
      have key : ∀ {i : Nat} {x : Region}, i ≠ 1 → (dispEx c s pc)[i]? = some x →
          Apart cw 4 x.1 x.2 := by
        intro i x hi hx
        have hi5 := hlt hx
        refine hcwX x ?_
        interval_cases i
        · obtain rfl : x = (c.ga, gpowBytes) := Option.some.inj (hx.symm.trans rfl)
          simp
        · exact absurd rfl hi
        · obtain rfl : x = (c.ph.program + 8#64, 16) := Option.some.inj (hx.symm.trans rfl)
          simp
        · obtain rfl : x = (opAddr c pc, 48) := Option.some.inj (hx.symm.trans rfl)
          simp
        · obtain rfl : x = (addrOf (segJtLabel 1), 24) := Option.some.inj (hx.symm.trans rfl)
          simp
      rcases hro with hro | hro <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hro
      · obtain rfl : j = 1 := by omega
        rw [h1 hj]
        exact key (Ne.symm hne) hj'
      · obtain rfl : j' = 1 := by omega
        rw [h1 hj']
        exact (key hne hj).symm
  -- The words the walk loads.
  have add0 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hslot : ∀ {o n v : Nat}, WordAt st.data.dmem (c.slot o) n v →
      env.load 0 (o + 8) n = BitVec.ofNat 64 v :=
    fun {o _ _} hw ↦ LoopEnv.load_of_wordAt hb0e (by rw [c.slot_eq]; exact hw)
  obtain ⟨i12, i184, i136, i64, i128, i96, i104⟩ := hit'
  have hPc : env.load 0 192 8 = BitVec.ofNat 64 pc := hslot i184
  have hFp : env.load 0 72 8 = BitVec.ofNat 64 s.r.fp := hslot i64
  have hCntP : env.load 0 1120 8 = s.hc.ptr :=
    (hslot (o := 1112) (hon.slot (w := (1112, 8, s.hc.ptr.toNat)) (by simp [slotWords]))).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hPcs : env.load 0 1368 8 = BitVec.ofNat 64 s.pcs :=
    hslot (o := 1360) (hon.slot (w := (1360, 8, s.pcs)) (by simp [slotWords]))
  have hProg : env.load 0 96 8 = c.ph.program :=
    (hslot (o := 88) (hon.slot (w := (88, 8, c.ph.program.toNat)) (by simp [slotWords]))).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hGa : env.load 4 184 8 = c.ga := by
    rw [LoopEnv.load_of_wordAt (o := 184) hb4 O.held.full.g, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hAb : env.load 4 264 1 = BitVec.ofNat 64 (if s.mem.seg.abandoned then 1 else 0) :=
    LoopEnv.load_of_wordAt (o := 264) hb4 (Scalars.of_full O.held.full).abandoned
  set N := s.mem.mem.g.strides.size with hNd
  have hN : env.load 5 16 8 = BitVec.ofNat 64 N := LoopEnv.load_of_wordAt (o := 16) hb5 hG.1.2.2.1
  have hN64 : N < 2 ^ 64 := by have := LoopEnv.lt_of_wordAt hG.1.2.2.1; simpa using this
  have hOps : env.load 7 0 8 = c.ph.ops := by
    rw [LoopEnv.load_of_wordAt (o := 0) hb7 (by rw [add0]; exact P.opsPtr), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hLen : env.load 7 8 8 = BitVec.ofNat 64 c.plan.prog.size :=
    LoopEnv.load_of_wordAt (o := 8) hb7
      (by rw [show c.ph.program + 8#64 + BitVec.ofNat 64 8 = c.ph.program + 16#64 by
            rw [BitVec.add_assoc]; rfl]; exact P.opsLen)
  have hTag : env.load 8 0 1 = BitVec.ofNat 64 (opTag op) :=
    LoopEnv.load_of_wordAt (o := 0) hb8 (by rw [add0]; exact htag)
  have hV : env.load 6 0 4 = BitVec.ofNat 64 v :=
    LoopEnv.load_of_wordAt (o := 0) hb6 (by rw [add0]; exact hcw0)
  have htag6 : opTag op < 6 := opTag_lt op
  have hTagN : (dOpTag.eval env).toNat = opTag op := by
    show (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.zext .W8) .W32 (env.load 8 0 1))).toNat = _
    have h0 : (env.load 8 0 1).toNat = opTag op := by
      rw [hTag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [LoopEnv.zext8_toNat (by rw [LoopEnv.zext8_toNat (by omega), h0]; omega),
      LoopEnv.zext8_toNat (by omega), h0]
  have hTagV : dOpTag.eval env = BitVec.ofNat 64 (opTag op) :=
    BitVec.eq_of_toNat_eq (by rw [hTagN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hOpOff : dOpOff.eval env = BitVec.ofNat 64 (48 * pc) := by
    show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (env.load 0 192 8)
      (BinOp.apply .mul .W64 (env.load 0 192 8) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = _
    rw [hPc]
    exact LoopEnv.opOff_eval hpc32
  have hPc2 : dPc2.eval env = BitVec.ofNat 64 (pc + 2) := by
    show BinOp.apply .add .W64 (env.load 0 192 8) (BitVec.ofNat 64 2) = _
    rw [hPc, add64_eval, ← BitVec.ofNat_add]
  -- The g-power table's cover.
  set U := max (pc + 2) s.r.fp with hUd
  have hU64 : U < 2 ^ 64 := by rw [hUd]; exact max_lt (by omega) (by omega)
  have hUpto : dUpto.eval env = BitVec.ofNat 64 U := by
    show (if ((!(CmpOp.apply .ult .W64 (env.load 0 72 8) (dPc2.eval env))) &&
        !(CmpOp.apply .eq .W64 (env.load 0 72 8) (dPc2.eval env))) = true
      then env.load 0 72 8 else dPc2.eval env) = _
    rw [hFp, hPc2]
    exact LoopEnv.selMax_eval (by omega) (by omega)
  have hShr : (Sym.bin .shr .W64 dUpto (.lit 6)).eval env = BitVec.ofNat 64 (U / 64) := by
    apply BitVec.eq_of_toNat_eq
    show (BinOp.apply .shr .W64 (dUpto.eval env) (BitVec.ofNat 64 6)).toNat = _
    rw [LoopEnv.shr_toNat _ (by decide), hUpto, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show U < 2 ^ 64 from hU64), Nat.mod_eq_of_lt (show U / 64 < 2 ^ 64 by omega)]
    rfl
  have hNc : dNc.eval env = !decide (U / 64 < N) := by
    show (!CmpOp.apply .ult .W64 ((Sym.bin .shr .W64 dUpto (.lit 6)).eval env) (env.load 5 16 8)) = _
    rw [hShr, hN, LoopEnv.ult_eval (by omega) hN64]
  have hcov : s.mem.mem.g.covers U = decide (U / 64 < N) := by
    rw [Bool.eq_iff_iff, ProverAsm.Model.Hints.GPow.covers_iff, decide_eq_true_iff]
  set b' := !s.mem.mem.g.covers U || s.mem.seg.abandoned with hb'd
  have hAbV : dAb.eval env = BitVec.ofNat 64 (if b' then 1 else 0) := by
    show BinOp.apply .or .W8 (env.load 4 264 1) (BinOp.apply .merge .W8
      ((Sym.bin .shr .W64 dUpto (.lit 6)).eval env)
      (if dNc.eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) = _
    rw [hAb, LoopEnv.orFlag_eval, hNc, hb'd, hcov]
  -- The walk's state.
  have hm : Match env dispS st.data := by
    refine hon.handler_match (fun l hl ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      (fun w hw ↦ by cases hw) (fun q hq ↦ ?_)
    · simp only [List.mem_singleton] at hl
      subst hl
      exact hb9
    · simp only [List.mem_singleton] at hq
      subst hq
      show (dOpTag.eval env).toNat < 6
      rw [hTagN]
      exact htag6
    · simp only [List.mem_singleton] at hq
      subst hq
      show st.data.regs.get64 .r10 = env.base 4 + BitVec.ofInt 64 0
      rw [hb4]
      simpa using hr10
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · show env.load 4 184 8 = env.base 5 + BitVec.ofInt 64 0
        rw [hGa, hb5]
        simp
      · show BinOp.apply .add .W64 (env.load 0 1120 8)
          (BinOp.apply .mul .W64 (env.load 0 192 8) (BitVec.ofNat 64 4)) = env.base 6 + BitVec.ofInt 64 0
        rw [hCntP, hPc, hb6]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [LoopEnv.mul4]
        simp [hcwd]
      · show env.load 0 96 8 = env.base 7 + BitVec.ofInt 64 (-8)
        rw [hProg, hb7, BitVec.add_assoc,
          show (8#64 : BitVec 64) + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
      · show BinOp.apply .add .W64 (env.load 7 0 8) (dOpOff.eval env) = env.base 8 + BitVec.ofInt 64 0
        rw [hOps, hOpOff, hb8]
        simp only [BinOp.apply, low_W64, ext_W64]
        simp [opAddr]
  obtain ⟨hmem2, hrdi, hr11, hr8, hr13, hr12, hr14, hrbp, hr10', hrsp, hr15, hww⟩ := disp_S2
  refine walk_then hpl disp_leaves hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm
    ⟨fun st' ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_, fun st' ⟨_, ⟨hc, _⟩, _⟩ ↦ ?_,
      fun st' ⟨hm', _, hpc'⟩ ↦ ?_, trivial⟩
  · -- The counts' bound: `pc < pcs`.
    exfalso
    have hc' : (CmpOp.apply .ult .W64 (env.load 0 1368 8) (env.load 0 192 8) ||
        CmpOp.apply .eq .W64 (env.load 0 1368 8) (env.load 0 192 8)) = true := hc
    rw [hPcs, hPc, LoopEnv.cmpLe_eval (by omega) (by omega)] at hc'
    have := of_decide_eq_true hc'
    omega
  · -- The ops' bound: `pc < prog.size`.
    exfalso
    have hc' : (CmpOp.apply .ult .W64 (env.load 7 8 8) (env.load 0 192 8) ||
        CmpOp.apply .eq .W64 (env.load 7 8 8) (env.load 0 192 8)) = true := hc
    rw [hLen, hPc, LoopEnv.cmpLe_eval (by omega) (by omega)] at hc'
    have := of_decide_eq_true hc'
    omega
  -- The jump: what the dispatch wrote.
  have hk : Kept st.data.dmem st'.data.dmem := hm'.kept_ro hwf
  have hs : SameOutside st.data.dmem st'.data.dmem (limW env dispLim) := hm'.sameOutside_within hwf hww
  have hnwF : NoWrap (c.R - 8#64) frameRegBytes :=
    (hon.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
  have hnwS' : c.sa.toNat + 272 ≤ 2 ^ 64 := hnwS
  have hsa264 : (c.sa + 264#64).toNat = c.sa.toNat + 264 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 264) (by decide),
      Nat.mod_eq_of_lt (by omega)]
  have hfok := hon.frameFree_ok (ex := dispEx c s pc) (ret := 0) disp_free
  have hcls : ∀ p, limW env dispLim p → limW env [(0, 56, 64), (0, 824, 832)] p ∨
      InRange cw 4 p ∨ InRange (c.sa + 264#64) 1 p := by
    rintro p ⟨q, hq, bb, sz, hbb, h1, h2⟩
    simp only [dispLim, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact .inl ⟨_, List.mem_cons_self, bb, sz, hbb, h1, h2⟩
    · exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, bb, sz, hbb, h1, h2⟩
    · right; left
      dsimp only at hbb h1 h2
      rw [hr6, Option.some.injEq, Prod.mk.injEq] at hbb
      obtain ⟨rfl, rfl⟩ := hbb
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwcw]
      omega
    · right; right
      dsimp only at hbb h1 h2
      rw [hr4, Option.some.injEq, Prod.mk.injEq] at hbb
      obtain ⟨rfl, rfl⟩ := hbb
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsa264]; omega), hsa264]
      omega
  have habS : ∀ p, InRange (c.sa + 264#64) 1 p → InRange c.sa segBytes p := fun p hp ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsa264]; omega), hsa264] at hp
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS, show segBytes = 272 from rfl]
    omega
  have cwNotF : ∀ p, InRange b0.1 b0.2 p → ¬ c.inFrame p := fun p hp ↦ H.blocks_off ⟨b0, hb0B, hp⟩
  have abNotF : ∀ p, InRange c.sa segBytes p → ¬ c.inFrame p := fun p hp ↦
    H.off_frame (Ctx.mem_restRegs_seg hsaS) hp
  -- What the pieces keep in the frame, and what `Held` reads outside it, are kept.
  have hkeep : ∀ p, (slotBytes c p ∨ heldFrame c p ∨ (true ∧ InRange (c.slot 1384) 8 p)) →
      st'.data.dmem.get? p = st.data.dmem.get? p := fun p hp ↦ hs p fun hw ↦ by
    have hF := inFrame_of_keep hnwF hp
    rcases hcls p hw with h | h | h
    · exact (hfok p h).2 hp
    · exact cwNotF p (hcwB p h) hF
    · exact abNotF p (habS p h) hF
  have hreadsAg : ∀ p, heldReads c s st.data.dmem p → st'.data.dmem.get? p = st.data.dmem.get? p :=
    fun p hp ↦ hs p fun hw ↦ by
      rcases hcls p hw with h | h | h
      · exact H.frame_not_reads (hfok p h).1 hp
      · exact H.not_reads_of hb0R hb0own (fun y hy ↦ H.hc_apart hb0 hy)
          (H.cross (c.ra, runBytes) (List.mem_append_left _ (by simp [Ctx.fixedRegs])) b0 hb0B).symm
          (H.cross (c.la, 24) (List.mem_append_left _ (by simp [Ctx.fixedRegs])) b0 hb0B).symm
          (hcwB p h) hp
      · exact H.not_reads_of hsaR (by simp [LS.ownRegions])
          (fun y hy ↦ H.cross _ (List.mem_append_right _ hsaS) y (LS.mem_blocks_rest hy))
          (H.fixed_seg (c.ra, runBytes) (by simp [Ctx.fixedRegs]) _ hsaS).symm
          (H.fixed_seg (c.la, 24) (by simp [Ctx.fixedRegs]) _ hsaS).symm (habS p h) hp
  have slotKeep : ∀ {o n : Nat}, o + 8 + n ≤ frameRegBytes → 0 < n →
      (o + 8 + n ≤ 56 ∨ 64 ≤ o + 8) → (o + 8 + n ≤ 824 ∨ 832 ≤ o + 8) →
      ∀ p, InRange (c.slot o) n p → st'.data.dmem.get? p = st.data.dmem.get? p := by
    intro o n hle hn h1 h2 p hp
    have hr := slot_range hnwF hle hn hp
    have hnwF' : (c.R - 8#64).toNat + frameRegBytes ≤ 2 ^ 64 := hnwF
    have hF : c.inFrame p := by
      show InRange (c.R - 8#64) frameRegBytes p
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwF']
      omega
    refine hs p fun hw ↦ ?_
    rcases hcls p hw with ⟨q, hq, bb, sz, hbb, e1, e2⟩ | h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;>
        (dsimp only at hbb e1 e2
         rw [hr0, Option.some.injEq, Prod.mk.injEq] at hbb
         obtain ⟨rfl, rfl⟩ := hbb
         omega)
    · exact cwNotF p (hcwB p h) hF
    · exact abNotF p (habS p h) hF
  -- The counts: the pc's one more, the others kept.
  set f : Nat → Nat := fun i ↦ if i = pc then s.r.bytecodeCount i + 1 else s.r.bytecodeCount i
    with hfd
  have hfpc : f pc = v + 1 := by simp [hfd, hvd]
  have hcntNew : ∀ i < s.pcs, WordAt st'.data.dmem (s.hc.ptr + BitVec.ofNat 64 (4 * i)) 4 (f i) := by
    intro i hi
    by_cases hip : i = pc
    · rw [hip, hfpc]
      have hbw := hm'.bytesAt_write hr6 (o := 0) (n := 4) (le_refl _)
        (v := .bin .add .W32 (.load 6 0 4) (.lit 1)) (fun j hj ↦ by
          rw [hmem2]; interval_cases j <;> rfl)
      have he : (Sym.bin .add .W32 (.load 6 0 4) (.lit 1)).eval env = BitVec.ofNat 64 (v + 1) := by
        show BinOp.apply .add .W32 (env.load 6 0 4) (BitVec.ofNat 64 1) = _
        rw [hV, LoopEnv.add32_one hv1]
      rw [he, add0] at hbw
      have hw4 := wordAt4_of_bytes (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hv1) hbw
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hw4
    · rw [show f i = s.r.bytecodeCount i by simp [hfd, hip]]
      have hiC : i < s.hc.cap.toNat := by omega
      refine wordAt_keep (hcnt i hi) fun p hp ↦ hs p fun hw ↦ ?_
      have hpi := hwordIn hiC p hp
      rcases hcls p hw with h | h | h
      · exact cwNotF p hpi.1 (hfok p h).1
      · have hpc' := hwordIn hpcC p h
        exact hip (by omega)
      · exact not_inRange_of_apart' hnwS hnwb0
          (H.cross _ (List.mem_append_right _ hsaS) b0 hb0B) (habS p h) hpi.1
  -- The segment's machine, `abandoned` written.
  have hab1 : WordAt st'.data.dmem (c.sa + 264#64) 1 (if b' then 1 else 0) := by
    have hbw := hm'.bytesAt_write hr4 (o := 264) (n := 1) (by decide) (v := dAb) (fun j hj ↦ by
      rw [hmem2]; interval_cases j; rfl)
    have h0 := hbw 0 (by simp)
    simp only [List.getElem_map, List.getElem_range, hAbV] at h0
    rw [add0] at h0
    have := wordAt1_of h0
    have hv : (Sym.byteOf (BitVec.ofNat 64 (if b' then 1 else 0)) 0).toNat = if b' then 1 else 0 := by
      rcases Bool.eq_false_or_eq_true b' with hb | hb <;> simp only [hb] <;> rfl
    rwa [hv] at this
  have inScalars : ∀ {p : BitVec 64}, InRange (c.sa + 264#64) 1 p → scalarsAt c.sa p := fun {p} h' ↦ by
    have hb : c.sa + 264#64 = (c.sa + 248#64) + BitVec.ofNat 64 16 := by rw [BitVec.add_assoc]; rfl
    have hnw : NoWrap (c.sa + 248#64) 18 := by
      unfold NoWrap
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 248) (by omega)]
      omega
    rw [hb] at h'
    exact inRange_of_off hnw (by decide) h'
  have segKeep : ∀ {o kk : Nat}, o + kk ≤ segBytes → (o + kk ≤ 264 ∨ 265 ≤ o) →
      ∀ p, InRange (c.sa + BitVec.ofNat 64 o) kk p → st'.data.dmem.get? p = st.data.dmem.get? p := by
    intro o kk hle hsep p hp
    have hpS : InRange c.sa segBytes p := inRange_of_off hnwS hle hp
    refine hs p fun hw ↦ ?_
    rcases hcls p hw with h | h | h
    · exact abNotF p hpS (hfok p h).1
    · exact not_inRange_of_apart' hnwS hnwb0 (H.cross _ (List.mem_append_right _ hsaS) b0 hb0B) hpS
        (hcwB p h)
    · exact not_both_off (o' := 264) (k' := 1) hnwS hle (by decide) hsep hp h
  have sc := Scalars.of_full O.held.full
  have hsc' : Scalars st'.data.dmem c.sa (s.mod s.r.steps b' f).mem.seg :=
    ⟨wordAt_keep sc.used (segKeep (o := 248) (kk := 8) (by decide) (by decide)),
      wordAt_keep sc.parLo (segKeep (o := 256) (kk := 4) (by decide) (by decide)),
      wordAt_keep sc.counts (segKeep (o := 260) (kk := 4) (by decide) (by decide)), hab1,
      wordAt_keep sc.nbump (segKeep (o := 265) (kk := 1) (by decide) (by decide))⟩
  have hSH : SegHeld s.σ st'.data.dmem c.sa s.h (s.mod s.r.steps b' f).mem c.pg c.pgt c.ga c.n c.gh
      s.tb :=
    O.held.scalars hk (fun p hp hns ↦ hs p fun hw ↦ by
      rcases hcls p hw with h | h | h
      · exact foot_not_frame O.held H.frame hp (hfok p h).1
      · exact hon.foot_not_block hb0B hp (hcwB p h)
      · exact hns (inScalars h)) rfl (by constructor <;> rfl) hsc'
  have hfix : frameReg c.R ∈ c.fixedRegs ++ s.blocks := List.mem_append_left _ List.mem_cons_self
  have hss : SegStep c.rt (c.hS + 8) s.σ c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb
      (fun p ↦ c.inFrame p ∨ InRange b0.1 b0.2 p) s.σ s.h (s.mod s.r.steps b' f).mem s.tb
      st.data st'.data :=
    SegStep.of_writes (X := limW env dispLim) O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1 O.held.live hk hs
      (fun p hw ↦ by
        rcases hcls p hw with h | h | h
        · exact .inr (.inl (hfok p h).1)
        · exact .inr (.inr (hcwB p h))
        · exact .inl (.inl (habS p h)))
      (fun p hw ↦ by
        rcases hcls p hw with h | h | h
        · exact H.notOwned p ⟨_, hfix, (hfok p h).1⟩
        · exact H.notOwned p ⟨b0, List.mem_append_right _ hb0B, hcwB p h⟩
        · exact O.held.notOwned p ⟨_, hsaS, habS p h⟩)
      (fun l hl i hi hw ↦ by
        rcases hcls _ hw with h | h | h
        · exact H.got _ hfix l hl i hi (hfok _ h).1
        · exact H.got b0 (List.mem_append_right _ hb0B) l hl i hi (hcwB _ h)
        · exact O.held.got _ hsaS l hl i hi (habS _ h))
      hSH rfl
  have hrsp' : rspOf st'.data = c.R := by
    have := hm'.regs .rsp _ hrsp
    show st'.data.regs.get64 .rsp = c.R
    rw [this]
    exact (LoopEnv.env_ptr c.loopRegs_frame 8).trans (BitVec.sub_add_cancel _ _)
  have hdf' : st'.data.df = false := hm'.df.trans hon.df
  have hOn' := SegOn.of_step O hss (hrsp'.trans hon.rsp.symm) hdf' fun p hp ↦
    hp.elim hon.frame_not_ro fun h ↦ H.blocksRo b0 hb0B p h
  -- The objects.
  have htk : TakenAt c (s.mod s.r.steps b' f) st'.data.dmem := by
    refine ⟨hsz, hcap, fun i hi ↦ ⟨LoopEnv.streamAt_of_agree (hstr i hi).1 fun p hp ↦ ?_,
      c.K.entries_frame _ _ _ _ (hstr i hi).2 fun p hp ↦ hreadsAg p (.inl hp)⟩, hpcs, hplsz,
      hcntNew⟩
    exact hreadsAg p (.inr (.inl (inRegions_mono
      (fun _ hb ↦ List.mem_append_left _ (List.mem_append_left _ hb))
      (LoopEnv.VecHdr.inBlock_of (Nat.lt_of_lt_of_le hi hsz) hp))))
  have hst' : WordAt st'.data.dmem (c.slot 1384) 8 s.r.steps :=
    wordAt_keep H.steps fun p hp ↦ hkeep p (.inr (.inr ⟨rfl, hp⟩))
  have H' : Held c (s.mod s.r.steps b' f) st'.data.dmem :=
    H.agreeR hk hreadsAg (fun p hp ↦ hkeep p (.inr (.inl hp))) hst' htk
  have hon' : On c (s.mod s.r.steps b' f) st'.data :=
    { rsp := hrsp'
      align := hon.align
      df := hdf'
      on := hOn'
      held := H'
      slots := hon.slots.agree rfl rfl fun p hp ↦ hkeep p (.inl hp)
      r15 := (hm'.regs _ _ hr15).trans hon.r15 }
  have hstep : Step c s (s.mod s.r.steps b' f) [] st.data st'.data :=
    Step.of_writes hon hk hs (fun p hw ↦ by
        rcases hcls p hw with h | h | h
        · exact .inl (hfok p h).1
        · exact .inr (.inr ⟨b0, hb0B, hcwB p h⟩)
        · exact .inr (.inl (habS p h)))
      rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  -- The op's bytes in the registers.
  have hreg : ∀ {r : Reg64} {x : Sym}, wDisp.S2.reg r = some x → reg st'.data r = x.eval env :=
    fun h ↦ hm'.regs _ _ h
  have opW : ∀ {o n : Nat}, o + n ≤ 48 → n ≤ 8 →
      WordAt st'.data.dmem (opAddr c pc + BitVec.ofNat 64 o) n (env.load 8 o n).toNat := by
    intro o n hle hn
    have hmap : Mapped env.mem0 (opAddr c pc + BitVec.ofNat 64 o) n := fun i hi ↦ by
      rw [← add_ofNat_add]
      exact hO.1 (o + i) (by omega)
    refine (LoopEnv.wordAt_load hb8 hmap hn).of_agree fun i hi ↦ ?_
    rw [← add_ofNat_add]
    exact hreadsAg _ (.inl ((H.planReads _ hqO).2 _ (by omega)))
  have hlt8 : ∀ {o : Nat}, o + 1 ≤ 48 → (env.load 8 o 1).toNat < 256 := fun h ↦ by
    have := LoopEnv.lt_of_wordAt (opW (n := 1) h (by omega))
    simpa using this
  have hwordOf : ∀ {o n : Nat}, o + n ≤ 48 → n ≤ 8 →
      (env.load 8 o n).toNat = wordOf st'.data.dmem (opAddr c pc + BitVec.ofNat 64 o) n :=
    fun h hn ↦ (opW h hn).2.symm
  have w48 : WordAt st'.data.dmem (c.slot 48) 8
      ((Sym.bin .shr .W64 (.load 8 8 8) (.lit 32)).eval env).toNat :=
    slot_written hr0 hm' (o := 48) (fun j hj ↦ by rw [hmem2]; interval_cases j <;> rfl) (by decide)
  have w816 : WordAt st'.data.dmem (c.slot 816) 8 ((Sym.load 6 0 4).eval env).toNat :=
    slot_written hr0 hm' (o := 816) (fun j hj ↦ by rw [hmem2]; interval_cases j <;> rfl) (by decide)
  -- The jump's target.
  obtain ⟨w, hvw, hvt⟩ := H.jt.1 1 (by decide) (opTag op) (by simp [segJtTargets]; omega)
  have hJ : dJmp.eval env = (Host.addrOf (k + opEntry (opTag op))).toBitVec := by
    have hmul : (Sym.bin .mul .W64 dOpTag (.lit 4)).eval env = BitVec.ofNat 64 (4 * opTag op) := by
      show BinOp.apply .mul .W64 (dOpTag.eval env) (BitVec.ofNat 64 4) = _
      rw [hTagV]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact LoopEnv.mul4 _
    have hld : env.load 9 (0 + (BitVec.ofNat 64 (4 * opTag op)).toNat) 4 = BitVec.ofNat 64 w.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.zero_add]
      exact LoopEnv.load_of_wordAt hb9 hvw
    have hsx : UnOp.apply (.sext .W32) .W64 (BitVec.ofNat 64 w.toNat) = w.signExtend 64 := by
      show ext .W64 ((low .W32 (BitVec.ofNat 64 w.toNat)).signExtend 64) = _
      have : low .W32 (BitVec.ofNat 64 w.toNat) = w := by
        apply BitVec.eq_of_toNat_eq
        simp only [low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have := w.isLt
        omega
      rw [this, ext_W64]
    show BinOp.apply .add .W64 (Kraken.Labels.label! (segJtLabel 1)).toBitVec
      (UnOp.apply (.sext .W32) .W64
        (env.load 9 (0 + ((Sym.bin .mul .W64 dOpTag (.lit 4)).eval env).toNat) 4)) = _
    rw [hmul, hld, hsx, add64_eval]
    rw [← opEntry_addr hpl htag6]
    exact hvt
  -- The op's state.
  refine .done _ (.inl ⟨s.mod s.r.steps b' f, s.mem, s.r, op, pass, hf, hrows.1, hrows.2.1,
    hrows.2.2, getElem!_pos c.plan.prog pc hpcLt, ?_, hks, ⟨hon', ?_, hpcLt,
    Array.getElem?_eq_getElem hpcLt, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
    ⟨(H'.plan.ops pc hpcLt).1, (H'.plan.ops pc hpcLt).2.2⟩, H.planReads _ hqO⟩,
    acc.step hon hown hstep, ?_⟩)
  · unfold opFrom
    rw [gGrow_eq]
    rfl
  · exact ⟨wordAt_keep i12 (slotKeep (by decide) (by decide) (by decide) (by decide)),
      wordAt_keep i184 (slotKeep (by decide) (by decide) (by decide) (by decide)),
      wordAt_keep i136 (slotKeep (by decide) (by decide) (by decide) (by decide)),
      wordAt_keep i64 (slotKeep (by decide) (by decide) (by decide) (by decide)),
      wordAt_keep i128 (slotKeep (by decide) (by decide) (by decide) (by decide)),
      wordAt_keep i96 (slotKeep (by decide) (by decide) (by decide) (by decide)),
      wordAt_keep i104 (slotKeep (by decide) (by decide) (by decide) (by decide))⟩
  · show (reg st'.data .rdi).toNat = wordOf st'.data.dmem (opAddr c pc + BitVec.ofNat 64 0) 1
    rw [hreg hrdi]
    show (UnOp.apply (.zext .W8) .W32 (env.load 8 0 1)).toNat = _
    rw [LoopEnv.zext8_toNat (hlt8 (by omega))]
    exact hwordOf (by omega) (by omega)
  · show (reg st'.data .r11).toNat = wordOf st'.data.dmem (opAddr c pc + BitVec.ofNat 64 1) 1
    rw [hreg hr11]
    show (UnOp.apply (.zext .W8) .W32 (env.load 8 1 1)).toNat = _
    rw [LoopEnv.zext8_toNat (hlt8 (by omega))]
    exact hwordOf (by omega) (by omega)
  · show (reg st'.data .r8).toNat = wordOf st'.data.dmem (opAddr c pc + BitVec.ofNat 64 4) 4
    rw [hreg hr8]
    exact hwordOf (by omega) (by omega)
  · show (reg st'.data .r13).toNat = wordOf st'.data.dmem (opAddr c pc + BitVec.ofNat 64 8) 8
    rw [hreg hr13]
    exact hwordOf (by omega) (by omega)
  · show (reg st'.data .r12).toNat = wordOf st'.data.dmem (opAddr c pc + BitVec.ofNat 64 16) 8
    rw [hreg hr12]
    exact hwordOf (by omega) (by omega)
  · show (reg st'.data .r14).toNat = wordOf st'.data.dmem (opAddr c pc + BitVec.ofNat 64 24) 8
    rw [hreg hr14]
    exact hwordOf (by omega) (by omega)
  · show WordAt st'.data.dmem (c.R + 48#64) 8
      (wordOf st'.data.dmem (opAddr c pc + BitVec.ofNat 64 8) 8 / 2 ^ 32)
    have e : ((Sym.bin .shr .W64 (.load 8 8 8) (.lit 32)).eval env).toNat =
        wordOf st'.data.dmem (opAddr c pc + BitVec.ofNat 64 8) 8 / 2 ^ 32 := by
      show (BinOp.apply .shr .W64 (env.load 8 8 8) (BitVec.ofNat 64 32)).toNat = _
      rw [LoopEnv.shr_toNat _ (by decide), hwordOf (by omega) (by omega)]
    rw [← e]
    exact w48
  · show (reg st'.data .rbp).toNat = pc + 2
    rw [hreg hrbp, hPc2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · show WordAt st'.data.dmem (c.slot 816) 8 (f pc - 1)
    rw [hfpc, Nat.add_sub_cancel]
    have e : ((Sym.load 6 0 4).eval env).toNat = v := by
      show (env.load 6 0 4).toNat = v
      rw [hV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [← e]
    exact w816
  · show reg st'.data .r10 = c.sa
    rw [hreg hr10']
    show env.base 4 + BitVec.ofInt 64 0 = c.sa
    rw [hb4]
    simp
  · rw [hpc']
    show Int64.ofBitVec (dJmp.eval env) = _
    rw [hJ, Int64.ofBitVec_toBitVec]

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.disp_piece

end ProverX64V3Clmul.Execute.SegWalk.Loop
