module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Geom
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Heap
public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.ErrNew
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Writes
public import ProverX64V3Clmul.Execute.Ends.DropE
public import ProverX64V3Clmul.Execute.SegWalk.Loop.EnvIn
public import ProverX64V3Clmul.Hints.DlogUnique
public import ProverX64V3Clmul.Hints.Dlog.Ends

/-!
# `walk::<Segment>`'s exits: the loop's state they start from, the walk's end (x86-64)

The write-back and the error exit run from the loop's state `s` at `me` (`On`) as `Ends.Dropping`
(`Execute/Ends/Drop.lean`, shared with `walk::<Mem>`): the frame `frameRegBytes` from `R - 8`, the
callees' stack `c.hS`, the exits' own writes within `Ctx.ExitW` (the frame below the saved
registers, the result, the `Run`), the loop's blocks `s.blocks` the ones they may give back.

- `On.base`: what `Ends.Dropping` needs of the loop's state;
- `Dropping.seg_eq`, `Dropping.segFull`, `Dropping.cells`: the segment, its blocks, its empty
  tables' static groups and the pages stay along the exit's run (`SegFullAt`, the own cells);
- `Dropping.ret_bytes`: the entry's return address stays;
- `DroppingH`: `Dropping` with the hole left alone (`Ends.DroppingH`), the error exit's run;
- `On.ends`: the walk's `RtPost`, what the runtime owns, the live blocks, each handed out or the
  start's (`Ends.ends_post` at the walk's `Acc`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (GPowHdr tableNew TableMem)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.KeccakGkr (Frame InBlocks toNat_sub_of_le scratch_iff not_inRange_of_apart')

@[expose] public section

/-- **What an exit writes itself**: frame bytes below the saved registers (`R + 2744`), the
result, the `Run`. -/
def Ctx.ExitW (c : Ctx) (p : BitVec 64) : Prop :=
  (InRange (frameReg c.R).1 (frameReg c.R).2 p ∧ p.toNat < c.R.toNat + 2744) ∨
    InRange c.res walkResBytes p ∨ InRange c.ra runBytes p

/-- **The exit's run from the loop's state `s` at `me`**, the blocks `d` given back, its own writes
`X`. -/
abbrev Dropping [Kraken.Labels] (c : Ctx) (s : LS) (X : BitVec 64 → Prop) (me : MachineData)
    (d : List Region) (σ' : RtState) (m : MachineData) : Prop :=
  Ends.Dropping c.rt c.hS c.R s.σ c.ExitW X me d σ' m

/-- **The exit's run from the loop's state `s` at `me`, the hole left alone** (`Ends.DroppingH`):
the error exit's frees. -/
abbrev DroppingH [Kraken.Labels] (c : Ctx) (s : LS) (X : BitVec 64 → Prop) (me : MachineData)
    (d : List Region) (σ' : RtState) (m : MachineData) : Prop :=
  Ends.DroppingH c.rt c.hS c.R s.σ c.ExitW X me d σ' m

end

public section
variable {c : Ctx}

/-- An exit's write is in a fixed region. -/
theorem Ctx.exitW_fixed {p : BitVec 64} (h : c.ExitW p) : ∃ r ∈ c.fixedRegs, InRange r.1 r.2 p := by
  rcases h with ⟨h, -⟩ | h | h
  · exact ⟨frameReg c.R, by simp [Ctx.fixedRegs], h⟩
  · exact ⟨(c.res, walkResBytes), by simp [Ctx.fixedRegs], h⟩
  · exact ⟨(c.ra, runBytes), by simp [Ctx.fixedRegs], h⟩

end

/-! ## The exit's base -/

public section
variable [Kraken.Labels] {c : Ctx} {s : LS} {me m : MachineData}

/-- **What the exits need of the loop's state.** -/
theorem On.base (h : On c s me) : Ends.Base c.rt c.hS frameRegBytes c.R s.σ s.blocks me where
  rsp := h.rsp
  al := h.align
  df := h.df
  rt := h.on.rt
  frameLe := by decide
  frameNoWrap := h.held.frame.noWrap
  frameMapped := h.held.frame.mapped
  frameOwn := fun p hp ↦ h.held.frame.notOwned p ⟨_, List.mem_singleton_self _, hp⟩
  frameGot := h.held.frame.got
  live := h.held.live
  disj := (List.pairwise_append.mp h.held.disj.2).2.1
  pos := h.held.pos
  own := fun b hb p hp ↦ h.held.notOwned p ⟨b, List.mem_append_right _ hb, hp⟩
  frame := fun b hb ↦ ProverX64V3Clmul.KeccakGkr.apart_symm
    (h.held.fixed_block (r := frameReg c.R) (by simp [Ctx.fixedRegs]) hb)
  stack := fun b hb ↦ by
    have hap := h.held.stack b (List.mem_append_left _ hb)
    have e : c.R - 8#64 - BitVec.ofNat 64 c.hS = c.R - BitVec.ofNat 64 (c.hS + 8) := by
      rw [BitVec.sub_sub, BitVec.add_comm, ← BitVec.ofNat_add]
    rw [e] at hap
    unfold Apart at hap ⊢
    omega

/-- A byte of the callees' stack is none of the segment's machine's. -/
theorem On.seg_not_cs (h : On c s me) {r : Region}
    (hr : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ Ends.CS c.R c.hS p := fun hc ↦ by
  have hap := h.on.stack r hr
  rw [h.rsp] at hap
  have hnw := h.held.noWrap (Ctx.mem_regions_seg hr)
  have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 8 + 8) := by
    have := h.base.R_bounds
    unfold NoWrap; rw [toNat_sub_of_le this.1]; omega
  exact not_inRange_of_apart' hnw hnw' hap hp (ProverX64V3Clmul.Execute.LoopEnv.inRange_mono
    (by omega) hc)

/-- A byte of the segment's machine is none an exit writes. -/
theorem On.seg_not_exitW (h : On c s me) {r : Region}
    (hr : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ c.ExitW p := fun hx ↦ by
  obtain ⟨q, hq, hin⟩ := c.exitW_fixed hx
  exact h.held.not_both (Ctx.mem_regions_seg hr) (Ctx.mem_regions_fixed hq)
    (ProverX64V3Clmul.KeccakGkr.apart_symm (h.held.fixed_seg _ hq _ hr)) hp hin

/-- A byte of a block of the loop's is none an exit writes. -/
theorem On.block_not_exitW (h : On c s me) {b : Region} (hb : b ∈ s.blocks) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ c.ExitW p := fun hx ↦ by
  obtain ⟨q, hq, hin⟩ := c.exitW_fixed hx
  exact h.held.not_both (Ctx.mem_regions_block hb) (Ctx.mem_regions_fixed hq)
    (ProverX64V3Clmul.KeccakGkr.apart_symm (h.held.fixed_block hq hb)) hp hin

/-- The frame is apart from the other fixed regions. -/
theorem On.frame_apart (h : On c s me) {r : Region} (hr : r ∈ c.fixedRegs.tail) :
    Apart (frameReg c.R).1 (frameReg c.R).2 r.1 r.2 := by
  have hp : (frameReg c.R :: c.fixedRegs.tail).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
    (List.pairwise_append.mp (List.pairwise_append.mp h.held.disj.2).1).1
  exact List.rel_of_pairwise_cons hp hr

/-- A frame byte of the saved registers or the return address is none an exit writes. -/
theorem On.high_not_exitW (h : On c s me) {p : BitVec 64}
    (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) (hR : c.R.toNat + 2744 ≤ p.toNat) :
    ¬ c.ExitW p := by
  have hF := Ctx.mem_regions_fixed (c := c) (s := s) (r := frameReg c.R) (by simp [Ctx.fixedRegs])
  rintro (⟨-, hlt⟩ | hf | hf)
  · omega
  · exact h.held.not_both hF (Ctx.mem_regions_fixed (r := (c.res, walkResBytes))
      (by simp [Ctx.fixedRegs])) (h.frame_apart (by simp [Ctx.fixedRegs])) hp hf
  · exact h.held.not_both hF (Ctx.mem_regions_fixed (r := (c.ra, runBytes))
      (by simp [Ctx.fixedRegs])) (h.frame_apart (by simp [Ctx.fixedRegs])) hp hf

end

/-! ## What stays along the exit's run -/

public section
variable [Kraken.Labels] {c : Ctx} {s : LS} {me m : MachineData} {X : BitVec 64 → Prop}
  {ds : List Region} {σ' : RtState}

/-- A byte of a block given back is not the segment's machine's. -/
theorem On.seg_not_ds (h : On c s me) (hds : ∀ x ∈ ds, x ∈ s.blocks) {r : Region}
    (hr : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ InBlocks ds p := fun ⟨x, hx, hpx⟩ ↦
  h.held.not_both (Ctx.mem_regions_seg hr) (Ctx.mem_regions_block (hds x hx))
    (h.held.seg_block hr (hds x hx)) hp hpx

/-- **A byte of the segment's machine stays** along the exit's run. -/
theorem Dropping.seg_eq (D : Dropping c s X me ds σ' m) (h : On c s me)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {r : Region}
    (hr : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) (hm : (me.dmem.get? p).isSome) : m.dmem.get? p = me.dmem.get? p :=
  D.get_eq (h.on.held.notOwned p ⟨r, hr, hp⟩) (h.seg_not_cs hr hp)
    (fun hx ↦ h.seg_not_exitW hr hp (D.xw p hx)) (h.seg_not_ds hds hr hp) hm

/-- **An empty table's static group stays** along the exit's run. -/
theorem Dropping.empty_eq (D : Dropping c s X me ds σ' m) (h : On c s me)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {e : BitVec 64} (he : e ∈ emptyCtrls s.h) {p : BitVec 64}
    (hp : InRange e 16 p) : m.dmem.get? p = me.dmem.get? p := by
  obtain ⟨hnw, hmap, hown, -, -, -, -⟩ := h.on.held.empty e he
  have hoff := h.held.emptyOff e he
  refine D.get_eq (hown p ⟨_, List.mem_singleton_self _, hp⟩) (fun hc ↦ ?_) (fun hx ↦ ?_)
    (fun ⟨x, hx, hpx⟩ ↦ ?_) ?_
  · have hap := h.on.emptyStack e he
    rw [h.rsp] at hap
    have hnw' : NoWrap (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 8 + 8) := by
      have := h.base.R_bounds
      unfold NoWrap; rw [toNat_sub_of_le this.1]; omega
    exact not_inRange_of_apart' hnw hnw' hap hp
      (ProverX64V3Clmul.Execute.LoopEnv.inRange_mono (by omega) hc)
  · obtain ⟨q, hq, hin⟩ := c.exitW_fixed (D.xw p hx)
    exact not_inRange_of_apart' hnw (h.held.noWrap (Ctx.mem_regions_fixed hq))
      (hoff q (List.mem_append_left _ hq)) hp hin
  · exact not_inRange_of_apart' hnw (h.held.noWrap (Ctx.mem_regions_block (hds x hx)))
      (hoff x (List.mem_append_right _ (hds x hx))) hp hpx
  · have := hmap (p - e).toNat hp
    rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this

/-- **The segment in full stays** along the exit's run: its bytes, its blocks, its empty tables'
static groups. -/
theorem Dropping.segFull (D : Dropping c s X me ds σ' m) (h : On c s me)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) :
    SegFullAt m.dmem c.sa s.h s.mem.seg c.pgt c.ga c.n := by
  have H := h.on.held
  have hreg : ∀ {r : Region}, r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g →
      Mapped me.dmem r.1 r.2 → AgreeAt me.dmem m.dmem r.1 r.2 := fun hr hm ↦
    AgreeAt.of_inRange fun p hp ↦ D.seg_eq h hds hr hp (by
      have := hm (p - _).toNat hp
      rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this)
  exact SegFullAt.agree H (hreg (r := (c.sa, segBytes)) List.mem_cons_self
      (H.mapped _ List.mem_cons_self))
    (fun b hb ↦ hreg (mem_segRegions hb) (H.live b hb).2.1)
    fun e he ↦ AgreeAt.of_inRange fun p hp ↦ D.empty_eq h hds he hp

/-- **The segment's own cells stay** along the exit's run. -/
theorem Dropping.cells (D : Dropping c s X me ds σ' m) (h : On c s me)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {k : Nat} (hk : k < pageCells * c.n)
    (ho : segOwn s.mem.seg k = true) :
    CellAt m.dmem (cellAddr c.pg k) (s.mem.mem.cells k) := by
  have H := h.on.held
  have hr : segReads s.mem.seg k = true := by simp [segReads, ho]
  obtain ⟨ek, nk, hj⟩ := cellAddr_toNat H hk
  have hmem := page_mem (pg := c.pg) (n := c.n) (sa := c.sa) (ga := c.ga) (pgt := c.pgt) (h := s.h) (gh := c.gh) hj
    s.mem.mem.g
  have hmod := Nat.mod_lt k (show 0 < pageCells by decide)
  refine SegWalk.CellAt.agree (H.cells k hk hr) fun i hi ↦ ?_
  have hin : InRange (c.pg (k / pageCells)) (cellBytes * pageCells) (cellAddr c.pg k + BitVec.ofNat 64 i) := by
    have hc : cellBytes * (k % pageCells) + i < cellBytes * pageCells := by
      show 32 * (k % pageCells) + i < 32 * pageCells
      omega
    have hci : (cellAddr c.pg k + BitVec.ofNat 64 i).toNat = (c.pg (k / pageCells)).toNat +
        (cellBytes * (k % pageCells) + i) := by
      rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), ek]; omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff nk, hci]
    omega
  have hmap : Mapped me.dmem (c.pg (k / pageCells)) (cellBytes * pageCells) :=
    H.mapped _ (by simp [pageRegs]; exact .inr (.inr (.inr ⟨_, hj, rfl⟩)))
  exact D.seg_eq h hds hmem hin (by
    have := hmap _ hin
    rwa [ProverX64V3Clmul.Execute.SegWalk.base_off] at this)

/-- **The return address's bytes** at the end are the entry's. -/
theorem Dropping.ret_bytes (D : Dropping c s X me ds σ' m) (h : On c s me) {a : Start}
    {eb : List Region} (acc : Acc c a s eb me) (hds : ∀ x ∈ ds, x ∈ s.blocks) {i : Nat}
    (hi : i < 8) :
    m.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 i) = c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 i) := by
  obtain ⟨hN, hT, hmap⟩ := acc.start.2.2.1
  have hS := acc.start.2.2.2.1
  have hs : c.R + BitVec.ofNat 64 2792 = rspOf c.m0 := by
    unfold Ctx.R
    exact BitVec.sub_add_cancel _ _
  have hw := D.slot h.base hds (o := 2792) (by decide) h.slots.2.2.2.2.2.2.2.2 fun j hj hx ↦ by
    obtain ⟨ht, hf⟩ := h.base.slot_byte (o := 2792) (i := j) (by show 2792 + j + 8 < 2808; omega)
    exact h.high_not_exitW hf (by rw [ht]; omega) (D.xw _ hx)
  rw [hs] at hw
  have hm0 : Mapped c.m0.dmem (rspOf c.m0) 8 := fun j hj ↦ by
    have := hmap (c.S + j) (by omega)
    rwa [show rspOf c.m0 - BitVec.ofNat 64 c.S + BitVec.ofNat 64 (c.S + j) =
      rspOf c.m0 + BitVec.ofNat 64 j by
        rw [BitVec.ofNat_add c.S j, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at this
  rw [ProverX64V3Clmul.Hints.get?_of_wordAt hw hi,
    ProverX64V3Clmul.Hints.get?_of_wordAt (Ends.wordAt_retOf hm0) hi]

/-- **`bounded_dlog`'s table stays** along the exit's run, in the runtime's state after. -/
theorem Dropping.table (D : Dropping c s X me ds σ' m) (h : On c s me)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) : Hints.DlogTableAt σ' m.dmem s.tb := by
  have ht := h.on.held.table
  have hoff := h.held.offTable
  have hnwT : NoWrap (addrOf Hints.tableLabel) Hints.tableBytes := ht.2.1
  have hcs' : NoWrap (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 8 + 8) := by
    have := h.base.R_bounds
    unfold NoWrap; rw [toNat_sub_of_le this.1]; omega
  -- A byte of `TABLE`'s memory, in `TABLE` or a block of the table built.
  have hcase : ∀ p, TableMem s.tb p → ∃ q : Region, NoWrap q.1 q.2 ∧ InRange q.1 q.2 p ∧
      Apart q.1 q.2 (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 8 + 8) ∧
      ∀ r ∈ c.fixedRegs ++ s.blocks, Apart r.1 r.2 q.1 q.2 := by
    rintro p (hp | ⟨hb, hbt, b, hbm, hin⟩)
    · have hap := h.on.tableOff.1
      unfold Hints.TableOffStack at hap
      rw [h.rsp] at hap
      exact ⟨(addrOf Hints.tableLabel, Hints.tableBytes), hnwT, hp, hap,
        fun r hr ↦ (hoff r hr).1⟩
    · have ht' := ht
      rw [hbt] at ht'
      obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := ht'
      have hap := h.on.tableOff.2 hb hbt b hbm
      rw [h.rsp] at hap
      exact ⟨b, (hbl b hbm).2.2, hin, hap, fun r hr ↦ (hoff r hr).2 hb hbt b hbm⟩
  refine D.dlogTable h.on.rt.2.2.1 ht (fun p hp hc ↦ ?_) (fun p hp hx ↦ ?_)
    (fun p hp ⟨x, hx, hpx⟩ ↦ ?_) fun hb htb b hb' hbd ↦ ?_
  · obtain ⟨q, hnw, hin, hap, -⟩ := hcase p hp
    exact not_inRange_of_apart' hnw hcs' hap hin
      (ProverX64V3Clmul.Execute.LoopEnv.inRange_mono (by omega) hc)
  · obtain ⟨q, hnw, hin, -, hfx⟩ := hcase p hp
    obtain ⟨r, hr, hpr⟩ := c.exitW_fixed (D.xw p hx)
    exact not_inRange_of_apart' (h.held.noWrap (Ctx.mem_regions_fixed hr)) hnw
      (hfx r (List.mem_append_left _ hr)) hpr hin
  · obtain ⟨q, hnw, hin, -, hfx⟩ := hcase p hp
    exact not_inRange_of_apart' (h.held.noWrap (Ctx.mem_regions_block (hds x hx))) hnw
      (hfx x (List.mem_append_right _ (hds x hx))) hpx hin
  · have hap := (hoff b (List.mem_append_right _ (hds b hbd))).2 hb htb b hb'
    have := h.held.pos b (hds b hbd)
    unfold Apart at hap
    omega

end

/-! ## The exit under a run -/

/-- **What an exit from the loop's state `s` at `me` takes of the run `E`**: `free`'s stack, the walk's frame, the result and the `Run`, and that only the shared
tables' blocks are frozen. -/
public structure ExitIn [Host] (E : RunCfg) (c : Ctx) (s : LS) (me : MachineData) : Prop where
  ok : E.Ok
  rt : c.rt = E.rt
  budget : E.rt.budget ≤ c.hS
  stk : ∀ q, scratchRet me (c.hS + 8) q → E.Stk q
  fixed : FixedIn E c
  frozen : FrozenIsTable E (InRegions (c.gh.blocks s.mem.mem.g))
  on : On c s me

public section
variable [Host] {E : RunCfg} {c : Ctx} {s : LS} {me m : MachineData} {X : BitVec 64 → Prop} {ds : List Region} {σ' : RtState}

/-- The exit's part of the run, from the call's. -/
theorem CallIn.exitIn {a : Start} {eb : List Region} (h : CallIn E c a) (hE : E.Ok) (hb : E.rt.budget ≤ c.hS) (hon : On c s me) (acc : Acc c a s eb me) :
    ExitIn E c s me where
  ok := hE
  rt := h.walk.rt
  budget := hb
  stk := fun q hq ↦ h.walk.stk q (Ctx.stack_sub acc.start.2.2.1 acc.start.2.2.2.1 (by
    obtain ⟨h1, h2⟩ := hon.base.R_bounds
    rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by rw [hon.rsp]; omega) (by rw [hon.rsp]; omega), hon.rsp] at hq
    have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    by_cases hlt : q.toNat < c.R.toNat
    · refine .inr ?_
      have e : (c.R - 8#64 - BitVec.ofNat 64 c.hS).toNat = c.R.toNat - 8 - c.hS := by rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
      omega
    · refine .inl (hon.base.frame_iff.mpr ?_)
      have : frameRegBytes = 2808 := rfl
      omega))
  fixed := h.fixed hE acc.start.2.2.1 acc.start.2.2.2.1
  frozen := by rw [acc.g, h.gBlocks]; exact h.walk.frozen
  on := hon

/-- The walk's frame is the run's. -/
theorem ExitIn.frame (h : ExitIn E c s me) : SegWalk.Owns E (InRange (c.R - 8#64) frameRegBytes) := h.fixed (frameReg c.R) (by simp [Ctx.loopRegs, Ctx.fixedRegs])

/-- **A block of the loop is not frozen** after the frees `ds` and a push. -/
theorem ExitIn.thaw (h : ExitIn E c s me) (D : Dropping c s X me ds σ' m) (hds : ∀ x ∈ ds, x ∈ s.blocks) {b : Region} (hb : b ∈ s.blocks) :
    ∀ d', SameOutside m.dmem d' (InRange (c.R - 8#64) 8) → ∀ q, InRange b.1 b.2 q → ¬ E.Frozen d' q := fun d' hd' q hq ↦
  h.on.not_frozen h.frozen (D.table h.on hds) (fun p hp ↦ hd' p fun hin ↦ by
    have hfr : InRange (frameReg c.R).1 (frameReg c.R).2 p := LoopEnv.inRange_mono (show 8 ≤ 2808 by decide) hin
    obtain ⟨h1, h2⟩ := h.on.held.offTable (frameReg c.R) (by simp [Ctx.fixedRegs])
    have ht := h.on.on.held.table
    have hnw := h.on.held.frame.noWrap
    rcases hp with hp | ⟨g, hg, y, hy, hp⟩
    · exact not_inRange_of_apart' hnw ht.2.1 h1 hfr hp
    · rw [hg] at ht
      obtain ⟨-, -, -, -, -, -, -, hbl, -⟩ := ht
      exact not_inRange_of_apart' hnw (hbl y hy).2.2 (h2 g hg y hy) hfr hp) (List.mem_append_right _ hb) hq

/-- **A block of the loop that is not given back is the run's.** -/
theorem ExitIn.has (h : ExitIn E c s me) (D : Dropping c s X me ds σ' m) (hds : ∀ x ∈ ds, x ∈ s.blocks) {b : Region} (hb : b ∈ s.blocks) (hbd : b ∉ ds) :
    SegWalk.Has E m.dmem b.1 b.2 :=
  has_live h.ok (h.rt ▸ D.frame.2.1) D.frame.2.2.1 (by rw [D.live]; exact ProverX64V3Clmul.KeccakGkr.mem_eraseAll (h.on.held.live b hb).1 hbd)
    (h.thaw D hds hb _ fun _ _ ↦ rfl)

end

/-! ## The walk's end -/

public section
variable [Kraken.Labels] {c : Ctx} {a : Start} {s : LS} {eb : List Region} {me m : MachineData}
  {X : BitVec 64 → Prop} {ds : List Region} {σ' : RtState}

/-- `TABLE`'s new blocks are none of the loop's. -/
theorem On.tableNew_not_block (h : On c s me) {tb0 : Option GPowHdr} {b : Region}
    (hbt : b ∈ tableNew tb0 s.tb) (hb : b ∈ s.blocks) : False := by
  obtain ⟨-, x, hx, hbx⟩ := ProverX64V3Clmul.Execute.SegWalk.mem_tableNew hbt
  have hap := (h.held.offTable b (List.mem_append_right _ hb)).2 x hx b hbx
  have := h.held.pos b hb
  unfold Apart at hap
  omega

/-- `TABLE`'s new blocks are none of the segment's. -/
theorem On.tableNew_not_seg (h : On c s me) {tb0 : Option GPowHdr} {b : Region}
    (hbt : b ∈ tableNew tb0 s.tb) (hb : b ∈ s.h.blocks) : False := by
  obtain ⟨-, x, hx, hbx⟩ := ProverX64V3Clmul.Execute.SegWalk.mem_tableNew hbt
  have hap := (h.on.held.offTable b (mem_segRegions hb)).2 x hx b hbx
  have := h.on.held.pos b hb
  unfold Apart at hap
  omega

/-- `TABLE`'s new blocks have no repeats. -/
theorem On.tableNew_nodup (h : On c s me) {tb0 : Option GPowHdr} : (tableNew tb0 s.tb).Nodup := by
  have ht := h.on.held.table
  cases tb0 <;> cases htb : s.tb <;> simp only [tableNew, List.nodup_nil]
  rw [htb] at ht
  obtain ⟨-, -, -, -, -, -, -, -, hdj, -⟩ := ht
  exact Ends.nodup_of_apart (List.pairwise_cons.mp hdj.2).2
    fun b hb ↦ ProverX64V3Clmul.Hints.TableBuilt.blocks_pos (by
      have ht' := h.on.held.table; rw [htb] at ht'; exact ht'.2.2.2.2.2) hb

/-- **The walk's end**: from the run since the entry (`Acc`) and the exit's run giving back `ds` of
the loop's blocks, the walk's `RtPost` (its writes `WalkW` and `TABLE`'s memory), what the runtime
owns, the live blocks (the segment's and the loop's but `ds`, which are `bl'`; the error's;
`TABLE`'s new ones), each handed out or the start's. -/
theorem On.ends (h : On c s me) (acc : Acc c a s eb me) (D : Dropping c s X me ds σ' m)
    (hds : ∀ x ∈ ds, x ∈ s.blocks) {mf : MachineData} (hd : mf.dmem = m.dmem)
    (hsv : ∀ r, calleeSaved r = true → mf.regs.get64 r = c.m0.regs.get64 r)
    (heb : ∀ b ∈ eb, b ∉ s.h.blocks ++ s.blocks) {bl' : List Region}
    (hbl : ∀ b, b ∈ bl' ↔ (b ∈ s.h.blocks ∨ b ∈ s.blocks) ∧ b ∉ ds) :
    RtPostRel c.rt c.S a.σ0 σ' (fun p ↦ WalkW c.m0 a.bl0 a.x0.2.2.1 c.pg c.n p ∨ TableMem s.tb p)
      (InRegions a.bl0) c.m0 mf ∧
    (∀ p, σ'.own p → a.σ0.own p ∨ (c.m0.dmem.get? p).isNone ∨ InRegions a.bl0 p) ∧
    LiveSwap a.σ0 σ' a.bl0 (bl' ++ eb ++ tableNew a.tb0 s.tb) ∧
    (∀ b ∈ bl' ++ eb ++ tableNew a.tb0 s.tb,
      b ∈ a.bl0 ∨ Handed c.S a.σ0 σ' (InRegions a.bl0) c.m0 mf b.1 b.2) := by
  obtain ⟨hN, hT, -⟩ := acc.start.2.2.1
  have hS := acc.start.2.2.2.1
  have hw : walkFrame = 2792 := rfl
  have hR : c.R.toNat = (rspOf c.m0).toNat - 2792 :=
    toNat_sub_of_le (S := 2792) (by rw [hw] at hS; omega)
  have hhS : c.hS = c.S - 2800 := by unfold Ctx.hS; rw [hw]
  have hsc : ∀ {p : BitVec 64}, scratch c.m0 c.S p ↔
      (rspOf c.m0).toNat - c.S ≤ p.toNat ∧ p.toNat < (rspOf c.m0).toNat := scratch_iff hN
  have hcsc : ∀ {p : BitVec 64}, Ends.CS c.R c.hS p → scratch c.m0 c.S p := fun hq ↦ by
    have := h.base.cs_iff.mp hq
    rw [hsc]; rw [hhS] at this; rw [hw] at hS; omega
  -- the bytes of the four objects (`WalkW`'s first regions)
  have hobj : ∀ {r : Region}, r ∈ [(c.res, walkResBytes), (c.sa, segBytes), (c.ra, runBytes),
      (c.la, 24)] → ∀ {p : BitVec 64}, InRange r.1 r.2 p → WalkW c.m0 a.bl0 a.x0.2.2.1 c.pg c.n p :=
    fun hr _ hp ↦ .inl ⟨_, List.mem_append_left _ hr, hp⟩
  refine Ends.ends_post (S0 := c.S) acc.start.1 acc.start.2.1 acc.frame acc.live acc.src
    h.on.rt.2.2.1.2.1 D (fun x hx ↦ by simp [heldBlocks, hds x hx])
    (fun x hx ↦ h.held.pos x (hds x hx))
    (fun p hx ↦ by
      obtain ⟨r, hr, hin⟩ := c.exitW_fixed (D.xw p hx)
      exact .inl ⟨r, hr, hin⟩)
    (fun p ⟨x, hx, hp⟩ ↦ .inl (.inl ⟨x, List.mem_append_right _ hx, hp⟩)) hd hsv
    (fun p hW hnsc hnG _ _ ↦ ?_) fun b ↦ ?_
  · rcases hW with (⟨r, hr, hin⟩ | (hseg | hown) | hT' | hC) | hC
    · simp only [Ctx.fixedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · -- the frame: the walk's stack, or the return address, which the exit keeps
        have hin' := h.base.frame_iff.mp hin
        rw [hR] at hin'
        by_cases hlt : p.toNat < (rspOf c.m0).toNat
        · exact (hnsc (hsc.mpr ⟨by rw [hw] at hS; omega, hlt⟩)).elim
        · have hin8 : InRange (rspOf c.m0) 8 p := by
            rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
            have : frameRegBytes = 2808 := rfl
            omega
          have e := ProverX64V3Clmul.Execute.SegWalk.base_off (rspOf c.m0) p
          rw [← e, hd]
          exact D.ret_bytes h acc hds hin8
      · exact (hnG (.inl (hobj (by simp) hin))).elim
      · exact (hnG (.inl (hobj (by simp) hin))).elim
      · exact (hnG (.inl (hobj (by simp) hin))).elim
    · exact (hnG (.inl (hobj (r := (c.sa, segBytes)) (by simp) hseg))).elim
    · exact (hnG (.inl (.inr hown))).elim
    · exact (hnG (.inr hT')).elim
    · exact (hnsc (hcsc (by unfold Ends.CS; exact hC))).elim
    · exact (hnsc (hcsc hC)).elim
  · simp only [heldBlocks, List.mem_append]
    constructor
    · rintro ((hB | hE) | hT')
      · obtain ⟨hB', hnd⟩ := (hbl b).mp hB
        exact ⟨.inl (.inl hB'), hnd⟩
      · exact ⟨.inl (.inr hE), fun hd' ↦ heb b hE (List.mem_append_right _ (hds b hd'))⟩
      · exact ⟨.inr hT', fun hd' ↦ h.tableNew_not_block hT' (hds b hd')⟩
    · rintro ⟨(hB | hE) | hT', hnd⟩
      · exact .inl (.inl ((hbl b).mpr ⟨hB, hnd⟩))
      · exact .inl (.inr hE)
      · exact .inr hT'

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
