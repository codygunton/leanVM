module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Push
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Dlog.Contract

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the input: what `keccak_steps` is apart from

Between the pieces, at the reads' end `m` in `σ1` (the machine at `s` in the tables `h1`, `TABLE`
`tb1`):

- `lanes_off`: `keccak_steps`' 24 bytes and old block are apart from the machine's regions, its
  empty groups and `TABLE` (`LanesPre`'s, across the step from the entry);
- `foot_off`: a region apart from those holds no byte the machine reads (`Foot`);
- `solid_*`: the frame, the callees' stack, the machine's regions, its empty groups, `TABLE` and
  its blocks, the rows' blocks and `keccak_steps`' 24 bytes are `Solid` against the old block, so
  apart from the new one (`blk2_apart`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Input

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

public section

variable [Host] {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {s : SegMem GPow} {m : MachineData} {σ1 : RtState} {h1 : SegHdrs} {tb1 : Option GPowHdr}

/-- `keccak_steps`' regions: not wrapping, not empty, data memory none of the runtime's at the
entry. -/
theorem lanes_regs (H : OpPre c) (P : LanesPre c la hk ks) {b : Region}
    (hb : b ∈ (la, 24) :: hk.block lanesBytes) :
    NoWrap b.1 b.2 ∧ 0 < b.2 ∧ Mapped c.m0.dmem b.1 b.2 ∧
      ∀ p, InRange b.1 b.2 p → ¬ c.σ.own p := by
  rcases List.mem_cons.1 hb with rfl | hb
  · exact ⟨P.noWrap, (by decide : (0 : Nat) < 24), hdr_mapped P.hdr,
      fun p hp ↦ P.notOwned p ⟨_, List.mem_singleton_self _, hp⟩⟩
  · exact ⟨(P.live b hb).2.2, (blk_pos P.live b hb).2, (P.live b hb).2.1,
      fun p hp ↦ not_own_of_live H.on.rt.2.2.1 (P.live b hb).1 hp⟩

/-- **`keccak_steps` off the machine after the step from the entry**: its regions apart from the
machine's regions, its empty groups and `TABLE`. -/
theorem lanes_off (H : OpPre c) (P : LanesPre c la hk ks)
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s tb1
      c.m0 m) {b : Region} (hb : b ∈ (la, 24) :: hk.block lanesBytes) :
    (∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s.mem.g, Apart b.1 b.2 r.1 r.2) ∧
      (∀ e ∈ emptyCtrls h1, Apart b.1 b.2 e 16) ∧ OffTable tb1 [b] := by
  obtain ⟨hnw, hpos, hm, hown⟩ := lanes_regs H P hb
  refine ⟨SegStep.apart_regions H.on.held hs0 hnw hpos hm (fun i hi ↦ hown _ (inRange_off0 hi))
      (P.seg b hb), fun e he ↦ P.empty b hb e (hs0.empty e he),
    OffTable.of_step hs0 hnw hpos hm hown (fun p hp ⟨r, hr, hin⟩ ↦
      not_inRange_of_apart' hnw (H.on.held.disj.1 r (mem_segRegions hr)) (P.seg b hb r
        (mem_segRegions hr)) hp hin) fun r hr ↦ ?_⟩
  rw [List.mem_singleton.1 hr]
  exact P.table b hb

/-- **A region off the machine** holds no byte the machine reads. -/
theorem foot_off (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    {b : Region} (hnw : NoWrap b.1 b.2)
    (hseg : ∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s.mem.g, Apart b.1 b.2 r.1 r.2)
    (hemp : ∀ e ∈ emptyCtrls h1, Apart b.1 b.2 e 16) (htab : OffTable tb1 [b]) {p : BitVec 64}
    (hp : InRange b.1 b.2 p) : ¬ Foot c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 p := by
  have H := hOn.held
  rintro (⟨x, hx, hpx⟩ | (hpT | ⟨x, rfl, q, hq, hin⟩) | ⟨e, he, hin⟩)
  · exact not_inRange_of_apart' hnw (H.disj.1 x hx) (hseg x hx) hp hpx
  · exact not_inRange_of_apart' hnw H.table.2.1 (htab b List.mem_cons_self).1 hp hpT
  · have hTa := H.table
    exact not_inRange_of_apart' hnw (hTa.2.2.2.2.2.2.2.1 q hq).2.2
      ((htab b List.mem_cons_self).2 x rfl q hq) hp hin
  · exact not_inRange_of_apart' hnw (H.empty e he).1 (hemp e he) hp hin

/-- The regions `Solid` against `keccak_steps`' old block. -/
abbrev SolidO (σ1 : RtState) (m : MachineData) (hk : VecHdr) (x : Region) : Prop :=
  Solid σ1 m.dmem (hk.block lanesBytes) x

theorem solid_seg (H : OpPre c) (P : LanesPre c la hk ks)
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s tb1
      c.m0 m)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m) {r : Region}
    (hr : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s.mem.g) : SolidO σ1 m hk r :=
  ⟨hOn.held.disj.1 r hr, hOn.held.regions_pos r hr, fun p hp ↦
    ⟨hOn.held.notOwned p ⟨r, hr, hp⟩, (hOn.foot (.inl ⟨r, hr, hp⟩)).2.2⟩,
    fun _ hq ↦ apart_symm ((lanes_off H P hs0 (List.mem_cons_of_mem _ hq)).1 r hr)⟩

theorem solid_empty (H : OpPre c) (P : LanesPre c la hk ks)
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s tb1
      c.m0 m)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m) {e : BitVec 64}
    (he : e ∈ emptyCtrls h1) : SolidO σ1 m hk (e, 16) := by
  obtain ⟨hnw, hm, ho, -⟩ := hOn.held.empty e he
  exact ⟨hnw, (by decide : (0 : Nat) < 16), fun p hp ↦ ⟨ho p ⟨_, List.mem_singleton_self _, hp⟩, mapped_byte hm hp⟩,
    fun q hq ↦ apart_symm ((lanes_off H P hs0 (List.mem_cons_of_mem _ hq)).2.1 e he)⟩

theorem solid_table (H : OpPre c) (P : LanesPre c la hk ks)
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s tb1
      c.m0 m)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m) :
    SolidO σ1 m hk (addrOf tableLabel, tableBytes) := by
  have hTa := hOn.held.table
  exact ⟨hTa.2.1, (by decide : (0 : Nat) < tableBytes), fun p hp ↦ ⟨hTa.2.2.1 p ⟨_, List.mem_cons_self, hp⟩,
    mapped_byte hTa.1 hp⟩, fun q hq ↦
      apart_symm ((lanes_off H P hs0 (List.mem_cons_of_mem _ hq)).2.2 q List.mem_cons_self).1⟩

theorem solid_tblk (H : OpPre c) (P : LanesPre c la hk ks)
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s tb1
      c.m0 m)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m) {x : GPowHdr}
    (hx : tb1 = some x) {r : Region} (hr : r ∈ x.blocks babyTable) : SolidO σ1 m hk r := by
  have hTa := hOn.held.table
  rw [hx] at hTa
  obtain ⟨hl, hm, hnw⟩ := hTa.2.2.2.2.2.2.2.1 r hr
  exact ⟨hnw, tableBlocks_pos hTa.2.2.2.2.2.1 r hr, fun p hp ↦
    ⟨not_own_of_live hOn.rt.2.2.1 hl hp, mapped_byte hm hp⟩, fun q hq ↦
      apart_symm (((lanes_off H P hs0 (List.mem_cons_of_mem _ hq)).2.2 q
        List.mem_cons_self).2 x hx r hr)⟩

theorem solid_frame (P : LanesPre c la hk ks)
    (hF : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1) :
    SolidO σ1 m hk (frameReg c.R) :=
  ⟨hF.noWrap, (by decide : (0 : Nat) < frameRegBytes), fun p hp ↦ ⟨hF.notOwned p ⟨_, List.mem_singleton_self _, hp⟩,
    mapped_byte hF.mapped hp⟩, fun q hq ↦ apart_symm (P.frame q (List.mem_cons_of_mem _ hq))⟩

theorem solid_stack (P : LanesPre c la hk ks)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hrsp : rspOf m = c.R) : SolidO σ1 m hk (c.R - 8#64 - BitVec.ofNat 64 c.S, c.S + 16) := by
  have e : c.R - 8#64 - BitVec.ofNat 64 c.S = rspOf m - BitVec.ofNat 64 (c.S + 8) := by
    rw [hrsp, BitVec.ofNat_add]; ring
  obtain ⟨-, -, hmS⟩ := hOn.rt.1
  refine ⟨?_, by omega, fun p hp ↦ ?_, fun q hq ↦ apart_symm (P.stack q (List.mem_cons_of_mem _ hq))⟩
  · have := stack_noWrap hOn.rt.1
    dsimp only
    rw [e]
    exact this
  · dsimp only at hp
    rw [e] at hp
    exact ⟨hOn.rt.2.2.2.1 p hp, mapped_byte hmS hp⟩

theorem solid_rows (P : LanesPre c la hk ks)
    (hOn : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m)
    (hra : RowsAt σ1 m.dmem c.R s.seg c.rs) {y : Region} (hy : y ∈ rowBlocks c.rs) :
    SolidO σ1 m hk y :=
  ⟨(hra.live y hy).2.2, rowBlocks_pos hy, fun _ hp ↦
    ⟨not_own_of_live hOn.rt.2.2.1 (hra.live y hy).1 hp, mapped_byte (hra.live y hy).2.1 hp⟩,
    fun q hq ↦ apart_symm (P.rows q (List.mem_cons_of_mem _ hq) y hy)⟩

theorem solid_la (H : OpPre c) (P : LanesPre c la hk ks) (M : Mid c la hk s m)
    (hs0 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s tb1
      c.m0 m) : SolidO σ1 m hk (la, 24) :=
  ⟨P.noWrap, (by decide : (0 : Nat) < 24), fun p hp ↦ ⟨lanes_not_own H P hs0 (.inl hp), lanes_mapped P M (.inl hp)⟩,
    fun q hq ↦ (List.pairwise_cons.1 P.disj.2).1 q hq⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Input
