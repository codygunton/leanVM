module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.State

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): the placed write's state from `MidL` and back

- `PAt.ofMidL`: `MidL` (at the base's cut, `BaseDone`) is `PAt` with no temporary block;
- `PAt.toMidL`: `PAt` with no temporary block is `MidL`, and at the row's cut `RowPre`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)

public section

variable [Host] {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
  {tb1 : Option GPowHdr} {m : MachineData}

/-- `keccak_steps`' 24 bytes, data memory at the entry (its header). -/
theorem la_mapped (L : LanesPre c la hk ks) : Mapped c.m0.dmem la 24 := by
  obtain ⟨h0, h8, h16, -⟩ := L.hdr
  intro i hi
  by_cases i0 : i < 8
  · exact h0.1 i i0
  by_cases i1 : i < 16
  · have := h8.1 (i - 8) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega] at this
  · have := h16.1 (i - 16) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 16 + (i - 16) = i by omega] at this

/-- **`MidL` is the placed write's state with no temporary block.** -/
theorem PAt.ofMidL {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : KeccakFlags} (P : Pre c mo tail b8 cap out x flags la hk ks)
    (M : MidL c la hk ks lanes s m) :
    ∃ σ1 h1 tb1 hk', PAt c la hk ks lanes σ1 h1 s tb1 hk' [] m := by
  obtain ⟨σ1, h1, tb1, hk', hs, hra, hOn, hFr, hlk, hro, hls, hbl, hlr, hoff, htab, hno⟩ := M.step
  have L := P.lanes
  refine ⟨σ1, h1, tb1, hk', { M.toOpEnd with
    step := by rw [List.append_nil]; exact hs
    rows := hra
    on := hOn
    frame := hFr
    lookups := hlk
    rowsOff := hro
    lanes := hls
    live := by rw [List.append_nil]; exact hbl
    laMapped := ⟨ProverX64V3Clmul.Execute.SegWalk.Mapped.kept (la_mapped L) hs.frame.1, L.noWrap⟩
    off := ?_
    lanesRows := hlr
    tempsApart := fun _ h ↦ absurd h List.not_mem_nil
    tempsDisj := ⟨fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
    tempsPos := fun _ h ↦ absurd h List.not_mem_nil
    tempsRo := fun _ _ ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil
    rbLive := fun b hb ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · exact (P.rows.live b hb).1
      · exact (L.live b hb).1
    entry := M.entry
    own := M.own
    ownPaged := M.ownPaged
    rowsEq := M.rowsEq
    align := M.align
    segW := M.segW }⟩
  rw [List.append_nil]
  refine BlocksOff.mk (fun b hb ↦ (hoff b hb).1) (fun b hb ↦ (hoff b hb).2.1)
    (fun b hb ↦ (hoff b hb).2.2.1) (fun b hb ↦ (hoff b hb).2.2.2) htab fun p hp ho ↦ ?_
  obtain ⟨b, hb, hpb⟩ := hp
  rcases List.mem_cons.1 hb with hb | hb
  · subst hb
    exact hno p ⟨_, List.mem_singleton_self _, hpb⟩ ho
  · exact not_own_of_live hOn.rt.2.2.1 (hbl b hb).1 hpb ho

/-- **The placed write's state with no temporary block is `MidL`.** -/
theorem PAt.toMidL (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' [] m) : MidL c la hk ks lanes s m :=
  { M.toOpEnd with
    step := ⟨σ1, h1, tb1, hk', by simpa only [List.append_nil] using M.step,
      M.rows, M.on, M.frame, M.lookups, M.rowsOff, M.lanes,
      by simpa only [List.append_nil] using M.live, M.lanesRows,
      fun b hb ↦ ⟨M.off.frame b (List.mem_append_left _ hb), M.off.stack b (List.mem_append_left _ hb),
        M.off.seg b (List.mem_append_left _ hb), M.off.empty b (List.mem_append_left _ hb)⟩,
      fun b hb ↦ M.off.table b (List.mem_append_left _ hb),
      fun p ⟨b, hb, hp⟩ ↦ M.off.notOwned p ⟨b, List.mem_append_left _ (by
        rw [List.mem_singleton.1 hb]; exact List.mem_cons_self), hp⟩⟩
    entry := M.entry
    own := M.own
    ownPaged := M.ownPaged
    rowsEq := M.rowsEq
    align := M.align
    segW := M.segW }

/-- **At the row's cut**: `PAt` with no temporary block, RBX the segment, is `RowPre`. -/
theorem PAt.toRowPre (M : PAt c la hk ks lanes σ1 h1 s tb1 hk' [] m) (hrbx : reg m .rbx = c.sa) :
    RowPre c la hk ks lanes s m :=
  { M.toMidL with rbx := hrbx }

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed
