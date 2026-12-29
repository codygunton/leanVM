module

public import ProverX64V3Clmul.Execute.WalkMem.RowChunkProof
public import ProverX64V3Clmul.Execute.WalkMem.ErrCall
public import ProverX64V3Clmul.Execute.WalkMem.Run

/-!
# The lanes' push on `keccak_steps` and the loop's state (x86-64)

`KECCAK`'s handler pushes the lanes on the `Vec<Lanes>` at `la` (`keccak_steps.push`,
`execute.rs:1436`): if the `Vec` is full it first calls `grow_one`, which may move its block; then
it writes the lanes to the element at `200 len` and the length `len + 1`. The run changes the
`Vec`'s header (`la`'s 24 bytes) and its block, so `MemWalkKit.Held` changes through `held_lanes`
(`LanesPushed`), and the loop's blocks change: the old block `Ob` (`s.hk`'s) leaves, the new one
`N` (`hk'`'s) comes, an old one or fresh.

- `Held.lanesW_off`: a byte of the `Vec`'s header or block (`LanesW`) is none of what `Held`
  reads besides them, nor a fixed local.
- `On.of_lanes`: the loop after such a run (`On.of_swap` for the `Vec<Lanes>`):
  the runtime's new state, the steps `ks'`, the header `hk'`, a `Step`, the locals kept.
- `LanesAt`: the state at the push (directive 4217) from the loop's state, after `grow_one` or
  not (`On.lanesAt_room`, `On.lanesAt_grow`); `On.of_lanesAt`: the loop after the push's writes.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOnePostFor RawVecAt)
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt not_isNone_of_isSome isNone_of_kept)
open ProverX64V3Clmul.Hints (TableMem inRange_off0 tableLabel tableBytes)
open ProverX64V3Clmul.Execute.SegWalk (mapped_byte)
open ProverX64V3Clmul.Execute.SegRun (runBytes walkResBytes)
open ProverAsm.Model.Hints (babyTable)
open LeanVM.Semantics (KeccakState)

@[expose] public section

/-- **The bytes the lanes' push writes**: the `Vec<Lanes>`'s header and its block. -/
def LanesW (c : Ctx) (s : LS) (p : BitVec 64) : Prop :=
  InRange c.la 24 p ∨ InRegions (s.hk.block lanesBytes) p

end

public section

variable [Host] {c : Ctx} {s : LS} {d : DataMem}

/-- **A byte the lanes' push writes** is in none of the `Mem`'s regions, the result's, the `Run`'s,
the `RowSet`'s, the other blocks, `fp`'s or `next_free`'s slot, the fixed locals, and none of what
`Held` reads in no region. -/
theorem Held.lanesW_off (H : Held c s d) {p : BitVec 64} (hp : LanesW c s p) :
    ¬ InRegions ((c.ma, memBytes) :: s.hm.blocks s.mem) p ∧ ¬ InRange c.res walkResBytes p ∧
      ¬ InRange c.ra runBytes p ∧ ¬ InRange c.rows 192 p ∧
      ¬ InRegions (s.hs.block 40 ++ s.hc.block 4 ++ rowSetBlocks s.rh) p ∧
      ¬ InRange (c.slot 92) 4 p ∧ ¬ InRange (c.slot 956) 4 p ∧ ¬ slotBytes c p ∧
      ¬ c.K.reads p ∧ ¬ TableMem s.tb p ∧ ¬ (∃ q ∈ roData, InRange q.1 q.2 p) ∧
      ¬ (s.hm.t.mask = 0 ∧ InRange s.hm.ctrl 16 p) := by
  have hLa : (c.la, 24) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hsym : ∀ {a b : Region}, Apart a.1 a.2 b.1 b.2 → Apart b.1 b.2 a.1 a.2 := fun h ↦ h.symm
  have : Std.Symm (fun x y : Region ↦ Apart x.1 x.2 y.1 y.2) := ⟨fun _ _ h ↦ hsym h⟩
  obtain ⟨hnwR, hpw⟩ := H.disj
  obtain ⟨hpF, hpB, -⟩ := List.pairwise_append.mp hpw
  have hnwF : ∀ {r : Region}, r ∈ c.fixedRegs → NoWrap r.1 r.2 := fun hr ↦
    hnwR _ (List.mem_append_left _ hr)
  have hnwB : ∀ {r : Region}, r ∈ s.blocks → NoWrap r.1 r.2 := fun hr ↦
    hnwR _ (List.mem_append_right _ hr)
  -- The blocks besides the `Vec`'s, apart from the `Vec`'s.
  set A : List Region := s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4 ++ rowSetBlocks s.rh
  have hAB : ∀ {y : Region}, y ∈ A → y ∈ s.blocks := fun hy ↦ by
    unfold LS.blocks; exact List.mem_append_left _ hy
  have hAK : ∀ y ∈ A, ∀ b ∈ s.hk.block lanesBytes, Apart y.1 y.2 b.1 b.2 := by
    have hpB' := hpB
    unfold LS.blocks at hpB'
    exact (List.pairwise_append.mp hpB').2.2
  -- `p` is in the header or in the block, a region of the loop's.
  obtain ⟨x, hxR, hpx⟩ : ∃ x ∈ s.regions c, InRange x.1 x.2 p := by
    rcases hp with hp | ⟨b, hb, hpb⟩
    · exact ⟨_, List.mem_append_left _ hLa, hp⟩
    · exact ⟨b, List.mem_append_right _ (LS.mem_blocks.2.2.2.2 hb), hpb⟩
  -- No fixed region but the header holds `p`.
  have hfix : ∀ r ∈ c.fixedRegs, r ≠ (c.la, 24) → ¬ InRange r.1 r.2 p := by
    intro r hr hne hpr
    rcases hp with hp | ⟨b, hb, hpb⟩
    · exact not_inRange_of_apart (hpF.forall hr hLa hne) (hnwF hr) (hnwF hLa) hpr hp
    · exact H.fixed_not_block hr hpr ⟨b, LS.mem_blocks.2.2.2.2 hb, hpb⟩
  -- No other block holds `p`.
  have hblk : ∀ y ∈ A, ¬ InRange y.1 y.2 p := by
    intro y hy hpy
    rcases hp with hp | ⟨b, hb, hpb⟩
    · exact H.fixed_not_block hLa hp ⟨y, hAB hy, hpy⟩
    · exact not_inRange_of_apart (hAK y hy b hb) (hnwB (hAB hy))
        (hnwB (LS.mem_blocks.2.2.2.2 hb)) hpy hpb
  have hFr : c.frameReg ∈ c.fixedRegs := List.mem_cons_self
  have hnF : ¬ InRange (c.R - 8#64) frameBytes p :=
    hfix c.frameReg hFr fun h ↦ absurd (congrArg Prod.snd h) (by decide : ¬ (walkFrame + 8 = 24))
  have hnwFr : NoWrap (c.R - 8#64) frameBytes := hnwF hFr
  have hR := H.region_not_reads hxR hpx
  refine ⟨?_, hfix (c.res, walkResBytes) (by simp [Ctx.fixedRegs])
      (fun h ↦ absurd (congrArg Prod.snd h) (by decide : ¬ (walkResBytes = 24))),
    hfix (c.ra, runBytes) (by simp [Ctx.fixedRegs])
      (fun h ↦ absurd (congrArg Prod.snd h) (by decide : ¬ (runBytes = 24))),
    fun h ↦ hnF (rows_frame (c := c) hnwFr h).1, ?_,
    fun h ↦ hnF (c.slot_in_frame (o := 92) (n := 4) (by decide) h),
    fun h ↦ hnF (c.slot_in_frame (o := 956) (n := 4) (by decide) h),
    fun h ↦ hnF (local_inFrame (hl := false) hnwFr (.inl h)), hR.1, hR.2.1, hR.2.2.1, hR.2.2.2⟩
  · rintro ⟨y, hy, hpy⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hfix (c.ma, memBytes) (by simp [Ctx.fixedRegs])
        (fun h ↦ absurd (congrArg Prod.snd h) (by decide : ¬ (memBytes = 24))) hpy
    · exact hblk y (by simp only [A, List.mem_append]; exact .inl (.inl (.inl hy))) hpy
  · rintro ⟨y, hy, hpy⟩
    refine hblk y ?_ hpy
    simp only [A, List.mem_append] at hy ⊢
    rcases hy with (hy | hy) | hy
    · exact .inl (.inl (.inr hy))
    · exact .inl (.inr hy)
    · exact .inr hy

/-- **The loop after a run that pushes the lanes** (see the module's docstring): the run from `m`
a runtime frame whose writes are the callees' stack, the handler's spills, the `Vec`'s header and
the new block, the old block `Ob` given; the lanes pushed (`LanesPushed`) to the header `hk'` and
the steps `ks'`; the old block leaves the live blocks, the new one comes, an old one or fresh,
mapped, apart from the callees' stack. Then the loop holds `s` with the runtime at `σ'`, the steps
`ks'` and the header `hk'`, a `Step` from `m` handing nothing out, the handler's locals kept. -/
theorem On.of_lanes {L : Nat} {m m' : MachineData} (h : On c s L m) {σ' : RtState}
    {W : BitVec 64 → Prop} {hk' : VecHdr} {ks' : Array KeccakState}
    (hF : KeccakGkr.Frame c.rt s.σ σ' W (InRegions (s.hk.block lanesBytes)) m m')
    (hW : ∀ p, W p → InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨ OpScratch c s p ∨
      InRange c.la 24 p ∨ InRegions (hk'.block lanesBytes) p)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false)
    (hlp : LanesPushed m.dmem m'.dmem c.la s.hk hk' s.ks ks')
    (hls : LiveSwap s.σ σ' (s.hk.block lanesBytes) (hk'.block lanesBytes))
    (hfresh : ∀ b ∈ hk'.block lanesBytes, b ∈ s.hk.block lanesBytes ∨ ∀ i < b.2,
      s.σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
        InRegions (s.hk.block lanesBytes) (b.1 + BitVec.ofNat 64 i))
    (hNm : ∀ b ∈ hk'.block lanesBytes, Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2)
    (hNS : ∀ b ∈ hk'.block lanesBytes,
      Apart b.1 b.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8))
    (hform : hk'.ptr ≠ 0 ∧ hk'.ptr.toNat % 8 = 0) :
    On c { s with σ := σ', ks := ks', hk := hk' } L m' ∧
      Step c s { s with σ := σ', ks := ks', hk := hk' } [] m m' ∧ KeepsLocals c false m m' := by
  set Ob := s.hk.block lanesBytes
  set KB : List Region := s.hm.blocks s.mem ++ s.hs.block 40 ++ s.hc.block 4 ++ rowSetBlocks s.rh
  have hB : s.blocks.Perm (Ob ++ KB) := by unfold LS.blocks; exact List.perm_append_comm
  have hB' : ({ s with σ := σ', ks := ks', hk := hk' } : LS).blocks.Perm
      (hk'.block lanesBytes ++ KB) := by
    unfold LS.blocks; exact List.perm_append_comm
  have H := h.held
  have hLaF : (c.la, 24) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hX : ∀ p, InRange c.la 24 p → InRegions c.fixedRegs p := fun p hp ↦ ⟨_, hLaF, hp⟩
  have hF' : KeccakGkr.Frame c.rt s.σ σ' W (InRegions (Ob ++ [])) m m' := by
    rwa [List.append_nil]
  have hls' : LiveSwap s.σ σ' (Ob ++ []) (hk'.block lanesBytes ++ []) := by
    rwa [List.append_nil, List.append_nil]
  obtain ⟨hon, hkeep⟩ := h.of_swap (X := InRange c.la 24) (es' := s.es) (rh' := s.rh) hF' hW hX
    (fun p hp hl ↦ not_inRange_of_apart (h.fixed_apart (i := 0) (j := 4) (by decide) rfl rfl)
      h.frame_noWrap (h.fixed_noWrap hLaF) (h.local_facts hl).1 hp)
    (fun p hp ↦ by
      have o := H.lanesW_off hp
      exact ⟨o.1, o.2.2.1, fun hq ↦ o.2.2.2.2.1 (inRegions_mono
          (fun b hb ↦ List.mem_append_left _ hb) hq), o.2.2.2.2.2.1, o.2.2.2.2.2.2.1,
        o.2.2.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.2.2.1, o.2.2.2.2.2.2.2.2.2.2.1,
        o.2.2.2.2.2.2.2.2.2.2.2⟩)
    (fun ag _ ↦ by
      have agR : ∀ p, HeldReads c s p → (LanesW c s p → False) → m'.dmem.get? p = m.dmem.get? p :=
        fun p hp hw ↦ ag p hp (fun hx ↦ hw (.inl hx)) fun hO ↦ hw (.inr hO)
      have off := fun {p : BitVec 64} (h : LanesW c s p) ↦ H.lanesW_off h
      have hrows : ∀ p, InRange c.rows 192 p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
        agR p (.inr (.inr (.inl hp))) fun hw ↦ (off hw).2.2.2.1 hp
      have hrb : ∀ p, InRegions (rowSetBlocks s.rh) p → m'.dmem.get? p = m.dmem.get? p := by
        rintro p ⟨y, hy, hpy⟩
        exact agR p (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨y, LS.mem_blocks.2.2.2.1 hy, hpy⟩)))))))
          fun hw ↦ (off hw).2.2.2.2.1 ⟨y, by simp [hy], hpy⟩
      refine ⟨rowSetAt_of_agree H.rows fun p hp ↦ hp.elim (hrows p) (hrb p), ?_,
        c.K.held_lanes _ _ _ _ _ _ _ _ _ _ H.held hlp (fun i hi ↦ hrows _ (inRange_off0 hi)) hrb⟩
      rcases hlp with ⟨rfl, rfl, hag⟩ | ⟨-, -, -, hv, -⟩
      · exact Hints.VecHdrAt.of_agree H.lanes fun p hp ↦ hag p (.inl hp)
      · exact hv)
    hrsp hdf hB hB' hls' hfresh hNm VecHdr.block_pairwise hNS tempOff_nil
    (fun _ hb ↦ absurd hb List.not_mem_nil)
    (fun _ hb ↦ absurd hb List.not_mem_nil) ⟨H.rowsForm, H.vecsForm.1, hform⟩
  exact ⟨hon, Step.of_swap (X := InRange c.la 24) h hF hW hX hB hB' hls hfresh hNm hNS, hkeep⟩


/-! ## At the push -/

/-- **At the lanes' push** (directive 4217), from the loop's state `s` at `m`, at `M` with the
runtime at `σ'` and the `Vec<Lanes>`'s header `hk'`: the run from `m` a runtime frame writing the
callees' stack, the handler's spills and the header's first 16 bytes, the old block given; the
old block swapped for `hk'`'s, an old one or fresh, apart from the callees' stack; `hk'` at `la`
with the length `len` (the steps' count), room for one more; its first `len` elements the old
block's; the frame from `R` kept; RSP `R`, the direction flag clear. -/
structure LanesAt (c : Ctx) (s : LS) (m M : MachineData) (σ' : RtState) (hk' : VecHdr) : Prop where
  frame : KeccakGkr.Frame c.rt s.σ σ' (fun p ↦ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨
    OpScratch c s p ∨ InRange c.la 16 p) (InRegions (s.hk.block lanesBytes)) m M
  live : LiveSwap s.σ σ' (s.hk.block lanesBytes) (hk'.block lanesBytes)
  fresh : ∀ b ∈ hk'.block lanesBytes, b ∈ s.hk.block lanesBytes ∨ ∀ i < b.2,
    s.σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨
      InRegions (s.hk.block lanesBytes) (b.1 + BitVec.ofNat 64 i)
  stack : ∀ b ∈ hk'.block lanesBytes, Apart b.1 b.2 (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8)
  hdr : VecHdrAt M.dmem c.la hk' s.ks.size
  room : s.ks.size < hk'.cap.toNat
  bytes : ∀ i < lanesBytes * s.ks.size,
    M.dmem.get? (hk'.ptr + BitVec.ofNat 64 i) = m.dmem.get? (s.hk.ptr + BitVec.ofNat 64 i)
  above : ∀ p, InRange c.R walkFrame p → M.dmem.get? p = m.dmem.get? p
  rsp : rspOf M = c.R
  df : M.df = false
  /-- The new buffer lies as the build reads it. -/
  form : hk'.ptr ≠ 0 ∧ hk'.ptr.toNat % 8 = 0

/-- **The new block at the push**: `hk'`'s one block, live, mapped at `M`, not wrapping, apart from
the fixed regions. -/
theorem On.lanesAt_block {L : Nat} {m M : MachineData} (h : On c s L m) {σ' : RtState}
    {hk' : VecHdr} (hA : LanesAt c s m M σ' hk') :
    hk'.block lanesBytes = [(hk'.ptr, lanesBytes * hk'.cap.toNat)] ∧
      (hk'.ptr, lanesBytes * hk'.cap.toNat) ∈ σ'.live ∧
      Mapped M.dmem hk'.ptr (lanesBytes * hk'.cap.toNat) ∧
      NoWrap hk'.ptr (lanesBytes * hk'.cap.toNat) ∧
      ∀ r ∈ c.fixedRegs, Apart hk'.ptr (lanesBytes * hk'.cap.toNat) r.1 r.2 := by
  have H := h.held
  have hroom := hA.room
  have hc0 : hk'.cap ≠ 0 := fun h0 ↦ by rw [h0] at hroom; simp at hroom
  have hB : hk'.block lanesBytes = [(hk'.ptr, lanesBytes * hk'.cap.toNat)] := VecHdr.block_of_ne hc0
  have hb : (hk'.ptr, lanesBytes * hk'.cap.toNat) ∈ hk'.block lanesBytes := by
    rw [hB]; exact List.mem_singleton_self _
  have hlive := (hA.live _).2 (.inr hb)
  obtain ⟨hmap, hnw, -, -⟩ := hA.frame.2.2.1.2.2 _ hlive
  have hpos : 0 < lanesBytes * hk'.cap.toNat := Nat.mul_pos (by decide) (by omega)
  refine ⟨hB, hlive, hmap, hnw, fun r hr ↦ ?_⟩
  rcases hA.fresh _ hb with hbO | hf
  · exact ((List.pairwise_append.mp H.disj.2).2.2 r hr _ (LS.mem_blocks.2.2.2.2 hbO)).symm
  · exact apart_of_fresh hf hpos ⟨h.fixed_noWrap hr, c.fixedRegs_pos r hr, fun q hq ↦
      ⟨mapped_byte (H.mapped r hr) hq, H.notOwned q ⟨r, List.mem_append_left _ hr, hq⟩,
        fun hO ↦ H.fixed_not_block hr hq
          (inRegions_mono (fun b hb ↦ LS.mem_blocks.2.2.2.2 hb) hO)⟩⟩

/-- **At the push with room** (no `grow_one`): the loop's own state. -/
theorem On.lanesAt_room {L : Nat} {m : MachineData} (h : On c s L m)
    (hroom : s.ks.size < s.hk.cap.toNat) : LanesAt c s m m s.σ s.hk := by
  have H := h.held
  refine ⟨KeccakGkr.Frame.refl h.rt, fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩, fun b hb ↦ .inl hb,
    fun b hb ↦ H.stack.1 b (List.mem_append_left _ (LS.mem_blocks.2.2.2.2 hb)), H.lanes, hroom,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, h.rsp, h.df, H.vecsForm.2⟩
  · by_cases hbO : b ∈ s.hk.block lanesBytes
    · exact .inr hbO
    · exact .inl ⟨hb, hbO⟩
  · rcases hb with ⟨hb, -⟩ | hbO
    · exact hb
    · exact (H.live b (LS.mem_blocks.2.2.2.2 hbO)).1

/-- **At the push after `grow_one`**: from the loop's state at `m`, the handler's spills to the
call `m1` (none above `R`), RDI the `Vec<Lanes>`, the `Vec` full; `grow_one`'s return `M`
(`GrowOnePostFor`, 200-byte elements aligned to `8`) with RSP `R`. -/
theorem On.lanesAt_grow {L : Nat} {m m1 M : MachineData} (h : On c s L m)
    (hsl : SpillLeaf c s m m1) (hab1 : ∀ p, InRange c.R walkFrame p → m1.dmem.get? p = m.dmem.get? p)
    (hce : CallEntry c m1) (hrdi : reg m1 .rdi = c.la) (hfull : s.ks.size = s.hk.cap.toNat)
    (hpost : GrowOnePostFor lanesBytes 8 c.rt c.S s.σ s.hk m1 M) (hrsp : rspOf M = c.R) :
    ∃ σ' hk', LanesAt c s m M σ' hk' := by
  have H := h.held
  obtain ⟨hnwS, hN1⟩ := h.stack_noWrap
  have hLaF : (c.la, 24) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hnwLa : NoWrap c.la 24 := h.fixed_noWrap hLaF
  have hnwF : NoWrap (c.R - 8#64) frameBytes := h.frame_noWrap
  obtain ⟨W1, F1, hW1⟩ := h.spill_frame
    (KeccakGkr.Frame.refl (W := fun _ ↦ False) (G := fun _ ↦ False) h.rt) (fun _ h ↦ h.elim) hsl
  obtain ⟨σ2, h', hrt2, hraw, hcap, -, hal, -, hbytes, hlive2, hmoved, hno2, hdisj2, hdf2⟩ := hpost
  have F2 := frame_gift_writes (KeccakGkr.Frame.of_postRel hrt2 fun _ ↦ .inr) hrt2.1.2
    (G' := InRegions (s.hk.block lanesBytes)) (W' := InRange c.la 16) fun p hp ↦
      hp.elim (fun hq ↦ .inr ⟨by rw [← hrdi]; exact hq,
        hno2 p ⟨_, List.mem_singleton_self _, hq⟩⟩) .inl
  have F : KeccakGkr.Frame c.rt s.σ σ2 (fun p ↦ InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨
      OpScratch c s p ∨ InRange c.la 16 p) (InRegions (s.hk.block lanesBytes)) m M :=
    (F1.trans F2).mono (fun p hp ↦ by
        rcases hp with hp | hp | hp
        · exact .inr (.inl (hW1 p hp))
        · exact .inl (scratch_callee' hce.1 hp)
        · exact .inr (.inr hp))
      fun p hp ↦ hp.elim False.elim id
  rw [hrdi] at hraw hdisj2
  have h2c : 2 * s.hk.cap.toNat ≤ h'.cap.toNat := hcap ▸ le_max_left _ _
  have h4c : 4 ≤ h'.cap.toNat := hcap ▸ le_max_right _ _
  have hform : h'.ptr ≠ 0 ∧ h'.ptr.toNat % 8 = 0 := by
    have hbn : (h'.ptr, lanesBytes * h'.cap.toNat) ∈ h'.block lanesBytes := by
      rw [VecHdr.block_of_ne fun h0 ↦ by rw [h0] at h4c; simp at h4c]; exact List.mem_singleton_self _
    exact ⟨(hrt2.2.2.1.2.2 _ (by rw [hlive2]; exact List.mem_append_left _ hbn)).2.2.1, hal⟩
  -- The length's word, kept.
  have hlen : WordAt M.dmem (c.la + 16#64) 8 s.ks.size := wordAt_keep H.lanes.2.2.1 fun p hp ↦ by
    have hpla : InRange c.la 24 p := Hints.inRange_sub (o := 16) (N := 8) (by decide) hp
    have hpn := (inRange_off_iff (o := 16) (N := 8) hnwLa (by decide)).1 hp
    refine F.get_eq (H.notOwned p ⟨_, List.mem_append_left _ hLaF, hpla⟩) (fun hw ↦ ?_)
      (fun hO ↦ H.fixed_not_block hLaF hpla (inRegions_mono (fun b hb ↦ LS.mem_blocks.2.2.2.2 hb) hO))
      (mapped_byte (H.mapped _ hLaF) hpla)
    rcases hw with hw | hw | hw
    · exact not_inRange_of_apart (H.stack.1 (c.la, 24)
        (List.mem_append_right _ (by simp [Ctx.fixedRegs]))) hnwLa hnwS hpla hw
    · exact not_inRange_of_apart (h.fixed_apart (i := 4) (j := 0) (by decide) rfl rfl) hnwLa hnwF
        hpla hw.1
    · have := (inRange_nw_iff (M := 16) (by unfold NoWrap at hnwLa ⊢; omega)).1 hw
      omega
  refine ⟨σ2, h', F, fun b ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, ⟨hraw.1, hraw.2, hlen, by omega⟩,
    by omega, fun i hi ↦ ?_, fun p hp ↦ ?_, hrsp, hdf2.2, hform⟩
  · rw [hlive2, List.mem_append, mem_foldl_erase_block (by decide) h.rt.2.2.1.2.1]
    exact Or.comm
  · rcases hmoved with he | hd
    · exact .inl (he ▸ hb)
    · refine .inr fun i hi ↦ ?_
      rcases ((hd b hb).2.2 i hi).1 with h1 | h1 | h1
      · exact .inl h1
      · exact (or_assoc.1 (or_right_comm.1 (F1.none_at h1))).imp_right (.imp_right False.elim)
      · exact .inr (.inr h1)
  · have hst := (List.pairwise_cons.1 (List.pairwise_cons.1 hdisj2.2).2).1 b hb
    unfold stackRegion at hst
    have e8 : rspOf m1 - BitVec.ofNat 64 c.S = c.R - BitVec.ofNat 64 (c.S + 8) := by
      rw [hce.1, BitVec.ofNat_add]; abel
    rw [e8] at hst
    exact hst.symm
  · -- The old block's bytes, moved.
    have hi' : i < lanesBytes * s.hk.cap.toNat := by rw [← hfull]; exact hi
    have hlenB : i < (bytesOf m1.dmem s.hk.ptr (lanesBytes * s.hk.cap.toNat)).length := by
      simpa [bytesOf] using hi'
    rw [hbytes i hlenB]
    have hc0 : s.hk.cap ≠ 0 := fun h0 ↦ by simp [h0] at hi'
    have hbO : (s.hk.ptr, lanesBytes * s.hk.cap.toNat) ∈ s.hk.block lanesBytes := by
      rw [VecHdr.block_of_ne hc0]; exact List.mem_singleton_self _
    have hbB := LS.mem_blocks.2.2.2.2 hbO
    have hq : InRange s.hk.ptr (lanesBytes * s.hk.cap.toNat) (s.hk.ptr + BitVec.ofNat 64 i) :=
      inRange_off0 hi'
    have hm := mapped_byte (H.live _ hbB).2.1 hq
    have hk1 : m1.dmem.get? (s.hk.ptr + BitVec.ofNat 64 i) = m.dmem.get? (s.hk.ptr + BitVec.ofNat 64 i) :=
      F1.get_eq (H.notOwned _ ⟨_, List.mem_append_right _ hbB, hq⟩)
        (fun hw ↦ H.frame_not_block (hW1 _ hw).1 ⟨_, hbB, hq⟩) id hm
    simp only [bytesOf, List.getElem_map, List.getElem_range]
    rw [hk1]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hm
    rw [hv]
    rfl
  · -- The frame from `R`: the spills wrote none of it, `grow_one` none.
    obtain ⟨hf, hnS⟩ := h.above_R hp
    obtain ⟨hm, ho⟩ := H.frame_mapped hf
    refine ((KeccakGkr.Frame.of_postRel hrt2 fun _ ↦ .inr).get_eq ho (fun hw ↦ hnS (scratch_callee' hce.1 hw))
      (fun hg ↦ ?_) (F1.kept_at hm ho id)).trans (hab1 p hp)
    rcases hg with hg | ⟨b, hb, hpb⟩
    · rw [hrdi] at hg
      exact not_inRange_of_apart (h.fixed_apart (i := 0) (j := 4) (by decide) rfl rfl) hnwF hnwLa hf
        (inRange_mono (N := 24) (by decide) hg)
    · exact H.frame_not_block hf ⟨b, LS.mem_blocks.2.2.2.2 hb, hpb⟩

/-- **The loop after the lanes' push**: from the push's state (`LanesAt`), the push's writes to
`m'` (the length `len + 1` at `la + 16`, the lanes `lanes` in the element `len`, nothing else),
RSP `R`: the loop holds `s` with the runtime at `σ'`, the lanes pushed on the steps and the header
`hk'`, a `Step` from `m`, the locals kept. -/
theorem On.of_lanesAt {L : Nat} {m M m' : MachineData} (h : On c s L m) {σ' : RtState}
    {hk' : VecHdr} (hA : LanesAt c s m M σ' hk') {lanes : KeccakState}
    (hkM : Kept M.dmem m'.dmem) (hrsp' : rspOf m' = c.R) (hdf' : m'.df = false)
    (hdiff : ∀ p, m'.dmem.get? p ≠ M.dmem.get? p → InRange (c.la + 16#64) 8 p ∨
      InRange (hk'.ptr + BitVec.ofNat 64 (lanesBytes * s.ks.size)) lanesBytes p)
    (hlen : WordAt m'.dmem (c.la + 16#64) 8 (s.ks.size + 1))
    (hel : ∀ i (hi : i < 25), WordAt m'.dmem
      (hk'.ptr + BitVec.ofNat 64 (lanesBytes * s.ks.size + 8 * i)) 8 lanes[i].toNat) :
    On c { s with σ := σ', ks := s.ks.push lanes, hk := hk' } L m' ∧
      Step c s { s with σ := σ', ks := s.ks.push lanes, hk := hk' } [] m m' ∧
      KeepsLocals c false m m' := by
  have H := h.held
  have hLaF : (c.la, 24) ∈ c.fixedRegs := by simp [Ctx.fixedRegs]
  have hnwLa : NoWrap c.la 24 := h.fixed_noWrap hLaF
  obtain ⟨hB, hlive, hmapB, hnwB, hapB⟩ := h.lanesAt_block hA
  have hroom := hA.room
  have hbN : (hk'.ptr, lanesBytes * hk'.cap.toNat) ∈ hk'.block lanesBytes := by
    rw [hB]; exact List.mem_singleton_self _
  have hapLa : Apart hk'.ptr (lanesBytes * hk'.cap.toNat) c.la 24 := hapB _ hLaF
  -- The element is in the block, apart from the header.
  have helB : ∀ {p}, InRange (hk'.ptr + BitVec.ofNat 64 (lanesBytes * s.ks.size)) lanesBytes p →
      InRange hk'.ptr (lanesBytes * hk'.cap.toNat) p := fun hp ↦
    Hints.inRange_sub (by have : lanesBytes = 200 := rfl; rw [this]; omega) hp
  have hlaB : ∀ {p}, InRange (c.la + 16#64) 8 p → InRange c.la 24 p := fun hp ↦
    Hints.inRange_sub (o := 16) (N := 8) (by decide) hp
  have hlaNB : ∀ {p}, InRange c.la 24 p → ¬ InRange hk'.ptr (lanesBytes * hk'.cap.toNat) p :=
    fun hp hq ↦ not_inRange_of_apart hapLa hnwB hnwLa hq hp
  -- The push's writes: a runtime frame with nothing given.
  obtain ⟨-, hinvM, hlaM, -, hownM, hgsM, -⟩ := hA.frame
  have hnoLa : ∀ p, InRange c.la 24 p → ¬ σ'.own p := fun p hp ho ↦ by
    rcases hownM p ho with h1 | h1 | h1
    · exact H.notOwned p ⟨_, List.mem_append_left _ hLaF, hp⟩ h1
    · exact not_isNone_of_isSome (mapped_byte (H.mapped _ hLaF) hp) h1
    · exact H.fixed_not_block hLaF hp (inRegions_mono (fun b hb ↦ LS.mem_blocks.2.2.2.2 hb) h1)
  have hnoB : ∀ p, InRange hk'.ptr (lanesBytes * hk'.cap.toNat) p → ¬ σ'.own p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_byte hp
    exact hlaM.1 _ hlive i hi
  have Fp : KeccakGkr.Frame c.rt σ' σ' (fun p ↦ m'.dmem.get? p ≠ M.dmem.get? p) (fun _ ↦ False) M m' :=
    frame_of_safe hinvM hlaM hgsM hkM (fun p hp ↦ not_not.1 hp)
      (fun p hp ↦ (hdiff p hp).elim (fun h1 ↦ hnoLa p (hlaB h1)) fun h1 ↦ hnoB p (helB h1))
      fun l hl i hi hp ↦ (hdiff _ hp).elim
        (fun h1 ↦ H.got _ (List.mem_append_left _ hLaF) l hl i hi (hlaB h1))
        fun h1 ↦ hgsM.2.1 _ hlive l hl i hi (helB h1)
  have F := (hA.frame.trans Fp).mono (W' := fun p ↦
      InRange (c.R - BitVec.ofNat 64 (c.S + 8)) (c.S + 8) p ∨ OpScratch c s p ∨
        InRange c.la 24 p ∨ InRegions (hk'.block lanesBytes) p)
    (fun p hp ↦ by
      rcases hp with (hp | hp | hp) | hp
      · exact .inl hp
      · exact .inr (.inl hp)
      · exact .inr (.inr (.inl (inRange_mono (by decide) hp)))
      · rcases hdiff p hp with h1 | h1
        · exact .inr (.inr (.inl (hlaB h1)))
        · exact .inr (.inr (.inr ⟨_, hbN, helB h1⟩)))
    (G' := InRegions (s.hk.block lanesBytes)) fun p hp ↦ hp.elim id False.elim
  -- A byte of the header's first 16 or of the old elements is kept by the push.
  have keepP : ∀ p, ¬ InRange (c.la + 16#64) 8 p →
      ¬ InRange (hk'.ptr + BitVec.ofNat 64 (lanesBytes * s.ks.size)) lanesBytes p →
      m'.dmem.get? p = M.dmem.get? p := fun p h1 h2 ↦ by
    by_contra hne
    exact (hdiff p hne).elim h1 h2
  have hnwLa16 : ∀ {p : BitVec 64}, InRange (c.la + 16#64) 8 p →
      c.la.toNat + 16 ≤ p.toNat ∧ p.toNat < c.la.toNat + 16 + 8 := fun h1 ↦
    (inRange_off_iff (o := 16) (N := 8) hnwLa (by decide)).1 h1
  have hhdr : VecHdrAt m'.dmem c.la hk' (s.ks.push lanes).size := by
    rw [Array.size_push]
    refine ⟨wordAt_keep hA.hdr.1 fun p hp ↦ keepP p ?_ ?_,
      wordAt_keep hA.hdr.2.1 fun p hp ↦ keepP p ?_ ?_, hlen, by omega⟩
    · have := (inRange_off_iff (a := c.la) (o := 0) (N := 8) hnwLa (by decide)).1
        (by rwa [show c.la + BitVec.ofNat 64 0 = c.la from BitVec.add_zero _])
      intro h1
      have := hnwLa16 h1
      omega
    · intro h1
      exact hlaNB (inRange_mono (by decide) hp) (helB h1)
    · have := (inRange_off_iff (a := c.la) (o := 8) (N := 8) hnwLa (by decide)).1 hp
      intro h1
      have := hnwLa16 h1
      omega
    · intro h1
      exact hlaNB (Hints.inRange_sub (o := 8) (N := 8) (by decide) hp) (helB h1)
  -- The old elements, moved and kept.
  have hold : ∀ i < lanesBytes * s.ks.size,
      m'.dmem.get? (hk'.ptr + BitVec.ofNat 64 i) = m.dmem.get? (s.hk.ptr + BitVec.ofNat 64 i) := by
    intro i hi
    have hq : InRange hk'.ptr (lanesBytes * hk'.cap.toNat) (hk'.ptr + BitVec.ofNat 64 i) :=
      inRange_off0 (by have : lanesBytes = 200 := rfl; rw [this] at hi ⊢; omega)
    refine (keepP _ (fun h1 ↦ hlaNB (hlaB h1) hq) fun h1 ↦ ?_).trans (hA.bytes i hi)
    have hn := (inRange_off_iff (o := lanesBytes * s.ks.size) (N := lanesBytes) hnwB
      (by have : lanesBytes = 200 := rfl; rw [this]; omega)).1 h1
    have hq' := (inRange_nw_iff hnwB).1 hq
    have e : (hk'.ptr + BitVec.ofNat 64 i).toNat = hk'.ptr.toNat + i :=
      toNat_add_of_lt (by unfold NoWrap at hnwB; have : lanesBytes = 200 := rfl; rw [this] at hi hnwB; omega)
    omega
  have hlp : LanesPushed m.dmem m'.dmem c.la s.hk hk' s.ks (s.ks.push lanes) :=
    .inr ⟨lanes, rfl, H.lanes, hhdr, hel, hold⟩
  have hNm : ∀ b ∈ hk'.block lanesBytes, Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2 := by
    intro b hb
    rw [hB, List.mem_singleton] at hb
    subst hb
    exact ⟨fun i hi ↦ hkM _ (hmapB i hi), hnwB, Nat.mul_pos (by decide) (by omega)⟩
  exact h.of_lanes F (fun p hp ↦ hp) hrsp' hdf' hlp hA.live hA.fresh hNm hA.stack hA.form

end

end ProverX64V3Clmul.Execute.WalkMem
