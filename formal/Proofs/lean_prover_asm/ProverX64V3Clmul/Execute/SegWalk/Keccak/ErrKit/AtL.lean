module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.ErrKit.Call

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): a state between its pieces, for an error path

`AtL`: what an error path of the handler needs at the state `m` where it starts, whatever piece
it is in: the handler's end so far (`OpEnd`); the run from the entry on the machine, the rows and
`keccak_steps` (`OpStep` with the rows' blocks and `keccak_steps`' block, `keccak_steps`' 24 bytes
among its writes) to `σ1 h1 s tb1`; the rows' tables `rs'` in place and apart; the machine on its
segment with the frame apart; `keccak_steps` stepped (`LanesStep`), its block live and apart from
the frame and the callees' stack.

- `zAt`: the handler's context at `m` (`HCtx`), the path's entry for `ErrKit.err_call_at`;
- `AtL.hframe`, `AtL.errReads`: what `err_call_at` asks of it;
- `Mid.atL`, `MidL.atL`: the states before and after `keccak_steps`' push are `AtL`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RowsOff)
open ProverX64V3Clmul.Execute.SegWalk.Loop (LanesStep)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept not_isNone_of_isSome)

@[expose] public section

/-- **A state of the handler from which an error path starts**, at `m`: see the module's
docstring. -/
structure ErrKit.AtL [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) (σ1 : RtState) (h1 : SegHdrs) (s : SegMem GPow)
    (tb1 : Option GPowHdr) (rs' : Nat → RowTable) (hk' : VecHdr) (ks' : Array KeccakState)
    (m : MachineData) : Prop extends OpEnd c (fw c) m where
  step : OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb
    (fun p ↦ c.W p ∨ InRange la 24 p) (rowBlocks c.rs ++ hk.block lanesBytes) σ1 h1 s tb1
    (rowBlocks rs' ++ hk'.block lanesBytes) c.m0 m
  rows : RowsAt σ1 m.dmem c.R s.seg rs'
  on : SegOn c.rt (c.S + 8) σ1 c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1 m
  frame : FrameOk σ1 m.dmem c.R c.sa h1 s c.pg c.pgt c.ga c.n c.gh tb1
  lookups : ∀ l ∈ lookupLabels, OffTable tb1 [(addrOf l, 16)]
  rowsOff : RowsOff { c with rs := rs' } h1 s tb1
  lanes : LanesStep c.m0.dmem m.dmem la hk hk' ks ks'
  lanesLive : BlocksLive σ1 m.dmem (hk'.block lanesBytes)
  lanesApart : ∀ b ∈ hk'.block lanesBytes, Apart b.1 b.2 (frameReg c.R).1 (frameReg c.R).2 ∧
    Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16)
  lanesRows : ∀ b ∈ hk'.block lanesBytes, ∀ r ∈ rowBlocks rs', Apart b.1 b.2 r.1 r.2
  own : s.seg.own = c.s.seg.own
  ranges : SegMem.SameRanges c.s s

/-- **The handler's op context at `m`**: `c`'s, the runtime `σ1`, the tables `h1`, the machine
`s`, `TABLE` `tb1`. -/
def ErrKit.cAt (c : OpCtx) (σ1 : RtState) (h1 : SegHdrs) (s : SegMem GPow) (tb1 : Option GPowHdr)
    (m : MachineData) : OpCtx :=
  { c with σ := σ1, h := h1, s := s, tb := tb1, m0 := m }

/-- **The handler's context at `m`** (`cAt`'s). -/
abbrev ErrKit.zAt (c : OpCtx) (σ1 : RtState) (h1 : SegHdrs) (s : SegMem GPow)
    (tb1 : Option GPowHdr) (m : MachineData) : HCtx :=
  (ErrKit.cAt c σ1 h1 s tb1 m).toHCtx

end

namespace ErrKit

public section

variable [Host] {ρ : RunCfg} {c : OpCtx} {la : BitVec 64} {hk hk' : VecHdr}
  {ks ks' : Array KeccakState} {σ1 : RtState} {h1 : SegHdrs} {s : SegMem GPow}
  {tb1 : Option GPowHdr} {rs' : Nat → RowTable} {m : MachineData}

omit [Host] in
/-- `keccak_steps`' block is not empty. -/
theorem lanes_pos {b : Region} (hb : b ∈ hk.block lanesBytes) : 0 < b.2 := by
  unfold VecHdr.block at hb
  split at hb
  · cases hb
  · rw [List.mem_singleton.1 hb]
    rename_i h
    have : hk.cap.toNat ≠ 0 := fun h' ↦ h (BitVec.eq_of_toNat_eq (by simpa using h'))
    show 0 < lanesBytes * hk.cap.toNat
    unfold lanesBytes
    omega

/-- **The handler's frame at `m`** (`HFrame` of `zAt`). -/
theorem AtL.hframe (H : OpPre c) (A : AtL c la hk ks σ1 h1 s tb1 rs' hk' ks' m) :
    HFrame (zAt c σ1 h1 s tb1 m) :=
  ⟨A.rsp, A.on, H.align, A.frame, A.lookups, ownPaged_of_own H.ownPaged A.own⟩

/-- **The handler's bytes at `m` are the run's.** -/
theorem AtL.under {ρ : RunCfg} {k : Nat} (h : KOn ρ k c la)
    (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes)) (hrm : Room ρ s 1 1) (A : AtL c la hk ks σ1 h1 s tb1 rs' hk' ks' m) :
    Under ρ k (zAt c σ1 h1 s tb1 m) := h.later hR A.step A.ranges hrm

/-- **What `ExecError::new` reads at `m`** (`CellsKit.ErrReads` of `zAt`): `PieceCore.errReads_op`
with `keccak_steps`' 24 bytes among the run's writes, the reads off them (`Pre.readsOff`). -/
theorem AtL.errReads (H : OpPre c)
    (hR : ReadsOff c.toHCtx ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes))
    (A : AtL c la hk ks σ1 h1 s tb1 rs' hk' ks' m) :
    CellsKit.ErrReads (zAt c σ1 h1 s tb1 m) := by
  intro m' hrsp hd
  have HP := H.toHCore.toPieceCore
  have hs := A.step
  -- `ReadsOff`'s list: `keccak_steps`' 24 bytes, the rows' blocks, `keccak_steps`' block.
  have hoff : ∀ p, ¬ InRegions ((la, 24) :: rowBlocks c.rs ++ hk.block lanesBytes) p →
      ¬ InRange la 24 p ∧ ¬ InRegions (rowBlocks c.rs ++ hk.block lanesBytes) p :=
    fun p hp ↦ ⟨fun h ↦ hp ⟨(la, 24), by simp, h⟩, fun ⟨b, hb, hin⟩ ↦ hp ⟨b, by
      rcases List.mem_append.1 hb with hb | hb <;> simp [hb], hin⟩⟩
  obtain ⟨P, hP, hPr⟩ := hR.sites
  have hag : ∀ p, P p → m'.dmem.get? p = c.m0.dmem.get? p := fun p hp ↦
    (hd p fun hin ↦ hP.w p hp (.inr hin)).trans (hs.keeps (hP.mapped p hp) (hP.notOwned p hp)
      (hP.seg p hp) (hP.table p hp) (fun h ↦ h.elim (hP.w p hp) (hoff p (hPr p hp)).1)
      (hoff p (hPr p hp)).2)
  have hbyte : ∀ r ∈ errConstRegions, ∀ i < r.2,
      (c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isSome →
      m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) ∧
        ¬ σ1.own (r.1 + BitVec.ofNat 64 i) := fun r hr i hi hm ↦ by
    obtain ⟨ho, hw, hseg, htb⟩ := (HP.errConsts.2 r hr).2.2 i hi
    have hx := hoff _ (hR.consts r hr i hi)
    exact ⟨(hd _ fun hf ↦ hw (.inr hf)).trans (hs.keeps hm ho hseg htb
      (fun h ↦ h.elim hw hx.1) hx.2), hs.not_own hm ho hseg hx.2⟩
  have hmap : ∀ pr ∈ ProverX64V3Clmul.Execute.errConsts, ∀ i < pr.2.length,
      (c.m0.dmem.get? (addrOf pr.1 + BitVec.ofNat 64 i)).isSome := fun pr hpr i hi ↦ by
    rw [HP.errConsts.1 pr hpr i hi]; rfl
  refine ⟨hP.sites _ hag, fun q hq ↦ ?_, fun pr hpr i hi ↦ ?_, fun r hr ↦ ?_⟩
  · have hPq := hP.foot m'.dmem hag q hq
    exact ⟨hs.not_own (hP.mapped q hPq) (hP.notOwned q hPq) (hP.seg q hPq) (hoff q (hPr q hPq)).2,
      fun hsc ↦ hP.w q hPq (HP.w_of_scratch hrsp hsc)⟩
  · rw [(hbyte _ (List.mem_map_of_mem hpr) i hi (hmap pr hpr i hi)).1]
    exact HP.errConsts.1 pr hpr i hi
  · obtain ⟨hnw, hap, -⟩ := HP.errConsts.2 r hr
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hr
    exact ⟨hnw, by rw [hrsp]; exact hap, fun i hi ↦ (hbyte _ hr i hi (hmap pr hpr i hi)).2⟩

/-! ## The states before and after the push -/

/-- **No change, with the rows' blocks `rb`**: an `OpStep` from `c.m0` to itself. -/
theorem opStep_refl (H : OpPre c) {W : BitVec 64 → Prop} {rb : List Region}
    (hl : ∀ b ∈ rb, b ∈ c.σ.live)
    (hap : ∀ b ∈ rb, ∀ r ∈ c.h.blocks, Apart b.1 b.2 r.1 r.2) :
    OpStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb W rb c.σ c.h c.s c.tb rb
      c.m0 c.m0 where
  frame := ProverX64V3Clmul.KeccakGkr.Frame.refl H.on.rt
  held := H.on.held
  g := rfl
  table := fun _ ↦ rfl
  live b := by
    rw [tableNew_self, List.append_nil]
    constructor
    · intro h
      by_cases hb : b ∈ c.h.blocks ++ rb
      · exact .inr hb
      · exact .inl ⟨h, hb⟩
    · rintro (⟨h, -⟩ | hb)
      · exact h
      · rcases List.mem_append.1 hb with hb | hb
        · exact (H.on.held.live b hb).1
        · exact hl b hb
  handed b hb := .inl hb
  tableHanded b hb := by rw [tableNew_self] at hb; cases hb
  empty _ h := h
  apart b hb r hr := by
    rw [tableNew_self, List.append_nil] at hr
    exact hap b hb r hr
  hole := HoleKept.refl _

/-- **The state before `keccak_steps`' push is `AtL`**, `keccak_steps` unchanged. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Keccak.Mid.atL {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    (P : Pre c mo tail b8 cap out x flags la hk ks) (M : Mid c la hk s m) :
    ∃ σ1 h1 tb1, AtL c la hk ks σ1 h1 s tb1 c.rs hk ks m := by
  obtain ⟨σ1, h1, tb1, hs, hra, hOn, hFr, hlk, hro, hbl, hap⟩ := M.step
  have H := P.toOpPre
  have L := P.lanes
  -- The rows' and `keccak_steps`' blocks at the entry: live, none of the machine's.
  have hrb : ∀ b ∈ rowBlocks c.rs ++ hk.block lanesBytes, b ∈ c.σ.live ∧
      ∀ r ∈ c.h.blocks, Apart b.1 b.2 r.1 r.2 := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact ⟨(H.rows.live b hb).1, fun r hr ↦ H.rowsSeg b hb r (mem_segRegions hr)⟩
    · exact ⟨(L.live b hb).1, fun r hr ↦ L.seg b (List.mem_cons_of_mem _ hb) r (mem_segRegions hr)⟩
  have hpos : ∀ b ∈ rowBlocks c.rs ++ hk.block lanesBytes, 0 < b.2 := fun b hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    · exact rowBlocks_pos hb
    · exact lanes_pos hb
  have hnot : ∀ b ∈ rowBlocks c.rs ++ hk.block lanesBytes, b ∉ c.h.blocks := fun b hb hbh ↦ by
    have := apart_self_pos ((hrb b hb).2 b hbh)
    have := hpos b hb
    omega
  have h0 := opStep_refl (W := fun _ ↦ False) H (fun b hb ↦ (hrb b hb).1) fun b hb ↦ (hrb b hb).2
  have hst := OpStep.trans_seg M.entry.2.1 M.entry.2.2 h0 hs rfl rfl (fun b hb ↦ (hrb b hb).1)
    (fun b hb ↦ ⟨(hrb b hb).1, hnot b hb⟩) (fun b hb r hr ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hr with hr | hr
        · exact hro.seg b hb r (mem_segRegions hr)
        · obtain ⟨-, x, hx, hrx⟩ := mem_tableNew hr
          exact (hro.table b hb).2 x hx r hrx
      · exact hap b hb r hr)
  refine ⟨σ1, h1, tb1, { M.toOpEnd with
    step := hst.mono fun p hp ↦ hp.elim False.elim .inl
    rows := hra
    on := hOn
    frame := hFr
    lookups := hlk
    rowsOff := hro
    lanes := .inl ⟨rfl, rfl, M.lanes⟩
    lanesLive := hbl
    lanesApart := fun b hb ↦ ⟨L.frame b (List.mem_cons_of_mem _ hb),
      L.stack b (List.mem_cons_of_mem _ hb)⟩
    lanesRows := fun b hb ↦ L.rows b (List.mem_cons_of_mem _ hb)
    own := M.own
    ranges := M.ranges }⟩

/-- **The state after `keccak_steps`' push is `AtL`**, `keccak_steps` one element longer. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Keccak.MidL.atL {mo : Vector Nat 4}
    {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {lanes : KeccakState}
    (P : Pre c mo tail b8 cap out x flags la hk ks) (M : MidL c la hk ks lanes s m) :
    ∃ σ1 h1 tb1 hk', AtL c la hk ks σ1 h1 s tb1 c.rs hk' (ks.push lanes) m := by
  obtain ⟨σ1, h1, tb1, hk', hs, hra, hOn, hFr, hlk, hro, hls, hbl, hlr, -, -, -⟩ := M.step
  have H := P.toOpPre
  have L := P.lanes
  have HF := H.toHFrame
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  -- A frame byte or a byte of the callees' stack and return slot at the entry: mapped, not the
  -- runtime's, none of the machine's, the rows' or `keccak_steps`' blocks.
  have hstk : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) := by
    have hF : NoWrap (c.R - 8#64) frameRegBytes := HF.frame.noWrap
    have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    have e2 : (c.R - 8#64 - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 8 - c.S := by
      rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [e8]; omega), e8]
    unfold NoWrap at hF ⊢
    rw [e8] at hF
    rw [e2]
    unfold frameRegBytes at hF
    omega
  have hblk : ∀ b ∈ hk'.block lanesBytes, Apart b.1 b.2 (frameReg c.R).1 (frameReg c.R).2 ∧
      Apart b.1 b.2 (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) := by
    intro b hb
    have hbr : b ∈ h1.blocks ++ (rowBlocks c.rs ++ hk'.block lanesBytes) :=
      List.mem_append_right _ (List.mem_append_right _ hb)
    rcases hs.handed b hbr with hold | hd
    · -- an old block: the machine's, a row's or `keccak_steps`'
      rcases List.mem_append.1 hold with hb0 | hb0
      · have hr := mem_segRegions (sa := c.sa) (ga := c.ga) (pgt := c.pgt) (n := c.n) (pg := c.pg)
          (gh := c.gh) (t := c.s.mem.g) hb0
        refine ⟨(HF.frame.seg b hr).symm, ?_⟩
        · have := H.on.stack b hr
          rw [H.rsp, show c.R - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S by
            rw [BitVec.ofNat_add]; ring] at this
          unfold Apart at this ⊢
          omega
      · rcases List.mem_append.1 hb0 with hb0 | hb0
        · exact ⟨H.rows.frame b hb0, H.rowsStack b hb0⟩
        · exact ⟨L.frame b (List.mem_cons_of_mem _ hb0), L.stack b (List.mem_cons_of_mem _ hb0)⟩
    · -- a handed block: none of its bytes the frame's or the stack's
      have hpos := lanes_pos hb
      have hbnw : NoWrap b.1 b.2 := hd.2.1
      refine ⟨(Hints.apart_of_notIn (n := (frameReg c.R).2) (by show 0 < frameRegBytes; decide)
          hpos HF.frame.noWrap fun i hi hin ↦ ?_).symm, (Hints.apart_of_notIn (by omega) hpos hstk
          fun i hi hin ↦ ?_).symm⟩
      · obtain ⟨hsrc, -, -⟩ := handed_byte hd (inRange_off0 hi)
        obtain ⟨hm, hno, hnb⟩ := FrameAddress.frame_byte HF hin
        rcases hsrc with h | h | h | h
        · exact hno h
        · exact not_isNone_of_isSome hm h
        · exact hnb h
        · obtain ⟨r, hr, hpr⟩ := h
          rcases List.mem_append.1 hr with hr | hr
          · exact not_inRange_of_apart' (H.rows.live r hr).2.2 HF.frame.noWrap
              (H.rows.frame r hr) hpr hin
          · exact not_inRange_of_apart' (L.live r hr).2.2 HF.frame.noWrap
              (L.frame r (List.mem_cons_of_mem _ hr)) hpr hin
      · obtain ⟨-, -, hsr⟩ := handed_byte hd (inRange_off0 hi)
        refine hsr ?_
        unfold scratchRet
        rw [H.rsp, show c.R - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S by
          rw [BitVec.ofNat_add]; ring]
        exact (show c.S + 16 = c.S + 8 + 8 by omega) ▸ hin
  exact ⟨σ1, h1, tb1, hk', { M.toOpEnd with
    step := hs
    rows := hra
    on := hOn
    frame := hFr
    lookups := hlk
    rowsOff := hro
    lanes := hls
    lanesLive := hbl
    lanesApart := hblk
    lanesRows := hlr
    own := M.own
    ranges := M.ranges }⟩

end

end ErrKit

#guard_axioms ErrKit.AtL.errReads
#guard_axioms Mid.atL
#guard_axioms MidL.atL

end ProverX64V3Clmul.Execute.SegWalk.Keccak
