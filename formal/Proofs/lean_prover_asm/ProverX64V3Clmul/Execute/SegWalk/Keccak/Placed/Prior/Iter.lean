module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Kit
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.LoopWalks

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: one iteration

From the loop's head (7839, `LoopAt j`): the cell `base + j` from the cells' block into R13
(`wHd`), its `observe` (`obs_done`, the page-index panics dead by `Side.ownPaged`), at 7832 the
word's two low lanes at `48(%rsp)` (`ObsAt`, `head_obs`); the lanes stored to the slot `pp + 16 j`
and the loop's test (`wObsT`): the head again before iteration `j + 1`, or 7917 after the last
(`obs_next`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_of_wordAt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP LPre ExOk gE gE_gh Shape)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OD slAt soAt observe_fst)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open ProverX64V3Clmul.Execute.WalkMem (lanesBytes)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' toNat_add_of_lt)
open LeanVM LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The word the observe of iteration `j` reads. -/
abbrev wordJ (cc : Fin 8) (base : Nat) (s : SegMem GPow) (j : Nat) : E :=
  ((getRun ((outs cc base).take j) s).2.observe (base + j)).1.word

/-- **At 7832, iteration `j`'s observe done**: `PAt` with the reads of the first `j + 1` cells, the
loop's words of the first `j`, the registers, the word's two low lanes at `48(%rsp)`. -/
structure ObsAt [Kraken.Labels] (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) (lanes : KeccakState) (cc : Fin 8) (base : Nat) (wr : List Nat × UInt64)
    (s : SegMem GPow) (cp pp : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  pat : ∃ σ1 h1 tb1 hk', PAt c la hk ks lanes σ1 h1 (getRun ((outs cc base).take (j + 1)) s).2
    tb1 hk' (cpBlocks cc cp pp) m
  words : Words c lanes cc base wr cp pp (getRun ((outs cc base).take j) s).1 m.dmem
  rbp : reg m .rbp = BitVec.ofNat 64 (placedCells cc)
  rbx : reg m .rbx = pp + BitVec.ofNat 64 (16 * j)
  r14 : reg m .r14 = BitVec.ofNat 64 j
  lane0 : WordAt m.dmem (c.R + 48#64) 8 (wordJ cc base s j).c0.lane.toNat
  lane1 : WordAt m.dmem (c.R + 56#64) 8 (wordJ cc base s j).c1.lane.toNat

/-- The observe piece's own ghosts: the slot, `j`, `n`, the cells' block. -/
abbrev exH (cc : Fin 8) (cp pp : BitVec 64) (j : Nat) : List (Nat × BitVec 64) :=
  [(60, pp + BitVec.ofNat 64 (16 * j)), (61, BitVec.ofNat 64 j),
    (62, BitVec.ofNat 64 (placedCells cc)), (63, cp)]

/-- The store piece's own ghosts: the slot, `j`, `n`, the lanes, the prior words' pointer, `2c`. -/
abbrev exS (cc : Fin 8) (pp : BitVec 64) (j : Nat) (w : E) : List (Nat × BitVec 64) :=
  [(60, pp + BitVec.ofNat 64 (16 * j)), (61, BitVec.ofNat 64 j),
    (62, BitVec.ofNat 64 (placedCells cc)), (64, w.c0.lane.toBitVec), (65, w.c1.lane.toBitVec),
    (66, pp), (67, BitVec.ofNat 64 (2 * cc.val))]

end

public section

/-! ## The model's steps -/

theorem take_succ_outs {cc : Fin 8} {base j : Nat} (hj : j < placedCells cc) :
    (outs cc base).take (j + 1) = (outs cc base).take j ++ [base + j] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [outs_length]; exact hj), outs_get,
    Option.toList_some]

theorem getRun_succ {cc : Fin 8} {base j : Nat} (hj : j < placedCells cc) (s : SegMem GPow) :
    getRun ((outs cc base).take (j + 1)) s =
      ((getRun ((outs cc base).take j) s).1 ++ [wordJ cc base s j],
        ((getRun ((outs cc base).take j) s).2.observe (base + j)).2) := by
  rw [take_succ_outs hj, getRun_snoc]

theorem getRun_take_length {cc : Fin 8} {base j : Nat} (hj : j ≤ placedCells cc)
    (s : SegMem GPow) : ((getRun ((outs cc base).take j) s).1).length = j := by
  rw [getRun_length, List.length_take, outs_length]
  omega

theorem n_le (cc : Fin 8) : placedCells cc ≤ 3 := (placedCells_le cc).2

/-- A small number as a word. -/
theorem lt64 {x : Nat} (h : x < 2 ^ 32) : x < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by decide))

theorem toNat_small {x : Nat} (h : x < 2 ^ 32) : (BitVec.ofNat 64 x).toNat = x :=
  FrameAddress.toNat_ofNat_lt (lt64 h)

theorem lane_lt (x : UInt64) : x.toBitVec.toNat < 256 ^ 8 :=
  Nat.lt_of_lt_of_eq x.toBitVec.isLt (by decide)

variable [Host] {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr} {ks : Array KeccakState}
  {lanes : KeccakState} {cc : Fin 8} {base : Nat} {wr : List Nat × UInt64} {s : SegMem GPow}
  {cp pp : BitVec 64}

/-! ## To the observe -/

/-- **The observe done, as `ObsAt`**: from the head's `PAt` and words, the piece `X` at `obs`. -/
theorem obs_out {j : Nat} (hj : j < placedCells cc) {σ1 : RtState} {h1 : SegHdrs}
    {tb1 : Option GPowHdr} {hk' : VecHdr} {m : MachineData}
    (M : PAt c la hk ks lanes σ1 h1 (getRun ((outs cc base).take j) s).2 tb1 hk'
      (cpBlocks cc cp pp) m)
    (W : Words c lanes cc base wr cp pp (getRun ((outs cc base).take j) s).1 m.dmem)
    (L : LPre (XP c σ1 h1 (getRun ((outs cc base).take j) s).2 tb1 m (base + j) (exH cc cp pp j))
      fr os)
    {g : Nat → BitVec 64} {st : MachineState}
    (hB : At2 k m 8 (Out (XP c σ1 h1 (getRun ((outs cc base).take j) s).2 tb1 m (base + j)
      (exH cc cp pp j)).d) NoH obs
      (OD (XP c σ1 h1 (getRun ((outs cc base).take j) s).2 tb1 m (base + j) (exH cc cp pp j)) fr)
      g st) :
    st.pc = Host.addrOf (k + 7832) ∧ ObsAt c la hk ks lanes cc base wr s cp pp j st.data := by
  set sj := (getRun ((outs cc base).take j) s).2 with hsj
  set X := XP c σ1 h1 sj tb1 m (base + j) (exH cc cp pp j) with hX
  obtain ⟨⟨hg, hdf, σ2, h2, tb2, hs, -⟩, hOW⟩ := hB.p
  have SB : Shape obs [] os := ⟨rfl, rfl, rfl⟩
  have hrsp : rspOf st.data = c.R := SB.rsp_at hB hg
  have hr15 : reg st.data .r15 = reg m .r15 :=
    (hB.m.regs .r15 (.var 15) (by decide)).trans (hB.fixed.regs .r15)
  have hWc : ∀ p, PutKit.WP X fr p → c.W p := fun p h ↦ (wp_cases M h).imp id And.left
  have b0 : (obs.envAt k g st.data).base 0 = c.R - 8#64 := by
    rw [(PutKit.base_rs (k := k) (B := obs) (rest := []) rfl).1, hg.base]; rfl
  have b1 : (obs.envAt k g st.data).base 1 = c.sa := by
    rw [(PutKit.base_rs (k := k) (B := obs) (rest := []) rfl).2, hg.sa]; rfl
  have hsegW : WordAt st.data.dmem c.R 8 c.sa.toNat := by
    have h := PutKit.cut_word hB (r := 0) (off := 8) (n := 8) (v := .ptr 1 0) (by decide)
      (x := c.sa.toNat) (by
        show ((obs.envAt k g st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
      (Nat.lt_of_lt_of_eq c.sa.isLt (by decide))
    rwa [b0, show c.R - 8#64 + BitVec.ofNat 64 8 = c.R from BitVec.sub_add_cancel _ _] at h
  have hkeep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      st.data.dmem.get? p = m.dmem.get? p := fun p hf hn ↦ by
    by_cases hR : c.R.toNat ≤ p.toNat ∧ p.toNat < c.R.toNat + 8
    · obtain ⟨i, hi, rfl⟩ := pat_R_off M hR
      exact segW_bytes M.segW hsegW hi
    · exact pat_frame_kept M hs hf fun hw ↦ hn (wp_fw M hw hf hR)
  have hown : (soAt sj X).seg.own = sj.seg.own := (Arith.Back.keeps_observe sj (base + j)).own
  have hrows : (soAt sj X).seg.rows = sj.seg.rows := (Arith.Back.keeps_observe sj (base + j)).rows
  have M2 := M.of_step hs (fun p h ↦ wp_cases M h) (fun p h ↦ PutKit.WP_ro L.toHFrame L.frIn h)
    hown (ProverAsm.Model.Segments.SegMem.observe_ranges _ _) hrows hrsp hdf hr15 hkeep hsegW
  have hlen : (getRun ((outs cc base).take j) s).1.length = j := getRun_take_length hj.le s
  refine ⟨hB.pc, ⟨σ2, h2, tb2, hk', by rw [getRun_succ hj]; exact M2⟩, W.of_agree ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rintro p (⟨i, h64, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact pat_frame_kept M hs (pat_R_frame M hi) (wp_frame_hi M (by rw [pat_R_add M (by omega)]; omega))
    · exact pat_temp_kept M hs hWc cp_mem (inRange_off0 hi)
    · rw [hlen] at hi
      exact pat_temp_kept M hs hWc pp_mem (inRange_off0 (by show i < 16 * placedCells cc; omega))
  · exact (hB.m.regs .rbp (.var 62) (by decide)).trans
      (hg.ex _ (List.mem_of_getElem? (i := 2) rfl))
  · exact (hB.m.regs .rbx (.var 60) (by decide)).trans
      (hg.ex _ (List.mem_of_getElem? (i := 0) rfl))
  · exact (hB.m.regs .r14 (.var 61) (by decide)).trans
      (hg.ex _ (List.mem_of_getElem? (i := 1) rfl))
  all_goals
    have hw : wordJ cc base s j = (slAt sj X).1.word := by
      show (sj.observe X.t).1.word = _
      rw [observe_fst]
  · have h := PutKit.cut_word hB (r := 0) (off := 56) (n := 8) (v := .var 24) (by decide)
      (x := (wordJ cc base s j).c0.lane.toNat) (by show (g 24).toNat = _; rw [hOW.1, hw]; rfl)
      (lane_lt _)
    rwa [b0, FrameAddress.sub8_add _ 56 (by decide)] at h
  · have h := PutKit.cut_word hB (r := 0) (off := 64) (n := 8) (v := .var 25) (by decide)
      (x := (wordJ cc base s j).c1.lane.toNat) (by show (g 25).toNat = _; rw [hOW.2.1, hw]; rfl)
      (lane_lt _)
    rwa [b0, FrameAddress.sub8_add _ 64 (by decide)] at h

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
