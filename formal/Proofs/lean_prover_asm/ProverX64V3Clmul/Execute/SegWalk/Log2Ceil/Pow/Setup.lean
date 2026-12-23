module

public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow.Mu
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body.Loop
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Contract
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Ends
public import ProverX64V3Clmul.Execute.SegWalk.Streams
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), from the word to the put: the piece

After the read loop (`Body.EndAt`, its machine stepped from the handler's entry by `SegStep`),
the rest of the handler runs as a `PutKit` piece over the handler's own context `c` (`X`): its
cuts are `At2` from the handler's entry `c.m0`, so that the destination's fault composes with the
loop's steps (`ObsKit.err_leaf`). Its writes `fr` are the whole frame.

- `powEx`, `X`, `fr`: the piece, its own ghosts (the hint, the word's halves, `fp`, the program,
  the pc, `dst`, `floor`, the lookup, the cell, `μ`);
- `step_changed`: a byte a step from the handler's entry changed is outer memory, was not data
  memory, or lies in the segment or the frame;
- `frame_at`, `same_at`: the frame condition of `At2` after a step; a byte outside them kept;
- `cW_wp`: the handler's writes are the piece's;
- `ends_at`: the word's end (`Body.EndAt`) is at the cut `ends`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg out_hint out_lookup)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF WP gE ExOk Stepped regions_rs base_rs)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (wordOf maxCells)

@[expose] public section

/-- **The piece's own ghosts**: the hint (`50`), the word's halves (`53`, `54`), `fp` (`55`), the
program (`56`), the pc (`57`), `dst` (`60`), `floor` (`62`), the lookup (`69`), the cell (`74`),
`μ` (`75`). -/
def powEx [Kraken.Labels] (c : HCtx) (w fl dst : Nat) : List (Nat × BitVec 64) :=
  [(50, c.q), (53, BitVec.ofNat 64 (w % 2 ^ 64)), (54, BitVec.ofNat 64 (w / 2 ^ 64)),
    (55, BitVec.ofNat 64 c.fp), (56, BitVec.ofNat 64 c.prog), (57, BitVec.ofNat 64 c.pc),
    (60, BitVec.ofNat 64 dst), (62, BitVec.ofNat 64 fl), (69, addrOf spillLabel),
    (74, BitVec.ofNat 64 (c.fp + dst)), (75, BitVec.ofNat 64 (max (ceilLog w) fl))]

/-- **The piece**: the handler's context, no cell, no word, its own ghosts. -/
def X [Kraken.Labels] (c : HCtx) (w fl dst : Nat) : PCtx := ⟨c, 0, wordOf 0, powEx c w fl dst⟩

/-- The piece's writes: the whole frame. -/
def fr : List (Nat × Nat) := [(0, 2800)]

/-- **The piece's own ghosts** among a cut's. -/
structure PGh [Kraken.Labels] (c : HCtx) (w fl dst : Nat) (g : Nat → BitVec 64) : Prop where
  q : g 50 = c.q
  w0 : g 53 = BitVec.ofNat 64 (w % 2 ^ 64)
  w1 : g 54 = BitVec.ofNat 64 (w / 2 ^ 64)
  fp : g 55 = BitVec.ofNat 64 c.fp
  prog : g 56 = BitVec.ofNat 64 c.prog
  pc : g 57 = BitVec.ofNat 64 c.pc
  dstV : g 60 = BitVec.ofNat 64 dst
  flV : g 62 = BitVec.ofNat 64 fl
  lk : g 69 = addrOf spillLabel
  cell : g 74 = BitVec.ofNat 64 (c.fp + dst)
  mu : g 75 = BitVec.ofNat 64 (max (ceilLog w) fl)

end

public section

variable [Kraken.Labels] {c : HCtx} {w fl dst : Nat}

theorem X_exOk : ExOk (X c w fl dst) := by
  intro p hp
  simp only [X, powEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by dsimp only; omega, by simp [X, powEx, List.lookup]⟩

theorem pgh {g : Nat → BitVec 64} (hg : Gh (X c w fl dst) g) : PGh c w fl dst g := by
  have e : ∀ p ∈ powEx c w fl dst, g p.1 = p.2 := fun p hp ↦ hg.ex p hp
  simp only [powEx, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at e
  obtain ⟨a, b, d, e', f, h, i, j, l, m, n⟩ := e
  exact ⟨a, b, d, e', f, h, i, j, l, m, n⟩

end

/-! ## A step from the handler's entry -/

public section

variable [Host] {c : HCtx} {w fl dst : Nat}

/-- **A byte a step from the handler's entry changed** is outer memory, was not data memory, or
lies in the segment or the frame. -/
theorem step_changed (H : HFrame c) {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow}
    {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb'
      c.m0 m) {p : BitVec 64} (hne : m.dmem.get? p ≠ c.m0.dmem.get? p) :
    Out c p ∨ Unm c.m0 p ∨ InRange c.sa 272 p ∨ InRange (frameReg c.R).1 (frameReg c.R).2 p := by
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨hO, hU, hS, hF⟩ := hn
  apply hne
  refine hs.frame.2.2.2.1 p fun h ↦ ?_
  rcases h with h | (h | h | h) | h | h
  · exact hO (.inl h)
  · rcases h with h | h | h
    · exact hS h
    · exact hO (.inr (.inr (.inl h)))
    · exact hO (.inr (.inr (.inr (.inl h))))
  · rcases h with h | ⟨x, hx, hpx⟩
    · exact hO (.inr (.inr (.inr (.inr (.inl h)))))
    · cases htb : c.tb with
      | some y =>
        have e : tb' = c.tb := hs.table (by rw [htb]; rfl)
        exact hO (.inr (.inr (.inr (.inr (.inr ⟨x, e.symm.trans hx, hpx⟩)))))
      | none =>
        obtain ⟨b, hb, hpb⟩ := hpx
        have hbn : b ∈ tableNew c.tb tb' := by rw [htb, hx]; exact hb
        rcases (SegWalk.handed_byte (hs.tableHanded b hbn) hpb).1 with h | h | h
        · exact hO (.inl h)
        · exact hU h
        · exact hO (.inr (.inr (.inl h)))
  · rcases h with h | h
    · have hT1 := H.on.rt.1.1
      have hT2 := H.on.rt.1.2.1
      rw [H.rsp] at hT1 hT2
      obtain ⟨w1, w2, -⟩ := FrameAddress.window_iff (p := p) hT1 hT2
      unfold scratchRet at h
      rw [H.rsp, w1] at h
      by_cases hlt : p.toNat < c.R.toNat - 8
      · exact hO (.inr (.inl (w2.2 ⟨by omega, hlt⟩)))
      · exact hF (FrameAddress.frame_of H (by omega) (by simp only [frameRegBytes]; omega)
          (by omega))
    · exact hF h
  · exact hO (.inr (.inr (.inl h)))
  · exact hU h

/-- **A byte outside the outer memory, the segment and the frame**, data memory at the entry, is
kept by a step from the handler's entry. -/
theorem same_at (H : HFrame c) {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow}
    {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb'
      c.m0 m) {p : BitVec 64} (hO : ¬ Out c p) (hm : (c.m0.dmem.get? p).isSome)
    (hS : ¬ InRange c.sa 272 p) (hF : ¬ InRange (frameReg c.R).1 (frameReg c.R).2 p) :
    m.dmem.get? p = c.m0.dmem.get? p := by
  by_contra hne
  rcases step_changed H hs hne with h | h | h | h
  · exact hO h
  · exact ProverX64V3Clmul.KeccakGkr.not_isNone_of_isSome hm h
  · exact hS h
  · exact hF h

/-- **The handler's frame writes as a cut's dirty ranges**: region 0 the frame from `R - 8`,
region 1 the segment; the return slot and each range of `fwRs` (within the first 2800 bytes from
`R`) among `D`'s. -/
theorem fw_inLim (H : HFrame c) {env : Env} (h0 : env.regions[0]? = some (c.R - 8#64, 2808))
    {D : List (Nat × Nat × Nat)} (hD0 : (0, 0, 8) ∈ D)
    (hD : ∀ r ∈ fwRs, (0, r.1 + 8, r.1 + 8 + r.2) ∈ D ∧ 0 < r.2 ∧ r.1 + r.2 ≤ 2800)
    {p : BitVec 64} (h : fw c p) : InLim env D p := by
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  unfold NoWrap at hnwF
  rw [e8] at hnwF
  rcases (show PutEach.frameW c fwRs p from h) with h | ⟨r, hr, h⟩
  · refine ⟨(0, 0, 8), hD0, _, _, h0, ?_⟩
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega)] at h
    dsimp only
    omega
  · obtain ⟨hmem, hpos, hle⟩ := hD r hr
    refine ⟨_, hmem, _, _, h0, ?_⟩
    have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R) (i := r.1) (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
    dsimp only
    rw [e8]
    omega

/-- **`At2`'s frame after a step from the handler's entry**: a cut over the frame and the segment
whose dirty ranges `D` hold the segment and the handler's frame writes, the frame outside them
the entry's. -/
theorem frame_at (H : HFrame c) {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow}
    {tb' : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb'
      c.m0 m)
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      m.dmem.get? p = c.m0.dmem.get? p)
    {env : Env} (h0 : env.regions[0]? = some (c.R - 8#64, 2808))
    (h1 : env.regions[1]? = some (c.sa, 272)) {D : List (Nat × Nat × Nat)} (hD0 : (0, 0, 8) ∈ D)
    (hD1 : (1, 0, 272) ∈ D)
    (hD : ∀ r ∈ fwRs, (0, r.1 + 8, r.1 + 8 + r.2) ∈ D ∧ 0 < r.2 ∧ r.1 + r.2 ≤ 2800)
    {Y : BitVec 64 → Prop} :
    SameOutside c.m0.dmem m.dmem (fun a ↦ InLim env D a ∨ Y a ∨ Out c a ∨ Unm c.m0 a) := by
  intro p hp
  by_contra hne
  rcases step_changed H hs hne with h | h | h | h
  · exact hp (.inr (.inr (.inl h)))
  · exact hp (.inr (.inr (.inr h)))
  · have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
    refine hp (.inl ⟨(1, 0, 272), hD1, _, _, h1, ?_⟩)
    rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS] at h
    dsimp only
    omega
  · by_cases hfw : fw c p
    · exact hp (.inl (fw_inLim H h0 hD0 hD hfw))
    · exact hne (hk p h hfw)

/-- **The handler's writes are the piece's**: the callees' stack, the return slot, the frame. -/
theorem cW_wp (H : HFrame c) {p : BitVec 64} (h : c.W p) : WP (X c w fl dst) fr p := by
  rcases h with h | h
  · exact .inl h
  · have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
    have hT := H.on.rt.1.1
    rw [H.rsp] at hT
    have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    unfold NoWrap at hnwF
    rw [e8] at hnwF
    have hp := (ProverX64V3Clmul.Runtime.inRange_iff (a := c.R - 8#64) (n := 2808)
      (by rw [e8]; omega)).1 h
    rw [e8] at hp
    by_cases hlt : p.toNat < c.R.toNat
    · refine .inr (.inl ?_)
      show InRange (c.R - 8#64) 8 p
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8]
      omega
    · refine .inr (.inr ⟨(0, 2800), List.mem_singleton_self _, ?_⟩)
      have e : (c.R + BitVec.ofNat 64 0).toNat = c.R.toNat + 0 := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl
      show InRange (c.R + BitVec.ofNat 64 0) 2800 p
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e]
      omega

end

public section

variable [Host] {k : Nat} {c : HCtx} {w fl dst : Nat}

/-- **A frame word outside the handler's writes** is kept where the frame is kept outside them. -/
theorem kept_fw (H : HFrame c) {m : MachineData}
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      m.dmem.get? p = c.m0.dmem.get? p)
    {o n v : Nat} (hon : o + n ≤ 2800) (hav : ∀ r ∈ fwRs, o + n ≤ r.1 ∨ r.1 + r.2 ≤ o)
    (hv : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) :
    WordAt m.dmem (c.R + BitVec.ofNat 64 o) n v := by
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  have hT := H.on.rt.1.1
  rw [H.rsp] at hT
  have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  unfold NoWrap at hnwF
  rw [e8] at hnwF
  have eA : ∀ a, a < 2800 → (c.R + BitVec.ofNat 64 a).toNat = c.R.toNat + a := fun a ha ↦
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  refine WordAt.of_agree hv fun i hi ↦ hk _ ?_ ?_
  · have e : (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = c.R.toNat + (o + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, eA _ (by omega)]
    show InRange (c.R - 8#64) 2808 _
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e]
    omega
  · have e : (c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = c.R.toNat + (o + i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, eA _ (by omega)]
    rintro (h | ⟨r, hr, h⟩)
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e] at h
      omega
    · have hr' := hav r hr
      have hle : 0 < r.2 ∧ r.1 + r.2 ≤ 2800 := by
        simp only [fwRs, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA _ (by omega)]; omega),
        eA _ (by omega), e] at h
      omega

omit [Host] in
/-- The frame's handler writes are `ends`'s dirty ranges. -/
theorem ends_dirty : (0, 0, 8) ∈ ends.dirty ∧ (1, 0, 272) ∈ ends.dirty ∧
    ∀ r ∈ fwRs, (0, r.1 + 8, r.1 + 8 + r.2) ∈ ends.dirty ∧ 0 < r.2 ∧ r.1 + r.2 ≤ 2800 := by
  decide

/-- **The word's end is at the cut `ends`**: the handler's precondition at its entry, the loop's
locals, the hint's `dst` and `floor`; at `st` (the word's end, 1106) RSP `R`, the direction flag
clear, the word's halves in R13 and R14, R15 the entry's, the frame outside the handler's writes
the entry's, the machine stepped from the entry to `s'`. -/
theorem ends_at (H : HandlerPre c) (hl2 : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hdst : WordAt c.m0.dmem (c.q + 4#64) 4 dst) (hfl : WordAt c.m0.dmem (c.q + 12#64) 4 fl)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 1106)) (hrsp : rspOf st.data = c.R)
    (hdf : st.data.df = false) (hr13 : reg st.data .r13 = BitVec.ofNat 64 (w % 2 ^ 64))
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 (w / 2 ^ 64))
    (hr15 : reg st.data .r15 = reg c.m0 .r15)
    (hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      st.data.dmem.get? p = c.m0.dmem.get? p)
    {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h' s' tb'
      c.m0 st.data) :
    At2 k c.m0 8 (Out c) NoH ends (PF (X c w fl dst) fr s' fun _ ↦ True) (gE (X c w fl dst))
      st := by
  have HF := H.toHFrame
  have hg : Gh (X c w fl dst) (gE (X c w fl dst)) := PutKit.gE_gh HF X_exOk
  have ho := pgh hg
  have hk0 : Kept c.m0.dmem st.data.dmem := hs.frame.1
  have hl : spillLabel ∈ lookupLabels := by simp [lookupLabels, spillLabel]
  have hlk := H.on.consts.1 spillLabel hl
  have hlS : FrameAddress.spillLabel = spillLabel := rfl
  have hreg := regions_rs (k := k) (B := ends) (rest := [(50, 24), (69, 16)]) rfl
    (g := gE (X c w fl dst)) (d := st.data)
  rw [hg.base, hg.sa] at hreg
  simp only [List.map_cons, List.map_nil, ho.q, ho.lk] at hreg
  have hb : ∀ r b n, (ends.envAt k (gE (X c w fl dst)) st.data).regions[r]? = some (b, n) →
      (ends.envAt k (gE (X c w fl dst)) st.data).base r = b := fun _ _ _ h ↦ Env.base_eq h
  have b0 := hb 0 _ _ (by rw [hreg]; rfl)
  have b1 := hb 1 _ _ (by rw [hreg]; rfl)
  have b2 := hb 2 _ _ (by rw [hreg]; rfl)
  have b3 := hb 3 _ _ (by rw [hreg]; rfl)
  have hnS : NoWrap c.sa 272 := H.on.held.disj.1 (c.sa, segBytes) List.mem_cons_self
  have hnQ := H.hint.noWrap
  -- A hint byte and a lookup byte are the entry's.
  have hintSame : ∀ i < 24, st.data.dmem.get? (c.q + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (c.q + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq := ProverX64V3Clmul.Hints.inRange_off0 (b := c.q) (n := hintBytes) (i := i)
      (by simp only [hintBytes]; omega)
    exact same_at HF hs (out_hint H i (by simp only [hintBytes]; omega))
      (H.hint.mapped i (by simp only [hintBytes]; omega))
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnQ hnS
        (H.hint.seg (c.sa, segBytes) List.mem_cons_self) hq)
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnQ H.frame.noWrap H.hint.frame hq)
  have lkSame : ∀ i < 16, st.data.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq := ProverX64V3Clmul.Hints.inRange_off0 (b := addrOf spillLabel) (n := 16) hi
    refine same_at HF hs (out_lookup HF i hi) ?_
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hlk.2.2.1 hnS
        ((H.on.held.consts (c.sa, segBytes) List.mem_cons_self).1 spillLabel hl) hq)
      (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hlk.2.2.1 H.frame.noWrap
        (H.frame.lookups spillLabel hl _ List.mem_cons_self) hq)
    rw [hlk.1 i (by simp [Field.Inv.spillBytes]; omega)]
    rfl
  have L := H.locals
  have kw := fun {o n v : Nat} (hon : o + n ≤ 2800)
      (hav : ∀ r ∈ fwRs, o + n ≤ r.1 ∨ r.1 + r.2 ≤ o)
      (hv : WordAt c.m0.dmem (c.R + BitVec.ofNat 64 o) n v) ↦ kept_fw HF hk hon hav hv
  refine
    { pc := hpc
      fixed := PutKit.gE_fixed (X := X c w fl dst)
      wf := ?_
      m := ?_
      kept := hk0
      frame := ?_
      outer := ?_
      born := fun r hr ↦ by cases hr
      p := ⟨hg, hdf, σ', h', tb', hs.mono fun _ h ↦ cW_wp HF h, trivial⟩ }
  · -- The regions: the frame, the segment, the hint, the lookup.
    have A01 := H.frame.seg (c.sa, segBytes) List.mem_cons_self
    have A02 := (FrameAddress.apart_shrink H.hint.frame (n' := 24) (by decide)).symm
    have A03 := (H.frame.lookups spillLabel hl _ List.mem_cons_self).symm
    have A12 := (FrameAddress.apart_shrink (H.hint.seg (c.sa, segBytes) List.mem_cons_self)
      (n' := 24) (by decide)).symm
    have A13 := ((H.on.held.consts (c.sa, segBytes) List.mem_cons_self).1 spillLabel hl).symm
    refine Env.wf_of_ro (by
      rw [hreg]
      exact ⟨⟨fun i hi ↦ hk0 _ (H.frame.mapped i hi), H.frame.noWrap⟩,
        ⟨fun i hi ↦ hk0 _ (H.on.held.mapped (c.sa, segBytes) List.mem_cons_self i hi), hnS⟩,
        ⟨fun i hi ↦ hk0 _ (H.hint.mapped i (by simp only [hintBytes]; omega)),
          by simp only [NoWrap, hintBytes] at *; omega⟩,
        ⟨fun i hi ↦ by
          have := hlk.1 i (by simp [Field.Inv.spillBytes]; omega)
          exact hk0 _ (by rw [this]; rfl), hlk.2.2.1⟩, trivial⟩) ?_
    intro r r' b b' n n' hr hne h1 h2
    rw [hreg] at h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr'4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hro : (ends.envAt k (gE (X c w fl dst)) st.data).roRegions = [2, 3] := rfl
    rw [hro] at hr
    interval_cases r <;> simp at hr <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at h1 <;>
      obtain ⟨rfl, rfl⟩ := h1 <;>
      interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
    all_goals first
      | exact absurd rfl hne
      | exact A01 | exact A02 | exact A03 | exact A01.symm | exact A12 | exact A13
  · refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ ?_)
      (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
    · simp only [ends, mkCut, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · show rspOf st.data = (ends.envAt k _ st.data).base 0 + BitVec.ofInt 64 8
        rw [b0, hrsp]; exact (BitVec.sub_add_cancel _ _).symm
      · show st.data.regs.get64 .r13 = gE (X c w fl dst) 53
        rw [ho.w0]; exact hr13
      · show st.data.regs.get64 .r14 = gE (X c w fl dst) 54
        rw [ho.w1]; exact hr14
      · show st.data.regs.get64 .r15 = gE (X c w fl dst) 15
        rw [show st.data.regs.get64 .r15 = reg c.m0 .r15 from hr15]
        exact ((PutKit.gE_fixed (X := X c w fl dst)).regs .r15).symm
    · simp only [ends, mkCut, frameWords, ObsKit.frameWords, roWords, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hw
      change st.data.dmem.get? ((ends.envAt k _ st.data).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
        some (Sym.byteOf (w'.v.eval (ends.envAt k _ st.data)) i)
      rcases hw with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl) | rfl | rfl | rfl | rfl <;>
        dsimp only at hi ⊢
      · rw [b0]
        refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          have := kw (o := 0) (n := 8) (v := c.sa.toNat) (by decide) (by decide)
            (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)
          rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)) ?_ i hi
        show ((ends.envAt k _ st.data).base 1 + BitVec.ofInt 64 0).toNat = _
        rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        rfl
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) H.hintW))
          (by show (gE _ 50).toNat = _; rw [ho.q]) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) L.fpW))
          (by show (gE _ 55).toNat = _; rw [ho.fp]
              exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) L.progW))
          (by show (gE _ 56).toNat = _; rw [ho.prog]
              exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) L.pcW))
          (by show (gE _ 57).toNat = _; rw [ho.pc]
              exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) hl2.progW))
          (by show (gE _ 56).toNat = _; rw [ho.prog]
              exact toNat_ofNat_of_wordAt hl2.progW le_rfl) i hi
      · rw [b0]
        exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) hl2.pcW))
          (by show (gE _ 57).toNat = _; rw [ho.pc]
              exact toNat_ofNat_of_wordAt hl2.pcW (by decide)) i hi
      · rw [b0]; exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) L.c27.1)) rfl i hi
      · rw [b0]; exact known_of_wordAt (FrameAddress.frameW (kw (by decide) (by decide) L.c27.2)) rfl i hi
      · rw [b2]
        exact known_of_wordAt (WordAt.of_agree hdst fun j hj ↦ by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact hintSame (4 + j) (by omega))
          (by show (gE _ 60).toNat = _; rw [ho.dstV]
              exact toNat_ofNat_of_wordAt hdst (by decide)) i hi
      · rw [b2]
        exact known_of_wordAt (WordAt.of_agree hfl fun j hj ↦ by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            exact hintSame (12 + j) (by omega))
          (by show (gE _ 62).toNat = _; rw [ho.flV]
              exact toNat_ofNat_of_wordAt hfl (by decide)) i hi
      · rw [b3]
        show st.data.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (0 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) i)
        rw [lkSame (0 + i) (by omega), hlk.1 (0 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl
      · rw [b3]
        show st.data.dmem.get? (addrOf spillLabel + BitVec.ofNat 64 (8 + i)) =
          some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) i)
        rw [lkSame (8 + i) (by omega), hlk.1 (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
        interval_cases i <;> rfl
    · simp only [ends, mkCut, List.mem_singleton] at hp
      subst hp
      exact b3
    · simp only [ends, mkCut, List.mem_singleton] at hp
      subst hp
      show gE (X c w fl dst) 50 = (ends.envAt k _ st.data).base 2 + BitVec.ofInt 64 0
      rw [b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ho.q]
    · simp only [ends, mkCut, List.mem_singleton] at hp
      subst hp
      show (BinOp.apply .and .W64 ((ends.envAt k _ st.data).base 3 + BitVec.ofInt 64 0)
        (BitVec.ofNat 64 15)).toNat < 1
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, b3]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      have := hlk.2.1
      omega
  · obtain ⟨hD0, hD1, hD⟩ := ends_dirty
    exact frame_at HF hs hk (by rw [hreg]; rfl) (by rw [hreg]; rfl) hD0 hD1 hD
  · intro r b n hr _
    have hr' : (ends.envAt k (gE (X c w fl dst)) st.data).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame HF
    · exact out_seg HF
    · exact fun i hi ↦ out_hint H i (by simp only [hintBytes]; omega)
    · exact out_lookup HF

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Pow
