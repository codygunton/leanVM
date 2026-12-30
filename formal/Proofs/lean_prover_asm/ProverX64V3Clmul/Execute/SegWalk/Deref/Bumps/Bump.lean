module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Mid
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.After
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
import Mathlib.Tactic.IntervalCases
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Cert

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64), `bumps`: `bump(a2)`

`RowKit.Bump`'s edges on `Deref`'s first bump:

- `rc`, `bpre_of`: the piece's context and `bump`'s precondition from `BumpsPre`;
- `entry_at`: the entry (directive 8317) is at the cut `entry`, the word at `32(%rsp)` (ghost
  34, `a2` in its low 32 bits) and `a3` (ghost 38) its own;
- `to_tag`: from the entry, `bump(a2)` (an own cell through its page, any other through
  `Segment::over` and the pending count) to its end `tag` (8377), ghosts 34 and 38 kept, or a stop
  entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC PageIdx CellOff rs0 σPendS)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (gE gE_gh gE_fixed base_gh regions_gh got_facts
  out_frame out_seg env_gh loads stop_at)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads (SegLoads low32_ofNat shr16 page_eval add1_64)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.RC (gOf_keep)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (gC_keep)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (known_of_wordAt toNat_ofNat_of_wordAt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (trunc32)

public section

/-! ## The code's values -/

theorem own_iff {T : Type} (s : SegMem T) (c : Nat) :
    s.own c = true ↔ (s.seg.own.1.1 ≤ c ∧ c < s.seg.own.1.2) ∨
      (s.seg.own.2.1 ≤ c ∧ c < s.seg.own.2.2) := by
  simp [SegMem.own, ProverAsm.Model.Segments.inRange, Nat.ble_eq, Nat.blt_eq]

theorem pageIdx_ok [Kraken.Labels] : PageIdx pageIdx := fun env c hc h30 ↦ by
  simp only [pageIdx, acS, Sym.eval, h30, trunc32 hc]
  exact shr16 hc

theorem cellOff_ok [Kraken.Labels] : CellOff cellOffS := fun env c h30 ↦ by
  have e : (Sym.un (.zext .W16) .W32 acS).eval env = BitVec.ofNat 64 (c % 65536) := by
    simp only [acS, Sym.eval, h30]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [cellOffS, Sym.eval, e]
  apply BitVec.eq_of_toNat_eq
  have hm : c % 65536 < 65536 := Nat.mod_lt _ (by decide)
  simp only [Sym.eval, BinOp.apply, ext, Sym.low, Width.bits, shiftCount, shiftMask,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    cellBytes, pageCells]
  norm_num
  omega

/-- The page test, the cell's `u32` shifted. -/
theorem page_test [Kraken.Labels] {env : Env} {hc : SegHdrs} {sc : SegMem GPow} {pgt : BitVec 64}
    {n c : Nat} (L : SegLoads env hc sc pgt n) (h30 : env.vars 30 = BitVec.ofNat 64 c)
    (hac : c < 2 ^ 32) :
    (SBool.not (.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 30)) (.lit 16))
      (.load 1 80 8))).eval env = !decide (c / pageCells < n) := by
  have hv : (Sym.un .trunc .W32 (.var 30)).eval env = BitVec.ofNat 64 c := by
    simp only [Sym.eval, h30, trunc32 hac]
  have hp := page_eval (e := .un .trunc .W32 (.var 30)) hv L.pages hac L.lt.2.2.2.2.1
  simp only [SBool.eval] at hp ⊢
  rw [hp]

/-! ## The word at `32(%rsp)` -/

theorem wordOf_split (d : DataMem) (a : BitVec 64) (n m : Nat) :
    wordOf d a (n + m) = wordOf d a n + 256 ^ n * wordOf d (a + BitVec.ofNat 64 n) m := by
  unfold wordOf
  rw [List.range_add, List.map_append, List.sum_append, List.map_map, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.add_assoc, ← BitVec.ofNat_add, pow_add]
  ring

theorem wordOf_lt_pow (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  induction n with
  | zero => simp [wordOf]
  | succ n ih =>
    rw [wordOf_split, pow_succ]
    have h1 : wordOf d (a + BitVec.ofNat 64 n) 1 < 256 := by
      simp only [wordOf, List.range_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        pow_zero, mul_one, add_zero]
      exact UInt8.toNat_lt _
    nlinarith

/-- **The 8-byte word over a `u32`**: mapped bytes from `a`, the first four the `u32` `v`: a word
whose low 32 bits are `v`. -/
theorem word_of_u32 {d : DataMem} {a : BitVec 64} {v : Nat} (hv : WordAt d a 4 v)
    (hm : ∀ i < 8, (d.get? (a + BitVec.ofNat 64 i)).isSome) :
    ∃ W : BitVec 64, WordAt d a 8 W.toNat ∧ Sym.low .W32 W = BitVec.ofNat 32 v := by
  have hlt : wordOf d a 8 < 2 ^ 64 := lt_of_lt_of_eq (wordOf_lt_pow d a 8) (by norm_num)
  refine ⟨BitVec.ofNat 64 (wordOf d a 8), ⟨hm, ?_⟩, ?_⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · apply BitVec.eq_of_toNat_eq
    have e : wordOf d a 8 = wordOf d a 4 + 256 ^ 4 * wordOf d (a + BitVec.ofNat 64 4) 4 :=
      wordOf_split d a 4 4
    have hv4 : v < 2 ^ 32 := lt_of_lt_of_eq (FrameAddress.wordAt_lt hv) (by norm_num)
    simp only [Sym.low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hlt, e, hv.2, show (256 : Nat) ^ 4 = 2 ^ 32 by norm_num,
      Nat.add_mul_mod_self_left]

/-! ## The piece's context -/

/-- **The piece's context** at the bumps' entry: `Deref`'s writes `fw`. -/
abbrev rc (c : OpCtx) (s : SegMem GPow) (m : MachineData) (σ : RtState) (h : SegHdrs)
    (tb : Option GPowHdr) : RC := ⟨c, fw c, s, m, σ, h, tb⟩

variable [Host] {c : OpCtx} {a2 a3 : Nat} {s : SegMem GPow} {m : MachineData}

/-- A frame offset `o` of one byte outside `fw`, kept. -/
theorem keep_byte (H : OpPre c) {fwm : BitVec 64 → Prop} (M : OpEnd c fwm m) (hfw : fwm = fw c)
    {o : Nat} (ho : o < 2800) (hn : ∀ q ∈ [(24, 16), (48, 8), (64, 8), (96, 8), (112, 8),
      (144, 1), (160, 8), (192, errBytes), (528, 32), (rowsOff 3, 32)],
      o < q.1 ∨ q.1 + q.2 ≤ o) :
    m.dmem.get? (c.R + BitVec.ofNat 64 o) = c.m0.dmem.get? (c.R + BitVec.ofNat 64 o) := by
  have HF := H.toHFrame
  have hin : InRange (c.R + BitVec.ofNat 64 o) 1 (c.R + BitVec.ofNat 64 o) := by
    have := inRange_off0 (b := c.R + BitVec.ofNat 64 o) (n := 1) (i := 0) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine M.keep _ ((Arith.frame_range HF (o := o) (k := 1) (by decide) (by omega)).2.2 _ hin) ?_
  have hp := Arith.frame_in HF (o := o) (k := 1) (by decide) (by omega) hin
  rw [hfw]
  rintro (h | ⟨q, hq, h⟩)
  · unfold InRange at h
    have e8 : c.R + BitVec.ofNat 64 o - (c.R - 8#64) = BitVec.ofNat 64 (o + 8) := by
      rw [BitVec.ofNat_add o]; ring
    rw [e8, FrameAddress.toNat_ofNat_lt (by omega)] at h
    omega
  · have hq' := hn q hq
    have hlt : 0 < q.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hle : q.1 + q.2 ≤ 2800 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have := Arith.frame_in HF hlt hle h
    omega

/-- The loop's pc at `12(%rsp)`, outside `fw`, kept. -/
theorem pc_word (H : OpPre c) (M : Mid c s m) : WordAt m.dmem (c.R + 12#64) 4 c.pc :=
  H.opLocals.pc32.of_agree fun i hi ↦ by
    have e : c.R + 12#64 + BitVec.ofNat 64 i = c.R + BitVec.ofNat 64 (12 + i) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]
    rw [e]
    exact keep_byte H M.toOpEnd rfl (by omega) fun q hq ↦ by
      simp only [show rowsOff 3 = 1248 by decide, errBytes, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;>
        omega

/-- **`bump(a2)`'s precondition from `BumpsPre`**, `Mid`'s witnesses. -/
theorem bpre_of (H : OpPre c) (M : BumpsPre c a2 a3 s m) :
    ∃ σ h tb, (rc c s m σ h tb).BPre a2 := by
  obtain ⟨σ, h, tb, hs, hr, hon, hfr, hlk, hoff⟩ := M.step
  refine ⟨σ, h, tb, ⟨⟨⟨M.toOpEnd, hr, hon, hfr, hlk, hoff, M.own, H.ownPaged,
    M.align, M.segW, M.pendW, M.fixW, pc_word H M.toMid⟩, H, hs, M.entry⟩, M.a2Lt,
    fun k ↦ by have := M.fit k; show (s.slot k).1.count + 1 < _; omega,
    by rw [M.nbump]; decide⟩⟩

variable {E : RunCfg} {k : Nat} {r : RC}

/-- The entry's ghosts: the word at `32(%rsp)` in ghost 34, `a3` in ghost 38, `a2` in the others
from `18` on that `Gh` leaves. -/
abbrev gEnt (r : RC) (a2 : Nat) (W : BitVec 64) (a3 : Nat) : Nat → BitVec 64 :=
  r.gE fun j ↦ if j = 34 then W else if j = 38 then BitVec.ofNat 64 a3 else BitVec.ofNat 64 a2

/-- **The entry's environment is well formed.** -/
theorem entry_wf (P : r.Pre) {g : Nat → BitVec 64} (hg : r.Gh g) {d : MachineData}
    (hmF : Mapped d.dmem (r.c.R - 8#64) 2808) (hmS : Mapped d.dmem r.c.sa 272)
    (hmG : Mapped d.dmem (gotAddr "malloc") 8) {A : Cut2} (hrs : A.rs = rs0 ++ []) :
    (A.envAt k g d).WFRo := by
  have hreg := regions_gh (k := k) (B := A) (more := []) hrs hg (d := d)
  obtain ⟨-, hgnw, hFG, hSG, -⟩ := got_facts P.toLoc
  have hFS : Apart (r.c.R - 8#64) 2808 r.c.sa 272 := P.fr.seg _ List.mem_cons_self
  refine Env.wf_of_ro (by
    rw [hreg]
    exact ⟨⟨hmF, P.fr.noWrap⟩, ⟨hmS, P.on.held.disj.1 _ List.mem_cons_self⟩, ⟨hmG, hgnw⟩,
      trivial⟩) ?_
  intro i j b b' n n' _ hne h1 h2
  rw [hreg] at h1 h2
  have hi : i < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hj : j < 3 := (List.getElem?_eq_some_iff.mp h2).1
  interval_cases i <;> interval_cases j <;>
    simp only [List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne | exact hFS | exact hFS.symm | exact hFG | exact hFG.symm
    | exact hSG | exact hSG.symm

/-- **The entry's state matches the cut `entry`**: R12 `a2`, R14 `a2 + 1`, the word `W` at
`32(%rsp)`, `a3` at `24(%rsp)` and `48(%rsp)`. -/
theorem entry_match (P : r.Pre) {W : BitVec 64}
    (hW : WordAt r.m.dmem (r.c.R + 32#64) 8 W.toNat)
    (a3W : WordAt r.m.dmem (r.c.R + 24#64) 8 a3) (a3W48 : WordAt r.m.dmem (r.c.R + 48#64) 8 a3)
    (hr12 : reg r.m .r12 = BitVec.ofNat 64 a2) (hr14 : reg r.m .r14 = BitVec.ofNat 64 (a2 + 1)) :
    Match (entry.envAt k (gEnt r a2 W a3) r.m) entry.S r.m := by
  have hg := gE_gh P.toLoc (fun j ↦ if j = 34 then W else if j = 38 then BitVec.ofNat 64 a3
    else BitVec.ofNat 64 a2)
  have hfx : Fixed r.m 8 (gEnt r a2 W a3) := gE_fixed _
  obtain ⟨b0, b1, b2⟩ := base_gh (k := k) (B := entry) (more := []) rfl hg (d := r.m)
  obtain ⟨hgw, -⟩ := got_facts P.toLoc
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [entry, RowKit.entryOf, RowKit.mkCut, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · show rspOf r.m = (entry.envAt k _ r.m).base 0 + BitVec.ofInt 64 8
      rw [b0, P.mid.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · exact hr12
    · show reg r.m .r14 = BinOp.apply .add .W64 (BitVec.ofNat 64 a2) (BitVec.ofNat 64 1)
      rw [add1_64]; exact hr14
    · exact (hfx.regs .r15).symm
  · simp only [entry, RowKit.entryOf, RowKit.mkCut, RowKit.baseWords, w1, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hw
    change r.m.dmem.get? ((entry.envAt k _ r.m).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k _ r.m)) i)
    rcases hw with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact P.segW)) ?_ i hi
      show ((entry.envAt k _ r.m).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW P.pendW) ?_ i hi
      show ((entry.envAt k _ r.m).base 1 + BitVec.ofInt 64 48).toNat = _
      rw [b1]; rfl
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW P.fixW) ?_ i hi
      show ((entry.envAt k _ r.m).base 1 + BitVec.ofInt 64 24).toNat = _
      rw [b1]; rfl
    · rw [b2]
      exact known_of_wordAt (off := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hgw) rfl i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW P.pcW)
        (by show (gEnt r a2 W a3 33).toNat = _; rw [show gEnt r a2 W a3 33 = _ from hg.pc]
            exact toNat_ofNat_of_wordAt P.pcW (by decide)) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW hW) rfl i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW a3W)
        (by show (BitVec.ofNat 64 a3).toNat = _; exact toNat_ofNat_of_wordAt a3W le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW a3W48)
        (by show (BitVec.ofNat 64 a3).toNat = _; exact toNat_ofNat_of_wordAt a3W48 le_rfl) i hi
  · simp only [entry, RowKit.entryOf, RowKit.mkCut, List.mem_singleton] at hp
    subst hp
    exact b2

/-- **The entry is at the cut `entry`.** -/
theorem entry_at (B : r.BPre a2) {W : BitVec 64}
    (hW : WordAt r.m.dmem (r.c.R + 32#64) 8 W.toNat)
    (a3W : WordAt r.m.dmem (r.c.R + 24#64) 8 a3) (a3W48 : WordAt r.m.dmem (r.c.R + 48#64) 8 a3)
    (hr12 : reg r.m .r12 = BitVec.ofNat 64 a2) (hr14 : reg r.m .r14 = BitVec.ofNat 64 (a2 + 1)) :
    r.At k entry (r.qE a2) (gEnt r a2 W a3) ⟨r.m, Host.addrOf (k + 8317)⟩ where
  pc := rfl
  fixed := gE_fixed _
  wf := entry_wf B.pre (gE_gh B.pre _) B.pre.fr.mapped
    (B.pre.on.held.mapped _ List.mem_cons_self) (got_facts B.pre).1.1 rfl
  m := entry_match B.pre hW a3W a3W48 hr12 hr14
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer i b n hr _ := by
    have hreg := regions_gh (k := k) (B := entry) (more := []) rfl
      (gE_gh B.pre.toLoc (fun j ↦ if j = 34 then W else if j = 38 then BitVec.ofNat 64 a3
      else BitVec.ofNat 64 a2)) (d := r.m)
    have hr' : (entry.envAt k (gEnt r a2 W a3) r.m).regions[i]? = some (b, n) := hr
    rw [hreg] at hr'
    have hi3 : i < 3 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases i <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq, Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame B.pre
    · exact out_seg B.pre
    · exact (got_facts B.pre).2.2.2.2
  born i hi := by simp [entry, RowKit.entryOf, RowKit.mkCut] at hi
  p := ⟨gE_gh B.pre _, B.pre.mid.df, rfl, r.σ, r.h, r.tb, B.pre.seg, trivial⟩

/-! ## `bump(a2)` -/

/-- Ghosts 34 and 38: the word at `32(%rsp)` and `a3`. -/
abbrev G (W : BitVec 64) (a3 : Nat) (g : Nat → BitVec 64) : Prop :=
  g 34 = W ∧ g 38 = BitVec.ofNat 64 a3

/-- The goal of `bump(a2)`'s run: its end, ghosts 34 and 38 kept, or a stop entry. -/
abbrev TagGoal (E : RunCfg) (k : Nat) (r : RC) (a2 : Nat) (W : BitVec 64) (a3 : Nat) (st : MachineState) :
    Prop :=
  (∃ g', r.At k tag (r.qTag a2) g' st ∧ G W a3 g') ∨ E.Stp st

/-- Ghosts 34 and 38 across an edge whose `σ` keeps them. -/
theorem G_of {σ : List (Nat × Sym)} (h34 : σ.lookup 34 = none) (h38 : σ.lookup 38 = none)
    {env : Env} {W : BitVec 64} (hG : G W a3 env.vars) : G W a3 (gOf σ env) :=
  ⟨(gOf_keep h34).trans hG.1, (gOf_keep h38).trans hG.2⟩

/-- **From the overlay cell to `bump(a2)`'s end**: the overlay cell's count, the pending count
pushed. -/
theorem over_tag (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (B : r.BPre a2) (hp : Placed code k)
    (hG : GrowOneE E Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {W : BitVec 64}
    (hlow : Sym.low .W32 W = BitVec.ofNat 32 a2) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k overRet (r.qOver a2) g st) (hg : G W a3 g) :
    Eventually E.tr (TagGoal E k r a2 W a3) st := by
  obtain ⟨cg, cw, cc, ch, crd, crs⟩ := ok_overGrow
  obtain ⟨mo0, mo1⟩ := mem_over
  obtain ⟨ms1, ms2, ms3, ms4⟩ := mem_pendS
  obtain ⟨-, -, -, rO, rP, rS, -⟩ := rsp_bump
  have pend : ∀ g1 st1, r.At k pendCut (r.qPend a2) g1 st1 → G W a3 g1 →
      Eventually E.tr (TagGoal E k r a2 W a3) st1 := by
    intro g1 st1 hP hg1
    refine At2.walkE hR hp hP (hP.cut0 hR hI rfl RowKit.ro2_mkCut) wPend ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    set g2 := gOf σPendS (pendCut.envAt k g1 st1.data) with hg2d
    have hS : r.At k pendStore (r.qPendS a2) g2 st2 :=
      RowKit.RC.pend_store B rP hP hm hpc ok_pendStore
    have hg2 : G W a3 g2 := G_of (by decide) (by decide) (env := pendCut.envAt k g1 st1.data) hg1
    have hx2 : Sym.low .W32 (a2wS.eval (pendStore.envAt k g2 st2.data)) = BitVec.ofNat 32 a2 := by
      show Sym.low .W32 (g2 34) = _
      rw [hg2.1]
      exact hlow
    refine At2.walkE hR hp hS (hS.cut_pendS hR hI) wPendS ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
    obtain ⟨hm, -, hpc⟩ := hl
    exact .done _ (.inl ⟨_, RowKit.RC.pend_tag_of B rS hS hm hpc ok_pendTag ms1 ms2 ms3 hx2 ms4,
      G_of (by decide) (by decide) (env := pendStore.envAt k g2 st2.data) hg2⟩)
  refine At2.walkE hR hp hA (hA.cut_over hR hI) wOver ⟨trivial, rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hl
    exact pend _ _ (RowKit.RC.over_pend B rO hA hm hc hpc ok_overPend mo0 (by decide))
      (G_of (σ := RowKit.σPend) (env := overRet.envAt k g st.data) (by decide) (by decide) hg)
  · obtain ⟨hm, hc, hpc⟩ := hl
    refine (RowKit.RC.over_grow hF hI B hG rO hA hm hc hpc cg cw cc ch crd crs mo1 (by decide)).bindR
      fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact pend _ _ h2 ⟨(gC_keep (by decide) (by decide)).trans hg.1,
        (gC_keep (by decide) (by decide)).trans hg.2⟩
    · exact .done _ (.inr h2)

/-- **From an own cell's page to `bump(a2)`'s end.** -/
theorem page_tag (hR : E.Ok) (hI : HIn E r.ctx) (B : r.BPre a2) (hp : Placed code k) {W : BitVec 64} {g : Nat → BitVec 64}
    {st : MachineState} (hA : r.At k pageCut (r.qPage a2) g st) (hg : G W a3 g) :
    Eventually E.tr (TagGoal E k r a2 W a3) st := by
  obtain ⟨-, rP, rC, -⟩ := rsp_bump
  obtain ⟨mc1, mc2, mc3⟩ := mem_cell
  refine At2.walkE hR hp hA (hA.cut_page hR hI) wPage ⟨trivial, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hC := RowKit.RC.page_cell B cellOff_ok rP hA hm hpc ok_pageCell
  have hg1 : G W a3 (gOf (RowKit.σCellOf cellOffS) (pageCut.envAt k g st.data)) :=
    G_of (by decide) (by decide) hg
  refine At2.walkE hR hp hC (hC.cut_cell hR hI) wCell ⟨trivial, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  exact .done _ (.inl ⟨_, RowKit.RC.cell_tag B rC hC hm hpc ok_cellTag mc1 mc2 mc3 (by decide),
    G_of (σ := RowKit.σCnt) (env := cellCut.envAt k _ st1.data) (by decide) (by decide)
      hg1⟩)

/-- **`bump(a2)`**: from the bumps' entry to its end, ghosts 34 and 38 kept, or a stop entry. -/
theorem to_tag (hR : E.Ok) (hF : E.Full) (hI : HIn E r.ctx) (B : r.BPre a2) (hp : Placed code k) (hO : OverE E r.c.rt r.c.S)
    (hG : GrowOneE E Arith.Reads.RC.pendGrowLabel 8 4 r.c.rt r.c.S) {W : BitVec 64}
    (hW : WordAt r.m.dmem (r.c.R + 32#64) 8 W.toNat) (hlow : Sym.low .W32 W = BitVec.ofNat 32 a2)
    (a3W : WordAt r.m.dmem (r.c.R + 24#64) 8 a3) (a3W48 : WordAt r.m.dmem (r.c.R + 48#64) 8 a3)
    (hr12 : reg r.m .r12 = BitVec.ofNat 64 a2) (hr14 : reg r.m .r14 = BitVec.ofNat 64 (a2 + 1)) :
    Eventually E.tr (TagGoal E k r a2 W a3) ⟨r.m, Host.addrOf (k + 8317)⟩ := by
  have P := B.pre
  have hA := entry_at (k := k) B hW a3W a3W48 hr12 hr14
  obtain ⟨hg, -, -, σc, hc, tbc, hS, -⟩ := hA.p
  set V := entry.envAt k (gEnt r a2 W a3) r.m with hV
  have hG0 : G W a3 (gEnt r a2 W a3) := ⟨rfl, rfl⟩
  have L : SegLoads V hc r.s r.c.pgt r.c.n := loads (more := []) rfl hg hS.step.held
  have hacl := B.c_lt
  -- The page past the table (the bounds panic) is dead: an own cell's page is one of the `n`.
  have hpo : ∀ t, r.s.own t = true → t < pageCells * r.c.n := B.pre.hf.ownPaged
  have h30 : V.vars 30 = BitVec.ofNat 64 a2 := rfl
  have hx : Sym.low .W32 ((Sym.var 34).eval V) = BitVec.ofNat 32 a2 := hlow
  obtain ⟨o1, o2, o3, o4⟩ := RowKit.own_evals_of (x := .var 34) L hx hacl
  have o5 := page_test L h30 hacl
  obtain ⟨ov0, ov1⟩ := ok_entryOver
  obtain ⟨u0, u1, u3⟩ := used_entry
  obtain ⟨rE, -⟩ := rsp_bump
  have over : ∀ {S}, overLeafOk entry overRet a2wS S = true → UsedW S → ∀ st1,
      Match V S st1.data → Stop.Ok V k st1 (.call overLabel 8355) → r.s.own a2 = false →
      Eventually E.tr (TagGoal E k r a2 W a3) st1 := by
    intro S hok hu st1 hm hpc hown
    simp only [overLeafOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hcall, hwl⟩, hcov⟩, hhb⟩, hrsp1⟩, hrdi⟩, hrsi⟩ := hok
    refine (RowKit.RC.entry_over_of hF hI B hO (A := entry) (D := dirty1) (io := 8355)
      (regs := [(.rax, .ptr 3 0)]) (ws := w1) (ret := 8366) rfl rE hA hm hpc hcall hwl hcov hhb
      hrsp1 hrdi hrsi hx hu hown).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact over_tag hR hF hI B hp hG hlow h2 ⟨(gC_keep (by decide) (by decide)).trans hG0.1,
        (gC_keep (by decide) (by decide)).trans hG0.2⟩
    · exact .done _ (.inr h2)
  have page : ∀ st1, Match V wEntry.S2 st1.data → st1.pc = Host.addrOf (k + pageCut.i) →
      r.s.own a2 = true → a2 / pageCells < r.c.n →
      Eventually E.tr (TagGoal E k r a2 W a3) st1 :=
    fun st1 hm hpc hown hpg ↦ page_tag hR hI B hp
      (RowKit.RC.entry_page B pageIdx_ok (A := entry) rfl rE hA hm hpc ok_entryPage u3 hown hpg)
      (G_of (σ := RowKit.σPageOf pageIdx) (env := V) (by decide) (by decide) hG0)
  refine At2.walkE hR hp hA (hA.cut0 hR hI rfl RowKit.ro2_mkCut) wEntry
    ⟨rfl, rfl, trivial, trivial, trivial, trivial, rfl, rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_,
      trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hl <;> change CondsOk V _ at hc <;>
    simp only [CondsOk, AllOf, o1, o2, o3, o4, o5, decide_eq_true_eq, decide_eq_false_iff_not,
      Bool.not_eq_false', Bool.not_eq_true', and_true, not_lt] at hc
  · exact over ov0 u0 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact over ov1 u1 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact absurd (ownPaged_page_lt hpo (t := a2) ((own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)
  · exact absurd (ownPaged_page_lt hpo (t := a2) ((own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)
  · exact over ov0 u0 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact over ov1 u1 st1 hm hpc (Bool.eq_false_iff.2 fun h ↦ by rw [own_iff] at h; omega)
  · exact absurd (ownPaged_page_lt hpo (t := a2) ((own_iff _ _).2 (by omega))) (by omega)
  · exact page st1 hm hpc ((own_iff _ _).2 (by omega)) (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.Deref.Bumps
