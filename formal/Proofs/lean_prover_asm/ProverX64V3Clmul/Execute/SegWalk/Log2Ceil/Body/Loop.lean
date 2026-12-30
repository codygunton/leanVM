module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body.Obs
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Model
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Err
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Eval
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), the read loop as a whole

The read loop `word |= (get(b + j) ≠ 0) << j` for `j < nbits`, from its head `.LBB520_203` (1253) at
`j = 0` to the word's end `.LBB520_187` (1106), over the handler's context `c` (`log2Word`):

- `HeadAt`: at the head after `j` reads: RSP `R`, RBX `j`, R13 and R14 the word's halves, R15 the
  entry's, `nbits` and `b` in the frame, the frame outside the handler's writes (`fw`) the entry's,
  the machine stepped from the handler's entry to `log2Word s1 b j`'s (`ReadStep`);
- `EndAt`: at the word's end, the same after `nbits` reads;
- `iter_head`: one iteration, its observe a piece over the head's context (`HCtx.at`): the head at
  `j + 1` or, after the last read, the word's end;
- `loop_run`: the loop.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF gE ExOk regions_rs base_rs Stepped AtP
  LPre frIn_of stepped_trans stepped_keep cut_rsp)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (sl so OD OW observe_fst)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (same_of_nil)
open ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body (cell_eval)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells wordOf)

@[expose] public section

/-- **The loop's ghosts**: `j`, `nbits`, the bits' base `b`, the word's halves. -/
def loopEx (nbits b w j : Nat) : List (Nat × BitVec 64) :=
  [(50, BitVec.ofNat 64 j), (51, BitVec.ofNat 64 nbits), (52, BitVec.ofNat 64 b),
    (53, BitVec.ofNat 64 (w % 2 ^ 64)), (54, BitVec.ofNat 64 (w / 2 ^ 64))]

/-- **After `j` reads**: the machine stepped from the handler's entry `c.m0` to `m`, to
`log2Word s1 b j`'s, its writes the handler's (`c.W`). -/
def ReadStep [Kraken.Labels] (c : HCtx) (s1 : SegMem GPow) (b j : Nat) (m : MachineData) : Prop :=
  ∃ σ' h' tb', SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ' h'
    (log2Word s1 b j).2 tb' c.m0 m

/-- **The loop's state after `j` reads**, at `st`: RSP `R`, the word's halves in R13 and R14, R15
kept, the segment, `nbits` and `b` in the frame, the frame outside `fw` the entry's, the machine
`log2Word s1 b j`'s. -/
structure LoopSt [Host] (k : Nat) (c : HCtx) (s1 : SegMem GPow) (b nbits j : Nat)
    (st : MachineState) : Prop where
  rsp : rspOf st.data = c.R
  df : st.data.df = false
  r13 : reg st.data .r13 = BitVec.ofNat 64 ((log2Word s1 b j).1 % 2 ^ 64)
  r14 : reg st.data .r14 = BitVec.ofNat 64 ((log2Word s1 b j).1 / 2 ^ 64)
  r15 : reg st.data .r15 = reg c.m0 .r15
  segW : WordAt st.data.dmem c.R 8 c.sa.toNat
  nbW : WordAt st.data.dmem (c.R + 24#64) 8 nbits
  bW : WordAt st.data.dmem (c.R + 48#64) 8 b
  keep : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
    st.data.dmem.get? p = c.m0.dmem.get? p
  step : ReadStep c s1 b j st.data

/-- **At the loop's head after `j` reads**: RBX `j`. -/
structure HeadAt [Host] (k : Nat) (c : HCtx) (s1 : SegMem GPow) (b nbits j : Nat)
    (st : MachineState) : Prop extends LoopSt k c s1 b nbits j st where
  pc : st.pc = Host.addrOf (k + 1253)
  rbx : reg st.data .rbx = BitVec.ofNat 64 j

/-- **At the word's end**, after `nbits` reads. -/
structure EndAt [Host] (k : Nat) (c : HCtx) (s1 : SegMem GPow) (b nbits : Nat)
    (st : MachineState) : Prop extends LoopSt k c s1 b nbits nbits st where
  pc : st.pc = Host.addrOf (k + 1106)

/-- **The loop at its head**, at the piece's entry `X.d.m0`: `j` in RBX, the word's halves in R13
and R14, `nbits` at `24(%rsp)`, `b` at `48`; `j < nbits ≤ 128`, the word below `2^128`, the run
below `MAX_CELLS`; the piece's cell `b + j`, no word, its own ghosts the loop's. -/
structure LoopAt (X : PCtx) (nbits b w j : Nat) : Prop where
  rbx : reg X.d.m0 .rbx = BitVec.ofNat 64 j
  r13 : reg X.d.m0 .r13 = BitVec.ofNat 64 (w % 2 ^ 64)
  r14 : reg X.d.m0 .r14 = BitVec.ofNat 64 (w / 2 ^ 64)
  segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat
  nbW : WordAt X.d.m0.dmem (X.d.R + 24#64) 8 nbits
  bW : WordAt X.d.m0.dmem (X.d.R + 48#64) 8 b
  wlt : w < 2 ^ 128
  df : X.d.m0.df = false
  jlt : j < nbits
  nb : nbits ≤ 128
  bLt : b + nbits ≤ maxCells
  t : X.t = b + j
  v : X.v = wordOf 0
  ex : X.ex = loopEx nbits b w j

/-- **The loop's ghosts** among a cut's. -/
structure LGh (nbits b w j : Nat) (g : Nat → BitVec 64) : Prop where
  j : g 50 = BitVec.ofNat 64 j
  nbits : g 51 = BitVec.ofNat 64 nbits
  b : g 52 = BitVec.ofNat 64 b
  w0 : g 53 = BitVec.ofNat 64 (w % 2 ^ 64)
  w1 : g 54 = BitVec.ofNat 64 (w / 2 ^ 64)

/-- At the head: the kit's facts on the entry's machine. -/
def PH [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X fr X.d.s fun _ ↦ True

end

public section

/-! ## The model -/

/-- The reads keep the machine's own ranges and rows. -/
theorem log2Word_keeps (s : SegMem GPow) (b j : Nat) : Arith.Back.Keeps s (log2Word s b j).2 := by
  induction j with
  | zero => exact Arith.Back.Keeps.refl s
  | succ j ih =>
    rw [log2Word_succ]
    exact ih.trans (Arith.Back.keeps_observe _ _)

/-- The reads keep the segment's ranges. -/
theorem log2Word_ranges (s : SegMem GPow) (b j : Nat) : SegMem.SameRanges s (log2Word s b j).2 := by
  induction j with
  | zero => exact .refl s
  | succ j ih =>
    rw [log2Word_succ]
    exact ih.trans (SegMem.observe_ranges _ _)

/-- After `j` reads the word is below `2^j`. -/
theorem log2Word_lt (s : SegMem GPow) (b j : Nat) : (log2Word s b j).1 < 2 ^ j := by
  induction j with
  | zero => exact Nat.zero_lt_one
  | succ j ih =>
    rw [log2Word_succ]
    split
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Nat.one_shiftLeft, pow_succ]
      refine lt_of_lt_of_le (Nat.or_lt_two_pow (n := j + 1) ?_ ?_) (by rw [pow_succ])
      · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by omega))
      · exact Nat.pow_lt_pow_right (by decide) (by omega)

/-! ## The word's bit -/

variable [Kraken.Labels] (env : Env)

/-- **`1 << j`'s words** as the code computes them, `j < 128`. -/
theorem bit_eval {j : Nat} (hj : j < 128) (h : env.vars 50 = BitVec.ofNat 64 j) :
    loB.eval env = BitVec.ofNat 64 ((1 <<< j) % 2 ^ 64) ∧
    hiB.eval env = BitVec.ofNat 64 ((1 <<< j) / 2 ^ 64) := by
  simp only [loB, hiB, c64, Sym.eval, SBool.eval, h, BinOp.apply, CmpOp.apply, TernOp.apply,
    UnOp.apply]
  clear h
  obtain ⟨i, rfl⟩ : ∃ i : Fin 128, i.val = j := ⟨⟨j, hj⟩, rfl⟩
  clear hj
  revert i
  decide +kernel

omit [Kraken.Labels] in
theorem or_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]

/-- **The word's new halves**: bit `j` set unless the cell's word is zero (`z`). -/
theorem word_eval {j w : Nat} {z : Bool} (hj : j < 128) (hw : w < 2 ^ 128)
    (h50 : env.vars 50 = BitVec.ofNat 64 j) (h53 : env.vars 53 = BitVec.ofNat 64 (w % 2 ^ 64))
    (h54 : env.vars 54 = BitVec.ofNat 64 (w / 2 ^ 64)) (hz : zT.eval env = z) :
    r13S.eval env = BitVec.ofNat 64 ((if z then w else w ||| 1 <<< j) % 2 ^ 64) ∧
    r14S.eval env = BitVec.ofNat 64 ((if z then w else w ||| 1 <<< j) / 2 ^ 64) := by
  obtain ⟨hl, hh⟩ := bit_eval env hj h50
  have hlo : w % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have hhi : w / 2 ^ 64 < 2 ^ 64 := by omega
  have hb : 1 <<< j < 2 ^ 128 := by
    rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) hj
  simp only [r13S, r14S, Sym.eval, BinOp.apply, low_W64, ext_W64, h53, h54, hz]
  cases z
  · simp only [Bool.false_eq_true, ↓reduceIte, hl, hh]
    rw [or_ofNat hlo (Nat.mod_lt _ (by decide)), or_ofNat hhi (by omega)]
    exact ⟨congrArg _ Nat.or_mod_two_pow.symm, congrArg _ Nat.or_div_two_pow.symm⟩
  · simp

/-- **The zero test of the cell's word** (ghosts `24`, `25`, `26` its lanes). -/
theorem zT_eval {v : LeanVM.Parameters.E} (h24 : env.vars 24 = v.c0.lane.toBitVec)
    (h25 : env.vars 25 = v.c1.lane.toBitVec) (h26 : env.vars 26 = v.c2.lane.toBitVec) :
    zT.eval env = decide (v = 0) := by
  simp only [zT, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, h24, h25, h26]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  refine Bool.eq_iff_iff.2 ?_
  rw [beq_iff_eq, decide_eq_true_iff, Arith.Back.Get.or3_eq_zero, Arith.Back.Get.E_zero_iff]

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx} {nbits b w j : Nat}

omit [Host] in
theorem LoopAt.exOk (L : LoopAt X nbits b w j) : ExOk X := by
  intro p hp
  rw [L.ex] at hp ⊢
  simp only [loopEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩

omit [Host] in
/-- **The loop's ghosts**, from the kit's. -/
theorem LoopAt.lgh (L : LoopAt X nbits b w j) {g : Nat → BitVec 64} (hg : Gh X g) :
    LGh nbits b w j g := by
  have e : ∀ p ∈ loopEx nbits b w j, g p.1 = p.2 := fun p hp ↦ hg.ex p (by rw [L.ex]; exact hp)
  have m : ∀ {p : Nat × BitVec 64} {l : List (Nat × BitVec 64)} (q : Nat × BitVec 64), p ∈ l →
      p ∈ q :: l := fun _ h ↦ List.mem_cons_of_mem _ h
  exact ⟨e _ List.mem_cons_self, e _ (m _ List.mem_cons_self), e _ (m _ (m _ List.mem_cons_self)),
    e _ (m _ (m _ (m _ List.mem_cons_self))), e _ (m _ (m _ (m _ (m _ List.mem_cons_self))))⟩

theorem LoopAt.lpre (H : HFrame X.d) (L : LoopAt X nbits b w j) : LPre X fr [] where
  toHFrame := H
  ex := L.exOk
  tlt := by
    have := L.bLt; have := L.jlt; rw [L.t]
    unfold maxCells at *; omega
  frIn := frIn_of H fr_ok
  osOk := by decide

/-- **The head's state matches the cut `head`.** -/
theorem head_match (H : HFrame X.d) (L : LoopAt X nbits b w j) :
    Match (head.envAt k (gE X) X.d.m0) head.S X.d.m0 := by
  have hg : Gh X (gE X) := PutKit.gE_gh H L.exOk
  have hl : LGh nbits b w j (gE X) := L.lgh hg
  have hS := H.on.held.full
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := head) (rest := []) rfl (g := gE X) (d := X.d.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [head, mkCut, loopRegs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show rspOf X.d.m0 = (head.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show X.d.m0.regs.get64 .rbx = gE X 50
      rw [hl.j]; exact L.rbx
    · show X.d.m0.regs.get64 .r13 = gE X 53
      rw [hl.w0]; exact L.r13
    · show X.d.m0.regs.get64 .r14 = gE X 54
      rw [hl.w1]; exact L.r14
    · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
  · simp only [head, mkCut, loopWords, segWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    change X.d.m0.dmem.get? ((head.envAt k _ X.d.m0).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (Sym.byteOf (w'.v.eval (head.envAt k _ X.d.m0)) i)
    rcases hw with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.segW)) ?_ i hi
      show ((head.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.nbW)
        (by show (gE X 51).toNat = _; rw [hl.nbits]
            exact toNat_ofNat_of_wordAt L.nbW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.bW)
        (by show (gE X 52).toNat = _; rw [hl.b]
            exact toNat_ofNat_of_wordAt L.bW le_rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.1
        (by show (gE X 40).toNat = _; rw [hg.own0]
            exact toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.1
        (by show (gE X 41).toNat = _; rw [hg.own1]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.1
        (by show (gE X 42).toNat = _; rw [hg.own2]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.2
        (by show (gE X 43).toNat = _; rw [hg.own3]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.1
        (by show (gE X 45).toNat = _; rw [hg.pgt]) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.2
        (by show (gE X 46).toNat = _; rw [hg.n]
            exact toNat_ofNat_of_wordAt hS.pages.2 le_rfl) i hi

/-- **The head's machine is at the cut `head`.** -/
theorem head_at (H : HFrame X.d) (L : LoopAt X nbits b w j) :
    At2 k X.d.m0 8 (Out X.d) NoH head (PH X) (gE X) ⟨X.d.m0, Host.addrOf (k + 1253)⟩ where
  pc := rfl
  fixed := PutKit.gE_fixed
  wf := PutKit.wf_rs H rfl (PutKit.gE_gh H L.exOk) H.frame.mapped
    (H.on.held.mapped _ List.mem_cons_self)
  m := head_match H L
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := head) (rest := []) rfl (g := gE X) (d := X.d.m0)
    have hg : Gh X (gE X) := PutKit.gE_gh H L.exOk
    rw [hg.base, hg.sa] at hreg
    have hr' : (head.envAt k (gE X) X.d.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H
    · exact out_seg H
  born r hr := by cases hr
  p := ⟨PutKit.gE_gh H L.exOk, L.df, PutKit.stepped_refl H⟩

/-- **To the own test**: the cell `b + j` in ghost 33. -/
theorem head_own (hp : On ρ k X.d) (H : LPre X fr []) (L : LoopAt X nbits b w j)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH head (PH X) g st) :
    Eventually ρ.tr (AtP k X own1 (PF X fr X.d.s fun _ ↦ True)) st := by
  have hg : Gh X g := hA.p.1
  have hl := L.lgh hg
  refine hp.walk hA (run_cut hp hA.p) wHead ⟨trivial, trivial⟩ ⟨fun st' hl' ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl'
  have hg' : Gh X (gOf σT (head.envAt k g st.data)) := by
    refine hg.of_eq (fun i _ ↦ ?_) H.ex
    by_cases h33 : i = 33
    · subst h33
      show cellT.eval _ = g 33
      rw [cell_eval hl.b hl.j, hg.t, L.t]
    · simp only [gOf, sv, σT, List.lookup, beq_eq_false_iff_ne.2 h33, Option.getD_none]
      rfl
  exact .done _ ⟨_, PutKit.frame_leaf H (A := head) (B := own1) (restA := []) rfl rfl hA
    (P' := PF X fr X.d.s fun _ ↦ True) id rfl (σ := σT) (lim := []) (p := 2) ok_headOwn.1
    (by rw [List.append_nil]; exact ok_headOwn.2) (fun q hq ↦ by cases hq) hg' hm hpc
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) id⟩

/-- The frame's bounds: `R` at least 8, the frame's 2800 bytes from it not wrapping. -/
theorem frame_num (H : HFrame X.d) : 8 ≤ X.d.R.toNat ∧ X.d.R.toNat + 2800 ≤ 2 ^ 64 := by
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  have hnw : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  unfold NoWrap at hnw
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at hnw
  omega

/-- **A frame byte outside the handler's writes is kept** at a cut over the frame and the segment
whose dirty ranges are the handler's (`ObsKit.DirtyIn`). -/
theorem keep_at {B : Cut2} (H : HFrame X.d) (hrs : B.rs = PutKit.rs)
    (hD : ObsKit.DirtyIn B.dirty iterRs = true) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH B P g st)
    (hg : Gh X g) : ∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p →
      ¬ PutEach.frameW X.d iterRs p → st.data.dmem.get? p = X.d.m0.dmem.get? p := by
  have hreg := regions_rs (k := k) (B := B) (rest := []) (by rw [hrs, List.append_nil]) (g := g)
    (d := st.data)
  rw [hg.base, hg.sa] at hreg
  have hN := frame_num H
  have e8 : (X.d.R - 8#64).toNat = X.d.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  intro p hp hn
  refine hA.frame p fun h ↦ ?_
  rcases h with h | h | h | h
  · exact hn (ObsKit.dirty_fw H hD (by rw [hreg]; rfl) (by rw [hreg]; rfl) h hp)
  · exact h
  · have hpF : X.d.R.toNat - 8 ≤ p.toNat ∧ p.toNat < X.d.R.toNat - 8 + 2808 := by
      have := (ProverX64V3Clmul.Runtime.inRange_iff H.frame.noWrap).1 hp
      rw [show (frameReg X.d.R).1 = X.d.R - 8#64 from rfl, e8] at this
      exact this
    obtain ⟨i, hi, hpi⟩ := addr_of_range (b := X.d.R - 8#64) (n := 2808) (a := p)
      (by rw [e8]; omega) (by rw [e8]; omega)
    rw [hpi] at h
    exact out_frame H i hi h
  · have hm : (X.d.m0.dmem.get? p).isSome := mapped_byte H.frame.mapped hp
    unfold Unm at h
    rw [Option.isNone_iff_eq_none] at h
    rw [h] at hm
    cases hm

omit [Host] in
theorem obs_dirty : ObsKit.DirtyIn obs.dirty iterRs = true := by decide +kernel

/-- **After an iteration**, at `st`: RSP `R`, the direction flag clear, the observe done (a step
from the head), RBX `j + 1`, R13 and R14 the word's new halves, R15 kept, the frame kept outside
`fw`; at the head while `j + 1 < nbits`, else at the word's end. -/
def IterOut (k : Nat) (X : PCtx) (nbits w j : Nat) (st : MachineState) : Prop :=
  rspOf st.data = X.d.R ∧ st.data.df = false ∧
    Stepped X fr (so X) (fun _ ↦ True) st.data ∧
    reg st.data .rbx = BitVec.ofNat 64 (j + 1) ∧
    reg st.data .r13 = BitVec.ofNat 64
      ((if (X.d.s.observe X.t).1.word = 0 then w else w ||| 1 <<< j) % 2 ^ 64) ∧
    reg st.data .r14 = BitVec.ofNat 64
      ((if (X.d.s.observe X.t).1.word = 0 then w else w ||| 1 <<< j) / 2 ^ 64) ∧
    reg st.data .r15 = reg X.d.m0 .r15 ∧
    (∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ PutEach.frameW X.d iterRs p →
      st.data.dmem.get? p = X.d.m0.dmem.get? p) ∧
    ((j + 1 < nbits ∧ st.pc = Host.addrOf (k + 1253)) ∨
      (j + 1 = nbits ∧ st.pc = Host.addrOf (k + 1106)))

/-- **From the observe**: bit `j`, `j + 1`, to the head or the word's end (`IterOut`). -/
theorem obs_next (hp : On ρ k X.d) (H : LPre X fr []) (L : LoopAt X nbits b w j)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH obs (OD X fr) g st) :
    Eventually ρ.tr (IterOut k X nbits w j) st := by
  obtain ⟨⟨hg, hdf, hst⟩, hw⟩ := hA.p
  have hl := L.lgh hg
  have hj : j < 128 := by have := L.jlt; have := L.nb; omega
  have hkeep := keep_at H.toHFrame rfl obs_dirty hA hg
  obtain ⟨hnil, hrsp, hrbx, hr13, hr14, hr15⟩ := ok_O
  have hz : zT.eval (obs.envAt k g st.data) = decide ((X.d.s.observe X.t).1.word = 0) := by
    rw [observe_fst]; exact zT_eval _ hw.1 hw.2.1 hw.2.2
  obtain ⟨e13, e14⟩ := word_eval (obs.envAt k g st.data) hj L.wlt hl.j hl.w0 hl.w1 hz
  simp only [decide_eq_true_eq] at e13 e14
  have eC : endC.eval (obs.envAt k g st.data) = decide (nbits = j + 1) := by
    show CmpOp.apply .eq .W64 (g 51) (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1)) = _
    rw [hl.nbits, hl.j]
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [← BitVec.ofNat_add, Arith.Put.eq64 (by have := L.nb; omega) (by omega)]
  have leaf : ∀ st' : MachineState, Match (obs.envAt k g st.data) wObs.S0 st'.data →
      rspOf st'.data = X.d.R ∧ st'.data.df = false ∧
        Stepped X fr (so X) (fun _ ↦ True) st'.data ∧
        reg st'.data .rbx = BitVec.ofNat 64 (j + 1) ∧
        reg st'.data .r13 = BitVec.ofNat 64
          ((if (X.d.s.observe X.t).1.word = 0 then w else w ||| 1 <<< j) % 2 ^ 64) ∧
        reg st'.data .r14 = BitVec.ofNat 64
          ((if (X.d.s.observe X.t).1.word = 0 then w else w ||| 1 <<< j) / 2 ^ 64) ∧
        reg st'.data .r15 = reg X.d.m0 .r15 ∧
        (∀ p, InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p → ¬ PutEach.frameW X.d iterRs p →
          st'.data.dmem.get? p = X.d.m0.dmem.get? p) := by
    intro st' hm
    have hsame := same_of_nil hA.wf hm hnil
    refine ⟨?_, hm.df.trans hdf, stepped_keep H.toHFrame hst
      (cut_rsp (B := obs) (rest := []) rfl rfl hA hg) (hm.kept_ro hA.wf) hsame
      GetKit.so_seg_own fun _ h ↦ h, ?_, ?_, ?_, ?_, fun p hp hn ↦ (hsame p).trans (hkeep p hp hn)⟩
    · show st'.data.regs.get64 .rsp = _
      rw [hm.regs .rsp _ hrsp]
      show (obs.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = X.d.R
      rw [PutKit.base_rs (k := k) (B := obs) (rest := []) rfl (g := g) (d := st.data) |>.1, hg.base]
      exact BitVec.sub_add_cancel _ _
    · show st'.data.regs.get64 .rbx = _
      rw [hm.regs .rbx _ hrbx]
      show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
      rw [hl.j]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [← BitVec.ofNat_add]
    · show st'.data.regs.get64 .r13 = _
      rw [hm.regs .r13 _ hr13]; exact e13
    · show st'.data.regs.get64 .r14 = _
      rw [hm.regs .r14 _ hr14]; exact e14
    · show st'.data.regs.get64 .r15 = _
      rw [hm.regs .r15 _ hr15]
      exact hA.fixed.regs .r15
  refine hp.walk hA (run_cut hp hA.p) wObs ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩
  · have h : endC.eval (obs.envAt k g st.data) = true := hcd.1
    rw [eC] at h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := leaf st' hm
    exact .done _ ⟨a1, a2, a3, a4, a5, a6, a7, a8, .inr ⟨(of_decide_eq_true h).symm, hpc⟩⟩
  · have h : endC.eval (obs.envAt k g st.data) = false := hcd.1
    rw [eC] at h
    have hne : nbits ≠ j + 1 := of_decide_eq_false h
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := leaf st' hm
    exact .done _ ⟨a1, a2, a3, a4, a5, a6, a7, a8, .inl ⟨by have := L.jlt; omega, hpc⟩⟩

/-- **One iteration from the head**: the observe, then `IterOut`, or a stop entry. -/
theorem iter_run (hp : On ρ k X.d) (hO : OverE ρ X.d.rt X.d.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (H : HFrame X.d) (L : LoopAt X nbits b w j) :
    Eventually ρ.tr (fun st ↦ IterOut k X nbits w j st ∨ ρ.Stp st)
      ⟨X.d.m0, Host.addrOf (k + 1253)⟩ := by
  have HL := LoopAt.lpre H L
  refine (head_own hp HL L (head_at H L)).bindR fun _ ⟨_, hO1⟩ ↦ ?_
  refine (obs_done hp hO hG HL hO1).bindR fun _ h ↦ ?_
  rcases h with ⟨_, hD⟩ | h
  · exact (obs_next hp HL L hD).monoR fun _ h ↦ .inl h
  · exact .done _ (.inr h)

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {s1 : SegMem GPow} {b nbits j : Nat}

omit [Host] in
/-- An iteration's writes are the handler's. -/
theorem iter_fw {p : BitVec 64} (h : PutEach.frameW c iterRs p) : fw c p := by
  rcases h with h | ⟨r, hr, h⟩
  · exact .inl h
  · refine .inr ⟨r, ?_, h⟩
    simp only [iterRs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [fwRs]

omit [Host] in
/-- **A frame word below the iteration's writes is kept** by it. -/
theorem kept_word {R : BitVec 64} (hN : 8 ≤ R.toNat ∧ R.toNat + 2800 ≤ 2 ^ 64)
    {d d' : DataMem} {c' : HCtx} (hR : c'.R = R)
    (hk : ∀ p, InRange (frameReg R).1 (frameReg R).2 p → ¬ PutEach.frameW c' iterRs p →
      d'.get? p = d.get? p)
    {o m v : Nat} (hon : o + m ≤ 144) (hv : WordAt d (R + BitVec.ofNat 64 o) m v) :
    WordAt d' (R + BitVec.ofNat 64 o) m v := by
  subst hR
  refine WordAt.of_agree hv fun i hi ↦ ?_
  have eA : ∀ a, a < 2800 → (c'.R + BitVec.ofNat 64 a).toNat = c'.R.toNat + a := fun a ha ↦
    ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
  have e : (c'.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = c'.R.toNat + (o + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, eA _ (by omega)]
  have e8 : (c'.R - 8#64).toNat = c'.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
  refine hk _ ?_ ?_
  · show InRange (c'.R - 8#64) 2808 _
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e]
    omega
  · rintro (h | ⟨r, hr, h⟩)
    · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e8]; omega), e8, e] at h
      omega
    · simp only [iterRs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only at h <;>
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [eA _ (by omega)]; omega),
          eA _ (by omega), e] at h <;> omega

/-- **One iteration from the head**: to the head after `j + 1` reads, or after the last to the
word's end, or a stop entry. -/
theorem iter_head (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (H : PieceCore c) (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 (nbits + 1) 1) (hnb : nbits ≤ 128)
    (hbb : b + nbits ≤ maxCells) (hj : j < nbits) {st : MachineState}
    (hA : HeadAt k c s1 b nbits j st) :
    Eventually ρ.tr (fun st' ↦ (j + 1 < nbits ∧ HeadAt k c s1 b nbits (j + 1) st') ∨
      (j + 1 = nbits ∧ EndAt k c s1 b nbits st') ∨ ρ.Stp st') st := by
  obtain ⟨σ', h', tb', hs⟩ := hA.step
  have hown := hsr.1
  let X : PCtx := ⟨c.at σ' h' (log2Word s1 b j).2 tb' st.data, b + j, wordOf 0,
    loopEx nbits b (log2Word s1 b j).1 j⟩
  have HX : HFrame X.d := HFrame.at H.toHFrame hs hA.rsp hA.df ((log2Word_keeps s1 b j).own.trans hown)
  have hwlt : (log2Word s1 b j).1 < 2 ^ 128 :=
    lt_of_lt_of_le (log2Word_lt s1 b j) (Nat.pow_le_pow_right (by decide) (by omega))
  have L : LoopAt X nbits b (log2Word s1 b j).1 j :=
    { rbx := hA.rbx, r13 := hA.r13, r14 := hA.r14, segW := hA.segW, nbW := hA.nbW, bW := hA.bW,
      wlt := hwlt, df := hA.df, jlt := hj, nb := hnb, bLt := hbb, t := rfl, v := rfl, ex := rfl }
  have hst : st = ⟨st.data, Host.addrOf (k + 1253)⟩ := by rw [← hA.pc]
  have hN := frame_num (X := X) HX
  rw [hst]
  refine (iter_run (hp.at H.sites hs (hsr.trans (log2Word_ranges s1 b j))
    ((hr1.mono (show 1 + j ≤ nbits + 1 by omega) (Nat.le_refl 1)).uses (r := 1) (j := 0) (log2Word_uses s1 b j))) hO hG HX L).bindR fun st1 h ↦ ?_
  rcases h with hI | h
  · obtain ⟨hr', hdf', hstp, hrbx, hr13, hr14, hr15, hkeep, hcase⟩ := hI
    have hown' : (log2Word s1 b j).2.seg.own = c.s.seg.own :=
      (log2Word_keeps s1 b j).own.trans hown
    have hso : so X = (log2Word s1 b (j + 1)).2 := by rw [log2Word_succ]; rfl
    have hword : (if (X.d.s.observe X.t).1.word = 0 then (log2Word s1 b j).1
        else (log2Word s1 b j).1 ||| 1 <<< j) = (log2Word s1 b (j + 1)).1 := by
      rw [log2Word_succ]; rfl
    have hstep : ReadStep c s1 b (j + 1) st1.data := by
      have := stepped_trans H.toHFrame hown' hs hA.rsp X rfl (frIn_of HX fr_ok) hstp
      rwa [hso] at this
    have hk : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p →
        ¬ PutEach.frameW c iterRs p → st1.data.dmem.get? p = st.data.dmem.get? p := hkeep
    have hkeep' : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
        st1.data.dmem.get? p = c.m0.dmem.get? p := fun p hp hn ↦
      (hk p hp fun h ↦ hn (iter_fw h)).trans (hA.keep p hp hn)
    have hseg : WordAt st1.data.dmem c.R 8 c.sa.toNat := by
      have := kept_word hN (c' := c) rfl hk (o := 0) (m := 8) (by decide)
        (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hA.segW)
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have LS : LoopSt k c s1 b nbits (j + 1) st1 :=
      { rsp := hr', df := hdf', r13 := by rw [hr13, hword], r14 := by rw [hr14, hword],
        r15 := hr15.trans hA.r15, segW := hseg,
        nbW := kept_word hN (c' := c) rfl hk (o := 24) (by decide) hA.nbW,
        bW := kept_word hN (c' := c) rfl hk (o := 48) (by decide) hA.bW,
        keep := hkeep', step := hstep }
    rcases hcase with ⟨hlt, hpc⟩ | ⟨heq, hpc⟩
    · exact .done _ (.inl ⟨hlt, { LS with pc := hpc, rbx := hrbx }⟩)
    · subst heq
      exact .done _ (.inr (.inl ⟨rfl, { LS with pc := hpc }⟩))
  · exact .done _ (.inr (.inr h))

/-- **The read loop**, from its head at `j = 0`, `nbits > 0` reads: at the word's end, or a stop
entry. -/
theorem loop_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (H : PieceCore c) (hsr : SegMem.SameRanges c.s s1) (hr1 : Room ρ s1 (nbits + 1) 1) (hnb : nbits ≤ 128)
    (hbb : b + nbits ≤ maxCells) (hn0 : 0 < nbits) {st : MachineState}
    (h0 : HeadAt k c s1 b nbits 0 st) :
    Eventually ρ.tr (fun st' ↦ EndAt k c s1 b nbits st' ∨ ρ.Stp st') st :=
  PutEach.loop (n := nbits) (fun j st ↦ (j < nbits ∧ HeadAt k c s1 b nbits j st) ∨
      (j = nbits ∧ EndAt k c s1 b nbits st))
    (fun j hj st hP ↦ by
      rcases hP with ⟨-, hH⟩ | ⟨heq, -⟩
      · exact (iter_head hp hO hG H hsr hr1 hnb hbb hj hH).monoR fun st' h ↦ by
          rcases h with h | ⟨h1, h2⟩ | h
          · exact .inl (.inl h)
          · exact .inl (.inr ⟨h1, h2⟩)
          · exact .inr (.inr h)
      · omega)
    (fun st hP ↦ by
      rcases hP with ⟨hlt, -⟩ | ⟨-, hE⟩
      · omega
      · exact .done _ (.inl hE))
    (.inl ⟨hn0, h0⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body
