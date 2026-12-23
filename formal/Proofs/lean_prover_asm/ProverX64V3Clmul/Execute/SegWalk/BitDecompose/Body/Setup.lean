module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Walks
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: the head's frame

One iteration of the loop runs as a `put` piece (`PutKit`): its context `X` the handler's at the
head's machine `X.d.m0`, the cell `t = bb + j` and the word `wordOf (word_bit(w, j))`.

- `LoopAt`: the loop's state at the head (`j` in R13, `nbits`, `bb`, the value `w` in the frame);
- `gH`, `LGh`: the head's ghosts, the kit's (`PutKit.gE`) and the loop's (`50` to `55`);
- `head_at`: the head's machine is at the cut `head`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF gE regions_rs base_rs)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells wordOf wordBit)
open LeanVM.Parameters (E)

@[expose] public section

/-- The frame ranges an iteration writes: the value's copy at `192(%rsp)`, the value at `528`. -/
def fr : List (Nat × Nat) := [(192, 24), (528, 24)]

/-- **The loop at its head**, at the piece's entry `X.d.m0`: `j` in R13, `nbits` at `32(%rsp)`,
the bits' base `bb` at `1144`, the value `w`'s lanes at `48`, `56`, `24`; `j < nbits ≤ 192`, the
run below `MAX_CELLS`; the piece's cell `bb + j`, its word bit `j` of `w`. -/
structure LoopAt (X : PCtx) (nbits bb : Nat) (w : E) (j : Nat) : Prop where
  r13 : reg X.d.m0 .r13 = BitVec.ofNat 64 j
  segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat
  nbW : WordAt X.d.m0.dmem (X.d.R + 32#64) 8 nbits
  bbW : WordAt X.d.m0.dmem (X.d.R + 1144#64) 8 bb
  w0 : WordAt X.d.m0.dmem (X.d.R + 48#64) 8 w.c0.lane.toNat
  w1 : WordAt X.d.m0.dmem (X.d.R + 56#64) 8 w.c1.lane.toNat
  w2 : WordAt X.d.m0.dmem (X.d.R + 24#64) 8 w.c2.lane.toNat
  df : X.d.m0.df = false
  jlt : j < nbits
  nb : nbits ≤ 192
  bbLt : bb + nbits ≤ maxCells
  t : X.t = bb + j
  v : X.v = wordOf (wordBit w j)

/-- **The head's ghosts**: the kit's, and the loop's `j`, `nbits`, `bb` and `w`'s lanes. -/
def gH [Kraken.Labels] (X : PCtx) (nbits bb : Nat) (w : E) (j : Nat) (i : Nat) : BitVec 64 :=
  if i = 50 then BitVec.ofNat 64 j else if i = 51 then BitVec.ofNat 64 nbits
  else if i = 52 then BitVec.ofNat 64 bb else if i = 53 then w.c0.lane.toBitVec
  else if i = 54 then w.c1.lane.toBitVec else if i = 55 then w.c2.lane.toBitVec
  else gE X i

/-- **The loop's ghosts.** -/
structure LGh (nbits bb : Nat) (w : E) (j : Nat) (g : Nat → BitVec 64) : Prop where
  j : g 50 = BitVec.ofNat 64 j
  nbits : g 51 = BitVec.ofNat 64 nbits
  bb : g 52 = BitVec.ofNat 64 bb
  w0 : g 53 = w.c0.lane.toBitVec
  w1 : g 54 = w.c1.lane.toBitVec
  w2 : g 55 = w.c2.lane.toBitVec

/-- At the head and at `lane`: the kit's facts on the entry's machine, the loop's ghosts. -/
def PH [Kraken.Labels] (X : PCtx) (nbits bb : Nat) (w : E) (j : Nat) (g : Nat → BitVec 64)
    (m : MachineData) : Prop :=
  PF X fr X.d.s (fun _ ↦ True) g m ∧ LGh nbits bb w j g

end

public section

variable [Host] {k : Nat} {X : PCtx} {nbits bb : Nat} {w : E} {j : Nat}

theorem gH_gh (H : HFrame X.d) : Gh X (gH X nbits bb w j) :=
  (PutKit.gE_gh (X := X) H).of_eq fun i hi ↦ by
    simp only [PutKit.keptGh, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem gH_lgh : LGh nbits bb w j (gH X nbits bb w j) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem gH_fixed : Fixed X.d.m0 8 (gH X nbits bb w j) where
  regs r := by
    have : r.idx < 18 := by cases r <;> decide
    have h50 : r.idx ≠ 50 := by omega
    simp only [gH, show r.idx ≠ 50 by omega, show r.idx ≠ 51 by omega, show r.idx ≠ 52 by omega,
      show r.idx ≠ 53 by omega, show r.idx ≠ 54 by omega, show r.idx ≠ 55 by omega, ↓reduceIte]
    exact (PutKit.gE_fixed (X := X)).regs r
  ret := by simp [gH, gE, fixedG]
  base := by
    show gE X 17 + _ = _
    exact (PutKit.gE_fixed (X := X)).base

/-- **The head's state matches the cut `head`.** -/
theorem head_match (H : HFrame X.d) (L : LoopAt X nbits bb w j) :
    Match (head.envAt k (gH X nbits bb w j) X.d.m0) head.S X.d.m0 := by
  have hg : Gh X (gH X nbits bb w j) := gH_gh H
  have hl : LGh nbits bb w j (gH X nbits bb w j) := gH_lgh
  have hS := H.on.held.full
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := head) (rest := []) rfl (g := gH X nbits bb w j)
    (d := X.d.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  have hj : j < 2 ^ 64 := by have := L.jlt; have := L.nb; omega
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
  · simp only [head, mkCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show rspOf X.d.m0 = (head.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show X.d.m0.regs.get64 .r13 = gH X nbits bb w j 50
      rw [hl.j]
      exact L.r13
    · exact ((gH_fixed (X := X) (nbits := nbits) (bb := bb) (w := w) (j := j)).regs .r15).symm
  · simp only [head, mkCut, frameWords, segWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    change X.d.m0.dmem.get? ((head.envAt k _ X.d.m0).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (Sym.byteOf (w'.v.eval (head.envAt k _ X.d.m0)) i)
    rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.segW)) ?_ i hi
      show ((head.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.nbW)
        (by show (gH X nbits bb w j 51).toNat = _; rw [hl.nbits]
            exact toNat_ofNat_of_wordAt L.nbW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.bbW)
        (by show (gH X nbits bb w j 52).toNat = _; rw [hl.bb]
            exact toNat_ofNat_of_wordAt L.bbW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.w0)
        (by show (gH X nbits bb w j 53).toNat = _; rw [hl.w0]; rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.w1)
        (by show (gH X nbits bb w j 54).toNat = _; rw [hl.w1]; rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.w2)
        (by show (gH X nbits bb w j 55).toNat = _; rw [hl.w2]; rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.used
        (by show (gH X nbits bb w j 44).toNat = _; rw [hg.used]
            exact toNat_ofNat_of_wordAt hS.seg.used le_rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.1
        (by show (gH X nbits bb w j 40).toNat = _; rw [hg.own0]
            exact toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.1
        (by show (gH X nbits bb w j 41).toNat = _; rw [hg.own1]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.1
        (by show (gH X nbits bb w j 42).toNat = _; rw [hg.own2]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.2
        (by show (gH X nbits bb w j 43).toNat = _; rw [hg.own3]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.1
        (by show (gH X nbits bb w j 45).toNat = _; rw [hg.pgt]) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.2
        (by show (gH X nbits bb w j 46).toNat = _; rw [hg.n]
            exact toNat_ofNat_of_wordAt hS.pages.2 le_rfl) i hi
  · exact PutKit.bounds_ok H.align b0 (os := [56, 200]) (by decide) p hp

/-- **The head's machine is at the cut `head`.** -/
theorem head_at (H : HFrame X.d) (L : LoopAt X nbits bb w j) :
    At2 k X.d.m0 8 (Out X.d) NoH head (PH X nbits bb w j) (gH X nbits bb w j)
      ⟨X.d.m0, Host.addrOf (k + 2953)⟩ where
  pc := rfl
  fixed := gH_fixed
  wf := PutKit.wf_rs H rfl (gH_gh H) H.frame.mapped (H.on.held.mapped _ List.mem_cons_self)
  m := head_match H L
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := head) (rest := []) rfl (g := gH X nbits bb w j)
      (d := X.d.m0)
    have hg : Gh X (gH X nbits bb w j) := gH_gh H
    rw [hg.base, hg.sa] at hreg
    have hr' : (head.envAt k (gH X nbits bb w j) X.d.m0).regions[r]? = some (b, n) := hr
    rw [hreg] at hr'
    have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H
    · exact out_seg H
  born r hr := by cases hr
  p := ⟨⟨gH_gh H, L.df, PutKit.stepped_refl H⟩, gH_lgh⟩

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
