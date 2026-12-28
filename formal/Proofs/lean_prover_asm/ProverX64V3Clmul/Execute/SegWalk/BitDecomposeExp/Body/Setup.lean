module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body.Walks
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Glue
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `BitDecomposeExp` handler (x86-64), the loop: the head's frame

One iteration of the loop runs as a `put` piece (`PutKit`): its context `X` the handler's at the
head's machine `X.d.m0`, the cell `t = bb + j` and the word `wordOf ((n >> j) & 1)`, `n` the
logarithm `bounded_dlog` found.

- `LoopAt`: the loop's state at the head (`j` in RBP, `nbits`, `bb`, `n`'s lanes in the frame);
- `loopEx`, `LGh`: the loop's ghosts (`50` to `54`), the piece's own (`PCtx.ex`);
- `head_at`: the head's machine is at the cut `head`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF gE ExOk regions_rs base_rs)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells wordOf)
open LeanVM.Parameters (E)

@[expose] public section

/-- The frame range an iteration writes: the value at `192(%rsp)`. -/
def fr : List (Nat × Nat) := [(192, 24)]

/-- **The loop's ghosts**: `j`, `nbits`, the bits' base `bb`, `n`'s lanes. -/
def loopEx (nbits bb n j : Nat) : List (Nat × BitVec 64) :=
  [(50, BitVec.ofNat 64 j), (51, BitVec.ofNat 64 nbits), (52, BitVec.ofNat 64 bb),
    (53, BitVec.ofNat 64 n), (54, BitVec.ofNat 64 (n / 2 ^ 64))]

/-- **The loop at its head**, at the piece's entry `X.d.m0`: `j` in RBP, `nbits` at `32(%rsp)`,
the bits' base `bb` at `1136`, `n`'s lanes at `48` and `24`; `j < nbits < 81` (`hintWF`), `n` a
`u128`, the run below `MAX_CELLS`; the piece's cell `bb + j`, its word bit `j` of `n`, its own
ghosts the loop's. -/
structure LoopAt (X : PCtx) (nbits bb n j : Nat) : Prop where
  rbp : reg X.d.m0 .rbp = BitVec.ofNat 64 j
  segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat
  nbW : WordAt X.d.m0.dmem (X.d.R + 32#64) 8 nbits
  bbW : WordAt X.d.m0.dmem (X.d.R + 1136#64) 8 bb
  n0 : WordAt X.d.m0.dmem (X.d.R + 48#64) 8 (n % 2 ^ 64)
  n1 : WordAt X.d.m0.dmem (X.d.R + 24#64) 8 (n / 2 ^ 64)
  nlt : n < 2 ^ 128
  df : X.d.m0.df = false
  jlt : j < nbits
  nb : nbits < 81
  bbLt : bb + nbits ≤ maxCells
  t : X.t = bb + j
  v : X.v = wordOf (n >>> j &&& 1 : Nat)
  ex : X.ex = loopEx nbits bb n j

/-- **The loop's ghosts** among a cut's. -/
structure LGh (nbits bb n j : Nat) (g : Nat → BitVec 64) : Prop where
  j : g 50 = BitVec.ofNat 64 j
  nbits : g 51 = BitVec.ofNat 64 nbits
  bb : g 52 = BitVec.ofNat 64 bb
  n0 : g 53 = BitVec.ofNat 64 n
  n1 : g 54 = BitVec.ofNat 64 (n / 2 ^ 64)

/-- At the head: the kit's facts on the entry's machine. -/
def PH [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X fr X.d.s fun _ ↦ True

end

public section

variable [Host] {k : Nat} {X : PCtx} {nbits bb n j : Nat}

omit [Host] in
theorem LoopAt.exOk (L : LoopAt X nbits bb n j) : ExOk X := by
  intro p hp
  rw [L.ex] at hp ⊢
  simp only [loopEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩

omit [Host] in
/-- **The loop's ghosts**, from the kit's. -/
theorem LoopAt.lgh (L : LoopAt X nbits bb n j) {g : Nat → BitVec 64} (hg : Gh X g) :
    LGh nbits bb n j g := by
  have e : ∀ p ∈ loopEx nbits bb n j, g p.1 = p.2 := fun p hp ↦ hg.ex p (by rw [L.ex]; exact hp)
  have m : ∀ {p : Nat × BitVec 64} {l : List (Nat × BitVec 64)} (q : Nat × BitVec 64), p ∈ l →
      p ∈ q :: l := fun _ h ↦ List.mem_cons_of_mem _ h
  exact ⟨e _ List.mem_cons_self, e _ (m _ List.mem_cons_self), e _ (m _ (m _ List.mem_cons_self)),
    e _ (m _ (m _ (m _ List.mem_cons_self))), e _ (m _ (m _ (m _ (m _ List.mem_cons_self))))⟩

/-- **The head's state matches the cut `head`.** -/
theorem head_match (H : HFrame X.d) (L : LoopAt X nbits bb n j) :
    Match (head.envAt k (gE X) X.d.m0) head.S X.d.m0 := by
  have hg : Gh X (gE X) := PutKit.gE_gh H L.exOk
  have hl : LGh nbits bb n j (gE X) := L.lgh hg
  have hS := H.on.held.full
  obtain ⟨b0, b1⟩ := base_rs (k := k) (B := head) (rest := []) rfl (g := gE X)
    (d := X.d.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  have hj : j < 2 ^ 64 := by have := L.jlt; have := L.nb; omega
  have hn64 : ∀ x : Nat, (BitVec.ofNat 64 x).toNat = x % 2 ^ 64 := fun x ↦ BitVec.toNat_ofNat _ _
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
  · simp only [head, mkCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show rspOf X.d.m0 = (head.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show X.d.m0.regs.get64 .rbp = gE X 50
      rw [hl.j]
      exact L.rbp
    · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
  · simp only [head, mkCut, frameWords, segWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    change X.d.m0.dmem.get? ((head.envAt k _ X.d.m0).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (Sym.byteOf (w'.v.eval (head.envAt k _ X.d.m0)) i)
    rcases hw with (rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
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
      exact known_of_wordAt (FrameAddress.frameW L.bbW)
        (by show (gE X 52).toNat = _; rw [hl.bb]
            exact toNat_ofNat_of_wordAt L.bbW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.n0)
        (by show (gE X 53).toNat = _; rw [hl.n0]; exact hn64 n) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.n1)
        (by show (gE X 54).toNat = _; rw [hl.n1, hn64]
            exact Nat.mod_eq_of_lt (by have := L.nlt; omega)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.used
        (by show (gE X 44).toNat = _; rw [hg.used]
            exact toNat_ofNat_of_wordAt hS.seg.used le_rfl) i hi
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
  · cases hp

/-- **The head's machine is at the cut `head`.** -/
theorem head_at (H : HFrame X.d) (L : LoopAt X nbits bb n j) :
    At2 k X.d.m0 8 (Out X.d) NoH head (PH X) (gE X)
      ⟨X.d.m0, Host.addrOf (k + 3579)⟩ where
  pc := rfl
  fixed := PutKit.gE_fixed
  wf := PutKit.wf_rs H rfl (PutKit.gE_gh H L.exOk) H.frame.mapped (H.on.held.mapped _ List.mem_cons_self)
  m := head_match H L
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b n hr _ := by
    have hreg := regions_rs (k := k) (B := head) (rest := []) rfl (g := gE X)
      (d := X.d.m0)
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

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecomposeExp.Body
