module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.EntryRun
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.PutWalks
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the unplaced write: an iteration's `put`

An iteration runs as a `put` piece (`PutKit`) over the handler's context at the head's machine
(`Xj`: the cell `base + j`, the word `outW j`, the loop's ghosts `j`, `base`, `written`):

- `head_at`: the head's machine is at the cut `head`;
- `head_next`: the head's walk: `j = 13` is infeasible; the cell past `2^28`, to `errCut` (7348,
  `ErrLeaf`); else `ensure`, to `ens` (`PutKit.ens_leaf`);
- `put_run`: from the head, `put(base + j, outW j)` done at `exit` (`run_ensK`), `ErrLeaf` or a
  stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx gE Gh PF PN PX AtP ExOk LPre)
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- The loop's ghosts: `j` (`50`), `base` (`51`), `written` (`52`). -/
def loopEx (j base written : Nat) : List (Nat × BitVec 64) :=
  [(50, BitVec.ofNat 64 j), (51, BitVec.ofNat 64 base), (52, BitVec.ofNat 64 written)]

/-- **An iteration's piece**: the handler's context `d` at the head's machine, the cell
`base + j`, the word `outW j`. -/
def Xj (d : HCtx) (o : KeccakState) (odd : Bool) (base written j : Nat) : PCtx :=
  ⟨d, base + j, outW o odd j, loopEx j base written⟩

/-- The frame ranges an iteration's `put` writes: the cell and its successor at `24(%rsp)`, the
word's lanes at `48`, `96`, the word at `1536`. -/
def fr : List (Nat × Nat) := [(24, 16), (48, 8), (96, 8), (1536, 24)]

/-- At the head: the kit's facts on the entry's machine. -/
def PH [Kraken.Labels] (X : PCtx) : (Nat → BitVec 64) → MachineData → Prop :=
  PF X fr X.d.s fun _ ↦ True

/-- **At the cell past `2^28`** (`.LBB520_1196`, 7348), the machine at `s`: `MidL`, RBX the
segment, the loop's words. -/
structure ErrLeaf [Host] (k : Nat) (c : OpCtx) (la : BitVec 64) (hk : VecHdr)
    (ks : Array KeccakState) (lanes : KeccakState) (s : SegMem GPow) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 7348)
  mid : MidL c la hk ks lanes s st.data
  rbx : reg st.data .rbx = c.sa

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx} {base written j : Nat}

omit [Host] in
theorem exOk (hex : X.ex = loopEx j base written) : ExOk X := by
  intro p hp
  rw [hex] at hp ⊢
  simp only [loopEx, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> exact ⟨by simp, rfl⟩

omit [Host] in
/-- **The loop's ghosts** among a cut's. -/
theorem loopGh (hex : X.ex = loopEx j base written) {g : Nat → BitVec 64} (hg : Gh X g) :
    g 50 = BitVec.ofNat 64 j ∧ g 51 = BitVec.ofNat 64 base ∧ g 52 = BitVec.ofNat 64 written :=
  ⟨hg.ex (50, BitVec.ofNat 64 j) (by rw [hex]; simp [loopEx]),
    hg.ex (51, BitVec.ofNat 64 base) (by rw [hex]; simp [loopEx]),
    hg.ex (52, BitVec.ofNat 64 written) (by rw [hex]; simp [loopEx])⟩

/-- **The head's machine matches the cut `head`.** -/
theorem head_match (H : HFrame X.d) (hex : X.ex = loopEx j base written) (hj : j < 13)
    (rbp : reg X.d.m0 .rbp = BitVec.ofNat 64 j)
    (r13 : reg X.d.m0 .r13 = X.d.R + BitVec.ofNat 64 (552 + 16 * j))
    (rcx : reg X.d.m0 .rcx = BitVec.ofNat 64 base) (rbx : reg X.d.m0 .rbx = X.d.sa)
    (segW : WordAt X.d.m0.dmem X.d.R 8 X.d.sa.toNat)
    (writtenW : WordAt X.d.m0.dmem (X.d.R + 64#64) 8 written)
    (baseW : WordAt X.d.m0.dmem (X.d.R + 112#64) 8 base) :
    Match (head.envAt k (gE X) X.d.m0) head.S X.d.m0 := by
  have hg : Gh X (gE X) := PutKit.gE_gh H (exOk hex)
  obtain ⟨h50, h51, h52⟩ := loopGh hex hg
  have hS := H.on.held.full
  obtain ⟨b0, b1⟩ := PutKit.base_rs (k := k) (B := head) (rest := []) rfl (g := gE X)
    (d := X.d.m0)
  rw [hg.base] at b0
  rw [hg.sa] at b1
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
  · simp only [head, mkCut, loopRegs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · show rspOf X.d.m0 = (head.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg X.d.m0 .rbp = gE X 50
      rw [h50]; exact rbp
    · show reg X.d.m0 .r13 = r13S.eval _
      simp only [r13S, eval_mkAdd64, eval_mkBin]
      rw [r13]
      show _ = (head.envAt k _ X.d.m0).base 0 + BitVec.ofInt 64 560 +
        BinOp.apply .mul .W64 (gE X 50) (BitVec.ofNat 64 16)
      rw [b0, h50, show BitVec.ofInt 64 560 = 552#64 + 8#64 from rfl]
      simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
      rw [BitVec.ofNat_add, BitVec.ofNat_mul]
      ring
    · show reg X.d.m0 .rcx = gE X 51
      rw [h51]; exact rcx
    · show reg X.d.m0 .rbx = (head.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0
      rw [b1, rbx, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · exact ((PutKit.gE_fixed (X := X)).regs .r15).symm
  · simp only [head, mkCut, loopWords, segWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    change X.d.m0.dmem.get? ((head.envAt k _ X.d.m0).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
      some (Sym.byteOf (w'.v.eval (head.envAt k _ X.d.m0)) i)
    rcases hw with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact segW)) ?_ i hi
      show ((head.envAt k _ X.d.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW writtenW)
        (by show (gE X 52).toNat = _; rw [h52]
            exact toNat_ofNat_of_wordAt writtenW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW baseW)
        (by show (gE X 51).toNat = _; rw [h51]
            exact toNat_ofNat_of_wordAt baseW le_rfl) i hi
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
  · simp only [head, mkCut, List.mem_singleton] at hp
    subst hp
    show (gE X 50).toNat < 13
    rw [h50, toNat_ofNat_lt (by omega)]
    exact hj

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced
