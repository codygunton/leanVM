module

public import ProverAsm.Commit.X64.Keep.PubFields
public import ProverAsm.Commit.X64.Keep.PubHeap
public import ProverAsm.Commit.X64.Keep.PubSegs
public import ProverAsm.Contract.Commit.MerklePublishAdmissible
import ProverAsm.Heavy

/-!
# A Merkle sink's job against `transform`'s arguments

- `Place.ArgsOk`: the arguments of `transform` are those of a window of the place.
- `win_rows`: the window's rows in blocks of the model's context.
- `pubJob_steps`: `SinkJob.Steps`, if the job's invariant holds of some memory.
- `pubRealized`: the trusted steps of the job on a window at the stack `2 ^ 64`. No call starts there, so they are facts of the model, and need nothing of the sink's code.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-- **The arguments `aT` of `transform` are those of the window `w` of the place**: its table, layer, rows and lanes, its sink, and the block size that `transform` chooses is the place's. -/
structure Place.ArgsOk [Kraken.Labels] (P : Place) (w : Nat) (aT : TransformArgs) : Prop where
  N : aT.N = P.N
  start : aT.start = P.rate
  numNtts : aT.numNtts = P.rw
  lane : aT.lane = P.lane
  sink : aT.sink = P.sink
  first : aT.firstRow = P.firstRow w
  rows : aT.windowRows = P.winRows
  block : aT.blockLog P.T = P.k

section
variable [Host] {rt : Runtime} {P : Place} {lanes : Nat} {cx : Ctx} {a : BitVec 64}

/-- The window `w`'s rows: its first row, and its number of blocks. -/
theorem win_rows (h : P.Ok) (hcx : P.CtxOk cx lanes) (w : Nat) :
    P.firstRow w = 2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1) * 2 ^ cx.sh.b ∧ P.winRows / 2 ^ cx.sh.b = 2 ^ (cx.sh.h - cx.sh.b - P.b) := by
  have hbb : cx.sh.b + P.b ≤ cx.sh.h := by rw [hcx.hb, hcx.hh]; exact h.kb
  have hwr : P.winRows = 2 ^ (cx.sh.h - cx.sh.b - P.b) * 2 ^ cx.sh.b := by
    show 2 ^ (P.N - P.b) = _
    rw [← hcx.hh, ← Nat.pow_add]; congr 1; omega
  refine ⟨?_, by rw [hwr, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]⟩
  show P.winRows * (w - 1) = _
  rw [hwr, Nat.mul_right_comm]

/-- **`SinkJob.Steps` for the published job**, if its invariant holds of some memory: the invariant puts the read-only
bytes off the words that the claims write. -/
theorem pubJob_steps (h : P.Ok) (hcx : P.CtxOk cx lanes) (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i))
    (hInv : ∃ d, (P.readJobP cx a).Inv d) : (P.readJobP cx a).Steps := by
  obtain ⟨d, hInv⟩ := hInv
  have hrw := h.rw0
  refine merkleJobP_steps h.layout h.free hfa (by rw [hcx.hh])
    (fun q hF hr ↦ merkleRead_not_hdrW hInv hr (.inr hF)) (fun f ↦ ?_) ?_
  · rw [hcx.hb, h.rowBytes]
    show 8 * ((List.range (2 ^ P.k * P.rw)).map _).length = 2 ^ P.k * (8 * P.rw)
    rw [List.length_map, List.length_range, Nat.mul_left_comm]
  · rw [h.rowBytes]; omega

/-- **The published job's trusted steps on the window `w` at the stack `2 ^ 64`**: the representation `P.readPRep`, and
the cut of the steps `pSteps` into blocks and segments. -/
theorem pubRealized (h : P.Ok) (hcx : P.CtxOk cx lanes) (a : BitVec 64) (w : Nat) :
    SinkStepsRealized Host.exe rt (2 ^ 64) P.sink (P.readJobP cx a) P.readJ P.readHeap P.T (2 ^ (cx.sh.h - cx.sh.b - P.b)) (P.firstRow w) cx.sh.b
      (blockRows P.N P.rate P.rw cx.sh.b P.lane) (fun _ ↦ []) []
      (pSteps cx P.hdr P.np P.uptr (2 ^ P.N) P.cut P.Arena (fun _ ↦ a) (2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1))) MerkleInst.l0
      (P.readPReady cx a w) (MerkleSame P.hdr P.Arena P.Free) :=
  sinkStepsRealized_model
    (bsteps := pBsteps cx P.hdr P.np P.uptr (2 ^ P.N) P.cut P.Arena (fun _ ↦ a) (2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1)))
    (Rep := P.readPRep cx w) (Bl := mBl (2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1)))
    (segs := pSegs cx P.hdr P.np P.uptr (2 ^ P.N) P.cut P.Arena (fun _ ↦ a) (2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1)))
    (readPRep_init h hcx a w)
    (fun M M' s hM hs ↦ readPRep_reads w M M' s hM (by rw [← jobByte_readHeap]; exact hs))
    (fun M s hM ↦ by rw [jobByte_readHeap]; exact readPRep_final w M s hM)
    (pSplit _ _ _ _ _ _ _ _ _) (mBl0 _) (pFlat _ _ _ _ _ _ _ _ _)

/-- `pubRealized` in the words of `transform`'s arguments `aT`. An instance then needs no unfolding of the place's numbers. -/
theorem pubRealized_args (h : P.Ok) (hcx : P.CtxOk cx lanes) {aT : TransformArgs} {w : Nat} (hA : P.ArgsOk w aT) (a : BitVec 64) :
    SinkStepsRealized Host.exe rt (2 ^ 64) aT.sink (P.readJobP cx a) P.readJ P.readHeap P.T (2 ^ (cx.sh.h - cx.sh.b - P.b)) aT.firstRow cx.sh.b
      (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane) (fun _ ↦ []) []
      (pSteps cx P.hdr P.np P.uptr (2 ^ P.N) P.cut P.Arena (fun _ ↦ a) (2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1))) MerkleInst.l0
      ((P.readJobP cx a).Ready aT.firstRow aT.windowRows cx.sh.b (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane)) (MerkleSame P.hdr P.Arena P.Free) := by
  have hr := pubRealized (rt := rt) h hcx a w
  rw [Place.readPReady] at hr
  rw [hA.N, hA.start, hA.numNtts, hA.sink, hA.first, hA.rows, hA.lane]
  exact hr

/-- **The published job's calls on the window are admissible** at the stack `2 ^ 64`, for arguments `aT` of `transform` at the window `w`: `hJ`, `hrt`, `hcell` and `hAF` place the builder, the job's bytes and the
flags at the call. -/
theorem pubAdmissible (h : P.Ok) (hcx : P.CtxOk cx lanes) (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, P.Arena (a + BitVec.ofNat 64 i)) {aT : TransformArgs} {w : Nat} (hA : P.ArgsOk w aT)
    (σ : RtState) (sc : Scratches) (cell : BitVec 64) (rs : List (BitVec 64 × Nat)) (hAF : ∀ q, P.Arena q → ¬ P.Free q)
    (hJ : ∀ q, P.keepJ q → ¬ InRegions rs q) (hrt : ∀ q, P.readJ q → OffRt σ P.T sc.tbs sc.off sc.lines q)
    (hcell : ∀ i < 8, ¬ MerkleInst.Hdr P.hdr (cell + BitVec.ofNat 64 i) ∧
      ¬ InBuilder P.np P.uptr (2 ^ P.N) P.cut (cell + BitVec.ofNat 64 i) ∧ ¬ P.Arena (cell + BitVec.ofNat 64 i)) :
    SinkAdmissible Host.exe rt (2 ^ 64) aT.sink (P.readJobP cx a) aT.firstRow cx.sh.b (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane) σ P.T sc cell
      (aT.blockEff (P.readJobP cx a) cx.sh.b) (MerkleSame P.hdr P.Arena P.Free)
      ((P.readJobP cx a).Ready aT.firstRow aT.windowRows cx.sh.b (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane))
      (P.readJobP cx a).Inv P.readJ P.readHeap (aT.claimReady (P.readJobP cx a) cx.sh.b) P.Free rs (aT.windowRows / 2 ^ cx.sh.b) := by
  obtain ⟨hfirst, hwt⟩ := win_rows h hcx w
  rw [← hA.first] at hfirst
  rw [← hA.rows] at hwt
  rw [hwt]
  exact merkleP_sinkAdmissible σ P.T sc cell aT cx.sh.b (2 ^ (cx.sh.h - cx.sh.b - P.b) * (w - 1)) (2 ^ (cx.sh.h - cx.sh.b - P.b)) P.blk
    (blockRows aT.N aT.start aT.numNtts cx.sh.b aT.lane) P.readJ P.readHeap rs h.layout h.free hAF hfa (by rw [hcx.hh]) rfl hfirst hwt (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _)
    (fun q hq ↦ ⟨readJ_of_keepJ (hq.elim Or.inr merkleJ_builder), hJ q (hq.elim Or.inr merkleJ_builder)⟩) hrt
    (fun e q hB _ ↦ ⟨_, readHeap_sub _ _ (mem_merkleHeap hB.1), hB.2⟩) hcell Host.exe rt (2 ^ 64) (fun _ ↦ []) []
    (fun _ _ hx ↦ absurd hx List.not_mem_nil) (fun _ hx ↦ absurd hx List.not_mem_nil) (pubRealized_args h hcx hA a)

end

end

#guard_axioms win_rows
#guard_axioms pubJob_steps
#guard_axioms pubRealized
#guard_axioms pubAdmissible

end ProverAsm.Commit.X64.Keep
