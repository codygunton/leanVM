module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Head
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.RowsInv
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Claims
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Value
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Slices.Site
import ProverAsm.Heavy

/-!
# `open`'s dispatch of the slices: the job's memory at the head (x86-64)

- `SliceFile`: what the dispatch needs of the linked file besides the entry's facts;
- `sliceCtx`, `sliceEnv`: the job's data, and the environment of its tasks;
- `SliceSees`: a memory that has the bytes of the site as at the head, and what a claim reads in it;
- `SliceSees.jobIn`, `SliceSees.envOk`: the memory's conditions that `slices_claims` takes; `slice_model`: the environment is the model's.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.KeccakGkr.Stage (StepState)
open ProverX64V3Clmul.Mle.MleEval (bytesVal)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt used_shared)
open ProverX64V3Clmul.KeccakGkr.RowsSums (workerId)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (TaskEnv JobIn slotOf lits rodMasks)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **What the dispatch of the slices needs of the linked file**: no byte of it is one that the pool uses; `WORKER_ID` has no offset in its thread-local block; the closure's table does not wrap around. -/
structure SliceFile [Kraken.Labels] (c : OCall) : Prop where
  free : ImgFree c
  idx : WordAt c.m0.dmem (addrOf workerIdTlsIndexLabel + 8#64) 8 0
  vt : NoWrap (addrOf sliceK.vt) (vtableCall + 8)

/-- The bytes that a claim may read: of the frame, of the two tables, of what the call only reads. -/
abbrev sliceRd [Kraken.Labels] (c : OCall) (Q : TabPtrs) : BitVec 64 → Prop := RdAt sliceK c (Q.blocks c)

/-- **The job's data**, its claims with `S` bytes of stack, their stop at a refused allocation of the closure at `k1`. -/
def sliceCtx [Host] (c : OCall) (Q : TabPtrs) (sl : BitVec 64) (S k1 : Nat) : SlotSlices.Ctx where
  rt := c.rt
  S := S
  S' := c.rt.budget
  m0 := c.m0
  tb := 0
  w := 0
  start := 0
  stop := 0
  T := c.X.T
  slots := 64
  R := sliceRd c Q
  W _ := False
  data := c.of 624
  sv := c.of 88
  cl := c.of 328
  arr := sl
  p1 := c.of 704
  p2 := c.of 816
  p3 := c.of 808
  c2 := c.of 616
  cenv := c.of 256
  stp := ClaimNull (ProverX64V3Clmul.KeccakGkr.SlotSlices.sliceCalls k1)

/-- **The tasks' environment**, with the model's data. -/
def sliceEnv (c : OCall) (Q : TabPtrs) (rs : List E) : TaskEnv where
  cnt := 64
  n := c.n
  cl := c.col.size
  hl := 2 ^ (c.nv - 8)
  f40 := 768
  f48 := 32
  qc := c.of 808
  qn := c.of 800
  cp := c.colP
  fp := c.of 176
  nib := Q.nbP
  hv := c.of 400
  ha := Q.hiP
  cb i := ((c.col.getD (i / 8) 0).lane >>> (8 * (i % 8)).toUInt64).toUInt8
  hb i := ProverAsm.Mle.byteOf ((eqTable (rs.drop 8)).getD (i / 24) 0) (i % 24)
  nibs := (ProverAsm.Mle.bitFoldNew (eqTable (rs.take 8))).nibbles

/-- A table of the linked file with the words of `l`. -/
def tabHas (l : Label × List Nat) (t : Label × List UInt8) : Bool :=
  decide (t.1 = l.1) && decide (t.2.length = 8 * l.2.length) && (List.range l.2.length).all fun j ↦ decide (bytesVal ((t.2.drop (8 * j)).take 8) = l.2.getD j 0)

/-- **A memory with the site's bytes as at the head** `m`. -/
structure SliceSees [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (inP ptP : BitVec 64) (Q : TabPtrs) (x : StepState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (sl : BitVec 64) (m : MachineData) (e : DataMem) : Prop where
  head : SliceHead c lines inP ptP Q x sp pf pv σ sl m
  same : ∀ q, SiteG sliceK c ((sl, 128 * c.X.T) :: tabsBl c inP ptP Q) q → e.get? q = m.dmem.get? q

end

public section

theorem masks_in : (rodMasks.all fun l ↦ proveImageAll.tables.any (tabHas l) && decide (ProverAsm.Statement.tableAlign l.1 = 32) && decide (l.2.length = 4)) = true := by decide +kernel
theorem lits_in : (lits.all fun l ↦ proveImageAll.tables.any (tabHas (l.1, [l.2.toNat]))) = true := by decide +kernel
theorem low4_in : (".LCPI256_12", [(15 : UInt8)]) ∈ proveImageAll.tables := by decide +kernel
theorem tlsIdx_eq : workerIdTlsIndexLabel = workerId ++ "@TLSLD" := by decide

theorem sliceFit [Kraken.Labels] {c : OCall} (F : SliceFile c) : SiteFit sliceK := ⟨⟨by decide, by decide⟩, by decide, by decide +kernel, F.vt⟩

/-- A byte of a limb. -/
theorem lane_byte (x : UInt64) {i : Nat} (hi : i < 8) : UInt8.ofNat (x.toNat / 256 ^ i) = (x >>> UInt64.ofNat (8 * i)).toUInt8 := by
  apply UInt8.toNat_inj.mp
  have := x.toNat_lt
  interval_cases i <;> simp [Nat.shiftRight_eq_div_pow]

/-- **An element's bytes.** -/
theorem eAt_byte {d : DataMem} {a : BitVec 64} {y : E} (h : ProverX64V3Clmul.Mle.EqEval.EAt d a y) {i : Nat} (hi : i < 24) : d.get? (a + BitVec.ofNat 64 i) = some (ProverAsm.Mle.byteOf y i) := by
  obtain ⟨h1, h2, h3⟩ := h.at3
  unfold ProverAsm.Mle.byteOf
  rw [← lane_byte _ (Nat.mod_lt _ (by decide))]
  have key : ∀ {o : Nat} {v : Nat}, WordAt d (a + BitVec.ofNat 64 o) 8 v → o ≤ i → i < o + 8 → o % 8 = 0 → d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (v / 256 ^ (i % 8))) := fun {o v} hw h1 h2 h3 ↦ by
    have := hw.byte (i := i - o) (by omega)
    rwa [Prove.add_add_ofNat, show o + (i - o) = i by omega, show i - o = i % 8 by omega] at this
  by_cases h8 : i < 8
  · rw [show i / 8 = 0 by omega]; exact key h1 (Nat.zero_le _) (by omega) rfl
  by_cases h16 : i < 16
  · rw [show i / 8 = 1 by omega]; exact key h2 (by omega) (by omega) rfl
  · rw [show i / 8 = 2 by omega]; exact key h3 (by omega) (by omega) rfl

section
variable [Host] {k k1 S : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {m : MachineData} {inP ptP sl : BitVec 64} {Q : TabPtrs} {x : StepState} {e : DataMem}

/-- A byte of the committed column is one that the call only reads. -/
theorem col_img (he : OEntry c) {i : Nat} (hi : i < 8 * c.col.size) : RoB c (c.colP + BitVec.ofNat 64 i) ∧ c.m0.dmem.get? (c.colP + BitVec.ofNat 64 i) = some ((sliceEnv c Q x.rs).cb i) := by
  have hl : i / 8 < c.col.toList.length := by rw [Array.length_toList]; omega
  obtain ⟨h1, h2, h3⟩ := he.colAt.2.2.2 (i / 8) hl
  have hw := ProverX64V3Clmul.KeccakGkr.Prove.wordAt_of_natAt ⟨h1, h2, h3⟩
  have ea : BitVec.ofNat 64 (c.colP.toNat + 8 * (i / 8)) + BitVec.ofNat 64 (i % 8) = c.colP + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, Prove.add_add_ofNat]; exact congrArg (c.colP + BitVec.ofNat 64 ·) (by omega)
  have hb := hw.byte (i := i % 8) (Nat.mod_lt _ (by decide))
  rw [ea, lane_byte _ (Nat.mod_lt _ (by decide))] at hb
  have hr : c.Rd (c.colP + BitVec.ofNat 64 i) := by
    have : c.Rd (BitVec.ofNat 64 (c.colP.toNat + 8 * (i / 8)) + BitVec.ofNat 64 (i % 8)) := h3 (i % 8) (by simp [ProverAsm.Statement.leBytes]; omega)
    rwa [ea] at this
  have hm : (c.m0.dmem.get? (c.colP + BitVec.ofNat 64 i)).isSome := by rw [hb]; rfl
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := he.rd _ hr
  refine ⟨⟨hm, r2, he.rd_notWr hr, he.rd_notProv hr hm, fun h ↦ r6 (used_shared h), r7⟩, hb.trans ?_⟩
  simp only [sliceEnv]
  rw [show c.col.getD (i / 8) 0 = c.col.toList[i / 8] from by rw [Array.length_toList] at hl; simp [Array.getD_eq_getD_getElem?, hl]]

/-- **The environment is the model's.** -/
theorem slice_model (he : OEntry c) (rs : List E) : (sliceEnv c Q rs).Model c.shape c.col rs := by
  have hcol := he.facts.column
  have hP := he.facts.steps
  have hsz := he.colAt.2.2.1
  rw [Array.length_toList] at hsz
  refine ⟨by rw [shape_slotLog]; rfl, rfl, ?_, ?_, ?_, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩
  · rw [shape_slotLog, shape_n]
    have : 0 < c.n := Nat.two_pow_pos _
    omega
  · rw [shape_slotLog, shape_n]; exact Nat.le_of_eq hcol.symm
  · rw [shape_n, Nat.shiftRight_eq_div_pow]
    show 2 ^ (c.P + 4) / 2 ^ 8 ≤ 2 ^ (c.P + 4 - 8)
    rw [Nat.pow_div (by omega) (by decide)]

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.col_img
#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slice_model
