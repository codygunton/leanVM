module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Common
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.OpOk
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Reads
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Value
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Put
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Row
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Back
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the body from its segments

`bodyOk_of_segs`: the back-solve, the reads, the value, the put and the row (`Xor.Body.Common`)
make the body's obligation `BodyOk`; `opOk_xorMul_of_segs`, with `opOk_xorMul`, handlers `0` and
`1`'s. `opOk_xorMul_of`: with the reads (`readsOk`), the value (`valueOk`), the put (`putOk`) and
the row (`rowOk`) proved, from the back-solve and the callees' specifications;
`opOk_xorMul_of_pieces` with the back-solve proved too (`backOk`). The back
edge's model step is `finish` (`finish_eq`) from the back-solve's `Mem`, the
counts `runArith_counts`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewSpec)
open ProverAsm.Model.Execute (Op maxCells)
open ProverAsm.Statement.RawVec (GrowOneSpecFor)
open ProverAsm.Runtime.X64.GrowOneDrowVec (drowVecGrowOneSym)

@[expose] public section

variable [Host]

/-- **The body's segments make `BodyOk`.** -/
theorem bodyOk_of_segs {K : MemWalkKit} {rt : Runtime} {S : Nat} (hB : BackOk K rt S)
    (hR : ReadsOk K rt S) (hV : ValueOk K rt S) (hP : PutOk K rt S) (hW : RowOk K rt S) :
    BodyOk K rt S := by
  intro k hp c s0 L isXor a b cc m0 st hK hrt hS hpre hpc hE ha hb hc h14 h13 h8
  -- An error exit or a stop of a segment is the op's.
  have ofErr : ∀ st' : MachineState, XErr c k s0 L m0 isXor a b cc st' →
      OpPost c k s0 L (arithOp isXor a b cc) m0 st' := by
    rintro st' ⟨hkeep, hpc', s', eb, f, hon, hstep, herrAt, hnew, hrun⟩
    exact .inl ⟨hkeep, .inr (.inr ⟨hpc', s', eb, f, hon, hstep, herrAt, hnew, hrun⟩)⟩
  have ofStop : ∀ st' : MachineState, AtStop st' →
      Eventually (step1 Host.exe) (OpPost c k s0 L (arithOp isXor a b cc) m0) st' :=
    fun st' h ↦ .done _ (.inr h)
  refine (hB k hp c s0 L isXor a b cc m0 st hK hrt hS hpre hpc hE ha hb hc h14 h13 h8).bind ?_
  rintro st1 (⟨s1, hat, hA⟩ | herr | hstop)
  rotate_left
  · exact .done _ (ofErr _ herr)
  · exact ofStop _ hstop
  refine (hR k hp c s0 L isXor a b cc m0 s1 st1 hK hrt hS hpre.on hat hA).bind ?_
  rintro ⟨d2, pc2⟩ (⟨hpc2, s2, hVal⟩ | hstop)
  swap
  · exact ofStop _ hstop
  dsimp only at hpc2
  subst hpc2
  refine (hV k hp c s0 L isXor a b cc m0 s1.mem s2 d2 hK hrt hS hpre.on hVal).bind ?_
  rintro ⟨d3, pc3⟩ (⟨hpc3, s3, hPut⟩ | hstop)
  swap
  · exact ofStop _ hstop
  dsimp only at hpc3
  subst hpc3
  refine (hP k hp c s0 L isXor a b cc m0 s1.mem s3 d3 hK hrt hS hpre.on hPut).bind ?_
  rintro ⟨d4, pc4⟩ (⟨hpc4, s4, hBump⟩ | herr | hstop)
  rotate_left
  · exact .done _ (ofErr _ herr)
  · exact ofStop _ hstop
  dsimp only at hpc4
  subst hpc4
  refine (hW k hp c s0 L isXor a b cc m0 s1.mem s4 d4 hK hrt hS hpre.on hBump).mono ?_
  rintro st' (⟨hpc', hkeep, s', hon, hstep, hmem, hr, hks, hes, hrdi, h1232⟩ | hstop)
  swap
  · exact .inr hstop
  have hrunA : ProverAsm.Model.Execute.runArith isXor s0.mem s0.r a b cc = .ok (s'.mem, s'.r) := by
    rw [hBump.solved.1, finish_eq, hBump.put, hmem, hr]
    rfl
  have hrun : ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r (arithOp isXor a b cc) =
      .ok (s'.mem, s'.r, s'.ks) := by
    rw [runOp_arith, hrunA, hks]
    rfl
  obtain ⟨hle', hcnt', -⟩ := runArith_counts hpre.cnt.1 hrunA
  have hmc : maxCells = 2 ^ 28 := rfl
  refine .inl ⟨hkeep, .inl ⟨s', hon, hstep, hrun, hes, hpc', hrdi, by rw [hr], ?_, h1232, ?_⟩⟩
  · rw [hr]
    show s0.r.fp < 2 ^ 32
    omega
  · refine ⟨hle', ?_, fun i ↦ ?_⟩
    · show s'.mem.counts ≤ 30 * (s0.r.steps + 1)
      have := hpre.cnt.2.1
      omega
    · show s'.r.bytecodeCount i ≤ s0.r.steps + 1
      rw [hr]
      exact hpre.cnt.2.2.1 i

/-- **`Xor`'s and `Mul`'s handler meets `OpOk 0` and `OpOk 1`**, from the body's segments. -/
theorem opOk_xorMul_of_segs {K : MemWalkKit} {rt : Runtime} {S : Nat} (hB : BackOk K rt S)
    (hR : ReadsOk K rt S) (hV : ValueOk K rt S) (hP : PutOk K rt S) (hW : RowOk K rt S)
    (hS : ExecErrorNewSpec rt S) (hbaby : BabyBlocksPos) : OpOk K rt S 0 ∧ OpOk K rt S 1 :=
  opOk_xorMul (bodyOk_of_segs hB hR hV hP hW) hS hbaby

/-- **`Xor`'s and `Mul`'s handler meets `OpOk 0` and `OpOk 1`**, from the back-solve, with the
callees' specifications (`malloc`'s and `grow_one<Drow>`'s for the row's new chunk). -/
theorem opOk_xorMul_of {K : MemWalkKit} {rt : Runtime} {S : Nat} (hB : BackOk K rt S)
    (hmal : MallocSpec rt S) (hgoD : GrowOneSpecFor drowVecGrowOneSym 24 8 rt S)
    (hg : MemGrowSpec rt S) (hC : MemConflictSpec rt S)
    (hSp : MemSpreadSpec rt S) (hgo : ReadsGrowOneSpec rt S) (hS : ExecErrorNewSpec rt S)
    (hbaby : BabyBlocksPos) : OpOk K rt S 0 ∧ OpOk K rt S 1 :=
  opOk_xorMul_of_segs hB (readsOk hg hgo hbaby) (valueOk hg) (putOk hg hC hSp)
    (rowOk hmal hgoD) hS hbaby

/-- **`Xor`'s and `Mul`'s handler meets `OpOk 0` and `OpOk 1`**, the back-solve proved
(`backOk`): from the callees' specifications (`malloc`'s and `grow_one<Drow>`'s for the row's new
chunk) and `F64::inv`'s. -/
theorem opOk_xorMul_of_pieces {K : MemWalkKit} {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hgoD : GrowOneSpecFor drowVecGrowOneSym 24 8 rt S) (hg : MemGrowSpec rt S)
    (hC : MemConflictSpec rt S) (hSp : MemSpreadSpec rt S) (hgo : ReadsGrowOneSpec rt S)
    (hS : ExecErrorNewSpec rt S) (hbaby : BabyBlocksPos)
    (hInv : Spec (Kraken.Labels.label! invLabel) Field.Inv.InvPre Field.Inv.InvPost)
    (hIS : Field.Inv.invStack ≤ S) : OpOk K rt S 0 ∧ OpOk K rt S 1 :=
  opOk_xorMul_of (backOk hS hg hC hSp hbaby hInv hIS) hmal hgoD hg hC hSp hgo hS hbaby

end

#guard_axioms opOk_xorMul_of_pieces
#guard_axioms bodyOk_of_segs
#guard_axioms opOk_xorMul_of_segs
#guard_axioms opOk_xorMul_of

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
