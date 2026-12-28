module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RowW
public import ProverX64V3Clmul.Execute.WalkMem.InsMatch
import ProverAsm.Heavy

/-!
# `KECCAK`'s emit (x86-64)

- `keccakE_step`: the model's `KECCAK` with its emit (`keccak_step`'s);
- `keccak_emit`: the emit of a step from the cells, the reads, the base and the write;
- `rowFields_keccak`: a `KECCAK` emit's row's fields (`kFields`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine MachineM runOpE emitBase cellAt keccakOffsets keccakInputOf
  keccakReadsS keccakWriteE keccakFill Fault Run Plan)
open ProverAsm.Model.Execute.Except (ok_bind')
open ProverAsm.Model.Segments (SegMem segCnt)
open ProverAsm.Model.Trace (Emit readCountsN rowCounts rowCounts_length countsOf)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem (OpIns tableOf rowFields)

@[expose] public section

/-- **`KECCAK`'s emit**: the 17 cells read and the cells written, the input's fill, the placed
write's fills. -/
def keccakEmit (prog : LeanIsaProgram) (r : Run) (flags : KeccakFlags) (fp out : Nat)
    (cells : List Nat) (reads : List (K × K)) (pl : Vector UInt64 4) : Emit :=
  { emitBase prog r with
    cells := cells ++ outsOf (fp + out) flags, fill := (keccakFill flags reads).lane, placed := pl }

/-- `tailE` with the emit. -/
def tailEmit (prog : LeanIsaProgram) (r : Run) (ks : Array KeccakState) (flags : KeccakFlags)
    (fp out : Nat) (cells : List Nat) (reads : List (K × K)) (s : SegMem GPow) :
    Except Fault (((Run × Array KeccakState) × Emit) × SegMem GPow) :=
  match keccakInputOf flags reads with
  | none => .error .keccakInput
  | some lanes => (cellAt fp out).bind fun base ↦
      (keccakWriteE base flags (keccakF1600 lanes) s).bind fun p ↦
        .ok ((({ r with pc := r.pc + 1 }, ks.push lanes),
          keccakEmit prog r flags fp out cells reads p.1), p.2.row 5)

end

public section

/-- **The model's `KECCAK` with its emit** on a segment's machine. -/
theorem keccakE_step (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run)
    (mo : Vector Nat 4) (tail b8 cap out : Nat) (x : Vector Nat 2) (flags : KeccakFlags)
    (s : SegMem GPow) :
    runOpE (M := SegMem GPow) plan prog ks r (.keccak mo tail b8 cap out x flags) s =
      (cellsE r.fp (keccakOffsets mo tail b8 cap out x)).bind fun cells ↦
        (keccakReadsS cells s).bind fun p ↦ tailEmit prog r ks flags r.fp out cells p.1 p.2 := by
  simp only [runOpE, cellsE, MachineM.bind_apply, MachineM.monadLift_apply,
    ProverAsm.Model.Execute.Except.bind_eq', ProverAsm.Model.Execute.Except.bind_assoc',
    ProverAsm.Model.Execute.Except.ok_bind']
  refine ProverAsm.Model.Execute.Except.bind_congr' fun cells ↦
    ProverAsm.Model.Execute.Except.bind_congr' fun p ↦ ?_
  unfold tailEmit
  -- `keccakF1600` stays folded: no check may evaluate it.
  cases hin : keccakInputOf flags p.1 with
  | none => rfl
  | some lanes =>
    generalize keccakF1600 lanes = o
    simp only [MachineM.bind_apply, MachineM.monadLift_apply, MachineM.pure_apply,
      Machine.rowS, row_seg, ProverAsm.Model.Execute.Except.pure_eq',
      ProverAsm.Model.Execute.Except.bind_assoc', ProverAsm.Model.Execute.Except.ok_bind',
      keccakEmit, outsOf]

/-- An `at`'s cell. -/
theorem cellAt_eq {b o c : Nat} (h : cellAt b o = .ok c) : c = b + o := by
  unfold cellAt ProverAsm.Model.Execute.runAt at h
  split_ifs at h with h1
  cases h
  rfl

/-- **A `KECCAK` step's emit**, its row's words `v`: the reads' and the written cells' counts, the
input's fill, the placed write's fills. -/
theorem keccak_emit {plan : Plan} {ks : Array KeccakState} {r : Run} {mo : Vector Nat 4}
    {tail b8 cap out fp base : Nat} {x : Vector Nat 2} {flags : KeccakFlags} {cells : List Nat}
    {reads : List (K × K)} {lanes : KeccakState} {s0 s s' : SegMem GPow} {pl : Vector UInt64 4}
    (hfp : r.fp = fp) (hce : cellsE fp (keccakOffsets mo tail b8 cap out x) = .ok cells)
    (hrd : keccakReadsS cells s0 = .ok (reads, s)) (hin : keccakInputOf flags reads = some lanes)
    (hb : cellAt fp out = .ok base)
    (hw : keccakWriteE base flags (keccakF1600 lanes) s = .ok (pl, s')) (prog : LeanIsaProgram) :
    ∃ e, runOpE (M := SegMem GPow) plan prog ks r (.keccak mo tail b8 cap out x flags) s0 =
        .ok ((({ r with pc := r.pc + 1 }, ks.push lanes), e), s'.row 5) ∧
      readCountsN e.cells (segCnt s0) =
        readCountsN cells (segCnt s0) ++ readCountsN (outsOf base flags) (segCnt s) ∧
      e.fill = (keccakFill flags reads).lane ∧ e.placed = pl := by
  subst hfp
  refine ⟨keccakEmit prog r flags r.fp out cells reads pl, ?_, ?_, rfl, rfl⟩
  · rw [keccakE_step, hce, ok_bind', hrd, ok_bind']
    unfold tailEmit
    rw [hin]
    dsimp only
    rw [hb, ok_bind', hw, ok_bind']
  · show readCountsN (cells ++ outsOf (r.fp + out) flags) _ = _
    rw [readCountsN_append, ← reads_cnts cells s0 hrd, cellAt_eq hb]

/-- **A `KECCAK` emit's row's fields**, its words `v`. -/
theorem rowFields_keccak {e : Emit} {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2}
    {flags : KeccakFlags} (hi : OpIns (.keccak mo tail b8 cap out x flags) e.ins)
    {mc : Nat → Nat} {v : RowV} (hc : readCountsN e.cells mc = v.cs) (hf : e.fill = v.fill)
    (hp : e.placed = v.pl) (br : Nat) :
    tableOf e.ins = 5 ∧
      rowFields e (rowCounts e mc) br = kFields e.pc.toNat e.fp.toNat br v := by
  cases hins : e.ins with
  | keccak =>
    refine ⟨rfl, ?_⟩
    have h30 : countsOf e.ins = 30 := by rw [hins]; rfl
    have hl : (rowCounts e mc).length = 30 := (rowCounts_length e mc).trans h30
    have hm : (List.range 30).map (fun i ↦ (32 + 4 * i, 4, (rowCounts e mc).getD i 0)) =
        (List.range 30).map (fun i ↦ (32 + 4 * i, 4, v.cs.getD i 0)) :=
      List.map_congr_left fun i hi ↦ by
        have h := List.mem_range.1 hi
        unfold rowCounts
        rw [h30, hc]
        simp [List.getD_eq_getElem?_getD, h]
    unfold rowFields kFields
    rw [hins]
    dsimp only
    rw [hl, hm, hf, hp]
  | _ => rw [hins] at hi; exact False.elim hi

end

#guard_axioms keccak_emit
#guard_axioms rowFields_keccak

end ProverX64V3Clmul.Execute.SegWalk.Keccak
