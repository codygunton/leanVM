module

public import ProverAsm.Model.Execute.Machine
public import ProverX64V3Clmul.Execute.SegWalk.GLog.Model

/-!
# `walk::<Segment>`'s `KECCAK` handler: the model's step

`runOpS plan ks r (.keccak m tail b8 cap out x flags)` on a segment's machine (`keccak_step`), in
the code's order:

1. the 17 cells (`cellsE`): cell `c`'s `at(at(fp, o)?, s)?`, `(o, s)` its `cell_parts`, each `at`
   past `MAX_CELLS` an `OutOfMemory` fault (directives 4689 to 4780);
2. the 17 reads (`keccakReadsS`, each `Segment::read` of a cell: `keccakReadsS_cons`), a top limb
   not zero a `KeccakInput` fault (4950 to 5082);
3. `keccak_input` (`keccakInputOf`), `None` a `KeccakInput` fault, then the rounds on the lanes
   (`tailE`; 5683 to 6260);
4. the output's base `at(fp, out)?` (6260 to 6767);
5. the write (`keccakWriteS`): unplaced (`keccakWriteS_none`: `put_counted` of the first
   `written` cells, 6826 to 7517) or placed (`keccakWriteS_some`: the cells, their prior words,
   `place_value`, `put_counted` of each, 6768 to 8142);
6. `Machine::row(5)` (8143 to 8256), the pc advanced, the lanes pushed on `keccak_steps`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine MachineM runOpS cellAt cellParts keccakOffsets keccakInputOf
  keccakReadsS keccakWriteS placeValue Fault Run Plan)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The 17 read cells**, `offsets` the op's ten: cell `c`'s `at(at(fp, o)?, s)?`, `(o, s)` its
`cell_parts`; the first fault, `OutOfMemory`. -/
def cellsE (fp : Nat) (offsets : List Nat) : Except Fault (List Nat) :=
  (List.range 17).mapM fun c ↦ do
    let (o, s) := cellParts offsets c
    cellAt (← cellAt fp o) s

/-- **After the reads**: `keccak_input` of the reads (`None` a `KeccakInput` fault), the output's
base `fp + out` (past `MAX_CELLS` an `OutOfMemory` fault), the write of `keccak_f`'s output, the
row of table `5`, the pc advanced and the lanes pushed. -/
def tailE (r : Run) (ks : Array KeccakState) (flags : KeccakFlags) (fp out : Nat)
    (reads : List (K × K)) (s : SegMem GPow) :
    Except Fault ((Run × Array KeccakState) × SegMem GPow) :=
  match keccakInputOf flags reads with
  | none => .error .keccakInput
  | some lanes => (cellAt fp out).bind fun base ↦
      (keccakWriteS base flags (keccakF1600 lanes) s).bind fun p ↦
        .ok (({ r with pc := r.pc + 1 }, ks.push lanes), p.2.row 5)

/-- **The model's `KECCAK`** on a segment's machine: the cells, the reads, then `tailE`. -/
theorem keccak_step (plan : Plan) (ks : Array KeccakState) (r : Run) (mo : Vector Nat 4)
    (tail b8 cap out : Nat) (x : Vector Nat 2) (flags : KeccakFlags) (s : SegMem GPow) :
    runOpS (M := SegMem GPow) plan ks r (.keccak mo tail b8 cap out x flags) s =
      (cellsE r.fp (keccakOffsets mo tail b8 cap out x)).bind fun cells ↦
        (keccakReadsS cells s).bind fun p ↦ tailE r ks flags r.fp out p.1 p.2 := by
  simp only [runOpS, cellsE, MachineM.bind_apply, MachineM.monadLift_apply,
    ProverAsm.Model.Execute.Except.bind_eq', ProverAsm.Model.Execute.Except.bind_assoc',
    ProverAsm.Model.Execute.Except.ok_bind']
  refine ProverAsm.Model.Execute.Except.bind_congr' fun cells ↦
    ProverAsm.Model.Execute.Except.bind_congr' fun p ↦ ?_
  unfold tailE
  -- `keccakF1600` stays folded: no check may evaluate it.
  cases hin : keccakInputOf flags p.1 with
  | none => rfl
  | some lanes =>
    generalize keccakF1600 lanes = o
    simp only [MachineM.bind_apply, MachineM.monadLift_apply, MachineM.pure_apply,
      Machine.rowS, row_seg, ProverAsm.Model.Execute.Except.pure_eq',
      ProverAsm.Model.Execute.Except.bind_assoc', ProverAsm.Model.Execute.Except.ok_bind']

/-- **A read** on a segment's machine: `Segment::read` of the cell, a top limb not zero a
`KeccakInput` fault, else the two low limbs and the next reads. -/
theorem keccakReadsS_cons (c : Nat) (cs : List Nat) (s : SegMem GPow) :
    keccakReadsS (c :: cs) s =
      if (s.read c).1.c2 ≠ 0 then .error .keccakInput
      else (keccakReadsS cs (s.read c).2.2).bind fun p ↦
        .ok (((s.read c).1.c0, (s.read c).1.c1) :: p.1, p.2) := by
  simp only [keccakReadsS, Machine.readS, read_seg, MachineM.bind_apply, MachineM.pure_apply,
    MachineM.ite_apply, MachineM.throw_apply, ProverAsm.Model.Execute.Except.pure_eq',
    ProverAsm.Model.Execute.Except.ok_bind', ProverAsm.Model.Execute.Except.error_bind']

/-- **The reads of no cell.** -/
theorem keccakReadsS_nil (s : SegMem GPow) : keccakReadsS [] s = .ok ([], s) := rfl

/-- **The unplaced write**: `put_counted` of output cell `j` (`cellsOfState`, `j mod 13`) to
`at(base, j)?`, for `j < written`. -/
theorem keccakWriteS_none {base : Nat} {flags : KeccakFlags} (output : KeccakState)
    (h : flags.place = none) (s : SegMem GPow) :
    keccakWriteS base flags output s =
      ((List.range flags.written).forM fun j ↦ do
        Machine.putCountedS (← cellAt base j)
          (cellsOfState output flags.outOdd ⟨j % 13, Nat.mod_lt _ (by decide)⟩) :
        MachineM (SegMem GPow) Unit) s := by
  unfold keccakWriteS
  rw [h]

/-- **The placed write** at `2c`: the output cells `at(base, j)?` for `j < written`, their prior
words (`get`), `place_value`'s cells `put_counted` to them. -/
theorem keccakWriteS_some {base : Nat} {flags : KeccakFlags} (output : KeccakState) {c : Fin 8}
    (h : flags.place = some c) (s : SegMem GPow) :
    keccakWriteS base flags output s =
      ((do
        let outs ← ((List.range flags.written).mapM fun j ↦ cellAt base j :
          Except Fault (List Nat))
        let words ← outs.mapM Machine.getS
        let prior := words.map fun w ↦ (w.c0, w.c1)
        (outs.zip (placeValue prior output c)).forM fun (a, (w0, w1)) ↦
          Machine.putCountedS a (E.ofLimbs w0 w1 0)) : MachineM (SegMem GPow) Unit) s := by
  unfold keccakWriteS
  rw [h]

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak
