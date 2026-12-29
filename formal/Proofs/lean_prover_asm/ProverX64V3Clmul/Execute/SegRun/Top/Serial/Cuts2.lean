module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Cuts1
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Edge

/-!
# `segments::run`'s serial part (x86-64): part a1's templates, from `predict`'s ratio on

The cuts from `predict`'s ratio (`.LBB485_115`, 798) to the qualification (1086), whose walks end
at `Checks 3` (1123) or at a2's `DropPred` (1545); the drops of `predict`'s and the walks' `Vec`s
on the way back to the loop's head (1007 to 1051, 1591, 1600); the cold frees before the
epilogue (4821 to 4839); `Again` (1589, 4753) to the head. Then part a1's table: its stops, its
templates by directive (`cutAt`), the callees' writes by return directive (`callLim`), the leaf
check (`leafOk`).

Ghosts from 170 on: 170 the count R13 holds through the ratio, 171 to 173 the registers at
`F64::inv`'s return, 177 the ratio, 190 to 194 the first product's parts (`rtM`), 178 the
arguments' old pointer at `grow_one`'s return, 179 the arguments' new entry, 180 the block R12
frees at 1591, 181 and 182 RBP and R14 at the at1 cursors' `free`'s return, 183 to 188 iteration
2's cell as the loop's body copied it into the frame.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## `predict`'s loop: the ratio and the argument -/

/-- Iteration 2's cell `c2`, as the loop's body copied it into the frame: its word's limbs (body
`480`, `488`, `224`: 184, 185, 183), the argument's state (body `288`, 186), the cell's padding
bytes (body `328`, `330`: 187, 188); the offset `o` (body `296`, 156). -/
def c2W : List Write :=
  [⟨0, 232, 8, .var 183⟩, ⟨0, 488, 8, .var 184⟩, ⟨0, 496, 8, .var 185⟩, ⟨0, 296, 1, .var 186⟩,
    ⟨0, 336, 2, .var 187⟩, ⟨0, 338, 1, .var 188⟩, ⟨0, 304, 8, .var 156⟩]

/-- The ratio's block (`.LBB485_115`): `c1`'s limbs (RDX, RAX, RCX), the count (R13, 170),
`frame1`'s cursor (R14). -/
def rt : Cut2 :=
  sc 798 ([(.rdx, .var 159), (.rax, .var 160), (.rcx, .var 161), (.r13, .var 170),
    (.r14, .var 157)] ++ a2R) (plW ++ c2W)

/-- After `F64::inv` (directive 895): RAX the inverse (173), R15 and RBP `c2`'s first limbs (171,
172). The spills at body `896` and `912` (`c1`'s norm's parts) are no words of the template: their
values, the ratio's block's products, are the step's (`SegWalk/Arith`), not the edge's. -/
def rtInv : Cut2 :=
  sc 895 ([(.rax, .var 173), (.r15, .var 171), (.rbp, .var 172), (.r13, .var 170),
    (.r14, .var 157)] ++ a2R) (plW ++ c2W)

/-- Between `predict`'s two products (directive 922): `c2.word * inv(c1.word)`'s reduced low limb
(RDX, 190) and its parts (XMM1's lanes, 191, 192), `.LCPI485_0` in XMM9 (193, 194). -/
def rtM : Cut2 :=
  sc 922 ([(.rdx, .var 190), (.r15, .var 171), (.rbp, .var 172), (.r13, .var 170),
    (.r14, .var 157)] ++ a2R) (plW ++ c2W)
    (vregs := [(.mm1, [.var 191, .var 192]), (.mm9, [.var 193, .var 194])])

/-- The argument found (`.LBB485_123`): R15 the ratio (177). -/
def ag : Cut2 :=
  sc 975 ([(.r15, .var 177), (.r13, .var 170), (.r14, .var 157)] ++ a2R) (plW ++ c2W)

/-- The arguments' words after `grow_one`: the `Vec`'s capacity and pointer new (150, 151), the
old pointer at body `424` (178). -/
def plW' : List Write :=
  pW ++ [⟨0, 104, 4, .var 146⟩, ⟨0, 1032, 8, .var 150⟩, ⟨0, 1040, 8, .var 151⟩,
    ⟨0, 1048, 8, .var 152⟩, ⟨0, 432, 8, .var 178⟩, ⟨0, 248, 8, .var 152⟩, ⟨0, 320, 8, .var 153⟩,
    ⟨0, 656, 8, .var 154⟩, ⟨0, 528, 8, .var 155⟩]

/-- After the arguments' `grow_one` (directive 985). -/
def agG : Cut2 :=
  sc 985 ([(.r15, .var 177), (.r13, .var 170), (.r14, .var 157)] ++ a2R) (plW' ++ c2W)

/-- The new argument's entry: `ptr + 48 len`, as `leaq (%rsi,%rsi,2)`, `shlq $4` compute it. -/
def argE : Sym :=
  .bin .add .W64 (.var 151)
    (.bin .shl .W64 (.bin .add .W64 (.var 152) (.bin .mul .W64 (.var 152) (.lit 2))) (.lit 4))

/-- The argument's push (`.LBB485_93`): its entry (region 13, 48 bytes). -/
def ap : Cut2 :=
  sc 677 ([(.r15, .var 177), (.r13, .var 170), (.r14, .var 157)] ++ a2R) (plW ++ c2W)
    (rs := [(179, 48)]) (al := [(argE, 13, 0)])

/-! ## `predict`'s end and the drops -/

/-- The words at `predict`'s end: the arguments' `Vec` and the stride. -/
def peW : List Write :=
  pW ++ [⟨0, 104, 4, .var 146⟩, ⟨0, 1032, 8, .var 150⟩, ⟨0, 1040, 8, .var 151⟩,
    ⟨0, 1048, 8, .var 152⟩]

/-- `predict`'s loop done (`.LBB485_125`): `Some`. -/
def pe : Cut2 := sc 989 a2R peW

/-- `predict` gave `None` in the loop (`.LBB485_104`): the arguments' `Vec` to drop, its pointer (151) also at 424. -/
def pn : Cut2 := sc 1007 a2R (peW ++ [⟨0, 432, 8, .var 151⟩])

/-- After the arguments' drop (`.LBB485_106`, 1011). -/
def pn1 : Cut2 := sc 1011 a2R pW

/-- The cursors' steps' `Vec` to drop (`.LBB485_107`, 1015). -/
def pn2 : Cut2 := sc 1015 ((.r13, .ptr 4 0) :: a2R) pW

/-- Iteration 2's cursors to drop (`.LBB485_69`, 1021). -/
def pn3 : Cut2 := sc 1021 ((.r13, .ptr 4 0) :: a2R) a2bW

/-- Iteration 1's cursors to drop (`.LBB485_71`, 1026): R13 the `Run`. -/
def pn4 : Cut2 := sc 1026 ((.r13, .ptr 4 0) :: a2R) w3W

/-- After iteration 1's cursors' `free` (1049): RBP and R14 (181, 182). -/
def pf : Cut2 :=
  sc 1049 ([(.rbp, .var 181), (.r14, .var 182), (.r13, .ptr 4 0)] ++ a2R) w3W

/-- The prediction or not (`.LBB485_127`, 1051). -/
def pq : Cut2 := sc 1051 ((.r13, .ptr 4 0) :: a2R) w3W

/-- The qualification (`.LBB485_129`, 1086). -/
def qu : Cut2 := sc 1086 ((.r13, .ptr 4 0) :: a2R) w3W

/-! ## Back to the loop's head, and the epilogue -/

/-- `Again` at 1589: R12 `frame1`'s buffer (180). -/
def ag1589 : Cut2 := sc 1589 [(.r12, .var 180)]

/-- `Again` at 4753. -/
def ag4753 : Cut2 := sc 4753 []

/-- The block's drop before the head (`.LBB485_202`, 1591): R12 the block (180). -/
def fr : Cut2 := sc 1591 [(.r12, .var 180)]

/-- After its `free` (1600). -/
def fr1 : Cut2 := sc 1600 []

/-- A walk's end before the result: iteration 1's cursors (R14 their count) and `frame1`'s buffer
to drop (`.LBB485_779`, 4821; `.LBB485_783`, 4833). -/
def ce1 : Cut2 := sc 4821 [(.r14, .var 64)] w3W
def ce3 : Cut2 := sc 4833 [(.r14, .var 64)] w3W

/-- After the cursors' `free`: on to the epilogue (4827), or to `Ok(true)` (4839). -/
def ce2 : Cut2 := sc 4827 []
def ce4 : Cut2 := sc 4839 []

/-- The templates of part a1, by directive. -/
def cuts : List Cut2 :=
  [head, w1, w1m, w1l, w1s, w2, a1m, a1v, a1q, a1o, a1u, a1j, f1m, f1l, f1c, w3, a2m, a2v, a2q, a2o,
    a2u, a2j, d0, dm, dm2, dl, dr, ds, dj, p0, pl, pc, pc2, pv, rt, rtInv, rtM, ag, agG, ap, pe, pn, pn1,
    pn2, pn3, pn4, pf, pq, qu, ag1589, ag4753, fr, fr1, ce1, ce2, ce3, ce4]

/-- The cuts of `segments::run`'s table part a1 reaches without a template of its own: `Checks 3`
(1123), a2's `DropPred` (1545), `Ready` (1873), `Ret` (4843). -/
def topStops : List Nat := [1123, 1545, 1873, 4843]

/-- Part a1's stops: its templates' directives and `topStops`. -/
def stops : List Nat := cuts.map (·.i) ++ topStops

/-- Part a1's template at directive `i`. -/
def cutAt (i : Nat) : Option Cut2 := cuts.find? (·.i == i)

/-- What the callee that returns to directive `i` writes besides its results (`callOk2`'s `clim`):
`walk::<Mem>` the result's slot (body `1024`-`1128`) and the objects, `RawVec::grow_one` and
`do_reserve_and_handle` the `Vec` at body `1024`; `malloc`, `free` and `F64::inv` nothing.
(`TOPOLOGY`'s initialization, a call to 1677, is not reached.) -/
def callLim : Nat → List (Nat × Nat × Nat)
  | 56 | 98 | 373 => [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)]
  | 625 | 985 => [(0, 1032, 1048)]
  | _ => []

/-- A leaf of a walk from `A`: at a template (`walkEdge`), at a cut of the table (`topStops`, the
bridge's), or a call that returns to a template (`callEdge`) or does not return (a panic, an
allocation failure: its proof is that it is not reached, or `SpecOrStop`'s stop). -/
def leafOk (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at i => match cutAt i with
    | some B => walkEdge A B lf.S
    | none => topStops.contains i
  | .call _ i => match cutAt i with
    | some B => callEdge A B lf.S (callLim i)
    | none => true
  | _ => false

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
