module

public import ProverAsm.Bus.X64.Table.Jobs.GrpTabs
public meta import ProverAsm.Bus.X64.Table.Jobs.GrpTabs
public meta import ProverX64V3Clmul.Whir.Slots.Seg
import ProverAsm.Heavy

/-!
# The job of `table_sumcheck::fold_and_message`: the block's tail, as tables

The stretch from `.LBB358_59`: the two sums of the block's products are reduced, the first with the block's constant column added, and each is multiplied by
`eqr`'s eight elements into its accumulators.
-/

namespace ProverAsm.Bus.X64.Table.Fold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.FieldE
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den addT coefT)
open ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1 (code)

@[expose] public section

/-- The first accumulator in the frame. -/
def accA : Nat → Nat → Bool → Loc := locOf ([1024, 1184, 864, 896, 1344, 1312, 1152, 1088, 960, 992, 1248, 1280].map fL)

/-- The second one. -/
def accB : Nat → Nat → Bool → Loc := locOf ([1216, 1120, 928, 1056, 1760, 1728, 1632, 1600, 1536, 1568, 1696, 1664].map fL)

/-- The second one at the tail's end, where two thirds of it are in registers. -/
def accB' : Nat → Nat → Bool → Loc :=
  locOf [fL 1216, fL 1120, fL 928, fL 1056, vL .mm14, vL .mm13, vL .mm6, vL .mm5, vL .mm8, vL .mm4, vL .mm1, vL .mm0]

/-- Where `eqr`'s 24 words are: at each offset, four of them from a word on. -/
def eqFr : List (Nat × Nat) :=
  [(768, 0), (832, 1), (704, 2), (1824, 6), (1856, 7), (800, 8), (1920, 18), (1888, 12), (672, 19), (1952, 13), (736, 20), (1984, 14)]

/-- `eqr`'s words, named from the element `q` on. -/
def eqTab (q : Nat) : Tab := eqFr.flatMap fun e ↦ (List.range 4).map fun j ↦ (fL e.1 j, nmT (3 * q + (e.2 + j)))

/-- The stretch: the frame, the table, and the block's constant column. -/
def tp : Ph where
  sizes := [2088, 32, 192]
  ro := [1]
  labels := [(tblL, 1)]
  words := tblWords
  regs := [(.rsp, .ptr 0 8), (.rcx, .ptr 2 0)]
  bounds := [alignFact 1 32, alignFact 2 32]
  keep := [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
  lim := [(0, 56, 216), (0, 296, 2008)]

/-- The elements by name: the constant column from `0`, the first sum's words from `8`, the second one's from `24`, `eqr` from `40`, the two factors from `48`
and `56`, the accumulators' words from `64` and `80`. -/
def tailT0 : Tab := vecTab 2 0 (·) ++ sumTab locA (prodN 8) ++ sumTab locB (prodN 24) ++ eqTab 40 ++ sumTab accA (prodN 64) ++ sumTab accB (prodN 80)

/-- A reduced word, from its double word's. -/
def redW (t : Bool → List Term) : List Term :=
  let h := t true
  t false ++ (h ++ (h.map (fun t ↦ (1, t.2)) ++ (h.map (fun t ↦ (3, t.2)) ++ (h.map (fun t ↦ (4, t.2)) ++ h.map fun t ↦ (65, t.2)))))

/-- What the factors are. -/
def tailD (i : Nat) : List Term :=
  let l := i / 3 % 8
  let c := i % 3
  if i / 24 = 6 then nmT (3 * l + c) ++ redW (prodN 8 l c) else if i / 24 = 7 then redW (prodN 24 l c) else nmT i

def allMm : List RegMm := [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15]

/-- The places that a cut may need. -/
def tailC : List Loc := (allMm.flatMap fun r ↦ (List.range 4).map (.vr r ·)) ++
  ((List.range 5).map (48 + 32 * ·) ++ (List.range 52).map (288 + 32 * ·)).flatMap (fun o ↦ (List.range 4).map (fL o ·)) ++ (vecTab 2 0 (·)).map (·.1)

/-- Half `hf` of the factor from `q` on, in the three registers `rs`. -/
def facT (q hf : Nat) (rs : List RegMm) : Tab := (List.range 4).flatMap fun j ↦ rs.zipIdx.map fun (r, c) ↦ (.vr r j, nmT (3 * (q + 4 * hf + j) + c))

def tailT1 : Tab :=
  sumTab accA (fun l c h ↦ addT (prodN 64 l c h) (coefT h [48 + l] [40 + l] c)) ++ sumTab accB' (fun l c h ↦ addT (prodN 80 l c h) (coefT h [56 + l] [40 + l] c))

def tailV : List RegMm := [.mm0, .mm1, .mm4, .mm5, .mm6, .mm8, .mm13, .mm14]

/-- **The stretch's five segments**, each but the last ending with half a factor. -/
def tailC1 : Option Tab := (tp.segA code 400 480 grpV (allMm.take 14) tailC tailT0).bind (nameT tailD (facT 48 0 [.mm4, .mm0, .mm13]))
def tailC2 (t : Tab) : Option Tab := (tp.segA code 480 581 (allMm.take 14) allMm tailC t).bind (nameT tailD (facT 48 1 [.mm0, .mm3, .mm2]))
def tailC3 (t : Tab) : Option Tab := (tp.segA code 581 666 allMm allMm tailC t).bind (nameT tailD (facT 56 0 [.mm2, .mm4, .mm5]))
def tailC4 (t : Tab) : Option Tab := (tp.segA code 666 744 allMm allMm tailC t).bind (nameT tailD (facT 56 1 [.mm2, .mm4, .mm5]))
def tailC5 (t : Tab) : Option Tab := tp.segA code 744 781 allMm tailV tailC t
def tailChain : Option Tab := (((tailC1.bind tailC2).bind tailC3).bind tailC4).bind tailC5

end

public theorem tailChain_ok : tailChain.any (sameT · tailT1) = true := by heavy_decide

end ProverAsm.Bus.X64.Table.Fold
