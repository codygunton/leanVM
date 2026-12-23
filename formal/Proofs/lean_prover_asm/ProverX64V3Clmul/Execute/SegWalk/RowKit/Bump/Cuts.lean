module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.TblCuts
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Row.Cuts

/-!
# An opcode handler's row piece (x86-64): `bump(c)`'s cuts

The cuts of `bump(c)` (`RowKit.Bump.Plan`) over `RowKit.mkCut`, from an instance's directives,
registers and words, the edges' ghosts and a leaf's checks (`EdgeChk`). Apart from the proofs, so
that an instance's walks import only these.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.Arith.Row (pendSlotS)

@[expose] public section

/-! ## The cuts -/

/-- The page `pidx`'s pointer's slot in the page table (`(%rcx,%rax,8)`, RCX the segment's word
at `72`). -/
def slotOf (pidx : Sym) : Sym := mkAdd64 (.load 1 72 8) (mkBin .mul .W64 pidx (.lit 8))

/-- The own cell's address from its page's pointer `x` and its offset `coff` (`24(%rax,%rcx)` its
count). -/
def cellAddrOf (coff x : Sym) : Sym := mkAdd64 x (mkBin .mul .W64 coff (.lit 1))

/-- The entry: `Segment::over` returns to `ret`. -/
def entryOf (D : List (Nat × Nat × Nat)) (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write)
    (ret : Nat) : Cut2 :=
  mkCut D i [] regs ws (ret := ret)

/-- An own cell below the pages' count: region 3 the page's pointer's slot (ghost 21). -/
def pageOf (D : List (Nat × Nat × Nat)) (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write)
    (pidx : Sym) : Cut2 :=
  mkCut D i [(21, 8)] regs ws [(slotOf pidx, 3, 0)] (ro := [3])

/-- An own cell: RAX its page (ghost 31), RCX its offset; region 3 the cell (ghost 22). -/
def cellOf (D : List (Nat × Nat × Nat)) (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write)
    (coff : Sym) : Cut2 :=
  mkCut D i [(22, 32)] regs ws [(cellAddrOf coff (.var 31), 3, 0)]

/-- After `Segment::over`: region 3 the overlay cell (ghost 23, RAX); `grow_one` of the pending
counts returns to `ret`. -/
def overOf (D : List (Nat × Nat × Nat)) (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write)
    (ret : Nat) : Cut2 :=
  mkCut D i [(23, 32)] regs ws (ret := ret)

/-- The pending count's room: its length (ghost 36) and `nbump` (37) in the instance's
registers. -/
def pendOf (D : List (Nat × Nat × Nat)) (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) :
    Cut2 :=
  mkCut D i [] regs ws

/-- The pending count's store: the pending counts' pointer (ghost 39); region 3 the count's slot
(ghost 24). -/
def pendSOf (D : List (Nat × Nat × Nat)) (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write) :
    Cut2 :=
  mkCut D i [(24, 8)] regs ws [(pendSlotS, 3, 0)]

/-- `bump(c)` done: the pending counts' length in ghost 40. -/
def tagOf (D : List (Nat × Nat × Nat)) (i : Nat) (regs : List (Reg64 × Sym)) : Cut2 :=
  mkCut D i [] regs []

/-- The edges' ghosts to `pageOf` and `cellOf`. -/
def σPageOf (pidx : Sym) : List (Nat × Sym) := [(21, slotOf pidx)]

def σCellOf (coff : Sym) : List (Nat × Sym) :=
  [(31, .load 3 0 8), (22, cellAddrOf coff (.load 3 0 8))]

/-- **A leaf's checks** from `A` to `B`: the edge (`edgeOk2`), the frame's, the segment's and the
GOT slot's ranges covered, the others born. -/
def EdgeChk (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState)
    (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeOk2 σ A B p S lim && (low (A.dirty ++ lim)).all (covered σ [] A B) &&
    highBorn A (A.dirty ++ lim)

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
