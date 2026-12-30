module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.TblCuts

/-!
# An opcode handler's row piece (x86-64): `bump(c)`'s cuts

The cuts of `bump(c)` (`RowKit.Bump.Plan`) over `RowKit.mkCut`, from an instance's directives,
registers and words, the edges' ghosts and a leaf's checks (`EdgeChk`). Apart from the proofs, so
that an instance's walks import only these.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## The bump's values, ghosts and write ranges -/

/-- The pending count's slot, `pending.ptr + 8 len` (`(%rax,%rbx,8)`, RAX the pointer, ghost 39). -/
def pendSlotS : Sym := mkAdd64 (.var 39) (mkBin .mul .W64 (.var 36) (.lit 8))

/-- An own cell's leaf's: the pending counts' length, the cell's count. -/
def σCnt : List (Nat × Sym) := [(40, .load 1 64 8), (90, .load 3 24 4)]

/-- `pendCut`'s: the pending counts' length, `nbump`, the overlay cell's count. -/
def σPend : List (Nat × Sym) := [(36, .load 1 64 8), (37, .load 1 265 1), (90, .load 3 24 4)]

/-- `pendStore`'s: the pending counts' pointer, the count's slot. -/
def σPendS : List (Nat × Sym) :=
  [(39, .load 1 56 8), (24, mkAdd64 (.load 1 56 8) (mkBin .mul .W64 (.var 36) (.lit 8)))]

/-- An own cell's leaf: the count's spill to the frame's `o` (region 0's), `counts`, `nbump`, the
cell's count. -/
def limCellAt (o : Nat) : List (Nat × Nat × Nat) :=
  [(0, o, o + 8), (1, 260, 264), (1, 265, 266), (3, 24, 28)]

/-- The count spilled to `32(%rsp)`. -/
def limCell : List (Nat × Nat × Nat) := limCellAt 40

/-- The overlay cell's leaf: the count's spill to the frame's `o`, the frame ranges `fl` (another
spill, as `Deref`'s read's `nbump`), the overlay cell's count. -/
def limOverAt (o : Nat) (fl : List (Nat × Nat × Nat) := []) : List (Nat × Nat × Nat) :=
  (0, o, o + 8) :: fl ++ [(3, 24, 28)]

/-- The count spilled to `32(%rsp)`. -/
def limOver : List (Nat × Nat × Nat) := limOverAt 40

/-- What `grow_one<(u8, u32)>`'s call may write of the cut's regions: the segment and, the
overlay cell being in the segment's blocks, region 3. -/
def climOverGrow : List (Nat × Nat × Nat) := [(1, 0, 272), (3, 0, 32)]

def limPendS : List (Nat × Nat × Nat) := [(1, 64, 72), (1, 265, 266), (3, 0, 1), (3, 4, 8)]

/-- `ac + 1`. -/
def ac1S : Sym := .bin .add .W64 (.var 30) (.lit 1)

/-- `used = max(used, ac + 1)`, as `cmova` forms it. -/
def usedS : Sym :=
  .ite (.and (.not (.cmp .ult .W64 ac1S (.load 1 248 8))) (.not (.cmp .eq .W64 ac1S (.load 1 248 8))))
    ac1S (.load 1 248 8)

def usedW : Write := ⟨1, 248, 8, usedS⟩

/-- `counts = max(counts, count + 1)` (`u32`). -/
def cntS : Sym := .bin .add .W32 (.load 3 24 4) (.lit 1)

def countsS : Sym :=
  .ite (.and (.not (.cmp .ult .W32 cntS (.load 1 260 4))) (.not (.cmp .eq .W32 cntS (.load 1 260 4))))
    cntS (.load 1 260 4)

/-- `nbump + 1` (`u8`). -/
def nbumpW : Write := ⟨1, 265, 1, .bin .add .W8 (.load 1 265 1) (.lit 1)⟩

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

/-- `bump(c)` done: the pending counts' length in ghost 40; the words `ws` the code reads after
it (a second bump's). -/
def tagOf (D : List (Nat × Nat × Nat)) (i : Nat) (regs : List (Reg64 × Sym))
    (ws : List Write := []) : Cut2 :=
  mkCut D i [] regs ws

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
