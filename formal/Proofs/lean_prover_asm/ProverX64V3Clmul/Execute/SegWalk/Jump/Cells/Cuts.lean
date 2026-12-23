module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Cuts

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `cells`: the cuts

`cell_at(fp, oc)?`, `cell_at(fp, od)?`, `cell_at(fp, of)?` (`execute.rs`), inlined as `Xor`/`Mul`'s
(`Arith.Cells.Cuts`, whose region, frame words, sums and error cuts these share): each cell
`fp + o` (`fp` the word at `64(%rsp)`), past `MAX_CELLS` (`2^28`) an `ExecError::new` of
`OutOfMemory`. Directives of `ProverX64V3Clmul.Execute.SegmentsSegment.code`:

- `4782` (`.LBB520_855`): the entry; `ac = fp + oc` (R8) in RBX;
- `4800` (`.LBB520_859`): `ad = fp + od` (R13D) in R12;
- `4816` (`.LBB520_863`): `af = fp + of` (`48(%rsp)`) in R14;
- `4830` (`.LBB520_866`): the reads' entry;
- after each `ExecError::new` (`4794`, `4810`, `4826`): the `Ok` niche test (never `-1`) to the
  error exit `9593` (`.LBB520_1550`, the `u32` in EBX), `9660` (`_1555`, R12D), `10464` (`_1668`,
  R14D).

The piece writes nothing in the frame on its way to the reads, and only the fault's tag and the
error on its way to an exit.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Cells

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.Arith.Cells (mkCut frameWords siteRegs aaS abS acS)

@[expose] public section

/-- The op's `of` at `48(%rsp)` (ghost 33). -/
def hiWord : Write := ⟨0, 56, 8, .var 33⟩

/-- `.LBB520_855`, the entry: R8 `oc`, R13 the op's word at `8`, `48(%rsp)` the op's `of`;
`ExecError::new` returns to `4794`. -/
def entry : Cut2 :=
  mkCut 4782 [(.rsp, .ptr 0 8), (.r8, .var 8), (.r13, .var 13)] (frameWords ++ [hiWord]) 4794

/-- `.LBB520_859`, `ac` below `MAX_CELLS`: RBX `ac`, the site's arguments; `ExecError::new`
returns to `4810`. -/
def cutB : Cut2 :=
  mkCut 4800 ([(.rsp, .ptr 0 8), (.rbx, aaS), (.r13, .var 13)] ++ siteRegs)
    (frameWords ++ [hiWord]) 4810

/-- `.LBB520_863`, `ad` too: R12 `ad`; `ExecError::new` returns to `4826`. -/
def cutC : Cut2 :=
  mkCut 4816 ([(.rsp, .ptr 0 8), (.rbx, aaS), (.r12, abS)] ++ siteRegs)
    (frameWords ++ [hiWord]) 4826

/-- `.LBB520_866`, the reads' entry: RBX `ac`, R12 `ad`, R14 `af`. -/
def exitReads : Cut2 :=
  mkCut 4830 [(.rsp, .ptr 0 8), (.rbx, aaS), (.r12, abS), (.r14, acS)] (frameWords ++ [hiWord])

/-- **What the exit `e`'s leaf `S` holds of the registers it copies the error from**
(`ErrExitRegs`): RAX the error's word at `192(%rsp)` (ghost 40, `afterErr`'s), and the `u32` at
`200(%rsp)` in EBX (9593), R12D (9660) or R14D (10464). -/
def exitSyms (e : Nat) (S : SState) : Bool :=
  match e with
  | 9593 => S.reg .rax == some (.var 40) && S.reg .rbx == some (.load 0 208 4)
  | 9660 => S.reg .rax == some (.var 40) && S.reg .r12 == some (.load 0 208 4)
  | 10464 => S.reg .rax == some (.var 40) && S.reg .r14 == some (.load 0 208 4)
  | _ => false

/-- The directives the jumps of the piece's paths go to (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(4788, 4800), (4797, 9593), (4804, 4816), (4813, 9660), (4820, 4830), (4829, 10464)]

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Cells
