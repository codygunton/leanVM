module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.PushWalk
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.Cfg.Rt

/-!
# A key's placement: the walks

From `K`: to the descent (`DL`, `DI`) or, the map empty, `malloc(368)` (to `M0`), the null test
(to `MB` or `handle_alloc_error`, `.LBB188_329`), the new root to the key's entry (`PG`).

The descent's leaves (`leafOkD`): the key found at index `j` (to `PG`), the key's index `j` at a
leaf (to `LI`), the edge `j`'s child (to `DL` or `DI`), or a branch the height left rules out. The
walks, one per node length `L` and size, and their checks are in `Desc*.lean` (`wD_ok`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## From `K`, the empty map -/

sym_walk wK := run code jt cuts K.i K.S

sym_walk wM0 := run code jt cuts M0.i M0.S

sym_walk wMB := run code jt cuts MB.i MB.S

sym_walk w329 := run code [] [] label_329Offset stopS

/-! ## The descent -/

/-- The descent's start state: the node's length `L` known. -/
def dS (sz L : Nat) : SState := (D sz).S.withKnownBytes 11 362 2 (.lit L)


/-! ## The edges from `K` and of the empty map -/

/-- `K → D`: the word counter stored, the root and the map's height. -/
def σKD : List (Nat × Sym) := [(75, .un .trunc .W32 (.var 76)), (80, .var 69), (83, .var 70)]

/-- `K → M0`: the word counter stored. -/
def σKM : List (Nat × Sym) := [(75, .un .trunc .W32 (.var 76))]

/-- `MB → PG`: the new root, the map's height `0` and length one more, the entry `0`. -/
def σMP : List (Nat × Sym) :=
  [(69, .ptr 11 0), (70, .lit 0), (71, .bin .add .W64 (.var 71) (.lit 1)), (73, .ptr 11 0),
    (79, .lit 0), (80, .ptr 11 0), (85, .ptr 11 96)]

/-- The frame's writes. -/
abbrev limF : List (Nat × Nat × Nat) := [(0, 0, fsz)]

theorem ok_KDL : edgeOk2 σKD K DL 11 wK.S1 limF = true := by decide +kernel
theorem ok_KDI : edgeOk2 σKD K DI 11 wK.S1 limF = true := by decide +kernel
theorem ok_KM : callOk2 σKM [(.rax, 81)] [] K M0 11 wK.S0 limF [] [] = true := by decide +kernel
theorem ok_M0B : edgeOk2 [] M0 MB 11 wM0.S0 [] = true := by decide +kernel
theorem ok_MP : edgeOk2 σMP MB PG 11 wMB.S0 [(0, 0, fsz), (11, 0, 368)] = true := by decide +kernel

theorem ww_K0 : writesWithin wK.S0 limF = true := by decide +kernel
theorem ww_K1 : writesWithin wK.S1 limF = true := by decide +kernel
theorem ww_M0 : writesWithin wM0.S0 [] = true := by decide +kernel
theorem ww_MB : writesWithin wMB.S0 [(0, 0, fsz), (11, 0, 368)] = true := by decide +kernel

theorem rdiK : wK.S0.reg .rdi = some (.lit 368) := by decide +kernel
theorem rspK : wK.S0.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem cov_KD : (K.dirty ++ limF).all (covered σKD [] K DL) = true ∧
    (K.dirty ++ limF).all (covered σKD [] K DI) = true := by decide +kernel
theorem cov_KM : (K.dirty ++ limF ++ []).all (covered σKM (exOf [(.rax, 81)] []) K M0) = true := by
  decide +kernel
theorem cov_M0B : (M0.dirty ++ []).all (covered [] [] M0 MB) = true := by decide +kernel
theorem cov_MP : (MB.dirty ++ [(0, 0, fsz)]).all (covered σMP [] MB PG) = true := by decide +kernel

/-- The new root's words, as `MB → PG` writes them: `parent` `0`, the key (R14, `78`), the
entry's `Vec` (capacity `0`, buffer `2`, length `0`), `len` `1`. -/
theorem wMB_w : (∀ t < 8, findWrite 11 (0 + t) wMB.S0.mem = some (.lit 0, t)) ∧
    (∀ t < 8, findWrite 11 (8 + t) wMB.S0.mem = some (.var 78, t)) ∧
    (∀ t < 8, findWrite 11 (96 + t) wMB.S0.mem = some (.lit 0, t)) ∧
    (∀ t < 8, findWrite 11 (104 + t) wMB.S0.mem = some (.lit 2, t)) ∧
    (∀ t < 8, findWrite 11 (112 + t) wMB.S0.mem = some (.lit 0, t)) ∧
    (∀ t < 2, findWrite 11 (362 + t) wMB.S0.mem = some (.lit 1, t)) := by decide +kernel

/-- The empty map's root's test, `RAX` `0`, and the walks' frames. -/
theorem m0_conds : wM0.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-! ## The descent's leaves -/

/-- The height test at the search's end, `g 83 < 1`: the node a leaf. -/
def hTest : SBool := .cmp .ult .W64 (.var 83) (.lit 1)

/-- `D → PG`, the key found at index `j`: the entry `j`, the node, the entry's `Vec`. -/
def σF (j : Nat) : List (Nat × Sym) :=
  [(79, .lit j), (80, .ptr 11 0), (85, .ptr 11 ((96 + 24 * j : Nat) : Int))]

/-- `D → LI`, the key's index `j` at a leaf of length `L`. -/
def σI (j L : Nat) : List (Nat × Sym) := [(79, .lit j), (85, .lit L)]

/-- `D → D`, the edge `j`'s child, one lower. -/
def σC (j : Nat) : List (Nat × Sym) :=
  [(80, .load 11 (368 + 8 * j) 8), (83, .bin .sub .W64 (.var 83) (.lit 1))]

/-- **A descent's leaf**, the node of length `L` and `sz` bytes: the key found at `j < L` (to `PG`),
the key's index `j ≤ L` at a leaf (to `LI`), the edge `j ≤ L`'s child (to `DL` and `DI`), or a branch
of the height test the node's size rules out. None writes. -/
def leafOkD (L sz : Nat) (lf : Leaf) : Bool :=
  writesWithin lf.S [] &&
  match lf.stop with
  | .at i =>
    (i == label_224Offset && (List.range L).any fun j => edgeOk2 (σF j) (D sz) PG 11 lf.S []) ||
    (i == label_152Offset && sz == 464 && lf.conds.head? == some (hTest, true)) ||
    (i == label_152Offset && sz == 368 && (List.range (L + 1)).any fun j =>
      edgeOk2 (σI j L) (D sz) LI 12 lf.S []) ||
    (i == label_143Offset && sz == 464 && (List.range (L + 1)).any fun j =>
      edgeOk2 (σC j) (D sz) DL 11 lf.S [] && edgeOk2 (σC j) (D sz) DI 11 lf.S [])
  | .stuck _ => sz == 368 && lf.conds.head? == some (hTest, false)
  | _ => false

/-- The descent's frames carry over. -/
theorem cov_D : (∀ sz ∈ [368, 464], ∀ j < 12, (D sz).dirty.all (covered (σF j) [] (D sz) PG) = true ∧
    (∀ L < 12, (D sz).dirty.all (covered (σI j L) [] (D sz) LI) = true) ∧
    (D sz).dirty.all (covered (σC j) [] (D sz) DL) = true ∧
    (D sz).dirty.all (covered (σC j) [] (D sz) DI) = true) := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
