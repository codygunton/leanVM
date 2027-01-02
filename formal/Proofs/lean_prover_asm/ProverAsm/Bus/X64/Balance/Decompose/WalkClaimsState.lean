module

public import ProverAsm.Bus.X64.Balance.Decompose.Block
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Balance.Decompose.Block
public import ProverAsm.Bus.X64.Balance.Forms.Edges
public meta import ProverAsm.Bus.X64.Balance.Forms.Edges
import ProverAsm.Heavy

/-!
# `decompose_prove`'s blocks loop: the walks of the framework blocks: what its walks start from

The definitions and facts of `WalkClaims` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafProveBalance

set_option Elab.async false

@[expose] public section

/-- The coordinate's address (ghost 94) as region 8's base, which `cK s` holds it as. -/
def σK : List (Nat × Sym) := [(94, .ptr 8 0)]

/-- The next coordinate's address, 32 bytes on. -/
def σKs : List (Nat × Sym) := [(94, addS (.lit 32) (.var 94))]

/-- `cK s`'s walk: the loop's step (`S0`, a tag not `1` or `2`), `cKv s` (the same state, a tag `1` or `2`). -/
def cKChk (s : Nat) (S : SState) : Bool := quietChk σK (cK s) (cKs s) 8 S && quietChk [] (cK s) (cKv s) 8 S

/-- `cKs s`'s walk: the blocks loop's head (the coordinates' end), the next coordinate (the same state). -/
def cKsChk (s : Nat) (S : SState) : Bool := quietChk [] (cKs s) (cH s) 8 S && quietChk σKs (cKs s) (cK s) 8 S

/-- Ghost 94 the coordinate's address (region 8's base), 96 its column. -/
def σKv : List (Nat × Sym) := [(94, .ptr 8 0), (96, .load 8 8 8)]

/-- The jobs' scan from its first job: RAX the jobs' bytes (ghost 122), RDX their buffer (123). -/
def σKJ : List (Nat × Sym) := σKv ++ [(122, .bin .shl .W64 (.var 83) (.lit 4)), (123, .var 82)]

/-- The claims' scan from its first claim at `κ = 0`: RAX its offset (ghost 124), region 8 at the claims' buffer. -/
def σKQ0 : List (Nat × Sym) := σKv ++ [(124, .lit 0), (125, .var 35)]

/-- The claims' scan from its first claim at `κ > 0`: region 8 at the claims' buffer. -/
def σKQ : List (Nat × Sym) := σKv ++ [(125, .var 35)]

/-- `cKv s`'s walk: the jobs' scan (no claims), the claims' scan at `κ > 0` or at `κ = 0`. -/
def cKvChk (s : Nat) (S0 S1 S2 : SState) : Bool :=
  quietChk σKJ (cKv s) (cJh s) 8 S0 && quietChk σKQ (cKv s) (cQ s) 8 S1 && quietChk σKQ0 (cKv s) (cQ0 s) 8 S2

/-- The next claim at `κ = 0`: its offset (ghost 124) and address (125), 56 bytes on. -/
def σQ0n : List (Nat × Sym) :=
  [(124, .bin .add .W64 (.lit 56) (.var 124)), (125, .bin .add .W64 (.var 35) (.bin .add .W64 (.lit 56) (.var 124)))]

/-- The jobs' scan from its first job: RAX the jobs' bytes (ghost 122), RDX their buffer (123). -/
def σJh : List (Nat × Sym) := [(122, .bin .shl .W64 (.var 83) (.lit 4)), (123, .var 82)]

/-- The next job: the bytes left (ghost 122) 16 fewer, its address (123) 16 bytes on. -/
def σJn : List (Nat × Sym) := [(122, .bin .add .W64 (.lit 18446744073709551600) (.var 122)), (123, .ptr 8 16)]

/-- `cQ0 s`'s walk: the scan's head (a claim not a match, `S0` and `S1`) or the loop's step (a match, `S1`). -/
def cQ0Chk (s : Nat) (S0 S1 : SState) : Bool :=
  quietChk [] (cQ0 s) (cQ0h s) 8 S0 && quietChk [] (cQ0 s) (cQ0h s) 8 S1 && quietChk [] (cQ0 s) (cKs s) 8 S1

/-- `cQ0h s`'s walk: the jobs' scan (the claims' end) or the next claim. -/
def cQ0hChk (s : Nat) (S0 S1 : SState) : Bool := quietChk σJh (cQ0h s) (cJh s) 8 S0 && quietChk σQ0n (cQ0h s) (cQ0 s) 8 S1

/-- `cJ s`'s walk: the scan's head (a job not a match, `S0` and `S1`) or the loop's step (a match, `S1`). -/
def cJChk (s : Nat) (S0 S1 : SState) : Bool :=
  quietChk σJn (cJ s) (cJh s) 8 S0 && quietChk σJn (cJ s) (cJh s) 8 S1 && quietChk [] (cJ s) (cKs s) 8 S1

/-- The jobs' length one more, at the new job. -/
def σNn : List (Nat × Sym) := [(83, addS (.var 83) (.lit 1))]

/-- The writes of the new job's leaf: the frame below the pushes, the job's slot (region 8). -/
def limN : List (Nat × Nat × Nat) := limO ++ [(8, 0, 16)]

/-- The new job's two words: the column, `κ`. -/
def jobW : List Write := [⟨8, 0, 8, .var 96⟩, ⟨8, 8, 8, .var 93⟩]

/-- `cN s`'s walk: the loop's step, the job written to its slot and the jobs' length one more. -/
def cNChk (s : Nat) (S : SState) : Bool :=
  edgeOk2 σNn (cN s) (cKs s) 8 S limN && ((cN s).dirty ++ limO).all (covered σNn [] (cN s) (cKs s)) &&
    Forms.wordsChk S false jobW

/-- Claim `q`'s address (ghost 125) as region 8's base, which `cQ s` holds it as. -/
def σQh : List (Nat × Sym) := [(125, .ptr 8 0)]

/-- Claim `q`'s point from its first coordinate: the claim's address (ghost 125), the point's buffer (126, and 128
region 8's base), RDX `16` (127), `ζ`'s buffer (129, region 9's base), the coordinates left `κ` (130). -/
def σPt0 : List (Nat × Sym) :=
  [(125, .ptr 8 0), (126, .load 8 8 8), (127, .lit 16), (128, .load 8 8 8), (129, .var 55), (130, .var 93)]

/-- The point's next coordinate: RDX (ghost 127) and both regions 24 bytes on, one coordinate fewer left (130). -/
def σPtn : List (Nat × Sym) :=
  [(127, addS (.lit 24) (.var 127)), (128, .ptr 8 24), (129, .ptr 9 24), (130, .bin .sub .W64 (.var 130) (.lit 1))]

/-- The next claim at `κ > 0`: its address (ghost 125), 56 bytes on. -/
def σQn : List (Nat × Sym) := [(125, addS (.lit 56) (.var 125))]

/-- `cQ s`'s walk: the scan's head (a claim not a match on its column or its point's length, `S0` and `S1`) or its
point's first coordinate (`S2`). -/
def cQChk (s : Nat) (S0 S1 S2 : SState) : Bool :=
  quietChk σQh (cQ s) (cQh s) 8 S0 && quietChk σQh (cQ s) (cQh s) 8 S1 && quietChk σPt0 (cQ s) (cPt s) 8 S2

/-- `cQh s`'s walk: the jobs' scan (the claims' end) or the next claim. -/
def cQhChk (s : Nat) (S0 S1 : SState) : Bool := quietChk σJh (cQh s) (cJh s) 8 S0 && quietChk σQn (cQh s) (cQ s) 8 S1

/-- `cPt s`'s walk: the claims' scan's head (a coordinate not `ζ`'s, `S0` to `S2`), the point's next coordinate or
the loop's step (the point `ζ[..κ]`, `S3`). -/
def cPtChk (s : Nat) (S0 S1 S2 S3 : SState) : Bool :=
  quietChk [] (cPt s) (cQh s) 8 S0 && quietChk [] (cPt s) (cQh s) 8 S1 && quietChk [] (cPt s) (cQh s) 8 S2 &&
    quietChk σPtn (cPt s) (cPt s) 8 S3 && quietChk [] (cPt s) (cKs s) 8 S3

end

end ProverAsm.Bus.X64.Balance
