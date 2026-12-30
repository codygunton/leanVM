module

public import ProverX64V3Clmul.Execute.PlaceValue.Cuts
public import Elf.X64.Sym.Cfg.Call2

/-!
# `place_value` (x86-64): what each cell's walks give

`WalkSet c`: the walks from the cuts of the cell `c` (`Walks/C<c>.lean`), each the literal leaves
`sym_walk` gives, and their checks (`OkAll`), which each cell's module decides. The steps'
proofs (`Steps.lean`) are over a `WalkSet c`, so one proof serves the eight cells.

The checks besides the edges': the copy's bytes the walk from `bytesC` writes are the lanes' value
at `2 c` (`spliceW`), the result's block's are the copy's (`copyW`), the fills are the copy's
limbs masked (`fillσ`), the result's seven words those of `(Vec, [u64; 4])`.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.KeccakPlaceValue (code)

@[expose] public section

/-- A leaf that tail-calls a function: RSP and the callee-saved registers the entry's, the leaf's writes in the frame's ranges `lim`. -/
def tailOk (fsz : Nat) (A : Cut) (S : SState) (lim : List (Nat × Nat × Nat)) : Bool :=
  S.reg .rsp == some (.ptr 0 fsz) && (A.rs[0]?.map (·.1)) == some 17 &&
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => S.reg q == some (.var q.idx)) &&
    writesWithin S lim && lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ fsz)

/-- `raw_vec::handle_error`, the stop after a failed allocation. -/
def handleErrorLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- A pointer tested against null (`test %r, %r`). -/
def nz (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)

/-- The frame's range. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, fsz)]

/-- The frame's range and the value's bytes in the copy. -/
def limB (c : Nat) : List (Nat × Nat × Nat) := [(0, 0, fsz), (12, 2 * c, 2 * c + 20)]

/-- The frame's range, the result and the result's block. -/
def limC (c : Nat) : List (Nat × Nat × Nat) := [(0, 0, fsz), (1, 0, 56), (13, 0, 16 * nOf c)]

/-- The bytes `[lo, hi)` of a limb, as a mask. -/
def maskN (lo hi : Nat) : Nat := 2 ^ (8 * hi) - 2 ^ (8 * lo)

/-- `part_b`: the bytes of the limb the value starts in below it, if it starts inside one. -/
def partB (c : Nat) : Sym :=
  if (2 * c) % 8 = 0 then .lit 0
  else .bin .and .W64 (.lit (maskN 0 ((2 * c) % 8))) (.load 12 (8 * ((2 * c) / 8)) 8)

/-- `part_a`: the bytes of the limb the value ends in past it, if it ends inside one. -/
def partA (c : Nat) : Sym :=
  if (2 * c + 20) % 8 = 0 then .lit 0
  else .bin .and .W64 (.lit (maskN ((2 * c + 20) % 8) 8)) (.load 12 (8 * ((2 * c + 20) / 8)) 8)

/-- `fill_b`: the last limb wholly below the value. -/
def fillB (c : Nat) : Sym := if 8 ≤ 2 * c then .load 12 (8 * ((2 * c) / 8 - 1)) 8 else .lit 0

/-- `fill_a`: the last limb wholly past the value. -/
def fillA (c : Nat) : Sym :=
  if 2 * c + 20 ≤ 8 * (2 * nOf c - 1) then .load 12 (8 * (2 * nOf c - 1)) 8 else .lit 0

/-- The fills' ghosts past the walk from `bytesC`. -/
def fillσ (c : Nat) : List (Nat × Sym) := [(32, partB c), (33, partA c), (34, fillA c), (35, fillB c)]

/-- Byte `i` of the copy after the splice: the lanes' first 20 bytes at `2 c`, else none written. -/
def spliceW (c i : Nat) : Option (Sym × Nat) :=
  if 2 * c ≤ i ∧ i < 2 * c + 8 then some (.load 2 0 8, i - 2 * c)
  else if 2 * c + 8 ≤ i ∧ i < 2 * c + 16 then some (.load 2 8 8, i - (2 * c + 8))
  else if 2 * c + 16 ≤ i ∧ i < 2 * c + 20 then some (.load 2 16 4, i - (2 * c + 16))
  else none

/-- Byte `i` of the result's block: the copy's. -/
def copyW (i : Nat) : Option (Sym × Nat) := some (.load 12 (8 * (i / 8)) 8, i % 8)

/-- The result's words: the `Vec`'s capacity, pointer and length, the fills. -/
def outWords (c : Nat) : List (Nat × Sym) :=
  [(0, .lit (nOf c)), (8, .ptr 13 0), (16, .lit (nOf c)), (24, .var 35), (32, .var 32),
    (40, .var 33), (48, .var 34)]

/-- **The checks of the walks** of the cell `c`, from the leaves' states. -/
def OkAll (c : Nat) (sE sA1 sC sY sB1 sP sT : SState) : Prop :=
  -- the entry: `malloc(16 n)`, then `allocA`
  callOk2 [] [(.rax, 30)] [] (entryC c) (allocA c) 12 sE lim0 [] [] = true ∧
  ((entryC c).dirty ++ lim0 ++ []).all (covered [] (exOf [(.rax, 30)] []) (entryC c) (allocA c)) = true ∧
  sE.reg .rsp = some (.ptr 0 0) ∧ sE.reg .rdi = some (.lit (16 * nOf c)) ∧
  -- `allocA` to `cpy`
  edgeOk2 [] (allocA c) (cpy c) 12 sA1 lim0 = true ∧
  ((allocA c).dirty ++ lim0).all (covered [] [] (allocA c) (cpy c)) = true ∧
  -- `memcpy`, then `bytesC`
  callOk2 [] [] [] (cpy c) (bytesC c) 12 sC lim0 [] [] = true ∧
  ((cpy c).dirty ++ lim0 ++ []).all (covered [] [] (cpy c) (bytesC c)) = true ∧
  sC.reg .rsp = some (.ptr 0 0) ∧ sC.reg .rdi = some (.var 30) ∧
  sC.reg .rsi = some (.var Reg64.rsi.idx) ∧ sC.reg .rdx = some (.lit (16 * nOf c)) ∧
  -- the fills and the splice, `malloc(16 n)`, then `allocB`
  callOk2 (fillσ c) [(.rax, 31)] [] (bytesC c) (allocB c) 13 sY (limB c) [] [] = true ∧
  ((bytesC c).dirty ++ limB c ++ []).all (covered (fillσ c) (exOf [(.rax, 31)] []) (bytesC c) (allocB c)) = true ∧
  sY.reg .rsp = some (.ptr 0 0) ∧ sY.reg .rdi = some (.lit (16 * nOf c)) ∧
  (∀ i < 16 * nOf c, findWrite 12 i sY.mem = spliceW c i) ∧
  -- `allocB` to `copyC`
  edgeOk2 [] (allocB c) (copyC c) 13 sB1 lim0 = true ∧
  ((allocB c).dirty ++ lim0).all (covered [] [] (allocB c) (copyC c)) = true ∧
  -- the cells copied, the result written
  edgeOk2 [] (copyC c) (tailC c) 14 sP (limC c) = true ∧
  ((copyC c).dirty ++ limC c).all (covered [] [] (copyC c) (tailC c)) = true ∧
  (∀ i < 16 * nOf c, findWrite 13 i sP.mem = copyW i) ∧
  (∀ w ∈ outWords c, ∀ i < 8, findWrite 1 (w.1 + i) sP.mem = some (w.2, i)) ∧
  -- the tail call of `free(copy)`
  tailOk fsz (tailC c).toCut sT lim0 = true ∧ sT.reg .rdi = some (.ptr 12 0)

/-- **The walks of the cell `c`** and their checks. -/
structure WalkSet (c : Nat) where
  sE : SState
  sA0 : SState
  sA1 : SState
  sC : SState
  sY : SState
  sB0 : SState
  sB1 : SState
  sP : SState
  sT : SState
  hE : run code (jumpTable code) cuts 0 (entryC c).S = some [⟨[], sE, .call "malloc" 24⟩]
  hA : run code (jumpTable code) cuts 24 (allocA c).S =
    some [⟨[(nz 30, true)], sA0, .call handleErrorLabel 409⟩, ⟨[(nz 30, false)], sA1, .at 31⟩]
  hC : run code (jumpTable code) cuts 31 (cpy c).S = some [⟨[], sC, .call "memcpy" 32⟩]
  hY : run code (jumpTable code) cuts 32 (bytesC c).S = some [⟨[], sY, .call "malloc" 302⟩]
  hB : run code (jumpTable code) cuts 302 (allocB c).S =
    some [⟨[(nz 31, true)], sB0, .call handleErrorLabel 413⟩, ⟨[(nz 31, false)], sB1, .at 304⟩]
  hP : run code (jumpTable code) cuts 304 (copyC c).S = some [⟨[], sP, .at 357⟩]
  hT : run code (jumpTable code) cuts 357 (tailC c).S = some [⟨[], sT, .out "free"⟩]
  ok : OkAll c sE sA1 sC sY sB1 sP sT

end

end ProverX64V3Clmul.Execute.PlaceValue
