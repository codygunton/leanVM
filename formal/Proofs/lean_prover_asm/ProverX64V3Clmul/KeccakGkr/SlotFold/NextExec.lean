module

public import ProverX64V3Clmul.Field.Powers.Exec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure0Next
public meta import ProverX64V3Clmul.Field.Powers.Exec
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.Closure0Closure0Next
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `slot_sumcheck`'s `FlatMap::next`: walks (x86-64)

`Closure0Closure0Next.code`, `<FlatMap<Iter<[F192; 128]>, Map<Range<usize>, _>, _> as
Iterator>::next(out, it)` (RDI, RSI), the iterator `slot_sumcheck`'s `fold` collects: for each pair
of slots `pair` (128 entries), the 64 entries `interp(pair[z], pair[64 + z], c)`. The iterator's
120 bytes: the front inner iterator (`pair` at `0`, `0` for none; `c` at `8`; the range at `32`,
`40`), the back one (`48` to `96`, never set by `fold`), the slice iterator (`96`, `104`) and `&c`
(`112`). The result's 32 bytes: the tag (`1` for an entry) at `0`, the entry at `8`.

One push (a frame of `8` bytes with the return address's `8`), then

- the front's next index `idx < end` (`start` stored back as `idx + 1`; `idx ≥ 64` panics, never
  under `NextPre`), else the front cleared;
- else the next pair from the slice (cut `rC`, at directive `27`): the front set to `(pair, c, 1,
  64)`, index `0`;
- else the back's (none: the result's tag `0`);
- the entry at index `idx` (cut `nC`, directive `39`: `lo = pair[idx]` region 4, `hi =
  pair[idx + 64]` region 5): `F192`'s product `c · (lo + hi)` inlined, cut before its first
  `vpshufb` (`aC`, directive `76`, the unreduced product's qwords as ghosts), then `lo` added and
  the entry stored.

Ghosts: `0` to `17` fixed; `18` the reduction table; `19` `&c` (at `rC`); `20` `pair`; `21`, `22`
`lo`'s and `hi`'s addresses; `23` `idx`; `24` `idx + 64`; `25` to `27` `lo`'s limbs; `44` to `49` the unreduced product's
qwords: `d_0`'s and `d_1`'s low (`44`, `45`) and high (`46`, `47`), `d_2`'s low and high (`48`,
`49`).
-/

namespace ProverX64V3Clmul.KeccakGkr.SlotFold.Next

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.Closure0Closure0Next
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- The reduction table's label. -/
def tableLabel : Label := ".LCPI259_0"

def labs : List (Label × Nat) := [(tableLabel, 16)]

def tableWords : List Write := [⟨3, 0, 8, .lit gSpillLo⟩, ⟨3, 8, 8, .lit gSpillHi⟩]

/-- The entry: the frame, the result (32 bytes), the iterator (120 bytes, its back inner iterator
none), the table. -/
def entryC : Cut2 :=
  Cut2.entry 8 [(Reg64.rdi.idx, 32), (Reg64.rsi.idx, 120)] labs (tableWords ++ [⟨2, 48, 8, .lit 0⟩]) 0
    [3] [alignFact 3 16]

def baseRs : List (Nat × Nat) := [(17, 16), (5, 32), (4, 120), (18, 16)]

def baseWords : List Write := ⟨0, 8, 8, .var 16⟩ :: tableWords

/-- The callee-saved registers, the caller's. -/
def keep : List (Reg64 × Sym) := [.rbx, .rbp, .r12, .r13, .r14, .r15].map fun r => (r, .var r.idx)

/-- The next pair from the slice: `c` (region 4) through `&c`, the pair `20`. -/
def rC : Cut2 where
  i := 27
  rs := baseRs ++ [(19, 24)]
  regs := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .var 20), (.rcx, .ptr 4 0)] ++ keep
  words := baseWords
  bounds := [alignFact 3 16]
  dirty := [(0, 0, 8), (2, 0, 120)]
  labels := [(tableLabel, 3)]
  ro := [3, 4]

/-- `p + 8 (3 x)`: the address of entry `x` of the pair at `p`. -/
def addrS (p x : Sym) : Sym :=
  .bin .add .W64 p (.bin .mul .W64 (.bin .add .W64 x (.bin .mul .W64 x (.lit 2))) (.lit 8))

/-- `lo`'s address: `pair + 8 (3 idx)`. -/
def loA : Sym := addrS (.var 20) (.var 23)

/-- `hi`'s address: `pair + 8 (3 (idx + 64))`. -/
def hiA : Sym := addrS (.var 20) (.var 24)

/-- The entry at index `idx`: `lo` (region 4), `hi` (region 5). -/
def nC : Cut2 where
  i := 39
  rs := baseRs ++ [(21, 24), (22, 24)]
  regs := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0), (.rdx, .var 20), (.rax, .var 23),
    (.rcx, .var 24)] ++ keep
  words := baseWords
  bounds := [alignFact 3 16]
  aliases := [(loA, 4, 0), (hiA, 5, 0)]
  dirty := [(0, 0, 8), (2, 0, 120)]
  labels := [(tableLabel, 3)]
  ro := [3, 4, 5]

def tableV : List Sym := [.lit gSpillLo, .lit gSpillHi]

/-- Before the first `vpshufb`: the unreduced product's qwords (ghosts `44` to `49`), `lo`'s limbs
(`25` to `27`), the result's tag written. -/
def aC : Cut2 where
  i := 76
  rs := baseRs ++ [(21, 24), (22, 24)]
  regs := [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0), (.rax, .var 27)] ++ keep
  vregs := [(.mm5, tableV), (.mm3, [.bin .shr .W64 (.var 46) (.lit 60), .bin .shr .W64 (.var 47) (.lit 60)]),
    (.mm4, [.var 44, .var 45]), (.mm2, [.var 46, .var 47]), (.mm1, [.var 48, .var 49]),
    (.mm0, [.var 25, .var 26])]
  words := baseWords ++ [⟨1, 0, 8, .lit 1⟩]
  bounds := [alignFact 3 16]
  dirty := [(0, 0, 8), (1, 0, 8), (2, 0, 120)]
  labels := [(tableLabel, 3)]
  ro := [3, 4, 5]

end

sym_walk wEntry := run code (jumpTable code) [27, 39] entryC.i entryC.S
sym_walk wR := run code (jumpTable code) [39] rC.i rC.S
sym_walk wN := run code (jumpTable code) [76] nC.i nC.S
sym_walk wA := run code (jumpTable code) [] aC.i aC.S

@[expose] public section

/-- A register of a leaf state, `0` if unknown. -/
def regOf (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- Lane `j` of a vector register of a leaf state, `0` if unknown. -/
def laneOf (S : SState) (r : RegMm) (j : Nat) : Sym := ((vlookup r S.vregs).bind (·[j]?)).getD (.lit 0)

/-- To the next pair from the slice: `&c`, the pair. -/
def σR : List (Nat × Sym) := [(19, .load 2 112 8), (20, .load 2 96 8)]

/-- To the entry from the front: the pair, `lo`, `hi`, `idx`, `idx + 64`. -/
def σF : List (Nat × Sym) :=
  [(20, .load 2 0 8), (21, addrS (.load 2 0 8) (.load 2 32 8)),
    (22, addrS (.load 2 0 8) (.bin .add .W64 (.load 2 32 8) (.lit 64))), (23, .load 2 32 8),
    (24, .bin .add .W64 (.load 2 32 8) (.lit 64))]

/-- To the entry from a new pair: index `0`. -/
def σRn : List (Nat × Sym) :=
  [(21, addrS (.var 20) (.lit 0)), (22, addrS (.var 20) (.lit 64)), (23, .lit 0), (24, .lit 64)]

end

public section

/-- `None`, the front none. -/
theorem ok_e_ret0 : exitOk 8 entryC.toCut wEntry.S0 (.var 16) [(0, 0, 8), (1, 0, 8)] = true ∧
    wEntry.S0.mem = [⟨1, 0, 8, .lit 0⟩, ⟨0, 0, 8, .var 0⟩] := by heavy_decide

/-- `None`, the front cleared. -/
theorem ok_e_ret2 : exitOk 8 entryC.toCut wEntry.S2 (.var 16) [(0, 0, 8), (1, 0, 8), (2, 0, 8)] = true ∧
    wEntry.S2.mem = [⟨1, 0, 8, .lit 0⟩, ⟨2, 0, 8, .lit 0⟩, ⟨0, 0, 8, .var 0⟩] := by heavy_decide

theorem ok_e_r1 : edgeOkF 18 σR entryC rC 4 wEntry.S1 [(0, 0, 8)] = true ∧
    (entryC.dirty ++ [(0, 0, 8)]).all (covered σR [] entryC rC) = true ∧
    wEntry.S1.mem = [⟨0, 0, 8, .var 0⟩] := by heavy_decide

theorem ok_e_r3 : edgeOkF 18 σR entryC rC 4 wEntry.S3 [(0, 0, 8), (2, 0, 8)] = true ∧
    (entryC.dirty ++ [(0, 0, 8), (2, 0, 8)]).all (covered σR [] entryC rC) = true ∧
    wEntry.S3.mem = [⟨2, 0, 8, .lit 0⟩, ⟨0, 0, 8, .var 0⟩] := by heavy_decide

theorem ok_e_n : edgeOkF 18 σF entryC nC 4 wEntry.S6 [(0, 0, 8), (2, 32, 40)] = true ∧
    (entryC.dirty ++ [(0, 0, 8), (2, 32, 40)]).all (covered σF [] entryC nC) = true ∧
    wEntry.S6.mem = [⟨2, 32, 8, .bin .add .W64 (.load 2 32 8) (.lit 1)⟩, ⟨0, 0, 8, .var 0⟩] := by
  heavy_decide

theorem ok_r : edgeOkF 18 σRn rC nC 4 wR.S0 [(2, 0, 48), (2, 96, 104)] = true ∧
    (rC.dirty ++ [(2, 0, 48), (2, 96, 104)]).all (covered σRn [] rC nC) = true ∧
    wR.S0.mem = [⟨2, 32, 8, .lit 1⟩, ⟨2, 40, 8, .lit 64⟩, ⟨2, 16, 8, .load 4 8 8⟩,
      ⟨2, 8, 8, .load 4 0 8⟩, ⟨2, 24, 8, .load 4 16 8⟩, ⟨2, 0, 8, .var 20⟩,
      ⟨2, 96, 8, .bin .add .W64 (.var 20) (.lit 3072)⟩] := by heavy_decide

theorem ok_a : exitOk 8 aC.toCut wA.S0 (.var 16) [(1, 8, 32)] = true := by heavy_decide

end

end ProverX64V3Clmul.KeccakGkr.SlotFold.Next
