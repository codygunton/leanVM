module

public import ProverAsm.Prove.Exec.G0.Cuts
public meta import ProverAsm.Prove.Exec.G0.Cuts

/-!
# `cpu::prove_execution`, pieces G6 to G9: the cuts' common shape

Every cut of G6 to G9 is anchored at the function's entry, as G0's (`G0.mk`): region `0` the frame (`2952`
bytes from ghost `17`, frame slot `o(%rsp)` at region offset `o + 8`), `1` the result (RDI's `296` bytes), `2`
the run (RDX's), `3` `keccak_blocks`' `Vec` (RCX's), `4` `free`'s GOT slot (ghost `18`), then the piece's own:
the GOT slots of `malloc`, `memcpy`, `memset` (ghosts `19` to `21`, label regions) where a walk calls them,
and the heap and read-only regions it reads.

The words every cut knows: the pushed registers and the return address (`G0.keepWords`), `free`'s GOT slot's
word (`G0.gotW`) and the result's address at `1816(%rsp)` (`resW`), which G9 writes through. The frame below
the return address and the result are dirty (`dBase`): the pieces before G6 wrote both.
-/

namespace ProverAsm.Prove.Exec.G6

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The result's address at `1816(%rsp)`. -/
def resW : List Write := [⟨0, 1824, 8, .ptr 1 0⟩]

/-- `Table::n_committed_columns` of the five tables' vtables (slot `24`): `Arith` (both of its instances share
`.Lanon…256`), `SetTable`, `DerefTable`, `JumpTable`, `KeccakTable`. -/
def nccLabels : List (Label × Label) :=
  [(".Lanon.fa7bb112913a791c48da4d7d7df50f96.256",
      "_RNvXs_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB4_5ArithNtB4_5Table19n_committed_columns"),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.258",
      "_RNvXs0_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_8SetTableNtB5_5Table19n_committed_columns"),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.259",
      "_RNvXs1_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_10DerefTableNtB5_5Table19n_committed_columns"),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.260",
      "_RNvXs2_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_9JumpTableNtB5_5Table19n_committed_columns"),
    (".Lanon.fa7bb112913a791c48da4d7d7df50f96.261",
      "_RNvXs3_NtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul6tablesNtB5_11KeccakTableNtB5_5Table19n_committed_columns")]

/-- The tables' first committed columns (`.Lanon…222`, six words). -/
def colStarts : List Nat := [6, 21, 36, 44, 59, 73]

/-- `.LCPI325_8`'s two words, the reduction's nibble table. -/
def lcpiWords : List Nat := [7815787534036572928, 14112292170975327407]

/-- The regions every cut has: the frame, the result, the run, `keccak_blocks`' `Vec` (`0` to `3`); the GOT slots
of `free`, `malloc`, `memcpy`, `memset` (`4` to `7`, ghosts `18` to `21`); `.LCPI325_8` (`8`, ghost `23`), the
column starts (`9`, ghost `24`) and the five vtables' first `32` bytes (`10` to `14`, ghosts `33` to `37`). -/
def rsBase : List (Nat × Nat) :=
  [(17, G0.frameSize + 8), (Reg64.rdi.idx, 296), (Reg64.rdx.idx, 296), (Reg64.rcx.idx, 24), (18, 8), (19, 8),
    (20, 8), (21, 8), (23, 16), (24, 48), (33, 32), (34, 32), (35, 32), (36, 32), (37, 32)]

/-- The base's label regions. -/
def labsBase : List (Label × Nat) :=
  [(gotLabel "free", 4), (gotLabel "malloc", 5), (gotLabel "memcpy", 6), (gotLabel "memset", 7),
    (".LCPI325_8", 8), (".Lanon.fa7bb112913a791c48da4d7d7df50f96.222", 9)] ++
    nccLabels.mapIdx fun k p => (p.1, 10 + k)

/-- The base's read-only words: the GOT slots, `.LCPI325_8`, the column starts, the vtables' slot `24`. -/
def roWords : List Write :=
  G0.gotW ++ [⟨5, 0, 8, .label "malloc"⟩, ⟨6, 0, 8, .label "memcpy"⟩, ⟨7, 0, 8, .label "memset"⟩] ++
    lcpiWords.mapIdx (fun j v => ⟨8, 8 * j, 8, .lit v⟩) ++ colStarts.mapIdx (fun j v => ⟨9, 8 * j, 8, .lit v⟩) ++
    nccLabels.mapIdx fun k p => ⟨10 + k, 24, 8, .label p.2⟩

/-- The frame below the return address, the result, the run and the `Vec`: dirty. -/
def dBase : List (Nat × Nat × Nat) := [(0, 0, 2944), (1, 0, 296), (2, 0, 296), (3, 0, 24)]

/-- The frame's 16-byte aligned slots: RSP is a multiple of `16` in the body (the entry's `8` modulo `16`, six
pushes, `2888`), so offset `o` of region `0` is aligned when `o` is `8` modulo `16` (`vmovdqa`, `vmovaps`);
`.LCPI325_8` is 16-byte aligned. -/
def frameAlign : List (Sym × Nat) :=
  alignFact 8 16 :: (List.range 184).map fun j => alignFactAt 0 (16 * j + 8) 16

/-- A walk's leaves, read off its `sym_walk` theorem (the kernel reduces it to the literal list). -/
def leavesOf {o : Option (List Leaf)} {lv : List Leaf} (_ : o = some lv) : List Leaf := lv

/-- The leaf's value of a register, of a vector register's lane. -/
def regOf (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

def laneOf (S : SState) (r : RegMm) (j : Nat) : Sym := ((S.vreg r).getD []).getD j (.lit 0)

/-- A new region's base as `σ` gives it when a register points `o` bytes into it: `x - o`, `x` the register's value
(`tsub` reads a pointer into a new region off such a difference, `ptrSub`). -/
def subBase (x : Sym) (o : Nat) : Sym := .bin .sub .W64 x (.lit o)

/-- The ghosts of `B`'s registers from the leaf `S`: each `.var j` register's value, and with `fresh` each register
pointing into one of `B`'s regions past the base, that region's base (`subBase` past its start). -/
def autoσ (B : Cut2) (S : SState) (fresh : Bool) : List (Nat × Sym) :=
  B.regs.filterMap fun q => match q.2 with
    | .var j => if 18 ≤ j then some (j, regOf S q.1) else none
    | .ptr r o => if fresh && 15 ≤ r then (B.rs[r]?).map fun x =>
        (x.1, if o = 0 then regOf S q.1 else subBase (regOf S q.1) o.toNat) else none
    | _ => none

/-- A walk's leaf against the cut its stop names (`tgt`), the ghosts from the leaf (`autoσ`): `B` new past the base
(`fresh`) when it has a region past the base and `A` has none or `B` is a loop's head (`heads`, the next element);
a call's callee writes `clim` of its return. -/
def leafOk (A : Cut2) (tgt : Nat → Option Cut2) (heads : List Nat) (clim : Nat → List (Nat × Nat × Nat))
    (lf : Leaf) : Bool :=
  let fr (B : Cut2) : Bool := decide (15 < B.rs.length) && (A.rs.length == 15 || heads.contains B.i)
  let p (B : Cut2) : Nat := if fr B then 15 else B.rs.length
  match lf.stop with
  | .at i => match tgt i with
    | some B => edgeOk2 (autoσ B lf.S (fr B)) A B (p B) lf.S A.dirty
    | none => false
  | .call _ i => match tgt i with
    | some B => callOk2 (autoσ B lf.S (fr B)) [] [] A B (p B) lf.S A.dirty (clim i) []
    | none => false
  | _ => false

/-- A stop cut (a panic's call, or `handle_error` after a failed allocation): the base only. -/
def stopCut (i : Nat) : Cut2 where
  i := i
  rs := rsBase
  regs := [(.rsp, .ptr 0 8)]
  words := G0.keepWords ++ roWords ++ resW
  dirty := dBase
  labels := labsBase
  ro := List.range' 4 11
  bounds := frameAlign

/-- The base's regions. -/
def nBase : Nat := 15

/-- A cut of G6 to G9: the base regions then `extra` (each dirty whole, `born` the born ones), the words
`G0.keepWords`, `roWords`, `resW` and `words`. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (extra : List (Nat × Nat) := []) (words : List Write := [])
    (ret : Nat := 0) (born : List Nat := []) (aliases : List (Sym × Nat × Int) := [])
    (bounds : List (Sym × Nat) := []) (vregs : List (RegMm × List Sym) := []) : Cut2 where
  i := i
  ret := ret
  rs := rsBase ++ extra
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := G0.keepWords ++ roWords ++ resW ++ words
  dirty := dBase ++ (List.range extra.length).map fun j => (nBase + j, 0, (extra.getD j (0, 0)).2)
  born := born
  labels := labsBase
  ro := List.range' 4 11
  aliases := aliases
  bounds := frameAlign ++ bounds

end

end ProverAsm.Prove.Exec.G6
