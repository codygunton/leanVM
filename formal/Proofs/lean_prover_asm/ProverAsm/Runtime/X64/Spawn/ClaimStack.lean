module

public import Bridge.ProverAsm.StatementX64.Functions
public import ProverAsm.Runtime.X64.Spawn.ClaimStackData
import ProverAsm.Heavy

/-!
# C12.05: the stack of the pool's claims and of a worker's start, read from the placed code

The ingested code modules (`Bridge/ProverX64V3Clmul/Code`) have the code of the pinned prover's functions. From it the kernel
reads, for a function `f`:

- `ownFrame`: its frame below its entry RSP: the return address, the pushes, the `sub rsp` and the stack probe of its
  prologue, and an `and rsp` alignment at its worst (the first 80 instructions);
- `callKinds`: its calls and tail jumps, each a direct callee, a call into the C library (a PLT or GOT call), or an
  indirect call.

`claimTable` (written by a script from the assembly, checked here entry by entry) bounds, for each function `f` in the
closure of the claims, `a`: the deepest chain of its own frames below `f`'s entry, and `b`: the offset below `f`'s entry
of the deepest call into the C library, which takes `rt.budget + 8` more. The stack that `f` needs is `max a (b + budget)`.
The check `entryOk` is the local inequality at each function, so `a` and `b` are upper bounds for every chain of
direct calls (the table is acyclic), if the callees named in `stopLabels` are left out: they are `core::panicking`'s
and the unwinder's, which a run that returns does not enter (a run ends at a stop entry).

**Not followed**: an indirect call (`indirectSites` lists the functions of the closure that have one: `std`'s `Once`
slow path and lock contention, and `drain`'s call of the claim). The claims do not take those paths in a run that returns
(the `Once` words are complete, the locks free).

**What the list `dispatchedClaims` is**: the functions that `drain` calls through a vtable, found in the pinned assembly
from the dispatch sites that a run to `ood_sample` can reach: the functions that call `drain` (the three of `Table::fill`
for the build, `transform`, `DeepPass::with_message`, `replicate`, `mle_eval_par`, `fill_eq_table`) and the vtables
(`.Lanon…`) that they take, whose `.quad` words are the claims' shims. The vtables are in the relocated read-only data,
which the Lean inventory does not have: the list is read from the assembly and is not checked here.
-/

namespace ProverAsm.Runtime.X64.Spawn

open Kraken.X64

@[expose] public section

/-- A local label of a function. -/
def isLocalLabel (l : String) : Bool := l.toList.take 2 == ['.', 'L']

/-- A call into the C library by the procedure linkage table. -/
def isPltLabel (l : String) : Bool := l.toList.reverse.take 4 == ['T', 'L', 'P', '@']

/-- What a call is. -/
inductive CallKind where
  | direct (l : String)
  | lib
  | indirect

/-- The calls and tail jumps of a function's code. -/
def callKinds (c : List Directive) : List CallKind :=
  c.filterMap fun d ↦ match d with
    | .instr (.regular _ _ (.call (.rel (.sub (.label l) _)))) => some (if isPltLabel l then .lib else .direct l)
    | .instr (.regular _ _ (.call (.mem ⟨some .rip, none, .sub (.label _) _, none⟩))) => some .lib
    | .instr (.regular _ _ (.call _)) => some .indirect
    | .instr (.regular _ _ (.jmp (.rel (.sub (.label l) _)))) =>
      if isLocalLabel l then none else some (if isPltLabel l then .lib else .direct l)
    | _ => none

/-- The frame of a function from its first instructions: the return address, the pushes, the stack probe, `sub rsp`, and
`and rsp, -k` at its worst. `skip`: the probe's loop step `sub 4096, rsp` follows. -/
def frameScan : List Directive → Nat → Nat → Bool → Nat
  | [], _, acc, _ => acc
  | d :: r, fuel, acc, skip =>
    match fuel with
    | 0 => acc
    | fuel + 1 =>
      match d with
      | .instr (.regular .W64 .W64 (.push _)) => frameScan r fuel (acc + 8) skip
      | .instr (.regular .W64 .W64 (.sub (.reg (.low .r11 .W64)) (.imm (.int64 k)))) =>
        frameScan r fuel (acc + k.toNatClampNeg) true
      | .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k)))) =>
        if skip && k.toNatClampNeg == 4096 then frameScan r fuel acc skip
        else frameScan r fuel (acc + k.toNatClampNeg) false
      | .instr (.regular .W64 .W64 (.and (.reg (.low .rsp .W64)) (.imm (.int64 k)))) =>
        frameScan r fuel (acc + (k.toInt.natAbs - 8)) skip
      | .instr _ => frameScan r fuel acc skip
      | _ => frameScan r (fuel + 1) acc skip

/-- A function's frame below its entry RSP, with the return address. -/
def ownFrame (c : List Directive) : Nat := frameScan c 80 8 false

/-- One entry of `claimTable` is true of the code `c` of its function. -/
def entryOkC (c : List Directive) (e : String × Nat × Nat × Option Nat) : Bool :=
  ownFrame c == e.2.1 && e.2.1 ≤ e.2.2.1 &&
    (callKinds c).all fun k ↦ match k with
      | .indirect => true
      | .lib => match e.2.2.2 with | some y => e.2.1 + 8 ≤ y | none => false
      | .direct g =>
        stopLabels.contains g ||
          match claimTable.find? (·.1 == g) with
          | none => false
          | some (_, _, a', b') =>
            e.2.1 + a' ≤ e.2.2.1 &&
              match b' with
              | none => true
              | some x => match e.2.2.2 with | some y => e.2.1 + x ≤ y | none => false

/-- The stack that the function of `claimTable` needs with a budget `B` for the library. -/
def claimNeed (l : String) (B : Nat) : Option Nat :=
  (claimTable.find? (·.1 == l)).map fun e ↦ max e.2.2.1 (e.2.2.2.getD 0 + B)

end

end ProverAsm.Runtime.X64.Spawn
