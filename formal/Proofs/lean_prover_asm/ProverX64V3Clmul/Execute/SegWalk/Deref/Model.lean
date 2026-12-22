module

public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverAsm.Model.Execute.Machine

/-!
# `walk::<Segment>`'s `Deref` handler: the model's step, split at the machine's calls

`runOpS` of `Op.deref o1 o2 o3 mode` on a segment's machine, in the parts the code runs in order
(`Deref/Contract.lean` places each at its directives):

1. `a1 = fp + o1`, an `OutOfMemory` past `MAX_CELLS`; `read(a1)` (`SegMem.read`): the word `p`;
   `p` not in the base field a `WildPointer` (`asBase`);
2. `a2` (`a2Of`): `g_log_below(p, MAX_CELLS)` plus `o2` if below `MAX_CELLS`, else (or on a miss)
   `g_log_below(p · g^o2, MAX_CELLS)`, a miss a `WildPointer`;
3. `a3 = fp + o3`, an `OutOfMemory` past `MAX_CELLS`;
4. the mode's write (`writeOf`): `deref_cell(a2, a3)`, or `put(a2, g^(pc + 2))`,
   `put(a2, g^fp)` after `g_note` of the exponent;
5. `bump(a2)`, `bump(a3)`, `row(3)` (`bumpsRow`).

Left: `deref_step`, `runOpS (.deref …)` on `SegMem GPow` equal to these parts in sequence. A
`simp` over the whole `do` block, every match arm unfolded at once, ran out of 9 GB; prove it per
arm (`cellAt`, `asBase`, the first `g_log_below`, `cellAt`, the mode) with the monad's lemmas
specialised to `SegMem` (`Machine.readS c s = .ok ((s.read c).1, (s.read c).2.2)`, …).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine runOpS cellAt runAt maxCells Fault Run Op Plan asBase)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- `g_log_below(x, bound)`, or the fault `f` on a miss, the machine dropped with the fault. -/
def gLogOrM (s : SegMem GPow) (x : K) (bound : Nat) (f : Fault) : Except Fault (Nat × SegMem GPow) :=
  match s.gLogBelow x bound with
  | (some k, s') => .ok (k, s')
  | (none, _) => .error f

/-- **`DEREF`'s `a2`**: the base's exponent plus `o2`, or the exponent of `p · g^o2`. -/
def a2Of (s : SegMem GPow) (pAddr : K) (o2 : Nat) (p : E) : Except Fault (Nat × SegMem GPow) :=
  match s.gLogBelow pAddr maxCells with
  | (some b, s') =>
    if b + o2 < maxCells then .ok (b + o2, s')
    else gLogOrM s' (pAddr * g ^ o2) maxCells (.wildPointer p)
  | (none, s') => gLogOrM s' (pAddr * g ^ o2) maxCells (.wildPointer p)

/-- **`DEREF`'s write by its mode**: `deref_cell`, or `g^(pc + 2)`, `g^fp` into `a2`. -/
def writeOf (mode : DerefMode) (pc fp : Nat) (s : SegMem GPow) (a2 a3 : Nat) : SegMem GPow :=
  match mode with
  | .cell => s.derefCell a2 a3
  | .pc => ((s.gNote (pc + 2)).gPow (pc + 2)).2.put a2 (ofK ((s.gNote (pc + 2)).gPow (pc + 2)).1)
  | .fp => ((s.gNote fp).gPow fp).2.put a2 (ofK ((s.gNote fp).gPow fp).1)

/-- **`DEREF`'s counts and row**: `bump(a2)`, `bump(a3)`, the row of table `3`. -/
def bumpsRow (s : SegMem GPow) (a2 a3 : Nat) : SegMem GPow := (((s.bump a2).2.bump a3).2).row 3

end

end ProverX64V3Clmul.Execute.SegWalk.Deref
