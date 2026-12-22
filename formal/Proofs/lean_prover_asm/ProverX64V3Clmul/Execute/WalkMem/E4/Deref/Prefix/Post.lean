module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Model

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the prefix's end

The prefix runs from the handler's entry (`.LBB484_567`, 3387) through `a1 = fp + o1`,
`read(a1)`, the pointer's logarithm (the index's probe or `GPow::log_miss`, then the product
`p · g^o2`'s) and `a3 = fp + o3` to the mode's dispatch (`.LBB484_722`, 4854). There `DerefSt`:
the loop in `s'` (`E3.OpRun` from the entry), whose `Mem` is `derefA2`'s, and the registers and
spills the mode's code reads.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (maxCells asBase derefA2)

@[expose] public section

/-- The mode's byte in the op (`isa::DerefMode`'s discriminant). -/
def modeByte : DerefMode → Nat
  | .cell => 0
  | .pc => 1
  | .fp => 2

variable [Host]

/-- **At the mode's dispatch** (4854), the op `Deref { o1, o2, o3, mode }` entered at `m0` in `s`:
the loop in `s'` (`E3.OpRun`), `a1 = fp + o1` in range, its word `p` a base field element whose
`derefA2` is `a2` with the `Mem` `s'.mem`, `a2` and `a3 = fp + o3` in range, the run and the rows
as at the entry; R14 `a2`, R10 `a3`, R13 `pc + 2`; the read's count before it (Drow's `r1`) at
`720(%rsp)`, the mode's byte at `448(%rsp)`. -/
structure DerefSt (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (o1 o2 o3 : Nat)
    (mode : DerefMode) (s' : LS) (a2 : Nat) (m : MachineData) : Prop where
  run : E3.OpRun c s L m0 s' m
  lt1 : s.r.fp + o1 < maxCells
  log : ∃ pAddr, asBase (s.mem.read (s.r.fp + o1)).1 = some pAddr ∧
    derefA2 (s.mem.read (s.r.fp + o1)).2.2 (s.mem.read (s.r.fp + o1)).1 pAddr o2 = .ok (a2, s'.mem)
  lt2 : a2 < maxCells
  lt3 : s.r.fp + o3 < maxCells
  same : s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧ s'.hk = s.hk
  r14 : reg m .r14 = BitVec.ofNat 64 a2
  r10 : reg m .r10 = BitVec.ofNat 64 (s.r.fp + o3)
  r13 : reg m .r13 = BitVec.ofNat 64 (s.r.pc + 2)
  r1 : WordAt m.dmem (c.slot 720) 8 (s.mem.read (s.r.fp + o1)).2.1
  mode : WordAt m.dmem (c.slot 448) 1 (modeByte mode)

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
