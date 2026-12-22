module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Post

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the modes' end

The modes run from the dispatch (`.LBB484_722`, 4854) in `DerefSt` to the bumps
(`.LBB484_791`, 5262) in `ModeSt`: the loop in `s'`, whose `Mem` is `derefMode`'s of the one at the
dispatch, R13 `a2`, R15 `a3`, RSI the `Mem`; or to the error exit (7658) in `E3.OpErr`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (maxCells asBase derefA2 derefMode)
open LeanVM.Semantics (DerefMode)

@[expose] public section

variable [Host]

/-- **At the bumps** (5262), the op `Deref { o1, o2, o3, mode }` entered at `m0` in `s`: the loop
in `s'` (`E3.OpRun`), `a1 = fp + o1` in range, its word `p` a base field element whose `derefA2`
is `a2` with a `Mem` `x`, `derefMode` of `x` the `Mem` `s'.mem`, `a2` and `a3 = fp + o3` in range,
the run and the rows as at the entry; R13 `a2`, R15 `a3`, RSI the `Mem`; the read's count before
it (Drow's `r1`) at `720(%rsp)`. -/
structure ModeSt (c : Ctx) (s : LS) (L : Nat) (m0 : MachineData) (o1 o2 o3 : Nat)
    (mode : DerefMode) (s' : LS) (a2 : Nat) (m : MachineData) : Prop where
  run : E3.OpRun c s L m0 s' m
  lt1 : s.r.fp + o1 < maxCells
  log : ∃ pAddr x, asBase (s.mem.read (s.r.fp + o1)).1 = some pAddr ∧
    derefA2 (s.mem.read (s.r.fp + o1)).2.2 (s.mem.read (s.r.fp + o1)).1 pAddr o2 = .ok (a2, x) ∧
    derefMode x s.r a2 (s.r.fp + o3) mode = .ok s'.mem
  lt2 : a2 < maxCells
  lt3 : s.r.fp + o3 < maxCells
  same : s'.r = s.r ∧ s'.ks = s.ks ∧ s'.es = s.es ∧ s'.rh = s.rh ∧ s'.hk = s.hk
  r13 : reg m .r13 = BitVec.ofNat 64 a2
  r15 : reg m .r15 = BitVec.ofNat 64 (s.r.fp + o3)
  rsi : reg m .rsi = c.ma
  r1 : WordAt m.dmem (c.slot 720) 8 (s.mem.read (s.r.fp + o1)).2.1

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
