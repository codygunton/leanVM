module

public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Common
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Xor`/`Mul` handler (x86-64): the back-solve's pieces

`BackOk` (`Xor.Body.Common`) runs from `3342` (`.LBB484_559`) in two pieces:

| piece | from | to |
|---|---|---|
| the tests (`TestsOk`) | `3342` | the first read `5400` (no back-solve), `Mul`'s back-solve `5384` (`AtSolve`), a stop |
| the back-solve (`SolveOk`) | `5384` (`.LBB484_809`) | the first read past its cover test `5403` or at it `6335`→`5403`, the error exit, a stop |

The tests: `Xor` (R15B `0`), or `ac` not covered (`used ≤ ac`), go to `5400`; else the state byte of
`ac`, then of `aa` and `ab` (each when covered: a cell past `used` reads unwritten). `ac` written
and exactly one of `aa`, `ab` written is `runArith`'s back-solve (`runArith_mul_solve`,
`runArith_mul_zero`): the code reaches `.LBB484_809` with R8 the written operand `k` and the
other's `u32` at `96(%rsp)`; otherwise `5400` with nothing changed (`runArith_xor`, `runArith_mul`).

The back-solve (`.LBB484_809` on): `k`'s word (`Mem::word`, `Cell::UNWRITTEN`'s past `used`); zero:
`ExecError::new(BackSolveThroughZero)` (`.LBB484_1161`, 7974) and the error exit; else
`c · k⁻¹` (`F64::inv` at 6209), its put at the other operand (`.LBB484_912`, 6292), then `aa`'s
cover test (6331 or, after `Mem::spread`, 6902) and `Mem::grow` (`.LBB484_920`, 6335) to `5403`.

`backOk_of_pieces`: the two pieces make `BackOk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E3.Xor

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Op maxCells Mem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun (pageCells cellBytes)

@[expose] public section

/-- The back-solve's known operand: the written one of `aa`, `ab`. -/
def knownOf (x : Mem GPow) (aa ab : Nat) : Nat := if x.isWritten aa then aa else ab

/-- The back-solve's unknown operand: the other one. -/
def unknownOf (x : Mem GPow) (aa ab : Nat) : Nat := if x.isWritten aa then ab else aa

variable [Host]

/-- **At `Mul`'s back-solve** (`5384`, `.LBB484_809`), the loop still at the entry's `s0`: `ac`
written, exactly one of `aa`, `ab`; R8 the written one (`knownOf`), the other's `u32` at
`96(%rsp)` (`unknownOf`); RAX `used`, RSI the pages, RDI the page table, RCX `ac`'s page and
RDX its offset there; RBP and R14 `aa`, R12 and
R13 `ab`, R15 the tag; `ac` at `112(%rsp)` and `128(%rsp)`. -/
structure AtSolve (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (a b cc : Nat)
    (m : MachineData) : Prop where
  run : XRun c s0 L m0 s0 m
  op : XOp c s0 false a b cc
  wc : s0.mem.isWritten (s0.r.fp + cc) = true
  wne : s0.mem.isWritten (s0.r.fp + a) ≠ s0.mem.isWritten (s0.r.fp + b)
  r8 : reg m .r8 = BitVec.ofNat 64 (knownOf s0.mem (s0.r.fp + a) (s0.r.fp + b))
  t96 : WordAt m.dmem (c.slot 96) 4 (unknownOf s0.mem (s0.r.fp + a) (s0.r.fp + b))
  rax : reg m .rax = BitVec.ofNat 64 s0.mem.used
  rsi : reg m .rsi = BitVec.ofNat 64 s0.mem.pages
  rdi : reg m .rdi = s0.hm.pt.ptr
  rcx : reg m .rcx = s0.hm.pg ((s0.r.fp + cc) / pageCells)
  rdx : reg m .rdx = BitVec.ofNat 64 (cellBytes * ((s0.r.fp + cc) % pageCells))
  rbp : reg m .rbp = BitVec.ofNat 64 (s0.r.fp + a)
  r14 : reg m .r14 = BitVec.ofNat 64 (s0.r.fp + a)
  r12 : reg m .r12 = BitVec.ofNat 64 (s0.r.fp + b)
  r13 : reg m .r13 = BitVec.ofNat 64 (s0.r.fp + b)
  tag : TagR15 false m
  c128 : WordAt m.dmem (c.slot 128) 8 (s0.r.fp + cc)
  c112 : WordAt m.dmem (c.slot 112) 8 (s0.r.fp + cc)

/-- What `BackOk` concludes: the first read (`ReadsAt`, `AtReads`), the error exit, a stop. -/
def BackPost (c : Ctx) (k : Nat) (s0 : LS) (L : Nat) (m0 : MachineData) (isXor : Bool)
    (a b cc : Nat) (st' : MachineState) : Prop :=
  (∃ s, ReadsAt k s0 a s st' ∧ AtReads c s0 L m0 isXor a b cc s st'.data) ∨
    XErr c k s0 L m0 isXor a b cc st' ∨ AtStop st'

/-- **The tests**: from `3342` as `BodyOk` gives it, the first read at its cover test with nothing
changed, `Mul`'s back-solve (`AtSolve`), or a stop. -/
def TestsOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L (isXor : Bool) a b cc m0 (st : MachineState),
    c.K = K → c.rt = rt → c.S = S → OpPre c s0 L (arithOp isXor a b cc) m0 →
    st.pc = Host.addrOf (k + 3342) → EntSt c s0 L m0 st.data →
    s0.r.fp + a < maxCells → s0.r.fp + b < maxCells → s0.r.fp + cc < maxCells →
    reg st.data .r14 = BitVec.ofNat 64 (s0.r.fp + a) →
    reg st.data .r13 = BitVec.ofNat 64 (s0.r.fp + b) →
    reg st.data .r8 = BitVec.ofNat 64 (s0.r.fp + cc) →
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ s, ReadsAt k s0 a s st' ∧ AtReads c s0 L m0 isXor a b cc s st'.data) ∨
      (isXor = false ∧ st'.pc = Host.addrOf (k + 5384) ∧ AtSolve c s0 L m0 a b cc st'.data) ∨
      AtStop st') st

/-- **The back-solve**: from `AtSolve` at `5384`, `BackPost` of `Mul`. -/
def SolveOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L a b cc m0 m,
    c.K = K → c.rt = rt → c.S = S → OpPre c s0 L (arithOp false a b cc) m0 →
    AtSolve c s0 L m0 a b cc m →
    Eventually (step1 Host.exe) (BackPost c k s0 L m0 false a b cc) ⟨m, Host.addrOf (k + 5384)⟩

/-- **The two pieces make `BackOk`.** -/
theorem backOk_of_pieces {K : MemWalkKit} {rt : Runtime} {S : Nat} (hT : TestsOk K rt S)
    (hS : SolveOk K rt S) : BackOk K rt S := by
  intro k hp c s0 L isXor a b cc m0 st hK hrt hSS hpre hpc hE ha hb hc h14 h13 h8
  refine (hT k hp c s0 L isXor a b cc m0 st hK hrt hSS hpre hpc hE ha hb hc h14 h13 h8).bind ?_
  rintro ⟨d, pc⟩ (hR | ⟨rfl, hpc', hA⟩ | hstop)
  · exact .done _ (.inl hR)
  · dsimp only at hpc'
    subst hpc'
    exact hS k hp c s0 L a b cc m0 d hK hrt hSS hpre hA
  · exact .done _ (.inr (.inr hstop))

end

#guard_axioms backOk_of_pieces

end ProverX64V3Clmul.Execute.WalkMem.E3.Xor
