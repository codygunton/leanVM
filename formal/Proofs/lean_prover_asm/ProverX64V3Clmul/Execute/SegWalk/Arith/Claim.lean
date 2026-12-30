module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Assemble
public import ProverX64V3Clmul.Runtime.Ghost.Lift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64) in a claim

`claim`: `arith_spec` on a claim's ghost run (`claimCfgX`), so a segment of the claim's walk in the machine (`ghost_alloc`): it steps within the claim's bytes, and
its allocator calls are the claim's. `isXor` selects `XOR` or `MUL`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM.Semantics
open ProverAsm.Model.Execute (runArithS Run)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`Xor`/`Mul` in a claim**: from the machine's state `st` of the ghost entry `c.m0`, with the claim's blocks `bs` and the shared blocks `H` that it only reads, the claim walks to the back edge with the
model's step, to an error exit with the model's fault (`Spec`), or it stops. -/
theorem claim [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)} {m : MachineData} {k : Nat} {c : OpCtx} {isXor : Bool} {r : Run} {a b c' : Nat}
    (hp : Placed code k) (hh : ∀ q, GBase S R W (fun _ ↦ False) m q → ¬ InHole q) (hI : HIn (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.toHCtx) (hC : Callees (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S)
    (hpre : OpPre c) (hA0 : ArithAt c isXor a b c') (hfr : ArithFrame c) (hpcLt : c.pc + 1 < 2 ^ 32)
    (hrows : c.s.seg.rows (if isXor then 0 else 1) < 2 ^ 32) (hfit : CountsFit 3 c.s) (hcnt : c.cnt < 2 ^ 32) (hpc : r.pc = c.pc) (hfp : r.fp = c.fp)
    {bs : List (BitVec 64 × Nat)} {st : MachineState} (hs : Sim S tb R W (fun _ ↦ False) m ⟨c.m0, Host.addrOf (k + 4510)⟩ st (bs ++ H)) {stop : MachineState → Prop} :
    ∃ j, AllocGo rt S tb (fun q ↦ R q ∨ InWords H q) W m (fun _ _ ↦ True) stop (Stands S tb R W (fun _ ↦ False) H m fun g ↦
      (g.pc = Host.addrOf (k + 9534) ∧ ∃ r' s',
        runArithS (M := SegMem GPow) isXor r a b c' c.s = .ok (r', s') ∧
        OpNext c (fw c) s' r'.pc r'.fp (if isXor then 0 else 1)
          (drowFields c.pc c.fp (ProverAsm.Model.Trace.readCountsN [c.fp + a, c.fp + b, c.fp + c']
            (ProverAsm.Model.Segments.segCnt c.s)) c.cnt) g.data) ∨
      (∃ e ∈ errExits, g.pc = Host.addrOf (k + e) ∧ ∃ f,
        runArithS (M := SegMem GPow) isXor r a b c' c.s = .error f ∧
        OpErrOut c (fw c) (faultTag f) e g.data) ∨ ProverAsm.Statement.AtAllocFailure g) j bs st :=
  ghost_alloc (arith_spec (claim_ok hh) claim_full hI hp hC hpre (.inl fun _ h ↦ h) hA0 hfr hpcLt hrows hfit hcnt hpc hfp) bs st hs

end

#guard_axioms claim

end ProverX64V3Clmul.Execute.SegWalk.Arith
