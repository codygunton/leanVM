module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Assemble
public import ProverX64V3Clmul.Runtime.Ghost.Lift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Set` handler (x86-64) in a claim

`claim`: the handler's contract on a claim's ghost run (`claimCfgX`), so a segment of the claim's walk in the machine (`ghost_alloc`): it steps within the claim's bytes, and its
allocator calls are the claim's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith (ArithFrame)
open LeanVM.Parameters (E)

public section

/-- **`Set` in a claim**: from the machine's state `st` of the ghost entry `c.m0`, with the claim's blocks `bs` and the shared blocks `H`, which it only reads, the claim walks to an exit of the handler
(`Done`), or it stops. -/
theorem claim [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)} {m : MachineData} {k : Nat} {c : OpCtx} {o : Nat} {v : E}
    (hp : Placed code k) (hh : ∀ q, GBase S R W (fun _ ↦ False) m q → ¬ InHole q) (hI : HIn (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.toHCtx)
    (hC : Callees (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S) (hpre : OpPre c)
    (hS : SetAt c o v) (hF : ArithFrame c) (hfit : CountsFit 1 c.s) (hpc1 : c.pc + 1 < 2 ^ 32)
    (hrows : c.s.seg.rows 2 < 2 ^ 32) (hcnt : c.cnt < 2 ^ 32)
    {bs : List (BitVec 64 × Nat)} {st : MachineState} (hs : Sim S tb R W (fun _ ↦ False) m ⟨c.m0, Host.addrOf (k + 4650)⟩ st (bs ++ H)) {stop : MachineState → Prop} :
    ∃ j, AllocGo rt S tb (fun q ↦ R q ∨ InWords H q) W m (fun _ _ ↦ True) stop (Stands S tb R W (fun _ ↦ False) H m (Done (claimCfgX rt S tb R W (fun _ ↦ False) H m) k c o v)) j bs st :=
  ghost_alloc (set_spec hp (claim_ok hh) claim_full hI hC hpre (.inl fun _ h ↦ h) hS hF hfit hpc1 hrows hcnt) bs st hs

end

#guard_axioms claim

end ProverX64V3Clmul.Execute.SegWalk.Set
