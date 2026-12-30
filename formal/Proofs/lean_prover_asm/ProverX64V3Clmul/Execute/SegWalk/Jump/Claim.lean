module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Spec
public import ProverX64V3Clmul.Runtime.Ghost.Lift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64) in a claim

`claim`: the handler's contract on a claim's ghost run (`claimCfgX`), so a segment of the claim's walk in the machine (`ghost_alloc`): it steps within the claim's bytes, and its
allocator calls are the claim's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM.Semantics
open ProverAsm.Model.Execute (Run Plan)

public section

/-- **`Jump` in a claim**: from the machine's state `st` of the ghost entry `c.m0`, with the claim's blocks `bs` and the shared blocks `H`, which it only reads, the claim walks to an exit of the handler
(`Done`), or it stops. -/
theorem claim [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)} {m : MachineData} {k : Nat} {c : OpCtx} {plan : Plan} {ks : Array KeccakState} {r : Run} {oc od of : Nat}
    (hp : Placed code k) (hh : ∀ q, GBase S R W (fun _ ↦ False) m q → ¬ InHole q) (hI : HIn (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.toHCtx)
    (hcs : CacheSound c.s) (hlen : Reads (claimCfgX rt S tb R W (fun _ ↦ False) H m) (InRange (lenAddr c) 8))
    (hE : ExecErrorNewE (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S)
    (hK : ReadKE (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S) (hC : RowKit.Callees (claimCfgX rt S tb R W (fun _ ↦ False) H m) Row.jumpT c.rt c.S)
    (hFd : FindE (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S) (hCi : CacheInsertE (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S)
    (hRd : ReadsOff c.toHCtx (rowBlocks c.rs)) (HP : OpPre c)
    (hJ : JumpAt c oc od of) (hfr : JumpFrame c) (hplan : PlanLen c plan)
    (hpcLt : c.pc + 1 < 2 ^ 32) (hrows : c.s.seg.rows 4 < 2 ^ 32) (hfit : CountsFit 3 c.s)
    (hcnt : c.cnt < 2 ^ 32)
    (hRo : ∀ p, RoByte p → ¬ InRegions (rowBlocks c.rs) p) (hpc : r.pc = c.pc) (hfp : r.fp = c.fp)
    {bs : List (BitVec 64 × Nat)} {st : MachineState} (hs : Sim S tb R W (fun _ ↦ False) m ⟨c.m0, Host.addrOf (k + 4782)⟩ st (bs ++ H)) {stop : MachineState → Prop} :
    ∃ j, AllocGo rt S tb (fun q ↦ R q ∨ InWords H q) W m (fun _ _ ↦ True) stop (Stands S tb R W (fun _ ↦ False) H m (Done (claimCfgX rt S tb R W (fun _ ↦ False) H m) k c plan ks r oc od of)) j bs st :=
  ghost_alloc (jump_spec hp (claim_ok hh) claim_full hI hcs hlen hE hK hC hFd hCi hRd HP (.inl fun _ h ↦ h) hJ hfr hplan hpcLt hrows hfit hcnt hRo hpc hfp) bs st hs

end

#guard_axioms claim

end ProverX64V3Clmul.Execute.SegWalk.Jump
