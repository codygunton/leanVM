module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Proof
public import ProverX64V3Clmul.Runtime.Ghost.Lift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64) in a claim

`claim`: the handler's contract on a claim's ghost run (`claimCfgX`), the shared blocks `H` read only; so a segment of the claim's walk in the machine (`ghost_alloc`): it steps within the claim's bytes, and its
allocator calls are the claim's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open LeanVM.Semantics (DerefMode KeccakState)
open ProverAsm.Model.Execute (Run Plan)

public section

/-- **`Deref` in a claim**: from the machine's state `st` of the ghost entry `c.m0`, with the claim's blocks `bs`, the claim walks to an exit of the handler
(`Done`), or it stops. -/
theorem claim [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)} {m : MachineData} {k : Nat} {c : OpCtx} {plan : Plan} {ks : Array KeccakState}
    {r : Run} {o1 o2 o3 : Nat} {mode : DerefMode}
    (hp : Placed code k) (hh : ∀ q, GBase S R W (fun _ ↦ False) m q → ¬ InHole q) (hI : HIn (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.toHCtx) (hcs : CacheSound c.s)
    (hE : ExecErrorNewE (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S) (hC : Bumps.BumpsCallees (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S)
    (hFd : FindE (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S) (hCi : CacheInsertE (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S)
    (hG : GrowOneE (claimCfgX rt S tb R W (fun _ ↦ False) H m) ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S)
    (hSp : SpreadE (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S) (hL : LinkE (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S)
    (hpre : OpPre c) (hfr : DerefFrame c) (hat : DerefAt c o1 o2 o3 mode) (hfit : CountsFit 3 c.s) (hpc2 : c.pc + 2 < 2 ^ 32)
    (hrows : c.s.seg.rows 3 < 2 ^ 32) (hcnt : c.cnt < 2 ^ 32) (hpc : r.pc = c.pc) (hfp : r.fp = c.fp)
    (hroom : Room (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.s 6 64)
    {bs : List (BitVec 64 × Nat)} {st : MachineState} (hs : Sim S tb R W (fun _ ↦ False) m ⟨c.m0, Host.addrOf (k + 4602)⟩ st (bs ++ H)) {stop : MachineState → Prop} :
    ∃ j, AllocGo rt S tb (fun q ↦ R q ∨ InWords H q) W m (fun _ _ ↦ True) stop
      (Stands S tb R W (fun _ ↦ False) H m (Done (claimCfgX rt S tb R W (fun _ ↦ False) H m) k c plan ks r o1 o2 o3 mode)) j bs st :=
  ghost_alloc (deref_spec (claim_ok hh) claim_full hp hI hcs hE hC hFd hCi hG hSp hL hpre hfr hat hfit hpc2 hrows hcnt hpc hfp hroom) bs st hs

end

#guard_axioms claim

end ProverX64V3Clmul.Execute.SegWalk.Deref
