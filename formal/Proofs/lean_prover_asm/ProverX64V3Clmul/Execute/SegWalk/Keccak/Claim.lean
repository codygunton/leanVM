module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Cells.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Err
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Input.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Rounds.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Base.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Unplaced.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Proof
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Proof
public import ProverX64V3Clmul.Runtime.Ghost.Lift
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64) in a claim

`pieces`: the handler's pieces, from its callees' contracts on the run. `claim`: `spec` on a claim's ghost run (`claimCfgX`), so a segment of the claim's walk in the
machine (`ghost_alloc`): it steps within the claim's bytes, and its allocator calls are the claim's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (runOpS Run Plan)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **The pieces' obligations at an entry**, from the callees' contracts (the rounds' needs none). -/
theorem pieces [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx} {la : BitVec 64} (hp : KOn ρ k c la) (C : SegKeccakCallees ρ c.rt c.S)
    {ks : Array KeccakState} (hlanes : AnyStop ρ ∨ ks.size ≤ ProverAsm.Model.Execute.maxSteps) (hk : VecHdr) : Pieces ρ k c la hk ks where
  cells := Cells.cells_spec hp C.errNew
  reads := Reads.reads_spec hp C.over C.pend C.errNew
  input := Input.input_spec hp C.keccakInput hlanes C.keccakFault C.lanesGrowOne
  rounds := Rounds.rounds_spec hp
  base := Base.base_spec hp C.errNew
  unplaced := Unplaced.unplaced_spec hp C
  placed := Placed.placed_spec hp C
  row := Row.row_spec hp C

/-- **`KECCAK` in a claim**: from the machine's state `st` of the ghost entry `c.m0`, with the claim's blocks `bs` and the shared blocks `H` that it only reads, the claim walks to the back edge with the model's
step, to an error exit with the model's fault (`Spec`), or it stops. -/
theorem claim [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {H : List (BitVec 64 × Nat)} {m : MachineData} {k : Nat} {c : OpCtx} {la : BitVec 64} {hk : VecHdr}
    {ks : Array KeccakState} {plan : Plan} {r : Run} {mo : Vector Nat 4} {tail b8 cap out : Nat} {x : Vector Nat 2} {flags : KeccakFlags}
    (hp : Placed code k) (hh : ∀ q, GBase S R W (fun _ ↦ False) m q → ¬ InHole q) (hI : HIn (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.toHCtx)
    (hop : Reads (claimCfgX rt S tb R W (fun _ ↦ False) H m) (InRange c.q 48)) (hst : Owns (claimCfgX rt S tb R W (fun _ ↦ False) H m) (InRange la 24))
    (hro : ∀ o ∈ WalkMem.keccakRoLabels, Reads (claimCfgX rt S tb R W (fun _ ↦ False) H m) (InRange (addrOf o.1) o.2)) (hC : SegKeccakCallees (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.rt c.S)
    (P : Pre c mo tail b8 cap out x flags la hk ks) (sd : Side c) (hfp : r.fp = c.fp) (hpc : r.pc = c.pc)
    (hroom : Room (claimCfgX rt S tb R W (fun _ ↦ False) H m) c.s 6 64)
    (hlanes : AnyStop (claimCfgX rt S tb R W (fun _ ↦ False) H m) ∨ ks.size ≤ ProverAsm.Model.Execute.maxSteps)
    {bs : List (BitVec 64 × Nat)} {st : MachineState} (hs : Sim S tb R W (fun _ ↦ False) m ⟨c.m0, Host.addrOf (k + entry)⟩ st (bs ++ H)) {stop : MachineState → Prop} :
    ∃ j, AllocGo rt S tb (fun q ↦ R q ∨ InWords H q) W m (fun _ _ ↦ True) stop (Stands S tb R W (fun _ ↦ False) H m fun g ↦
      (g.pc = Host.addrOf (k + 9534) ∧ ∃ r' ks' s' fs,
        runOpS (M := SegMem GPow) plan ks r (.keccak mo tail b8 cap out x flags) c.s = .ok ((r', ks'), s') ∧
        Next c (fw c) la hk ks ks' s' r'.pc r'.fp fs g.data) ∨
      (∃ e ∈ errExits, g.pc = Host.addrOf (k + e) ∧ ∃ f,
        runOpS (M := SegMem GPow) plan ks r (.keccak mo tail b8 cap out x flags) c.s = .error f ∧
        ErrOut c (fw c) la hk ks (faultTag f) e g.data) ∨ ProverAsm.Statement.AtAllocFailure g) j bs st :=
  ghost_alloc (spec (pieces ⟨⟨hp, claim_ok hh, claim_full, hI⟩, hop, hst, hro⟩ hC hlanes hk) P sd hfp hpc hroom) bs st hs

end

#guard_axioms claim

end ProverX64V3Clmul.Execute.SegWalk.Keccak
