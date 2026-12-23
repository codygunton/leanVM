module

public import ProverX64V3Clmul.Execute.WalkMem.E5.OpOk
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Reads
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Input
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Lanes
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Base
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): `AroundOk` from the write

The handler's way to the write, composed: the cells and the reads (`reads_ok`, from 3497),
`keccak_input` (`input_ok`), the lanes pushed (`push_ok`, to 4237, `RoundsPre`), and after the
inlined `keccak_f` (4718, `RoundsPost`, `PushDone.afterRounds`) the output's base (`base_step`, to
5750). `WriteOk`: what is left, from 5750 with the base in range to `OpPost` (the write, the row's
staging and its push). `aroundOk_of_write`: `WriteOk` makes `AroundOk`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E5.Pre (RoundsDone reads_ok input_ok push_ok)
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (base_step)
open ProverAsm.Model.Execute (maxCells keccakOffsets)
open LeanVM.Semantics (KeccakFlags KeccakState)

@[expose] public section

variable [Host]

/-- **The `KECCAK` handler from its write** (5750), from its callees' contracts: entered at `m0` in
`OpPre`, the lanes `lanes` permuted (`RoundsDone`), the output's base `fp + out` in range and in
RCX; the machine reaches `OpPost`. -/
def WriteOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  KeccakCallees rt S →
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData)
    (mo : Vector Nat 4) (tail b8 cap out : Nat) (xs : Vector Nat 2) (fl : KeccakFlags) (pb : Nat)
    (lanes : KeccakState) (s : LS) (m : MachineData) (st : MachineState),
    c.K = K → c.rt = rt → c.S = S → OpPre c s0 L (.keccak mo tail b8 cap out xs fl) m0 →
    st.pc = Host.addrOf (k + 5750) →
    RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st.data →
    s0.r.fp + out < maxCells → reg st.data .rcx = BitVec.ofNat 64 (s0.r.fp + out) →
    Eventually (step1 Host.exe) (OpPost c k s0 L (.keccak mo tail b8 cap out xs fl) m0) st

/-- **`AroundOk` from the write**: the reads, `keccak_input`, the lanes' push, and after the
rounds the output's base, then `WriteOk`. -/
theorem aroundOk_of_write {K : MemWalkKit} {rt : Runtime} {S : Nat} (hW : WriteOk K rt S) :
    AroundOk K rt S := by
  intro C k hpl c s L op m hK hrt hS ht hpre
  obtain ⟨mo, tail, b8, cap, out, xs, fl, rfl⟩ :
      ∃ mo tail b8 cap out xs fl, op = .keccak mo tail b8 cap out xs fl := by
    cases op <;> simp [opTag] at ht
    exact ⟨_, _, _, _, _, _, _, rfl⟩
  have hW' := hW C k hpl c s L m mo tail b8 cap out xs fl
  subst hrt hS
  refine reads_ok hpl C.memGrow C.readsGrowOne C.execErrorNew babyBlocksPos hpre
    (fun st' h ↦ .inl h) fun st s' pb hpc hpb hL ↦ ?_
  refine input_ok hpl C.keccakInput C.keccakFault babyBlocksPos hpre.on hL hpc (fun st' h ↦ .inl h)
    fun st' s'' lanes hpc' hD ↦ ?_
  refine push_ok hpl C.lanesGrowOne hpre.on hD hpc' (fun st'' h ↦ .done _ (.inl (.inr h)))
    fun st'' s3 hpc'' hP ↦ .done _ (.inr ⟨hpc'', lanes, hP.roundsPre, fun st4 hpc4 hR ↦ ?_⟩)
  exact base_step hpl C.execErrorNew babyBlocksPos hpre.on (hP.afterRounds hpre.on hR) hpc4
    (fun st5 h ↦ h) fun st5 hpc5 hD5 hlt hrcx ↦
      hW' pb lanes s3 st''.data st5 hK rfl rfl hpre hpc5 hD5 hlt hrcx

end

#guard_axioms aroundOk_of_write

end ProverX64V3Clmul.Execute.WalkMem.E5
