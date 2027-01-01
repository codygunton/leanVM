module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E5.OpOk
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Reads
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Input
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Lanes
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Base
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Unplaced
public import ProverX64V3Clmul.Execute.WalkMem.BabyBlocks
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): `AroundOk` from the write

The handler's way to the write, composed: the cells and the reads (`reads_ok`, from 3497),
`keccak_input` (`input_ok`), the lanes pushed (`push_ok`, to 4237, `RoundsPre`), and after the
inlined `keccak_f` (4718, `RoundsPost`, `PushDone.afterRounds`) the output's base (`base_step`, to
5750). `WriteOk`: what is left, from 5750 with the base in range to `OpPost` (the write, the row's
staging and its push). `aroundOk_of_write`: `WriteOk` makes `AroundOk`.

- `WriteOk` takes the fact that every cell at or past `used` has word `0` at `KECCAK`'s entry:
  the step's row (`emitOf`) takes its fill from the cells' words (`Mem.word`, `0` past `used`), the
  handler from the reads (`keccak_input`'s), which cover the cell first: they agree under this
  fact. `aroundOk_of_write` gives it from `OpPre.clean` (nothing past `used`).
- `PlacedOk`: `WriteOk` for a placed write (`flags.place = some _`); `writeOk_of_placed`: with
  the unplaced write (`Out.unplaced_ok`), `WriteOk`.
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
`OpPre`, every cell at or past `used` of word `0` there, the placed byte `pb` (`PlaceByte`), the
lanes `lanes` permuted (`RoundsDone`),
the output's base `fp + out` in range and in RCX; the machine reaches `OpPost`. -/
def WriteOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  KeccakCallees rt S →
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData)
    (mo : Vector Nat 4) (tail b8 cap out : Nat) (xs : Vector Nat 2) (fl : KeccakFlags) (pb : Nat)
    (lanes : KeccakState) (s : LS) (m : MachineData) (st : MachineState),
    c.K = K → c.rt = rt → c.S = S → OpPre c s0 L (.keccak mo tail b8 cap out xs fl) m0 →
    (∀ a, s0.mem.used ≤ a → (s0.mem.cells a).word = 0) → E5.Pre.PlaceByte fl pb →
    st.pc = Host.addrOf (k + 5750) →
    RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st.data →
    s0.r.fp + out < maxCells → reg st.data .rcx = BitVec.ofNat 64 (s0.r.fp + out) →
    Eventually (step1 Host.exe) (OpPost c k s0 L (.keccak mo tail b8 cap out xs fl) m0) st

/-- **`WriteOk` for a placed write** (`flags.place = some _`). -/
def PlacedOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  KeccakCallees rt S →
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData)
    (mo : Vector Nat 4) (tail b8 cap out : Nat) (xs : Vector Nat 2) (fl : KeccakFlags) (pb : Nat)
    (lanes : KeccakState) (s : LS) (m : MachineData) (st : MachineState),
    c.K = K → c.rt = rt → c.S = S → OpPre c s0 L (.keccak mo tail b8 cap out xs fl) m0 →
    (∀ a, s0.mem.used ≤ a → (s0.mem.cells a).word = 0) → fl.place.isSome →
    E5.Pre.PlaceByte fl pb → st.pc = Host.addrOf (k + 5750) →
    RoundsDone c s0 L m0 (keccakOffsets mo tail b8 cap out xs) fl pb out lanes s m st.data →
    s0.r.fp + out < maxCells → reg st.data .rcx = BitVec.ofNat 64 (s0.r.fp + out) →
    Eventually (step1 Host.exe) (OpPost c k s0 L (.keccak mo tail b8 cap out xs fl) m0) st

/-- **`WriteOk` from the placed write**: without one, the unplaced write (`Out.unplaced_ok`). -/
theorem writeOk_of_placed {K : MemWalkKit} {rt : Runtime} {S : Nat} (hP : PlacedOk K rt S) :
    WriteOk K rt S := by
  intro C k hpl c s0 L m0 mo tail b8 cap out xs fl pb lanes s m st hK hrt hS hpre hW hpb hpc hD
    hlt hrcx
  cases hpf : fl.place with
  | some x =>
    exact hP C k hpl c s0 L m0 mo tail b8 cap out xs fl pb lanes s m st hK hrt hS hpre hW
      (by rw [hpf]; rfl) hpb hpc hD hlt hrcx
  | none =>
    subst hrt hS
    exact Out.unplaced_ok C hpl hpre hW hD hpc hpf hlt hrcx

/-- **`AroundOk` from the write**: the reads, `keccak_input`, the lanes' push, and after the
rounds the output's base, then `WriteOk`, every cell at or past `used` of word `0` at the entry
(`OpPre.clean`). -/
theorem aroundOk_of_write {K : MemWalkKit} {rt : Runtime} {S : Nat} (hW : WriteOk K rt S) :
    AroundOk K rt S := by
  intro C k hpl c s L op m hK hrt hS ht hpre
  obtain ⟨mo, tail, b8, cap, out, xs, fl, rfl⟩ :
      ∃ mo tail b8 cap out xs fl, op = .keccak mo tail b8 cap out xs fl := by
    cases op <;> simp [opTag] at ht
    exact ⟨_, _, _, _, _, _, _, rfl⟩
  have hW' := hW C k hpl c s L m mo tail b8 cap out xs fl
  have hR' : ∀ a, s.mem.used ≤ a → (s.mem.cells a).word = 0 := fun a ha ↦
    congrArg (·.word) (hpre.clean a ha)
  subst hrt hS
  refine reads_ok hpl C.memGrow C.readsGrowOne C.execErrorNew babyBlocksPos hpre
    (fun st' h _ ↦ .inl h) fun st s' pb hpc hpb hL ↦ ?_
  refine Eventually.bind (input_ok hpl C.keccakInput C.keccakFault babyBlocksPos hpre.on hL hpc (fun st' h _ ↦ .inl h)
    fun st' s'' lanes hpc' hD ↦ ?_) fun _ h ↦ h.2
  refine push_ok hpl C.lanesGrowOne hpre.on hpre.ksFit hD hpc' (fun st'' h ↦ .done _ (.inl (.inr h)))
    fun st'' s3 hpc'' hP ↦ .done _ (.inr ⟨hpc'', lanes, hP.roundsPre, fun st4 hpc4 hR ↦ ?_⟩)
  exact base_step hpl C.execErrorNew babyBlocksPos hpre.on (hP.afterRounds hpre.on hR) hpc4
    (fun st5 h ↦ h) fun st5 hpc5 hD5 hlt hrcx ↦
      hW' pb lanes s3 st''.data st5 hK rfl rfl hpre hR' hpb hpc5 hD5 hlt hrcx

end

#guard_axioms writeOk_of_placed
#guard_axioms aroundOk_of_write

end ProverX64V3Clmul.Execute.WalkMem.E5
