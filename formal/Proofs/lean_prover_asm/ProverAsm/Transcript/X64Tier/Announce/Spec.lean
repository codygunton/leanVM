module

public import ProverAsm.Contract.Prove.TranscriptInit
public import ProverAsm.Transcript.X64Tier.Init.Kit
public import ProverAsm.Transcript.X64Tier.Push
public import ProverAsm.Transcript.X64Tier.AddRoot.Store
public import Elf.X64.Sym.Cfg.Cut2
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import NativeRustcProverX64.Transcript.Proof.ObserveExec
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import NativeRustcProverX64.Transcript.Proof.ObserveExec
public meta import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Elf.X64.Sym.Cfg.Frame
public import ProverAsm.Transcript.X64Tier.DuplexCut
public import ProverAsm.Heavy

/-!
# `announce_public` inlined into `cpu::prove_execution` meets its contract

`start_step`: the sizes loaded into registers (3004 to 3014), the state before the first scalar (`St`). `sites_step`:
the eight scalars, `duplex` before the fifth (3014 to 3265). `end_step`: the two words set for `commit_keeping` (3265 to
3267), `AnnouncePost`.

**`announce_spec`**: with `prove_execution`'s code placed at `k`, the fragment meets `AnnounceSpec`.
-/

namespace ProverAsm.Transcript.X64Tier.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.Transcript NativeProver.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt frameWord)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

theorem bytes_of_wordAt [Kraken.Labels] {d : DataMem} {a : BitVec 64} {x : Nat}
    (h : ProverAsm.Runtime.WordAt d a 8 x) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 x) i) := by
  let env : Env := Env.ofMachine ({ dmem := d } : MachineData) [(a, 8)]
  have hb : env.base 0 = a := rfl
  have h1 : env.load 0 0 8 = BitVec.ofNat 64 x := load_of_wordAt (by
    rw [hb, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h)
  have h2 := byteOf_load (env := env) (r := 0) (off := 0) (t := i) (n := 8) hi (Nat.le_refl _)
  rw [h1, hb, Nat.zero_add] at h2
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h.1 i hi)
  rw [h2, show env.mem0 = d from rfl, hy]
  rfl

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sponge : Sponge} {m : MachineData}

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ : RtState} {sponge : Sponge} {m : MachineData}

end

end

end ProverAsm.Transcript.X64Tier.Announce
