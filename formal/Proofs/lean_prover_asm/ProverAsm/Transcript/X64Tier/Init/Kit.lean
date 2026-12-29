module

public import ProverAsm.Contract.Prove.TranscriptInit
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Transcript.X64Tier.Common
public import ProverAsm.Transcript.X64Tier.Duplex

/-!
# `ProverState::new` inlined into `cpu::prove_execution`: bytes and frame slots

- `word_of_table`, `table_of_words`: a list of words' bytes in memory, word by word;
- `rawFs_seed`: the seed's state, 30 words of the frame, is a `FiatShamirState` on the seed's lanes (`RawFsAt`);
- `fsAt_move`: a state copied byte by byte;
- `slotN`, `slot_inRange`: a frame slot's address, and its bytes by their addresses.
-/

namespace ProverAsm.Transcript.X64Tier.Init

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

public section

theorem frag_at (m : MachineData) {j : Nat} (hj : 8 ≤ j) :
    Fragment.fragBase m + BitVec.ofNat 64 j = frameAt m (j - 8) := Fragment.fragBase_add m hj

theorem frame_add (m : MachineData) (o i : Nat) : frameAt m o + BitVec.ofNat 64 i = frameAt m (o + i) := addr_add _ _ _

section
variable [Kraken.Labels] {env : Env} {m : MachineData}

end

theorem length_rc : Statement.Keccak.rcBytes.length = rcSize := by
  simp [Statement.Keccak.rcBytes]
  rfl

end

end ProverAsm.Transcript.X64Tier.Init
