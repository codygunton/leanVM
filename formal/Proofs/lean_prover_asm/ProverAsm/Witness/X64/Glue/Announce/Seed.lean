module

public import ProverAsm.Witness.X64.Glue.Announce.Props
public import ProverAsm.Witness.X64.Glue.Announce.Walks
public import ProverAsm.Witness.X64.Glue.Announce.Relit

/-!
# `FiatShamirState::new`: from `c0` to `cD1`

The walk `w0` writes the IV and the public input in lanes `0..8` of the state at `480(%rsp)`, zeros the rest, and
calls `duplex(1344(%rsp), 480(%rsp))`, on a raw state (`DuplexRawSpec`). After it (`cD1r`) the state's words are
ghosts 64 to 93, the words of the seed's sponge (`StGhosts`); restated, the tag, the rate's lanes and the count are
literal zeros (`cD1`).
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section


end

end ProverAsm.Witness.X64.Glue.Announce
