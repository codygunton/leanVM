module

public import ProverX64V3Clmul.Whir.FoldMsg.Job.Cuts
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirAccumulateMsgChunksClosure1
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.FoldMsg.Job.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirAccumulateMsgChunksClosure1

/-!
# `fold_and_msg_lsb`'s claim closure: its walks (x86-64)
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Job

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.WhirAccumulateMsgChunksClosure1

set_option Elab.async false

public section

sym_walk_shared wE := run WhirAccumulateMsgChunksClosure1.code (jumpTable WhirAccumulateMsgChunksClosure1.code) cuts entry.i entry.S
sym_walk_shared w14 := run WhirAccumulateMsgChunksClosure1.code (jumpTable WhirAccumulateMsgChunksClosure1.code) cuts c14.i c14.S
sym_walk_shared w77 := run WhirAccumulateMsgChunksClosure1.code (jumpTable WhirAccumulateMsgChunksClosure1.code) cuts c77.i c77.S
sym_walk_shared wQff := run WhirAccumulateMsgChunksClosure1.code (jumpTable WhirAccumulateMsgChunksClosure1.code) cuts (cQ false false).i (cQ false false).S
sym_walk_shared wQft := run WhirAccumulateMsgChunksClosure1.code (jumpTable WhirAccumulateMsgChunksClosure1.code) cuts (cQ false true).i (cQ false true).S
sym_walk_shared wQtf := run WhirAccumulateMsgChunksClosure1.code (jumpTable WhirAccumulateMsgChunksClosure1.code) cuts (cQ true false).i (cQ true false).S
sym_walk_shared wQtt := run WhirAccumulateMsgChunksClosure1.code (jumpTable WhirAccumulateMsgChunksClosure1.code) cuts (cQ true true).i (cQ true true).S
sym_walk_shared w61 := run WhirAccumulateMsgChunksClosure1.code (jumpTable WhirAccumulateMsgChunksClosure1.code) cuts c61.i c61.S
sym_walk_shared w146 := run WhirAccumulateMsgChunksClosure1.code (jumpTable WhirAccumulateMsgChunksClosure1.code) cuts c146.i c146.S

end

end ProverX64V3Clmul.Whir.FoldMsg.Job
