module

public import ProverAsm.Contract.Prove.AddScalarSite

/-!
# `add_scalar` inlined into `whir::recursive_prover_with_prepared_basis`

Before a level's queries the opening sends a scalar with `ps.add_scalar(x)`, inlined (pinned assembly lines 268694 to
268711, directives 3193 to 3208): the scalar's three words are in R14, R11 and R13, are spilled at `3136(%rsp)`, whose
address is in R15, and `FiatShamirState::observe` is called on the `ProverState` whose address is at `7824(%rsp)` (the
first stack argument); R11 is not callee-saved, so its word is also at `1944(%rsp)`; the words are spilled again and
`ProverState::send` appends them. `ProverState::grind` follows, on the state this fragment leaves.

`SitePre` states the entry; the exit is `SitePost whirSite` and the word at `1944(%rsp)`, which later code reads.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir.AddScalarSite

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.AddScalarSite
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- The fragment's frame: up to the first stack argument. -/
def whirSite : Site where
  frame := 7832
  spill := 3136
  psSlot := 7824
  writes := [(3136, 24), (1944, 8)]
  keep := [.rbp, .rbx, .r12, .r13, .r14, .r15]

/-- The scalar's three words in registers, `y^0` first. -/
def wordRegs : List (Reg64 × Nat) := [(.r14, 0), (.r11, 1), (.r13, 2)]

/-- **The entry state** (3193): the fragment's (`SiteAt`), the scalar's words in registers and the spill slot's address
in R15. -/
structure SitePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (x : E) (ps : BitVec 64) (m : MachineData) : Prop
    extends SiteAt whirSite rt S σ sponge proof openings h ps m where
  slot : reg m .r15 = frameAt m 3136
  word0 : reg m .r14 = (x.limb 0).lane.toBitVec
  word1 : reg m .r11 = (x.limb 1).lane.toBitVec
  word2 : reg m .r13 = (x.limb 2).lane.toBitVec

end ProverAsm.Contract.Whir.AddScalarSite

end
