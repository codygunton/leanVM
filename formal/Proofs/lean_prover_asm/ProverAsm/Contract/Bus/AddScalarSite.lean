module

public import ProverAsm.Contract.Prove.AddScalarSite

/-!
# `add_scalar` inlined into `leaf::prove_balance`: the three sites with calls

`prove_balance` has three inlined `ps.add_scalar(x)` that keep `FiatShamirState::observe` and `ProverState::send` as
calls. In all, the scalar is spilled at `272(%rsp)` and the `ProverState`'s address is at `2520(%rsp)`, the last stack
argument.

- `jobSite`, directives 5274 to 5284 (pinned assembly lines 120356 to 120369): a job's value, which `mle_eval_par` has
  left at `1248(%rsp)`; `observe` reads it there;
- `shareSite`, directives 5552 to 5568 (lines 120661 to 120681): a table's value, two words at `208(%rsp)` and the third
  in RBX; the code also sets R14 and the word at `32(%rsp)` to 16;
- `balanceSite`, directives 5909 to 5925 (lines 121030 to 121050): the last scalar of `prove_bytecode_shares`, read at
  the address at `56(%rsp)`.

`JobPre`, `SharePre` and `SitePre` state the entries; the exits are `SitePost` of the sites, with what is named above.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus.AddScalarSite

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.AddScalarSite
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

/-- The fragment's frame: up to the last stack argument (RBX, R12 and R15 take the scalar's words). -/
def balanceSite : Site where
  frame := 2528
  spill := 272
  psSlot := 2520
  writes := [(272, 24)]
  keep := [.rbp, .r13, .r14]

/-- **The entry state** (5909): the fragment's (`SiteAt`), and the scalar `x` at `xa`, whose address is in the frame,
apart from the stack and the frame. -/
structure SitePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (x : E) (xa ps : BitVec 64) (m : MachineData) : Prop
    extends SiteAt balanceSite rt S σ sponge proof openings h ps m where
  argX : WordAt m.dmem (frameAt m 56) 8 xa.toNat
  xAt : BytesAt m.dmem xa x.toBytes
  xWrap : NoWrap xa scalarSize
  xApart : Apart (rspOf m - BitVec.ofNat 64 S) (S + balanceSite.frame) xa scalarSize

/-- The jobs loop's fragment. -/
def jobSite : Site where
  frame := 2528
  spill := 272
  psSlot := 2520
  writes := [(272, 24)]
  keep := [.rbp, .rbx, .r12, .r13, .r14, .r15]

/-- **The entry state of a job's value** (5274): the fragment's (`SiteAt`), and the value `x` at `1248(%rsp)`. -/
structure JobPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (x : E) (ps : BitVec 64) (m : MachineData) : Prop
    extends SiteAt jobSite rt S σ sponge proof openings h ps m where
  xAt : BytesAt m.dmem (frameAt m 1248) x.toBytes

/-- The bytecode table's fragment (R14 takes the count 16, also stored at `32(%rsp)`). -/
def shareSite : Site where
  frame := 2528
  spill := 272
  psSlot := 2520
  writes := [(272, 24), (32, 8)]
  keep := [.rbp, .rbx, .r12, .r13, .r15]

/-- **The entry state of a table's value** (5552): the fragment's (`SiteAt`), and the value `x`, its first two words at
`208(%rsp)` and the third in RBX. -/
structure SharePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (x : E) (ps : BitVec 64) (m : MachineData) : Prop
    extends SiteAt shareSite rt S σ sponge proof openings h ps m where
  words : BytesAt m.dmem (frameAt m 208) (K.toBytes (x.limb 0) ++ K.toBytes (x.limb 1))
  word2 : reg m .rbx = (x.limb 2).lane.toBitVec

end ProverAsm.Contract.Bus.AddScalarSite

end
