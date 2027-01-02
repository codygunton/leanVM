module

public import ProverX64V3Clmul.Field.Powers.Contract
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverAsm.Model.KeccakGkr.Clmul.Protocol
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProtocolMuAt
public import Bridge.ProverX64V3Clmul.Code.Field.FieldPowers
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# `mu_at`'s contract on x86-64

`mu_at(s) -> [F192; 16]` (`crates/prover/keccak_gkr/src/protocol.rs:34`) returns each instance's
weight, the sum of the powers `s^b`, `b < 24`, at the set bits of `RMFE.emb[i]`
(`Clmul.muAt`). On the pinned tier it takes the result's 384 bytes `out` (RDI) and `&s` (RSI). It
calls `powers(s, 24)` into a frame slot (RSI passed through), sums in a frame buffer, copies the
buffer to `out` by `memcpy`, and frees the powers' buffer by a tail call of `free`. It reads
`RMFE.emb` (sixteen `u32`s at `RMFE + 2048`) RIP-relative, so `RMFE`'s first `2112` bytes are
data memory. Its only panic, the bounds check of
`powers[b]`, never fires: the powers' length is `24`. So the one end besides the return is a refused allocation inside `powers`
(`AllocAbort`).

`MuAtPre rt S σ s`: the runtime's precondition with `S` bytes of stack for the runtime's functions
below the function's own `muFrame` and `powers`' `160` (`RtPre rt (S + muFrame + powersFrame) σ`),
the direction flag clear, RSP `8` modulo `16`, the GOT slots of `memcpy` and `free`, and `powers`'
inputs: `out` (384 bytes), `s` and its constants as `Powers.Area`s (with `S + muFrame` for
`powers`' `S`), `out` apart from the GOT, `s`' limbs at RSI; `RMFE`'s first `2112` bytes, `emb`'s
words among them, apart from the stack.

`MuAtPost rt S σ s`: the callee-saved registers and the data memory off the runtime's kept, the direction flag clear;
`out`'s entry `i` an `F192` that is `Clmul.muAt s i` in `E`; the run's effect a `Frame` from the
entry that writes only the stack below RSP and `out`, gives the runtime nothing, and leaves the
live blocks as they were.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE ProverX64V3Clmul.Field.Powers
  ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-- `mu_at`'s label in the pinned prover. -/
def muAtLabel : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul8protocol5mu_at"

/-- `RMFE`'s label: `emb` at `2048`. -/
def rmfeLabel : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul4rmfe4RMFE"

/-- The function's stack: two pushes, `408` bytes of locals, and the return slot of its call. -/
def muFrame : Nat := 432

/-- The runtime's functions the function calls through their GOT slots. -/
def gotSyms : List Label := ["memcpy", "free"]

/-- `RMFE`'s bytes up to the end of `emb`. -/
def rmfeBytes : Nat := 2112

/-- `RMFE.emb`'s 64 bytes: each embedding a little-endian `u32`. -/
def embBytes : List UInt8 :=
  LeanVM.Protocol.Verifier.rmfeEmbed.flatMap fun e ↦ (List.range 4).map fun t ↦ UInt8.ofNat (e / 256 ^ t)

/-- **`mu_at`'s precondition**: `out` (RDI), `&s` (RSI). -/
structure MuAtPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192)
    (m : MachineData) : Prop where
  rt : RtPre rt (S + muFrame + powersFrame) σ m
  df : m.df = false
  rsp16 : (rspOf m).toNat % 16 = 8
  got : GotAt m (S + muFrame + powersFrame) [] gotSyms
  out : Area (S + muFrame) σ m (reg m .rdi) 384
  outGot : GotApart (reg m .rdi) 384
  xp : Area (S + muFrame) σ m (reg m .rsi) 24
  x : F192At m.dmem (reg m .rsi) s
  one : Area (S + muFrame) σ m (addrOf oneLabel) 4
  oneBytes : BytesAt m.dmem (addrOf oneLabel) [1, 0, 0, 0]
  spill : Area (S + muFrame) σ m (addrOf spillLabel) 16
  spillBytes : BytesAt m.dmem (addrOf spillLabel) spillBytes
  spill16 : (addrOf spillLabel).toNat % 16 = 0
  rmfe : Area (S + muFrame) σ m (addrOf rmfeLabel) rmfeBytes
  emb : BytesAt m.dmem (addrOf rmfeLabel + 2048#64) embBytes
  outX : Apart (reg m .rdi) 384 (reg m .rsi) 24
  outOne : Apart (reg m .rdi) 384 (addrOf oneLabel) 4
  outSpill : Apart (reg m .rdi) 384 (addrOf spillLabel) 16
  outRmfe : Apart (reg m .rdi) 384 (addrOf rmfeLabel) rmfeBytes

/-- **`mu_at`'s postcondition.** -/
def MuAtPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (s : F192)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi
  SavedOff σ.own m m' ∧ m'.df = false ∧ ∃ σ' : RtState,
    (∀ i < 16, ∃ e : F192, F192At m'.dmem (out + BitVec.ofNat 64 (24 * i)) e ∧
      e.toE = ProverAsm.Model.KeccakGkr.Clmul.muAt s.toE i) ∧
    Frame rt σ σ' (fun p ↦ scratch m (S + muFrame + powersFrame) p ∨ InRange out 384 p)
      (fun _ ↦ False) m m' ∧ σ'.live = σ.live

/-- **`mu_at`'s contract**: it returns as `MuAtPost`, or stops at a refused allocation inside `powers`. -/
def MuAtSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ s, ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.Labels.label! muAtLabel) (MuAtPre rt S σ s) (MuAtPost rt S σ s)

/-- **What is to be proved of `mu_at`**: placed, with `powers` placed, the runtime's contracts give
its own. -/
def MuAtCorrect : Prop :=
  ∀ [Host] {k : Nat} (_hPlaced : Placed ProverX64V3Clmul.KeccakGkr.ProtocolMuAt.code k)
    {kp : Nat} (_hpp : Placed ProverX64V3Clmul.Field.FieldPowers.code kp) (rt : Runtime)
    (S : Nat) (_hmal : MallocSpec rt S) (_hcpy : MemcpySpec rt S) (_hfree : FreeSpec rt S), MuAtSpec rt S

end

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt
