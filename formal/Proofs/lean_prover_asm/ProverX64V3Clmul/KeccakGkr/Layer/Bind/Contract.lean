module

public import ProverX64V3Clmul.KeccakGkr.Layer.Contract
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverBind

/-!
# `bind`'s contract (x86-64)

`keccak_gkr::prover::bind(ps, &coeffs, &mut value, &mut point) -> F192`
(`crates/prover/keccak_gkr/src/prover.rs:888`) on the pinned `x86v3clmul` tier, ingested as
`ProverX64V3Clmul.KeccakGkr.ProverBind`. rustc returns the challenge through RDI and passes `ps`
(RSI), `&coeffs` (RDX, three `F192`s), `&mut value` (RCX) and `&mut point` (R8, a `Vec<F192>`).

The function is the model's `Layer.bindRound [c0, c1, c2]` (`play`ed on the `ProverState`'s
sponge): `add_round_poly(coeffs, true)` sends `c1` and `c2` (`add_scalar`, twice), `sample` (inlined:
the grind's challenge if one waits, else `duplex`) draws the challenge `r`, `poly_eval` (inlined, three
`F192` products) gives `value = c0 + c1 r + c2 r²`, and `point.push(r)` (`grow_one` when full).

The stack (`bindStack S`): five pushes and a call's return address above the callees' stacks, the
deepest `add_scalar`'s (`addScalarStack S`, which covers `duplex`'s and a runtime call's `S`).
It may stop (`SpecOrStop`): the proof's or the point's growth failing.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Bind

open NativeRustcX64 LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec

@[expose] public section

/-- `bind`'s label in the pinned prover. -/
def bindLabel : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4bind"

/-- `RawVec<F192>::grow_one`, `primitives`' copy in the pinned prover. -/
def f192GrowOneSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192E8grow_oneBS_"

/-- `bind`'s stack: five pushes and a call's return address, then `add_scalar`'s. -/
abbrev bindStack (S : Nat) : Nat := 48 + addScalarStack S

/-- Bytes of an `F192`. -/
abbrev f192Bytes : Nat := 24

/-- **The arguments of a call**: the challenge's 24 bytes `out`, the `ProverState` at `ps`, the
coefficients at `cf`, the value at `vp`, the point's `Vec` at `pa`. -/
structure Args where
  out : BitVec 64
  ps : BitVec 64
  cf : BitVec 64
  vp : BitVec 64
  pa : BitVec 64

/-- The arguments in their registers. -/
def Args.InRegs (a : Args) (m : MachineData) : Prop :=
  reg m .rdi = a.out ∧ reg m .rsi = a.ps ∧ reg m .rdx = a.cf ∧ reg m .rcx = a.vp ∧ reg m .r8 = a.pa

/-- The regions `bind` reads besides the `ProverState`'s: the round constants, the coefficients,
the value, the point's `Vec`, the challenge's bytes. -/
def Args.extra [Kraken.Labels] (a : Args) : List Region :=
  [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (a.cf, 3 * f192Bytes), (a.vp, f192Bytes), (a.pa, vecSize), (a.out, f192Bytes)]

/-- The regions `bind` writes itself: the challenge, the value, the point's `Vec`, the
`ProverState`'s first word (`sample`'s `ground.take()`). -/
def Args.own (a : Args) : List Region :=
  [(a.out, f192Bytes), (a.vp, f192Bytes), (a.pa, vecSize), (a.ps, psSize)]

/-- The point's `Vec<F192>` at `pa`, with capacity and pointer `h`, holding `pt` in its live block of
fewer than `2^63` bytes. -/
def PointAt (σ : RtState) (d : DataMem) (pa : BitVec 64) (h : VecHdr) (pt : List E) : Prop :=
  VecHdrAt d pa h pt.length ∧ BlocksLive σ d (h.block f192Bytes) ∧
    BytesAt d h.ptr (pt.flatMap E.toBytes) ∧ f192Bytes * h.cap.toNat < 2 ^ 63

/-- **`bind`'s precondition**, with `S` bytes of stack for the callees' runtime calls: a call on the
`ProverState` at RSI (`PsCallPre`, the regions `extra` and the point's block apart from it, the
stack and each other) with no grind's challenge waiting; the round constants; the coefficients
`cs` at RDX; the point `pt` at R8; the regions `bind` writes apart from the runtime's GOT slots;
the direction flag clear. -/
def BindPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : Args) (sponge : Sponge)
    (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (cs : List E) (pt : List E)
    (hp : VecHdr) (m : MachineData) : Prop :=
  a.InRegs m ∧ m.df = false ∧
    PsCallPre rt (bindStack S) σ a.ps sponge proof openings h (a.extra ++ hp.block f192Bytes) m ∧
    RcAt m.dmem ∧ sponge.ground = none ∧ cs.length = 3 ∧ BytesAt m.dmem a.cf (cs.flatMap E.toBytes) ∧
    PointAt σ m.dmem a.pa hp pt ∧ ∀ r ∈ a.own, GotApart r.1 r.2

/-- **`bind`'s postcondition**: `Layer.bindRound cs` played on the sponge draws the challenge `r` and
the value `v`, sending `sent`; the `ProverState` holds the sponge after and the proof then `sent`'s
bytes, its proof's block the old one or a new one (`ProofGrown`'s clauses); the challenge is at
`out`, the value at `vp`, the point `pt ++ [r]` in its old block or a new one; memory changes only
in the regions `bind` writes, the proof's and the point's old blocks (`RtPost`); the direction
flag clear. -/
def BindPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : Args) (sponge : Sponge)
    (proof : List UInt8) (openings : List (List UInt8)) (h : PsHeap) (cs : List E) (pt : List E)
    (hp : VecHdr) (m m' : MachineData) : Prop :=
  ∃ r v sponge' sent, play (ProverAsm.Model.KeccakGkr.Layer.bindRound cs) sponge = some ((r, v), sponge', sent) ∧
  ∃ σ' pv hp', let n := bindStack S
    RtPost rt n σ σ'
      (fun p ↦ InRegions (a.own ++ h.proof.block 1 ++ hp.block f192Bytes) p) m m' ∧
    ProverStateAt σ' m'.dmem a.ps sponge' (proof ++ sent.flatMap E.toBytes) openings
      { h with proof := pv } ∧
    BytesAt m'.dmem a.out r.toBytes ∧ BytesAt m'.dmem a.vp v.toBytes ∧
    PointAt σ' m'.dmem a.pa hp' (pt ++ [r]) ∧
    LiveSwap σ σ' (h.proof.block 1 ++ hp.block f192Bytes) (pv.block 1 ++ hp'.block f192Bytes) ∧
    Moved n σ σ' m m' (h.proof.block 1) (pv.block 1) ∧
    Moved n σ σ' m m' (hp.block f192Bytes) (hp'.block f192Bytes) ∧ m'.df = false

/-- **`bind`'s contract**: it returns as `BindPost`, or stops. -/
def BindSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ a sponge proof openings h cs pt hp, SpecOrStop (Kraken.label! bindLabel)
    (BindPre rt S σ a sponge proof openings h cs pt hp)
    (BindPost rt S σ a sponge proof openings h cs pt hp)

/-- **What is to be proved of `bind`**: placed, its callees' contracts give its own. -/
def BindCorrect : Prop :=
  ∀ [Host] {k : Nat} (_hPlaced : Placed ProverX64V3Clmul.KeccakGkr.ProverBind.code k) (_hdk : DfKept)
    (rt : Runtime) (S : Nat) (_hAdd : AddScalarSpec rt S) (_hDuplex : DuplexSpec)
    (_hGrow : GrowOneSpecFor f192GrowOneSym f192Bytes 8 rt (addScalarStack S)), BindSpec rt S

end

end ProverX64V3Clmul.KeccakGkr.Layer.Bind
