module

public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import ProverAsm.Model.KeccakGkr.Layer.Model
public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Field.Powers.Contract
public import ProverAsm.Runtime.X64.CommitStage
public import ProverAsm.Runtime.X64.GrowOneCopies
public import Bridge.ProverAsm.Statement.TranscriptTier.Contracts
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverBind

/-!
# `bind`'s contract (x86-64)

`keccak_gkr::prover::bind(ps, &coeffs, &mut value, &mut point) -> F192` (`crates/prover/keccak_gkr/src/prover.rs`) on the pinned
`x86v3clmul` tier, ingested as `ProverX64V3Clmul.KeccakGkr.ProverBind`. rustc returns the challenge through RDI and passes `ps` (RSI),
`&coeffs` (RDX, three `F192`s), `&mut value` (RCX) and `&mut point` (R8, a `Vec<F192>`).

The function is the model's `Layer.bindRound [c0, c1, c2]`, run on the transcript (`Prove.drive`): it sends `c1` and `c2` (`add_scalar`,
twice), draws the challenge `r` (`sample`, inlined: a call of `duplex`), sets the value to `c0 + c1 r + c2 r²` (`poly_eval`, inlined) and
pushes `r` to the point (`grow_one` when it is full).

**The ends** (`bindStage`): a return, or a failed allocation inside `add_scalar` (the proof's growth) or inside `grow_one` (the point's
growth). The end names the callee, not the call of the C library. A capacity overflow is no end: the premises `proof.length + 24 < 2 ^ 61` and
`GrowFits` exclude it.

**What the contract does not say.** That no call maps a byte of the hole (`HoleKept`): `add_scalar`'s contract does not say it. The contract is
for each runtime, so a caller gets it at the runtime that owns the hole's bytes (`HoleLift`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Bind

open NativeRustcX64 hiding rcAddr
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort GrowFits GrowOneAbortFor)
open ProverAsm.Runtime.X64.GrowOneCopies (f192GrowOneSym)
open ProverX64V3Clmul.Field.Powers (spillBytes)

@[expose] public section

/-- `bind`'s label in the pinned prover. -/
def bindLabel : Label := "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul6prover4bind"

/-- The label of `bind`'s one constant: `G_SPILL`'s 16 bytes, by which the field's products are reduced. -/
def tabLabel : Label := ".LCPI241_0"

/-- `bind`'s stack: five pushes and a call's return address, then `add_scalar`'s (it covers `duplex`'s and `grow_one`'s). -/
abbrev bindStack (S : Nat) : Nat := 48 + addScalarStack S

/-- Bytes of an `F192`. -/
abbrev f192Bytes : Nat := 24

/-- **The arguments of a call**: the challenge's 24 bytes `out`, the `ProverState` at `ps`, the coefficients at `cf`, the value at `vp`,
the point's `Vec` at `pa`. -/
structure Args where
  out : BitVec 64
  ps : BitVec 64
  cf : BitVec 64
  vp : BitVec 64
  pa : BitVec 64

/-- The arguments in their registers. -/
def Args.InRegs (a : Args) (m : MachineData) : Prop :=
  reg m .rdi = a.out ∧ reg m .rsi = a.ps ∧ reg m .rdx = a.cf ∧ reg m .rcx = a.vp ∧ reg m .r8 = a.pa

/-- The regions `bind` uses besides the `ProverState`'s and the point's block: the round constants, the coefficients, the value, the point's
`Vec`, the challenge. -/
def Args.extra [Kraken.Labels] (a : Args) : List Region :=
  [(ProverAsm.Statement.TranscriptTier.rcAddr, rcSize), (a.cf, 3 * f192Bytes), (a.vp, f192Bytes), (a.pa, vecSize), (a.out, f192Bytes)]

/-- The regions `bind` writes itself: the challenge, the value, the point's `Vec`, the `ProverState`. -/
def Args.own (a : Args) : List Region :=
  [(a.out, f192Bytes), (a.vp, f192Bytes), (a.pa, vecSize), (a.ps, psSize)]

/-- The point's `Vec<F192>` at `pa`, with capacity and pointer `h`, holding `pt` in its live block. -/
def PointAt (σ : RtState) (d : DataMem) (pa : BitVec 64) (h : VecHdr) (pt : List E) : Prop :=
  VecHdrAt d pa h pt.length ∧ BlocksLive σ d (h.block f192Bytes) ∧ BytesAt d h.ptr (pt.flatMap E.toBytes)

/-- **The point's `Vec` after a push on `n` elements**: with room it is the same buffer, and a full one has twice its capacity, at least 4. -/
def Pushed (n : Nat) (h h' : VecHdr) : Prop :=
  (n < h.cap.toNat ∧ h' = h) ∨ (n = h.cap.toNat ∧ h'.cap.toNat = max (2 * h.cap.toNat) 4)

/-- **`bind`'s constant in place**: `G_SPILL`'s 16 bytes at their label, aligned to 16, none of the runtime's, apart from each of the regions
`rs`. -/
def TabAt [Kraken.Labels] (σ : RtState) (d : DataMem) (rs : List Region) : Prop :=
  BytesAt d (addrOf tabLabel) spillBytes ∧ (addrOf tabLabel).toNat % 16 = 0 ∧ NoWrap (addrOf tabLabel) 16 ∧
    NotOwned σ [(addrOf tabLabel, 16)] ∧ ∀ r ∈ rs, Apart (addrOf tabLabel) 16 r.1 r.2

/-- The blocks that a call may give back: the proof's and the point's. -/
abbrev given (h : PsHeap) (hp : VecHdr) : List Region := h.proof.block 1 ++ hp.block f192Bytes

/-- **`bind`'s precondition**, with `S` bytes of stack for the callees' runtime calls: the calling rule; a call on the `ProverState` at RSI
(`PsCallPre`: the regions `extra` and the point's block apart from it, the stack and each other, none the runtime's) with no grind's
challenge waiting; the round constants and `G_SPILL`; the coefficients `cs` at RDX; the value's and the challenge's bytes data memory; the
point `pt` at R8; the regions `bind` writes apart from the runtime's GOT slots. -/
def BindPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : Args) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (cs pt : List E) (hp : VecHdr) (m : MachineData) : Prop :=
  CallRule m ∧ a.InRegs m ∧
    PsCallPre rt (bindStack S) σ a.ps sponge proof openings h (a.extra ++ hp.block f192Bytes) m ∧
    RcAt m.dmem ∧ TabAt σ m.dmem (stackRegion m (bindStack S) :: a.own ++ h.blocks ++ hp.block f192Bytes) ∧
    sponge.ground = none ∧ cs.length = 3 ∧ BytesAt m.dmem a.cf (cs.flatMap E.toBytes) ∧
    Mapped m.dmem a.vp f192Bytes ∧ Mapped m.dmem a.out f192Bytes ∧ PointAt σ m.dmem a.pa hp pt ∧
    ∀ r ∈ a.own, GotApart r.1 r.2

/-- **`bind`'s postcondition**: `Layer.bindRound cs`, run on the transcript, draws the challenge `r` and gives the value `v`, the sponge
`sponge'` and the proof `proof'`. The `ProverState` holds these, with its proof's block `pv`; the challenge is at `out`, the value at `vp`, the
point `pt ++ [r]` at `pa` with the buffer `hp'` (`Pushed`).

Memory changes only in the regions `bind` writes, in the two old blocks, which `realloc` may unmap, in the runtime's memory, on the stack and
where it was unmapped (`RtPostRel`). The new blocks replace the old ones among the live blocks, and each is made of old blocks or of memory that
the runtime handed out (`Handed`): the point's new block may lie in the proof's old one.

What a next call needs holds again: the regions apart from each other and the stack, none the runtime's, the direction flag clear. -/
def BindPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : Args) (sponge : Sponge) (proof : List UInt8)
    (openings : List (List UInt8)) (h : PsHeap) (cs pt : List E) (hp : VecHdr) (m m' : MachineData) : Prop :=
  ∃ r v sponge' proof', Prove.drive (ProverAsm.Model.KeccakGkr.Layer.bindRound cs) sponge proof = some ((r, v), sponge', proof') ∧
  ∃ σ' pv hp', let n := bindStack S
    RtPostRel rt n σ σ' (InRegions (a.own ++ given h hp)) (InRegions (given h hp)) m m' ∧
    ProverStateAt σ' m'.dmem a.ps sponge' proof' openings { h with proof := pv } ∧ sponge'.ground = none ∧
    BytesAt m'.dmem a.out r.toBytes ∧ BytesAt m'.dmem a.vp v.toBytes ∧
    PointAt σ' m'.dmem a.pa hp' (pt ++ [r]) ∧ Pushed pt.length hp hp' ∧
    LiveSwap σ σ' (given h hp) (pv.block 1 ++ hp'.block f192Bytes) ∧
    (∀ b ∈ pv.block 1 ++ hp'.block f192Bytes, Handed n σ σ' (InRegions (given h hp)) m m' b.1 b.2) ∧
    NotOwned σ' ((a.ps, psSize) :: a.extra ++ hp'.block f192Bytes) ∧
    Disjoint (stackRegion m n :: (a.extra ++ hp'.block f192Bytes) ++ (a.ps, psSize) :: { h with proof := pv }.blocks) ∧
    m'.df = false

/-- **`bind`'s calls that may fail**, by name: `add_scalar` and `grow_one`, each with a failed allocation as its only end. `bind` has no
allocation of its own (`bind_calls`). -/
def bindStage [Host] : Stage where
  libs := []
  subs := [SubSite.place addScalarSym AllocAbort, SubSite.place f192GrowOneSym AllocAbort]

/-- **`bind`'s contract**: for a proof and a point whose growth does not overflow a capacity, it returns as `BindPost`, or an allocation of
one of `bindStage`'s callees failed. -/
def BindSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ a sponge proof openings h cs pt hp, proof.length + 24 < 2 ^ 61 → GrowFits f192Bytes hp →
    ∀ m, BindPre rt S σ a sponge proof openings h cs pt hp m →
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        BindPost rt S σ a sponge proof openings h cs pt hp m st.data) ∨ StageStop bindStage ⟨m, Kraken.label! bindLabel⟩ st)
        ⟨m, Kraken.label! bindLabel⟩

/-- **`add_scalar`'s contract with its end named**: for a proof below `2 ^ 61` bytes, a failed allocation. -/
def AddScalarAbort [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings h x, proof.length < 2 ^ 61 → SpecOrAbort (Kraken.label! addScalarSym)
    (AddScalarPre rt S σ sponge proof openings h x) (AddScalarPost rt S σ sponge proof openings h x)

/-- **What is to be proved of `bind`**: placed, its callees' contracts give its own. -/
def BindCorrect : Prop :=
  ∀ [Host] {k : Nat} (_hPlaced : Placed ProverX64V3Clmul.KeccakGkr.ProverBind.code k) (rt : Runtime) (S : Nat)
    (_hAdd : AddScalarAbort rt S) (_hDuplex : DuplexSpec)
    (_hGrow : GrowOneAbortFor f192GrowOneSym f192Bytes 8 rt (addScalarStack S)), BindSpec rt S

end

public section

/-- **All calls of `bind`'s code**: `add_scalar` twice, `duplex`, which has no stop, and `grow_one`. -/
theorem bind_calls : callsIn ProverX64V3Clmul.KeccakGkr.ProverBind.code 0 ProverX64V3Clmul.KeccakGkr.ProverBind.code.length =
    [(13, some addScalarSym), (16, some addScalarSym), (29, some duplexSym), (183, some f192GrowOneSym)] := by
  decide +kernel

/-- **A named stop of `bind` is a failed allocation's entry**, as a caller's stage takes it (`SubSite.place bindLabel AllocAbort`). -/
theorem bindStage_abort [Host] {s0 st : MachineState} (h : StageStop bindStage s0 st) : AllocAbort st := by
  cases h with
  | lib mem => cases mem
  | sub mem call entry ends =>
    simp only [bindStage, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> exact ends.2
  | claim mem => cases mem
  | record mem => cases mem

/-- **The contract with the one end `AllocAbort`**, as a caller takes it. -/
theorem BindSpec.abort [Host] {rt : Runtime} {S : Nat} (H : BindSpec rt S) {σ : RtState} {a : Args} {sponge : Sponge} {proof : List UInt8}
    {openings : List (List UInt8)} {h : PsHeap} {cs pt : List E} {hp : VecHdr} (h1 : proof.length + 24 < 2 ^ 61) (h2 : GrowFits f192Bytes hp) :
    SpecOrAbort (Kraken.label! bindLabel) (BindPre rt S σ a sponge proof openings h cs pt hp)
      (BindPost rt S σ a sponge proof openings h cs pt hp) := fun m hm ↦
  (H σ a sponge proof openings h cs pt hp h1 h2 m hm).mono fun _ ↦ Or.imp_right bindStage_abort

/-- **What `bindRound` sends and draws**, on three coefficients. -/
theorem drive_bindRound (c0 c1 c2 : E) (sponge : Sponge) (proof : List UInt8) :
    let d := sampled (observed (observed sponge c1) c2)
    Prove.drive (ProverAsm.Model.KeccakGkr.Layer.bindRound [c0, c1, c2]) sponge proof =
      some ((d.1, LeanVM.Protocol.Verifier.polyEval [c0, c1, c2] d.1), d.2, proof ++ c1.toBytes ++ c2.toBytes) := rfl

end

end ProverX64V3Clmul.KeccakGkr.Layer.Bind

#guard_axioms ProverX64V3Clmul.KeccakGkr.Layer.Bind.BindSpec.abort
#guard_axioms ProverX64V3Clmul.KeccakGkr.Layer.Bind.bind_calls
