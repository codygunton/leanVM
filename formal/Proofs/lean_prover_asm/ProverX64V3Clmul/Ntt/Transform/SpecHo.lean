module

public import ProverX64V3Clmul.Ntt.Transform.SpecTp
public import ProverX64V3Clmul.Ntt.Transform.ValHoRF

/-!
# `transform` meets its contract, the hand-over's segment from its two routes

`Call.seg_hoAll`: the hand-over's segment (`c1231` to `c1417`) from the open premises of one call (`Call.HoOpen`),
on the route that `TransformPre`'s `SinkAdmissible` takes: the linearizable route (`Call.seg_hoS`) or the
race-free route (`Call.seg_hoRF`). `transform_spec_ho`: `transform_spec_tp` with its premise `hho` discharged by
`Call.seg_hoAll`.

CONDITIONAL. Each route takes one premise that is a HELD draft of lane B's race-free family, restated proof-side in
`ValKitRF`: the linearizable route takes `DrainSpecLinearizable03` (draft 03), the race-free route takes
`RaceFreeLive01` (drafts 01 and 02). These are NOT the runtime's contracts (`Statement/Runtime/Pool.lean`), and the
family's single-witness issue stays open. They are premises of `Call.HoOpen` only. They must not become
hypotheses of `Statement/Theorems.lean` or of an end theorem, and nothing here gets closure or milestone credit
until the actual runtime contract and a witness discharge them.

The fields of `Call.HoOpen`, by owner:

- the runtime's contracts and the stack bounds (`hho`, `hw`, `hSd`, `hSw`, `hSs`): the end theorem's
  composition (`HandOverSpec` is `handOver_spec`'s; `FutexWakeSpec` the runtime's);
- the held R1'(a) drafts on `TransformPre` (`hslot`, `hs4`, `hsW`, `hFrs`, `hF`, `hJA`, `hFA`, and rev 6's
  `hB`, `hP`, `stepW`, `stepH` inside `HoLinOk`, `hP` inside `HoRFOk`): lane A, held for a statement decision;
- the held entry separations (`hE`, `HoEntryHeapOff`, fix (A)): lane A, held; producers for the Merkle sink
  (`Keep.blk_entryOff`) and the witness sink (`jobHeap_entryOff`);
- the route (`route`): the linearizable route's `HoLinOk`, `HoGuard`, `HoReal` (`SinkAdmissible`'s
  `SinkStepsRealized`) and the trampoline's part `HoTramp` (the hand-over closure's own code; its `carry` and
  `stableCall` wait for the `SinkCodeSteps` decision); the race-free route's `HoRFOk` and `HoGuardRF`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host]

/-- **The hand-over's linearizable route** (CONDITIONAL on the held draft 03), placed at `k`, `Sd` bytes of stack
for the claims: `DrainSpecLinearizable03`, `SinkAdmissible`'s linearizable branch with rev 6 at some witnesses `x`
(`HoLinOk`), the guard, the sink's realization of the claims' steps and the trampoline's part at `drain`'s
entry. -/
def Call.HoLinRoute (c : Call) (k Sd : Nat) : Prop :=
  DrainSpecLinearizable03 c.rt Sd c.cell c.sc.off ∧
    ∃ x : HoLinW, c.HoLinOk x ∧ c.HoGuard ∧ c.HoReal x ∧
      ∀ g st w0 st', At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
        AtDrain hoK k (c.kctx w0) c.hoN Sd st.data st' →
        c.HoTramp Sd x (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data

/-- **The hand-over's race-free route** (CONDITIONAL on the held drafts 01 and 02), `Sd` bytes of stack for the
claims: `RaceFreeLive01`, `SinkAdmissible`'s race-free branch with rev 6 at some witnesses `x` (`HoRFOk`) and the
guard. -/
def Call.HoRFRoute (c : Call) (Sd : Nat) : Prop :=
  RaceFreeLive01 c.rt Sd c.cell c.sc.off ∧ ∃ x : HoRFW, c.HoRFOk x ∧ c.HoGuardRF x

/-- **The open premises of the hand-over's segment** for the call `c`, placed at `k`, `Sd` bytes of stack for the
claims, `Sw` for the futex wake. Each field is open; the module doc gives its owner. -/
structure Call.HoOpen (c : Call) (k Sd Sw : Nat) : Prop where
  hho : HandOverSpec c.rt Sd c.Ss c.cell c.sc.tbs c.sc.off
  hw : FutexWakeSpec Sw
  hSd : Sd + drainFrame + 8 + fsz ≤ c.S
  hSw : Sw + 8 + fsz ≤ c.S
  hSs : c.Ss + 32 ≤ Sd
  hslot : ∀ p, InRange c.slotA 8 p → ¬ c.J p
  hs4 : c.SlotR4
  hsW : ∀ p, InRange c.slotA 8 p → ¬ c.Wr p
  hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p
  hF : c.FreshOff
  hJA : ∀ q, c.J q → ¬ InRange (off (rspOf c.m0) 8) 8 q ∧ ¬ InRange (reg c.m0 .rdx) 33 q ∧
    ¬ InRange (reg c.m0 .rsi) 48 q
  hFA : ∀ q, c.ArgR q → (c.m0.dmem.get? q).isSome → ¬ c.j.Fresh q
  hE : c.HoEntryHeapOff
  route : c.HoLinRoute k Sd ∨ c.HoRFRoute Sd

variable {c : Call}

/-- **The hand-over's segment** from its open premises (`Call.HoOpen`), on the linearizable route
(`Call.seg_hoS`) or the race-free route (`Call.seg_hoRF`). CONDITIONAL: see the module doc. -/
theorem Call.seg_hoAll {k Sd Sw : Nat} (hk : Placed AdditiveNttF64Transform.code k) (h : Pre c) {rt : Runtime}
    {S Ss : Nat} {cell tb : BitVec 64} {o : Nat} (hc : c.Of rt S Ss cell tb o) (hO : c.HoOpen k Sd Sw) :
    SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1231 c1417 := by
  rcases hO.route with ⟨hdl, x, hx, hg, hR, hT⟩ | ⟨hrf, x, hx, hg⟩
  · exact c.seg_hoS hk h hc hdl hO.hho hO.hw hO.hSd hO.hSw hO.hSs hO.hslot hO.hs4 hO.hsW hx hg hR hO.hFrs hO.hF
      hO.hJA hO.hFA hO.hE hT
  · exact c.seg_hoRF hk h hc hrf hO.hho hO.hw hO.hSd hO.hSw hO.hSs hO.hslot hO.hs4 hO.hsW hx hg hO.hFrs hO.hF
      hO.hJA hO.hFA hO.hE

end

section
variable [Host] {k : Nat}

/-- **`transform` meets its contract**, `transform_spec_tp` with the hand-over's segment from `Call.seg_hoAll`.
Open: the deep pass's segment when the plan fuses rows (`hdpF`, lane B) and, for each call, the hand-over's open premises (`hopen`,
`Call.HoOpen`, CONDITIONAL: see the module doc). -/
theorem transform_spec_ho (hk : Placed AdditiveNttF64Transform.code k) {rt : Runtime} {S Ss : Nat}
    {cell tb : BitVec 64} {off : Nat} {Sr St Sw : Nat} (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hSr : Sr + fsz ≤ S)
    (hd : DrainSpecRaceFree rt (Transpose.tlmStack St) cell off) (hs : Transpose.TlmSpec rt St tb off)
    (hw : FutexWakeSpec Sw) (hSd : Transpose.tlmStack St + drainFrame + 8 + fsz ≤ S) (hSw : Sw + 8 + fsz ≤ S)
    {Sg : Nat} (hdg : DrainSpecRaceFree rt Sg cell off)
    (hgr : ∀ tbs : Nat → BitVec 64, tbs 0 = tb → GatheredRunSpec rt Sg cell tbs off)
    (hSg : Sg + drainFrame + 8 + fsz ≤ S)
    {S0 Salloc kd kr ka kf : Nat} (hkd : Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code kd)
    (htlsD : TlsGetAddrSpec rt (Deep.deepSc S0 Ss) tb)
    (hset : MemsetSpec (Deep.deepSc S0 Ss)) (hpr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hdk : DfKept) (hcxa : CxaThreadAtexitSpec rt (Deep.deepSrg S0 Ss))
    (hpa : Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hpf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hpm : PosixMemalignSpec rt Salloc) (hcpy : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hres : Deep.Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Deep.deepSc S0 Ss)
    (hrl : Deep.RunLayersSpecD (Deep.deepSr S0 Ss))
    (hdd : DrainSpecRaceFree rt (Deep.deepSd S0 Ss) cell off) (hSdp : Deep.deepSd S0 Ss + drainFrame + 8 + fsz ≤ S)
    (hdpF : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.plan.fusesRows = true →
      SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158)
    {Sh Swh : Nat} (hopen : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.HoOpen k Sh Swh)
    (hrep : ReplicateFnSpec rt (S - fsz) cell tb off) :
    TransformSpec rt S Ss cell tb off :=
  transform_spec_tp hk htls hplt hSr hd hs hw hSd hSw hdg hgr hSg hkd htlsD hset hpr hdk hcxa hpa hpf hpm hcpy hfree
    hres hrl hdd hSdp hdpF (fun c hp hc ↦ c.seg_hoAll hk hp hc (hopen c hp hc)) hrep

end

#guard_axioms transform_spec_ho

end

end ProverX64V3Clmul.Ntt.Transform
