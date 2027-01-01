module

public import ProverX64V3Clmul.Mle.FillTab.Hole
public import ProverX64V3Clmul.KeccakGkr.Prove.TailEnd
import ProverAsm.Heavy

/-!
# `Witness::prove` leaves the hole alone (x86-64)

`ProvePost` does not say that the call maps no byte of the hole (`HoleKept`). It follows from `prove`'s proof, which holds for every runtime:
applied at `holeRt rt m0.dmem`, the runtime that also owns the hole's bytes unmapped at the entry `m0`, its post's invariant says that they
are still unmapped.

- `Call.holed`: the call at that runtime; `ProvePre.holed`: its precondition, from the one at `rt`;
- `ProvePost.unholed`: the postcondition at `rt`, and `HoleKept`; `Done.unholed`: the same of `prove`'s return;
- `ProveHoleSpec`: `ProveSpec` with `HoleKept` in the post; `proveHoleSpec_of`: from `ProveSpec` at each `holeRt rt d0`.

The read bytes `Rd` are data memory (`ProvePre.rdMap`), so none is one of the hole's bytes that the runtime owns here.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Runtime
open ProverAsm.Statement
open ProverAsm.Statement.TranscriptTier (PsHeap InRegions psSize RcAt rcAddr rcSize)
open ProverAsm.Model.KeccakGkr (OutputClaim)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (KeccakClaim)
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

@[expose] public section

/-- The call at the runtime that also owns the hole's bytes unmapped at its entry. -/
def Call.holed (c : Call) : Call := { c with rt := holeRt c.rt c.m0.dmem, σ := withHole c.σ c.m0.dmem }

/-- **`Witness::prove`'s contract with the hole left alone**: `ProveSpec`, where the post states `HoleKept`. -/
def ProveHoleSpec [Host] (rt : Runtime) (S : Nat) (X : Disp) (Sc : Nat)
    (pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim) : Prop :=
  ∀ σ lines Rd w committed output sp pf os h, SpecOrStop (Kraken.label! proveSym)
    (ProvePre rt S σ X Sc lines Rd w committed output sp pf os h)
    (fun m m' ↦ ProvePost rt S σ X lines pl w committed output sp pf os h m m' ∧ HoleKept m m')

end

public section

variable [Kraken.Labels] {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat} {Rd : BitVec 64 → Prop}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim}
  {w : ProverAsm.Model.KeccakGkr.Witness.WitnessM} {committed : Array K} {output : OutputClaim} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {h : PsHeap} {m m' : MachineData}

/-- The round constants are data memory. -/
theorem rc_mapped {d : DataMem} (hr : RcAt d) : Mapped d rcAddr rcSize := fun i hi ↦ by
  rw [hr i (show i < ProverAsm.Statement.Keccak.rcBytes.length from (show ProverAsm.Statement.Keccak.rcBytes.length = rcSize from rfl) ▸ hi)]
  rfl

/-- **`prove`'s precondition, with the hole owned.** -/
theorem ProvePre.holed (hp : ProvePre rt S σ X Sc lines Rd w committed output sp pf os h m) :
    ProvePre (holeRt rt m.dmem) S (withHole σ m.dmem) X Sc lines Rd w committed output sp pf os h m :=
  have hn : ∀ q, HoleFree m.dmem q → (m.dmem.get? q).isNone := fun _ h ↦ h.2
  { hp with
    rt := rtPre_withHole hp.rt
    ps := hp.ps
    outOwn := fun p hq ↦ not_own_withHole hn (hq.elim (mapped_byte hp.outMap) fun hq ↦ hq.elim (mapped_byte (rc_mapped hp.rc))
      (mapped_byte hp.psMap)) (hp.outOwn p hq)
    rd := fun p hq ↦ ⟨not_own_withHole hn (hp.rdMap p hq) (hp.rd p hq).1, (hp.rd p hq).2⟩
    s32 := ⟨⟨hp.s32.1.1, hp.s32.1.2.1, fun i hi ↦
      ⟨not_own_withHole hn (hp.s32.1.1.1 i hi) (hp.s32.1.2.2 i hi).1, (hp.s32.1.2.2 i hi).2⟩⟩, hp.s32.2⟩
    disp := hp.disp.holed hn
    there := fun hT ↦ (hp.there hT).holed hn }

/-- **`prove`'s postcondition at `rt`, and the hole left alone**, from the one with the hole owned. -/
theorem ProvePost.unholed (hp : ProvePost (holeRt rt m.dmem) S (withHole σ m.dmem) X lines pl w committed output sp pf os h m m') :
    ProvePost rt S σ X lines pl w committed output sp pf os h m m' ∧ HoleKept m m' := by
  obtain ⟨o, sp', pf', h1, σ', pv, h2, h3, h4, h5, h6, h7, lines', h8, h9⟩ := hp
  obtain ⟨σ1, rfl, h2, hn⟩ := rtPost_unhole h2 fun _ h ↦ h.2
  have own : ∀ {p : BitVec 64} {A : Prop}, (withHole σ m.dmem).own p ∨ (m.dmem.get? p).isNone ∨ A → σ.own p ∨ (m.dmem.get? p).isNone ∨ A :=
    fun hq ↦ hq.elim (fun hq ↦ hq.imp_right fun hq ↦ .inl hq.2) .inr
  exact ⟨⟨o, sp', pf', h1, σ1, pv, h2, h3, fun p hq ↦ own (h4 p (.inl hq)), h5,
    openingAt_move h6 fun p hq ↦ ⟨fun ho ↦ hq (.inl ho), rfl⟩, h7, lines', h8.unholed, fun i hi p hq ↦ own (h9 i hi p hq)⟩,
    fun q hq hu ↦ hn q ⟨hq, hu⟩⟩

/-- **The entry's facts at the call with the hole owned.** -/
theorem Entry.holed {c : Call} (he : Entry c) : Entry c.holed := ProvePre.holed he

end

public section

variable [Host] {rt : Runtime} {S Sc : Nat} {X : Disp}
  {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → KeccakClaim → Script KeccakClaim}

/-- **`prove`'s return**, from the one of the call with the hole owned. -/
theorem Done.unholed {c : Call} {st : MachineState} (hd : Done c.holed pl st) : Done c pl st ∧ HoleKept c.m0 st.data :=
  have hp := ProvePost.unholed hd.2.2
  ⟨⟨hd.1, hd.2.1, hp.1⟩, hp.2⟩

/-- **`Witness::prove` leaves the hole alone**, from its contract at each runtime that also owns bytes of the hole. -/
theorem proveHoleSpec_of (hs : ∀ d0, ProveSpec (holeRt rt d0) S X Sc pl) : ProveHoleSpec rt S X Sc pl :=
  fun σ lines Rd w committed output sp pf os h m hm ↦
    (hs m.dmem (withHole σ m.dmem) lines Rd w committed output sp pf os h m hm.holed).mono fun _ hst ↦
      hst.imp_left fun ⟨a, b, c⟩ ↦ ⟨a, b, c.unholed⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.ProvePre.holed
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.ProvePost.unholed
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.Done.unholed
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.proveHoleSpec_of
