module

public import ProverX64V3Clmul.Mle.FillTab.Hole
public import ProverX64V3Clmul.KeccakGkr.Prove.TailCallees
import ProverAsm.Heavy

/-!
# `Witness::prove`'s callees, with the hole owned (x86-64)

`prove`'s proof takes the contracts of `prove_layer` and of `open` as premises at one runtime. Here each contract at `rt` gives it at
`holeRt rt d0`, the runtime that also owns the hole's bytes unmapped in `d0`, as its post states `HoleKept` (`TCallPost`).

The other callees need no lemma here. `malloc`, `realloc`, `posix_memalign`, `free` and `__tls_get_addr` are in `Runtime.HoleRt` and
`Runtime.HoleCalls`; `fill_eq_table` is in `Mle.FillTab.Hole`. The proofs of `sample_vec`, of `Vec`'s growth, of `eq_table` and of
`slot_weights` hold for every runtime, so they give their contracts at `holeRt rt d0` from these.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime hiding Disp
open ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier (PsHeap Region InRegions)
open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)

public section

variable [Kraken.Labels] {rt : Runtime} {N : Nat} {σ σ' : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat} {ps : BitVec 64}
  {sp sp' : Sponge} {pf pf' : List UInt8} {os : List (List UInt8)} {h : PsHeap} {rs F nb : List Region} {W : BitVec 64 → Prop}
  {d0 : DataMem} {m m' : MachineData}

/-- **A transcript call's precondition at `rt`**, from the one with the hole owned. -/
theorem tCallPre_unhole (hp : TCallPre (holeRt rt d0) N σ X lines ps sp pf os h rs m) :
    ∃ σ0, σ = withHole σ0 d0 ∧ TCallPre rt N σ0 X lines ps sp pf os h rs m ∧ ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hp
  obtain ⟨σ0, rfl, hrt, hn⟩ := rtPre_hole h1
  exact ⟨σ0, rfl, ⟨hrt, h2, h3, h4, h5, h6, h7, fun p hp ↦ have ⟨a, b, c, e, f, g⟩ := h8 p hp
    ⟨a, b, c, e, not_own_of_withHole f, g⟩, h9, h10, h11, fun p hp ↦ ⟨(h12 p hp).1, not_own_of_withHole (h12 p hp).2⟩, h13,
    h14.unholed, h15, fun hT ↦ (h16 hT).unholed⟩, hn⟩

/-- The linked file is off what the runtime owns, without the hole too. -/
theorem imageOff_unhole {σ0 : RtState} (hi : ImageOff (withHole σ0 d0) X lines N ps rs h m) : ImageOff σ0 X lines N ps rs h m :=
  ⟨hi.1, fun q hq ↦ have ⟨a, b, e⟩ := hi.2 q hq; ⟨a, not_own_of_withHole b, e⟩⟩

omit [Kraken.Labels] in
theorem gv_hole {p : BitVec 64} (hp : Gv σ X lines h F m p) : Gv (withHole σ d0) X lines h F m p := hp.imp_left .inl

/-- **A transcript call's postcondition with the hole owned**, from the one at `rt`, which states `HoleKept`. -/
theorem tCallPost_hole (hp : TCallPost rt N σ X lines ps os h W F nb sp' pf' σ' m m') (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) :
    TCallPost (holeRt rt d0) N (withHole σ d0) X lines ps os h W F nb sp' pf' (withHole σ' d0) m m' := by
  obtain ⟨h1, h2, h3, h4, hk, pv, h5, h6, lines', h7, h8, h9, h10, h11⟩ := hp
  have hn' : ∀ q, HoleFree d0 q → (m'.dmem.get? q).isNone := fun q h ↦ hk q h.1 (hn q h)
  exact ⟨rtPost_hole h1 hn hk, h2, fun p hp ↦ hp.elim (fun hp ↦ gv_hole (h3 p hp)) fun hp ↦ .inl (.inr hp), h4, hk, pv, h5,
    fun p hp ↦ gv_hole (h6 p hp), lines', h7.holed hn', fun hT ↦ (h8 hT).holed, fun i hi p hp ↦ gv_hole (h9 i hi p hp), h10,
    fun b hb ↦ ⟨(h11 b hb).1, (h11 b hb).2.1, fun p hp ↦ have ⟨a, b, c, e⟩ := (h11 b hb).2.2 p hp
      ⟨gv_hole a, not_own_withHole hn' c b, c, e⟩⟩⟩

end

public section

variable [Host] {rt : Runtime} {N : Nat} {X : Disp} {d0 : DataMem}

/-- **`prove_layer`'s contract with the hole owned.** -/
theorem proveLayerSpec_hole
    {pl : ProverAsm.Model.KeccakGkr.Witness.WitnessM → Nat → LeanVM.Protocol.Verifier.KeccakClaim →
      LeanVM.Prover.Script LeanVM.Protocol.Verifier.KeccakClaim}
    (h : ProveLayerSpec rt N X pl) : ProveLayerSpec (holeRt rt d0) N X pl := by
  intro σ lines Rd w cl pb wb tb pdb sp pf os hh hv m ⟨⟨hpre, h2, h3, h4⟩, hi⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := tCallPre_unhole hpre
  exact (h σ0 lines Rd w cl pb wb tb pdb sp pf os hh hv m
    ⟨⟨hpre0, h2, fun p hp ↦ ⟨not_own_of_withHole (h3 p hp).1, (h3 p hp).2⟩, h4⟩, imageOff_unhole hi⟩).mono
    fun st hst ↦ hst.imp_left fun ⟨a, b, cl', sp', pf', σ', pb', wb', c1, c2, c3, c4⟩ ↦
      ⟨a, b, cl', sp', pf', withHole σ' d0, pb', wb', c1, c2, c3, tCallPost_hole c4 hn⟩

/-- **`open`'s contract with the hole owned.** -/
theorem openKSpec_hole (h : OpenKSpec rt N X) : OpenKSpec (holeRt rt d0) N X := by
  intro σ lines Rd sh committed cl pb wb a ca ea ia sp pf os hh m ⟨⟨hpre, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hi⟩
  obtain ⟨σ0, rfl, hpre0, hn⟩ := tCallPre_unhole hpre
  exact (h σ0 lines Rd sh committed cl pb wb a ca ea ia sp pf os hh m
    ⟨⟨hpre0, h1, h2, h3, h4, h5, h6, h7, fun p hp ↦ ⟨not_own_of_withHole (h8 p hp).1, (h8 p hp).2⟩, h9⟩, imageOff_unhole hi⟩).mono
    fun st hst ↦ hst.imp_left fun ⟨a, b, o, sp', pf', σ', ob, sb, c1, c2, c3, c4, c5, c6, c7⟩ ↦
      ⟨a, b, o, sp', pf', withHole σ' d0, ob, sb, c1, c2, c3, c4, c5, c6, tCallPost_hole c7 hn⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.proveLayerSpec_hole
#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.openKSpec_hole
