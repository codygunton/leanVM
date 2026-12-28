module

public import ProverX64V3Clmul.Mle.FillTab.Contract
public import ProverX64V3Clmul.KeccakGkr.HoleLift
public import ProverX64V3Clmul.Runtime.HoleDispatch
import ProverAsm.Heavy

/-!
# A dispatch's shared memory and `fill_eq_table`, with the hole owned (x86-64)

`holeRt rt d0` is the runtime `rt` that also owns the hole's bytes unmapped in `d0` (`ProverX64V3Clmul.Runtime.HoleRt`). Here
the facts that `fill_eq_table` and its callers state of the runtime go there and back:

- `DispAt`, `Disp.There`: the shared memory is data memory, so none of it is one of the hole's unmapped bytes;
- `CallSince.holed`: what a call leaves of the pool (a run's effect is `Frame.holed`, `KeccakGkr.HoleLift`);
- `fillTabSpec_hole`: `fill_eq_table`'s contract at `rt` gives it at `holeRt rt d0`, as its post states `HoleKept`.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

variable [Kraken.Labels] {X : Disp} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {d d' d0 : DataMem}
  {m : MachineData}

/-- **The shared memory, with the hole owned.** -/
theorem DispAt.holed (h : DispAt X σ lines d) (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) : DispAt X (withHole σ d0) lines d :=
  { h with
    pub := { h.pub with itOwn := not_own_withHole hn (h.mapped _ (.inl (.inr (.inl (inRange_self (by decide)))))) h.pub.itOwn }
    pool := fun hT ↦
      have hp := h.pool hT
      { hp with own := fun q hq ↦ not_own_withHole hn (h.mapped q (.inl (.inl ⟨hT, .inl hq⟩))) (hp.own q hq) }
    tls := tlsScratch_hole h.tls hn
    own := fun q hq ↦ ⟨not_own_withHole hn (h.mapped q hq) (h.own q hq).1, (h.own q hq).2⟩ }

/-- Back. -/
theorem DispAt.unholed (h : DispAt X (withHole σ d0) lines d) : DispAt X σ lines d :=
  { h with
    pub := { h.pub with itOwn := not_own_of_withHole h.pub.itOwn }
    pool := fun hT ↦
      have hp := h.pool hT
      { hp with own := fun q hq ↦ not_own_of_withHole (hp.own q hq) }
    tls := tlsScratch_unhole h.tls
    own := fun q hq ↦ ⟨not_own_of_withHole (h.own q hq).1, (h.own q hq).2⟩ }

/-- **The pool's threads ready, with the hole owned.** -/
theorem Disp.There.holed (h : X.There σ lines d) (hn : ∀ q, HoleFree d0 q → (d.get? q).isNone) : X.There (withHole σ d0) lines d :=
  { h with ready := poolReady_hole h.ready hn }

theorem Disp.There.unholed (h : X.There (withHole σ d0) lines d) : X.There σ lines d :=
  { h with ready := poolReady_unhole h.ready }

omit [Kraken.Labels] in
/-- **`CallSince`, with the hole owned.** -/
theorem _root_.ProverAsm.Runtime.CallSince.holed {T : Nat} {pool wp : BitVec 64} {rs : List (BitVec 64 × Nat)}
    (h : CallSince T pool wp rs σ lines d σ' lines' d') :
    CallSince T pool wp rs (withHole σ d0) lines d (withHole σ' d0) lines' d' :=
  have up : ∀ q, Loose σ T lines rs d q → Loose (withHole σ d0) T lines rs d q := fun _ hq ↦ hq.imp_left fun hq ↦ hq.imp_left .inl
  { h with
    kept := fun q hq ↦ h.kept q fun hx ↦ hq (up q hx)
    own := fun q hq ↦ hq.elim (fun hq ↦ up q (h.own q hq)) fun hq ↦ .inl (.inl (.inr hq))
    lines := fun w hw q hq ↦ up q (h.lines w hw q hq) }

theorem Area.unholed {S : Nat} {a : BitVec 64} {n : Nat} (h : Area S (withHole σ d0) X lines m a n) : Area S σ X lines m a n :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i hi ↦ ⟨not_own_of_withHole (h.2.2.2.2 i hi).1, (h.2.2.2.2 i hi).2⟩⟩

theorem AreaRo.unholed {S : Nat} {a : BitVec 64} {n : Nat} (h : AreaRo S (withHole σ d0) X lines m a n) : AreaRo S σ X lines m a n :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i hi ↦ ⟨not_own_of_withHole (h.2.2.2.2 i hi).1, (h.2.2.2.2 i hi).2⟩⟩

end

public section

variable [Host] {rt : Runtime} {X : Disp} {Sc : Nat} {d0 : DataMem}

/-- **`fill_eq_table`'s contract with the hole owned.** -/
theorem fillTabSpec_hole (h : FillTabSpec rt Sc X) : FillTabSpec (holeRt rt d0) Sc X := by
  intro S σ lines r m hpre
  obtain ⟨σ0, rfl, hrt, hn⟩ := rtPre_hole hpre.rt
  refine (h S σ0 lines r m { hpre with
    rt := hrt
    rA := hpre.rA.unholed
    out := hpre.out.unholed
    oneA := hpre.oneA.unholed
    s32A := hpre.s32A.unholed
    s16A := hpre.s16A.unholed
    disp := hpre.disp.unholed
    there := fun hT ↦ (hpre.there hT).unholed }).mono fun st hst ↦ hst.imp_left fun ⟨a, b, c1, c2, hk, c3, σ', lines', f1, f2, f3, f4, f5, f6⟩ ↦ ?_
  have hn' : ∀ q, HoleFree d0 q → (st.data.dmem.get? q).isNone := fun q h ↦ hk q h.1 (hn q h)
  exact ⟨a, b, ⟨c1.1, fun q hq ↦ c1.2 q fun hx ↦ hq (hx.imp_left .inl)⟩, c2, hk, c3, withHole σ' d0, lines', f1.holed hn hk, f2,
    fun i hi q hq ↦ (f3 i hi q hq).imp_left .inl, f4.holed hn', fun hT ↦ (f5 hT).holed, f6⟩

end

end ProverX64V3Clmul.Mle.FillTab

#guard_axioms ProverX64V3Clmul.Mle.FillTab.fillTabSpec_hole
