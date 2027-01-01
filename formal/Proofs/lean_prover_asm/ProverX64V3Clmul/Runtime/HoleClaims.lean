module

public import ProverX64V3Clmul.Runtime.HoleCalls
public import ProverAsm.Runtime.ClaimDrains
import ProverAsm.Heavy

/-!
# The pool's dispatches, with the hole owned (x86-64)

`claimDrains_hole`: `ClaimDrains` at `rt` gives it at `holeRt rt d0`, the runtime that also owns the hole's bytes unmapped in `d0`. The site's
and the job's premises say of the runtime's memory only that some bytes are not in it, so they hold at `rt`; the dispatch is taken there; its
end states `HoleKept`, so the runtime's state after it is one with the hole owned (`rtStep_hole`).

So a run proved from `ClaimDrains` and the runtime's other contracts for every runtime can be applied at `holeRt rt m.dmem`, and then leaves
the hole alone.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J₀ I stop : MachineState → Prop} {d0 : DataMem}

omit [Host] in
/-- What the runtime may change is among what it may change with the hole owned. -/
theorem rtMem_mono_hole {d : DataMem} {q : BitVec 64} (h : RtMem σ T lines d q) : RtMem (withHole σ d0) T lines d q := h.imp_left .inl

/-- **A dispatch's premises at `rt`**, from the ones with the hole owned. -/
theorem dispatchAt_unhole (h : DispatchAt (holeRt rt d0) S T tbs off job cell (withHole σ d0) lines wp o m slot priv out J₀ I stop)
    (hrt : RtAt rt σ m.dmem) : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop := by
  have ids : WorkerIdsOk S T tbs off cell σ lines m := fun w hw q hq ↦
    have h1 := h.there.ids w hw q hq
    ⟨offRt_unhole h1.1, h1.2⟩
  have th := h.there
  exact {
    pre := h.pre
    cellEq := h.cellEq
    rtAt := hrt
    tls := tlsScratch_unhole h.tls
    cells := h.cells
    loc := fun q hq ↦ offRt_unhole (h.loc q hq)
    there := ⟨th.two, th.align, th.array, th.live, th.start, th.made, ids, th.vals, fun q hq ↦ ⟨offRt_unhole (th.far q hq).1, (th.far q hq).2⟩,
      th.apart, th.late, th.ro, fun q hq ↦ ⟨not_own_of_withHole (th.vtable q hq).1, (th.vtable q hq).2⟩⟩
    room := h.room
    entry0 := h.entry0
    exited0 := h.exited0
    opened := let ⟨μ, u⟩ := h.opened; ⟨μ, ⟨u.shut, u.opens, u.same, u.mapped, u.woken, u.others, u.quiet, u.last⟩⟩
    quiet := h.quiet
    stops := h.stops
    slots := fun stk mem q hq ↦
      have ⟨a, b, c, e, f, g⟩ := h.slots stk mem q hq
      ⟨a, b, fun hi ↦ c (hi.imp_right fun hi ↦ ⟨th.ids, hi.2⟩), e, offRt_unhole f, g⟩
    pool := fun stk mem ↦
      have B := h.pool stk mem
      ⟨fun q hq ↦ have ⟨a, b, c, e⟩ := B.bar q hq
        ⟨a, fun hi ↦ b (hi.imp_right fun hi ↦ ⟨th.ids, hi.2⟩), fun hr ↦ c (rtMem_mono_hole hr), e⟩,
        fun q hq ↦ have ⟨a, b, c⟩ := B.fix q hq
        ⟨a, fun hr ↦ b (rtMem_mono_hole hr), c⟩, B.got⟩ }

omit [Host] in
/-- **A dispatch's end with the hole owned**, from the one at `rt`, which leaves the hole alone. -/
theorem drainEnd_hole [Kraken.Labels] {c : Nat} {eff : Claim → DataMem → DataMem} {Free : BitVec 64 → Prop} {σ' : RtState}
    {lines' : Nat → BitVec 64 × Nat} {m' : MachineData} (h : DrainEnd S T job c eff Free rt σ tbs off lines m m' σ' lines')
    (hn : ∀ q, HoleFree d0 q → (m.dmem.get? q).isNone) :
    DrainEnd S T job c eff Free (holeRt rt d0) (withHole σ d0) tbs off lines m m' (withHole σ' d0) lines' where
  run := let ⟨cs, h1, h2⟩ := h.run
    ⟨cs, h1, fun q hq ↦ h2 q fun hx ↦ hq (hx.imp_right fun hx ↦ hx.imp_right fun hx ↦ hx.imp_right fun hx ↦
      ⟨rtMem_mono_hole hx.1, hx.2⟩)⟩
  step := rtStep_hole h.step hn h.hole
  heap := fun _ hb ↦ absurd hb List.not_mem_nil
  new := h.new
  hole := h.hole
  saved := ⟨h.saved.1, fun q hq ↦ h.saved.2 q fun hr ↦ hq (rtMem_mono_hole hr)⟩
  df := h.df
  ids := h.ids

/-- **The pool's dispatches with the hole owned.** -/
theorem claimDrains_hole {S : Nat} {cell : BitVec 64} {off : Nat} (hd : ClaimDrains rt S cell off) :
    ClaimDrains (holeRt rt d0) S cell off := by
  intro T tbs job wp σ lines o m slot priv out J₀ I stop hA Inv J eff W R hrun hc hap hJ hInv
  obtain ⟨σ0, rfl, hrt, hn⟩ := rtAt_hole hA.rtAt
  refine (hd (dispatchAt_unhole hA hrt) hrun hc hap (fun stk mem ↦ ?_) hInv).mono fun st h ↦ h.imp_right
    fun ⟨h1, h2, h3, ⟨σ', lines', h4⟩, h5⟩ ↦ ⟨h1, h2, h3, ⟨withHole σ' d0, lines', drainEnd_hole h4 hn⟩, h5⟩
  have K := hJ stk mem
  exact ⟨K.mapped, fun q hq ↦ have ⟨a, b, c, e⟩ := K.off q hq
    ⟨a, fun hi ↦ b (hi.imp_right fun hi ↦ ⟨hA.there.ids, hi.2⟩), c, offRt_unhole e⟩, K.reads, K.writes⟩

end

end ProverX64V3Clmul.Runtime

#guard_axioms ProverX64V3Clmul.Runtime.dispatchAt_unhole
#guard_axioms ProverX64V3Clmul.Runtime.drainEnd_hole
#guard_axioms ProverX64V3Clmul.Runtime.claimDrains_hole
