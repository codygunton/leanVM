module

public import ProverX64V3Clmul.Runtime.DispKit.ColdHead
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# The ends of the two setups, each asked only where a run can call the setup (x86-64)

`SetupsEnd Et Ep` speaks of both setups at each state where their contracts hold. A run that starts with `TOPOLOGY` set calls only `POOL`'s setup, so it need not know where `TOPOLOGY`'s ends.

- `TopoEnds`, `PoolEnds`: the two halves of `SetupsEnd`, and of `SetupStops` without its failed allocations;
- **`SetupsFrom tp d Et Ep`**: the first half only for `tp = false`, both only if `POOL` is not set up in `d`, the memory where the run starts. With `tp = true` the set `Et` can be empty;
- `SetupsFrom.of_setups`, `of_stops`: from the older forms, for each `tp` and `d`;
- `SetupsFrom.tied`: the ends inside a run from a given state.

**`tp = true` is no fact about a caller.** It comes with the premise that `TOPOLOGY` is set at the entry, which no caller is shown to meet. The setups' contracts stay premises (`TopologyInitSpec`, `PoolInitSpec`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage

@[expose] public section

variable [Host]

/-- **`TOPOLOGY`'s setup ends in `E` only**, at each stack of at least `rt.budget` where it has its trusted contract. -/
structure TopoEnds (E : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) : Prop where
  run : ∀ {S : Nat} {Rd : RtState → MachineData → Prop}, rt.budget ≤ S → (∀ σ m, TopoInitPre rt S Rd σ m → TopoSetupIn S σ tb m) → TopologyInitSpec rt S tb →
    TopoInitIn (TopologyInitEnd AtStop rt) rt S Rd (InStatics (topoStatics tb)) → TopoInitIn E rt S Rd (InStatics (topoStatics tb))

/-- **`POOL`'s setup ends in `E` only**, at each stack of at least `rt.budget` where it has its trusted contract. -/
structure PoolEnds (E : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) : Prop where
  run : ∀ {S : Nat}, rt.budget ≤ S → PoolInitSpec rt S tb off → PoolInitEnds rt S tb off → PoolInitIn E rt S tb off

/-- **The two setups end in `Et` and `Ep` only, as far as a run from the memory `d` can call them**: none if `POOL` is set up there, and for `tp = true` not `TOPOLOGY`'s. -/
structure SetupsFrom (tp : Bool) (d : DataMem) (Et Ep : MachineState → Prop) (rt : Runtime) (tb : BitVec 64) (off : Nat) : Prop where
  topo : tp = false → PoolUninit d → TopoEnds Et rt tb
  pool : PoolUninit d → PoolEnds Ep rt tb off

end

public section

variable [Host] {Et Ep Stp G : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {off S : Nat} {tp : Bool} {d : DataMem} {s0 : MachineState}

theorem SetupsEnd.topoEnds (h : SetupsEnd Et Ep rt tb off) : TopoEnds Et rt tb := ⟨h.topo⟩

theorem SetupsEnd.poolEnds (h : SetupsEnd Et Ep rt tb off) : PoolEnds Ep rt tb off := ⟨h.pool⟩

theorem SetupStops.topoEnds (h : SetupStops Stp rt tb off) : TopoEnds Stp rt tb := ⟨h.topo⟩

theorem SetupStops.poolEnds (h : SetupStops Stp rt tb off) : PoolEnds Stp rt tb off := ⟨h.pool⟩

/-- From the older form, asked only if there is no pool. -/
theorem SetupsFrom.of_setups (h : PoolUninit d → SetupsEnd Et Ep rt tb off) : SetupsFrom tp d Et Ep rt tb off := ⟨fun _ hu ↦ (h hu).topoEnds, fun hu ↦ (h hu).poolEnds⟩

/-- From the walks' form, asked only if there is no pool. -/
theorem SetupsFrom.of_stops (h : PoolUninit d → SetupStops Stp rt tb off) : SetupsFrom tp d Stp Stp rt tb off := ⟨fun _ hu ↦ (h hu).topoEnds, fun hu ↦ (h hu).poolEnds⟩

/-- For another start whose pool is not set up only if the first one's is not. -/
theorem SetupsFrom.later {d' : DataMem} (h : SetupsFrom tp d Et Ep rt tb off) (hd : PoolUninit d' → PoolUninit d) : SetupsFrom tp d' Et Ep rt tb off :=
  ⟨fun e hu ↦ h.topo e (hd hu), fun hu ↦ h.pool (hd hu)⟩

/-- **`POOL`'s setup, its stops in `Stp`**, from the trusted `PoolInitSpec`. -/
theorem PoolEnds.poolIn (h : PoolEnds Stp rt tb off) (hS : rt.budget ≤ S) (hdk : DfKept) (hp : PoolInitSpec rt S tb off) : PoolInitIn Stp rt S tb off := h.run hS hp (.of_spec hdk hp)

/-- **`TOPOLOGY`'s setup in a process with no pool**, its stops in `Stp`. -/
theorem TopoEnds.topoCold {I : Image} {line : BitVec 64 × Nat} (h : TopoEnds Stp rt tb) (hbS : rt.budget ≤ S) (hdk : Topo.TopologyInitDfIn (TopologyInitEnd AtStop rt) rt S tb) (hspec : TopologyInitSpec rt S tb)
    (hl : ImageLink I tb) (hI : setupImage.Sub I) : TopoInitIn Stp rt S (ColdCall I rt S tb off line) (InStatics (topoStatics tb)) :=
  h.run hbS (fun σ m ⟨h1, _, _, _, _, hdf, hal, h, ht, hs⟩ ↦ by
    have hS : SetupStack I S σ tb line m := ⟨h1.1, fun q hq ↦ ⟨h1.2.2.2.1 q hq, hs q hq⟩, h1.2.2.2.2.2, hdf, hal⟩
    obtain ⟨-, p1, -, -, p2, -, p3, p4, p5, p6, p7, p8, p9, p10, p11, -, -⟩ := topologyPre_of_cold h hl hS hI (.inl ht)
    obtain rfl := p1
    exact ⟨rfl, fun p hp ↦ (p2 p hp).2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩) hspec (topoInitIn_of_df hdk hl hI)

/-- **The setups' ends inside a run from `s0`**, or a state that no run from `s0` reaches. `h` also has that `POOL` was not set up at the start. -/
theorem SetupsFrom.tied (hN : SetupsFrom tp d Et Ep rt tb off)
    (h : PoolUninit d → ∀ st, SetupStopOf Et Ep rt tb off s0 st → G st) :
    SetupsFrom tp d (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) rt tb off where
  topo e hu := ⟨fun hS hRd hs hc σ ↦ callOrStop_tied ((hN.topo e hu).run hS hRd hs hc σ) fun st ⟨h1, m, hm, h2⟩ ↦
    h hu st (.inl ⟨_, hS, hs, σ, h1, m, ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hRd σ m hm⟩, h2⟩)⟩
  pool hu := ⟨fun hS hs hc σ T ↦ callOrStop_tied ((hN.pool hu).run hS hs hc σ T) fun st h1 ↦ h hu st (.inr ⟨_, hS, hs, σ, T, h1⟩)⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.TopoEnds.topoCold
#guard_axioms ProverX64V3Clmul.DispKit.SetupsFrom.tied
