module

public import ProverAsm.Runtime.X64.Topology.PerfCores.Contract
public import ProverX64V3Clmul.Runtime.SetupStopIn
public import ProverX64V3Clmul.Runtime.HoleCalls
import ProverAsm.Runtime.Mono

/-!
# The two setups with named ends (x86-64)

The trusted contracts of `TOPOLOGY`'s and `POOL`'s setups allow a stop at any entry of `stopEntries`. Here are the same contracts with the ends in a set, for a proof of the setups' code to supply:

- `TopologyInitIn.up`, `PoolInitIn.up`: they hold with more stack;
- `PoolInitIn.hole`, `SetupsEnd.hole`: `POOL`'s where the runtime owns the hole too, as at the build's dispatch;
- `topoSetupStops_of`: `TOPOLOGY`'s, in the form that a dispatch's slow path takes (`TopoSetupStops`);
- **`setupsEnd_of`**: from both at the stack `rt.budget`, `SetupsEnd Et Ep`. They are premises added to the trusted contracts, not in their place.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Topo

@[expose] public section

/-- `TOPOLOGY`'s setup with its ends in `E`, at each entry that has all that its trusted contract asks. -/
abbrev TopoSetupStops [Host] (E : MachineState → Prop) (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  TopoInitIn E rt S (fun σ m ↦ TopoSetupIn S σ tb m) (InStatics (topoStatics tb))

end

public section

variable [Host] {E Et Ep : MachineState → Prop} {rt : Runtime} {S S' off : Nat} {tb : BitVec 64}

/-- `TOPOLOGY`'s contract with named ends, with more stack. -/
theorem _root_.ProverAsm.Runtime.Topo.TopologyInitIn.up (h : TopologyInitIn E rt S tb) (hle : S ≤ S') : TopologyInitIn E rt S' tb :=
  fun σ m hm ↦ (h σ m <| by
    obtain ⟨a, tl, mp, nw, ns, ga, w, sr, sk, u, ov, ri, ti, er, r⟩ := hm
    exact ⟨RtPre.down hle a, tl, mp, nw, fun p hp ↦ ⟨fun hs ↦ (ns p hp).1 (scratch_mono a.1 hle hs), (ns p hp).2⟩, ga, w,
      StaticsReady.down a.1 hle sr, StaticsReady.down a.1 hle sk, u, OnceVtable.down a.1 hle ov, RandomInit.down a.1 hle ri,
      TopoImage.down a.1 hle ti, OnceErrnoSlot.down a.1 hle er, r⟩).mono
    fun _ h ↦ h.imp_left fun ⟨h1, h2, σ', T, a, b⟩ ↦ ⟨h1, h2, σ', T, RtPost.up hm.1.1 hle a, b⟩

/-- `POOL`'s contract with named ends, with the hole owned. -/
theorem PoolInitIn.hole (h : PoolInitIn E rt S tb off) (d : DataMem) : PoolInitIn E (ProverX64V3Clmul.Runtime.holeRt rt d) S tb off := fun σ T m hm ↦ by
  obtain ⟨σ0, rfl, h0, hn⟩ := ProverX64V3Clmul.Runtime.poolInitPre_unhole hm
  exact (h σ0 T m h0).mono fun _ h ↦ h.imp_left fun ⟨hpc, hsp, ⟨σ1, p, wp, h⟩, hdf⟩ ↦
    ⟨hpc, hsp, ⟨_, p, wp, ProverX64V3Clmul.Runtime.poolInitPost_hole hn h⟩, hdf⟩

/-- The same for the named ends of the trusted contract. -/
theorem PoolInitEnds.hole (h : PoolInitEnds rt S tb off) (d : DataMem) : PoolInitEnds (ProverX64V3Clmul.Runtime.holeRt rt d) S tb off := fun σ T m hm ↦ by
  obtain ⟨σ0, rfl, h0, hn⟩ := ProverX64V3Clmul.Runtime.poolInitPre_unhole hm
  exact (h σ0 T m h0).mono fun _ h ↦ h.imp_left fun ⟨hpc, hsp, ⟨σ1, p, wp, h⟩, hdf⟩ ↦
    ⟨hpc, hsp, ⟨_, p, wp, ProverX64V3Clmul.Runtime.poolInitPost_hole hn h⟩, hdf⟩

/-- **`POOL`'s setup at the build's dispatch**, where the runtime owns the hole too, ends in `Ep` only. -/
theorem SetupsEnd.hole (hN : SetupsEnd Et Ep rt tb off) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) (hS : rt.budget ≤ S) (h : PoolInitSpec rt S tb off) (d : DataMem) :
    PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) S tb off := (hN.pool hS h (hdk.up hS).pool).hole d

/-- **The slow path's contract with its ends in `E`**, from the setup's with these ends. -/
theorem topoSetupStops_of (hdk : DfKept) (h : TopologyInitIn E rt S tb) : TopoSetupStops E rt S tb := fun σ m ⟨h1, h2, h3, h4, h5, hdf, hal, hI⟩ ↦ by
  obtain rfl := hI.tls0
  refine (Eventually.dfKept hdk (h σ m ⟨h1, rfl, h2, h3, fun p hp ↦ ⟨h4 p hp, hI.off p hp⟩, h5, hI.once, hI.statics, hI.kept, hI.std, hI.vtable, hI.random, hI.image, hI.errno,
    hI.errnoTopo, hdf, hal⟩)).mono fun _ h' ↦ h'.1.imp (fun ⟨hpc, hsp, σ', T, hpost⟩ ↦ ⟨hpc, hsp, ⟨σ', T, hpost⟩, h'.2.trans hdf⟩) And.right

/-- **The slow path's contract with its ends in `E`**, from the setup's with these ends and the flag. -/
theorem topoSetupStops_df (h : TopologyInitDfIn E rt S tb) : TopoSetupStops E rt S tb := fun σ m ⟨h1, h2, h3, h4, h5, hdf, hal, hI⟩ ↦ by
  obtain rfl := hI.tls0
  refine (h σ m ⟨h1, rfl, h2, h3, fun p hp ↦ ⟨h4 p hp, hI.off p hp⟩, h5, hI.once, hI.statics, hI.kept, hI.std, hI.vtable, hI.random, hI.image, hI.errno,
    hI.errnoTopo, hdf, hal⟩).mono fun _ h' ↦ h'.imp ?_ And.right
  rintro ⟨hpc, hsp, σ', T, a, b, c, d, e, f, g, u, v, hd⟩
  exact ⟨hpc, hsp, ⟨σ', T, a, b, c, d, e, f, g, u, v⟩, hd⟩

/-- **The two setups end in `Et` and `Ep` only**, from their contracts with these ends at the library's stack `rt.budget`. -/
theorem setupsEnd_of (hT : TopologyInitDfIn Et rt rt.budget tb) (hP : PoolInitIn Ep rt rt.budget tb off) : SetupsEnd Et Ep rt tb off where
  topo hS hRd _ _ σ m hm := topoSetupStops_df (hT.up hS) σ m
    ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hRd σ m hm⟩
  pool hS _ _ := hP.up hS

end

#guard_axioms topoSetupStops_of
#guard_axioms SetupsEnd.hole
#guard_axioms setupsEnd_of

end ProverX64V3Clmul.DispKit
