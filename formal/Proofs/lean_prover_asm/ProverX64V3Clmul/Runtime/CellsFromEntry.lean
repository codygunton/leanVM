module

public import ProverAsm.EntryChain
public import ProverX64V3Clmul.Runtime.PoolSiteReady
import ProverAsm.Heavy

/-!
# Where a run's workers come from, at an entry

`CellsFrom` at an entry of the prover, from the premises on its statics (`StaticsOk`, `StaticsMemSafe`):
- `cellsFrom_of_statics`: the pool is not set up, or it was ready at the entry;
- `cellsFrom_of_poolInit`: the call itself sets the pool up.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64

public section

variable [Kraken.Labels] {σ : RtState} {tb cell : BitVec 64} {off : Nat} {L : ScratchList}
  {M : BitVec 64 → Prop} {d : DataMem}

/-- **At an entry** the pool is not set up, or its workers, with the dispatcher's block at `tb`, serve the call's
dispatches. `hTl` is `EntryImg`'s, `hTI` is `LoaderTls`'s second part (`StaticsOk.poolReady`). -/
theorem cellsFrom_of_statics (h : StaticsOk σ tb cell off L M d) (hI : ImageSafe σ d) (hla : LiveApart σ d)
    (hs : StaticsMemSafe σ M) (hTl : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → ¬ TlsCells tb cell off p)
    (hTI : ∀ p, InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ InRegions (relroRegions proverData) p) :
    PoolUninit d ∨ ∃ (T : Nat) (sc : Scratches), sc.tbs 0 = tb ∧ sc.off = off ∧ CellsFrom T cell sc.tbs sc.off :=
  (h.poolReady hI hla hs hTl hTI).imp_right fun ⟨T, _, _, sc, h0, ho, hr⟩ ↦ ⟨T, sc, h0, ho, .ready hr⟩

/-- **A pool that the call sets up**, from the runtime at `σ1` in `m`: the dispatcher's cell is the entry's, and its
`WORKER_ID` at `cell`. -/
theorem cellsFrom_of_poolInit {σ1 σ2 : RtState} {S T : Nat} {p wp : BitVec 64} {tbs : Nat → BitVec 64}
    {m m' : MachineData} (h : StaticsOk σ tb cell off L M d) (hs : StaticsMemSafe σ M)
    (hcell : cell = tb + addrOf workerIdDtpoffLabel) (hg : GotSlots σ1 m.dmem)
    (hw : WorkersFresh S σ1 σ2 p wp T tbs off m m') :
    CellsFrom T cell (fun i ↦ if i = 0 then tb else tbs i) off :=
  .setup (fun i hi ↦ ⟨h.cellGot hs, fun q hq ↦ by
    rcases hq with hq | ⟨h0, -⟩
    · exact (hs q (h.2.2.2.2.2.2.2.2.2.2.2 q (.inr (.inl (by rw [hcell]; exact hq))))).2.1
    · omega⟩) hg hw

end

#guard_axioms cellsFrom_of_statics
#guard_axioms cellsFrom_of_poolInit

end ProverX64V3Clmul.Runtime
