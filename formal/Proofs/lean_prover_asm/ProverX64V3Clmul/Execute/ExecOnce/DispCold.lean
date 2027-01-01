module

public import ProverX64V3Clmul.Execute.ExecOnce.DispTopo
public import ProverX64V3Clmul.Runtime.DispKit.ColdHead
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch in a process with no pool

`eo_cold`: from 244 in the cold state (`ColdAt`), with `TOPOLOGY` not initialized, through the calls of both setups (3067 and
3129), taken as their trusted contracts, to the head of the inline path (371, `POOL` still not set up) or to the dispatch
lock (262) with the pool that the setup made. The only stops are those of the setups (`SetupStops`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoD eoRs lvOf)

public section

variable [Host] {rt : Runtime} {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64} {N : Nat}

/-- **The first dispatch of a process, up to its inline path or its lock.** -/
theorem eo_cold (hp : Placed code k) (he2 : Entry2 c nc hs ctrl N) {I : Image} {tb : BitVec 64} {off : Nat} {X : DispPool}
    {line : BitVec 64 × Nat} (hl : ImageLink I tb) (hI : setupImage.Sub I) (hdk : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off) {St Sp : Nat}
    (hSt : rt.budget ≤ St ∧ St + 8 ≤ c.S) (hSp : rt.budget ≤ Sp ∧ Sp + 8 ≤ c.S) (htopo : TopologyInitSpec rt St tb) (hpool : PoolInitSpec rt Sp tb off)
    {Stp : MachineState → Prop} (hset : SetupStops Stp rt tb off) {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) {σc : RtState}
    (h : ColdAt I rt σc tb off line st.data) (hc : HeadCold I eoK (eoCtx rt c X) σc tb off line st.data)
    (hit : WordAt st.data.dmem X.it 1 0) (ht : WordAt st.data.dmem (addrOf topologyLabel + 16#64) 4 3) :
    Eventually (step1 Host.exe) (fun st' ↦ Stp st' ∨ ∃ σ1 T d1,
      TopoHead eoK (eoCtx rt c X) σc line (InStatics (topoStatics tb)) st.data σ1 T d1 ∧ ColdAt I rt σ1 tb off line d1 ∧
      (AtInlU eoK k (eoCtx rt c (withT X T)) eoRs d1 st' ∨ ∃ σ2 p wp d2,
        SetupHead eoK (eoCtx rt c (withT X T)) σ1 line d1 σ2 p wp d2 ∧
          AtPoolT eoK 262 eoRs k (initCtx (eoCtx rt c (withT X T)) p wp σ2.tls) ((hs.length + 1023) / 1024) d2 st')) st := by
  refine Eventually.bind (eo_topo hp he2 hc.it hSt.2 (hset.topoCold (line := line) hSt.1 (hdk.up hSt.1).topology htopo hl hI) hA
    (headInvT_of_cold h hl hI hc hit ht) fun m hk hso hr ↦ coldCall_of_head h hl hI hc ht hSt.2 hk hso hr) fun s1 h1 ↦ ?_
  rcases h1 with h1 | ⟨σ1, T, d1, hT, h1⟩
  · exact .done _ (.inl h1)
  obtain ⟨h2, -, hE⟩ := hT.cold h hl hI hc
  rcases h1 with h1 | h1
  · exact .done _ (.inr ⟨σ1, T, d1, hT, h2, .inl h1⟩)
  have hP : PoolInitIn Stp rt Sp (X.tbs 0) X.off := by
    rw [show X.tbs 0 = tb from hc.main, show X.off = off from hc.offE]
    exact hset.poolIn hSp.1 hdk hpool
  refine (poolSetup_step hp (lv := lvOf (run code jt Disp.iCuts 259 (onceS 2912)))
    (lv' := lvOf (run code jt [262] 3131 (callS 2912)))
    (Disp.dIni.trans (by rw [Disp.dIni]; rfl)) Disp.ok_dIni
    (Disp.dIniB.trans (by rw [Disp.dIniB]; rfl)) Disp.ok_dIniB Disp.ok_initKr eoD.okSl eoD.okHs hSp.2
    hP hT.inv hE h1).mono fun s2 h3 ↦ ?_
  exact h3.imp_right fun h3 ↦ ⟨σ1, T, d1, hT, h2, .inr h3⟩

end

#guard_axioms eo_cold

end ProverX64V3Clmul.Execute.ExecOnce
