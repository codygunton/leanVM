module

public import ProverX64V3Clmul.Shim.PoolEntry.EntryFrozen
public import ProverAsm.Contract.Prove.SetupWords
import ProverX64V3Clmul.Shim.PoolEntry.Entry
import ProverAsm.Heavy

/-!
# The build's entry with a pool that was set up before the call (x86-64)

`P05BuildEntry` takes a state whose pool has the clause `words` (`LeftReady`). **`p05_buildEntry_keys`** has the same conclusion from the state without it (`LeftReadyFrozen`), if the memory that
the statics hold has no byte of the dispatcher's `KEYS`. `LeftReadyFrozen.leftReady`: with that, the two states are the same.
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

public section

/-- **What a return left, with `words`**, if the kept memory is off `KEYS`. -/
theorem LeftReadyFrozen.leftReady [Host] {I : Image} {rt : Runtime} {σ : RtState} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {m : MachineData} (h : LeftReadyFrozen I rt σ tb cell off M m)
    (hI : setupImage.Sub I) (hk : ∀ p, M p → ¬ InRange (tb + addrOf keysDtpoffLabel) 24 p) : LeftReady I rt σ tb cell off M m :=
  ⟨h.run, h.ready.ready h.safe hI hk, h.safe, h.file, h.loader, h.image, h.hole⟩

/-- **The state at 118 with `words`**, for a pool that is there or not, from the state without it and `KEYS`. -/
theorem p05_buildEntry_keys [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {off k : Nat} {σ : RtState} {M : BitVec 64 → Prop} {hold rs : List (BitVec 64 × Nat)} {st : MachineState}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hpc : st.pc = Host.addrOf (k + 118)) (hl : ImageLink proveImage tb)
    (h : LeftReadyFrozen proveImage rt σ tb (tb + addrOf workerIdDtpoffLabel) off M st.data) (hk : ∀ p, M p → ¬ InRange (tb + addrOf keysDtpoffLabel) 24 p)
    (ht : ∃ T < 2 ^ 64, TopologyAt T st.data.dmem) (hr : RtPre rt S σ st.data) (hs : StackOffLive σ (rspOf st.data - BitVec.ofNat 64 S) (S + 8))
    (hb : ∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks st.data.dmem, b ∈ hold)
    (hg : ∀ q, InRegions ((rspOf st.data - BitVec.ofNat 64 S, S + 2888) :: rs) q → ¬ StartStatic q ∧ (M q → Still tb st.data.dmem q))
    (hP : ∀ T p wp sc, sc.tbs 0 = tb → sc.off = off → PoolReady σ T p wp (tb + addrOf workerIdDtpoffLabel) sc st.data.dmem →
      PoolPlacement σ T p wp (tb + addrOf workerIdDtpoffLabel) sc st.data.dmem) :
    BuildDispatchAt rt S σ tb off hold rs st.data :=
  ProverX64V3Clmul.Shim.PoolEntry.p05_buildEntry k σ M hold rs st hp hpc hl (h.leftReady setup_sub_prove hk) ht hr hs hb hg hP

end

end Wave0.Runtime

#guard_axioms Wave0.Runtime.p05_buildEntry_keys
