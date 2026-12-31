module

public import ProverX64V3Clmul.Execute.ExecOnce.EnvLookup
public import ProverX64V3Clmul.Execute.ExecOnce.PoolCalls
import ProverAsm.Heavy

/-!
# The lookup of `DBG_PROF` with the pool named (x86-64)

`envLookup_of`: `envLookup_call` for each vocabulary whose shared memory has the lock. `lockShared_pool`: the names with `PoolOf W` have it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)

public section

/-- **The lookup finds no `DBG_PROF`** (`EnvLookupP`), for each vocabulary with the lock, at each call of the walk after the dispatch, in the run from `m0` whose image is `hI`. -/
theorem envLookup_of [Host] {V : ExecVocab} {tb' : BitVec 64} {off' S n : Nat} {σ0 σ : RtState} {m0 m' : MachineData} {rt : Runtime}
    {Z Hc : BitVec 64 → Prop} {PR : ProgramRepr} {x : Input} {bl : List HeapBlock} {seg : Bool} {program : ProverAsm.Model.Shim.Program}
    (hSh : LockShared V.Sh) (hget : EnvLookupSite rt S off')
    (he : Entry (onceCall V rt S σ Hc program m'))
    (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ Hc x program bl seg m') (hI : ImageHere proveImage n σ0 tb' off' m0)
    (hf : ∀ q, InRegions proveImage.fixed q → ¬ HeapByte Z σ0 m0 q) (hk : KeyConst Z σ0 m0) :
    EnvLookupP (onceCall V rt S σ Hc program m') := fun σ' bl d hp ↦ by
  have same : ∀ r ∈ proveImage.fixed, ∀ q, InRange r.1 r.2 q → d.dmem.get? q = m0.dmem.get? q := fun r hr q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := range_exists hq
    obtain ⟨g1, g2⟩ := still_area h (Nat.zero_lt_of_lt hi) (hI.image r (fixed_region hr)).1 (hI.link.link.noWrap _ (List.mem_append_left _ hr)) fun q hq ↦ hf q ⟨r, hr, hq⟩
    exact (hp.areas _ _ g1 i hi).trans (g2 i hi)
  refine (hget _ hSh σ' d m' (envVarCall_site he hp (envReads_shared h hI hf hk)) hp.rsi hp.rsp (hp.rdi.trans (by rw [hp.rsp]))
    (hI.file.of_same same) (hI.loader.of_same same)).mono fun st ⟨a, b, hdf, hpost, w1, w8⟩ ↦ ⟨a, b, hdf, ?_, ?_, ?_⟩
  · rwa [hp.rdi] at hpost
  · rwa [hp.rdi] at w1
  · rw [hp.rdi, BitVec.add_assoc] at w8
    exact w8

theorem lockShared_pool [Host] {W : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {σs σ : RtState} {ms m : MachineData} {w0 w : DataMem} {H : BitVec 64 → Prop}
    {h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m)} : LockShared (poolVocab W tb cell off σs ms w0 σ H m h0 w).Sh := fun h ↦ lockShared_call h.1

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.envLookup_of
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.lockShared_pool
