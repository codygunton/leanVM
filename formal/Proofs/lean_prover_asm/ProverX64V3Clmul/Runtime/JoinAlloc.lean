module

public import ProverX64V3Clmul.Runtime.Join
public import ProverAsm.Runtime.DrainAlloc

/-!
# Jobs that keep the live blocks and stop only on an allocation failure

`KeepsLiveJobAlloc` is `KeepsLiveJob` with `SpecOrAlloc` for `SpecOrStop` (decision 14(c)). It gives
`KeepsLiveJob` (`KeepsLiveJobAlloc.orStop`), the job's contract that `DrainStopsAlloc` takes
(`KeepsLiveJobAlloc.jobSpec`, a `JobSpecAlloc`), and the inline path's contract
(`inline_spec_alloc`, `inline_spec` with `SpecOrAlloc`). Like `DrainStopsAlloc`, a proof-side form
until decision 14(c) restates the pool's contracts.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement (SpecOrAlloc)

@[expose] public section

/-- **A job whose claims keep the live blocks and stop only on an allocation failure**:
`KeepsLiveJob` with `SpecOrAlloc` for `SpecOrStop`. -/
def KeepsLiveJobAlloc [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (job : Job) (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrAlloc job.entry
    (JobPre rt S T tbs off job cell Inv J Ready H c σ lines)
    (fun m m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
      σ'.live = σ.live ∧ NewLiveIn σ σ' T lines lines' [])

end

public section

variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job}
  {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
  {Ready : Claim → DataMem → Prop} {eff : Claim → DataMem → DataMem}
  {Same : DataMem → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- A job that stops only on an allocation failure may stop: `KeepsLiveJob`. -/
theorem KeepsLiveJobAlloc.orStop (h : KeepsLiveJobAlloc rt S T tbs off job cell Inv J Ready eff Same H) :
    KeepsLiveJob rt S T tbs off job cell Inv J Ready eff Same H :=
  fun c hc σ lines ↦ (h c hc σ lines).orStop

/-- The job's contract without its live blocks' clause: `JobSpecAlloc`. -/
theorem KeepsLiveJobAlloc.jobSpec (h : KeepsLiveJobAlloc rt S T tbs off job cell Inv J Ready eff Same H) :
    JobSpecAlloc rt S T tbs off job cell Inv J Ready eff Same H :=
  fun c hc σ lines m hm ↦ (h c hc σ lines m hm).mono fun _ h ↦
    h.imp_left fun ⟨h1, h2, σ', lines', h3, h4, h5, _⟩ ↦ ⟨h1, h2, σ', lines', h3, h4, h5⟩

/-- **The inline path, stopping only on an allocation failure**: `inline_spec` under
`KeepsLiveJobAlloc`. -/
theorem inline_spec_alloc (hjob : KeepsLiveJobAlloc rt S T tbs off job cell Inv J Ready eff Same H)
    {w0 : Nat} (hw0 : w0 < T) (hn : 0 < job.tasks) (σ : RtState) (lines : Nat → BitVec 64 × Nat) :
    SpecOrAlloc job.entry
      (fun m ↦ ClaimPre S job cell Inv J Ready ⟨0, job.tasks, w0⟩ m ∧
        HeapPre S σ T tbs off lines H m ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
      (fun m m' ↦ RanInOrder T job.tasks eff Same m.dmem
          (fun q ↦ scratch m S q ∨ RtMem σ T lines m.dmem q) m'.dmem ∧
        (∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m' ∧ NewLiveIn σ σ' T lines lines' []) ∧
        Saved m m' ∧ m'.df = false) := by
  intro m hP
  refine (hjob ⟨0, job.tasks, w0⟩ ⟨hn, Nat.le_refl _, hw0⟩ σ lines m hP).mono fun _ hpo ↦
    hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, hs, hso⟩, hsv, hdf, -⟩, hst, -, -, hnew⟩
  exact ⟨hpc, hsp, ⟨[⟨0, job.tasks, w0⟩], d, ⟨rfl, hn, Nat.le_refl _, hw0, Nat.le_refl _⟩, hs,
    fun q hq ↦ hso q fun h' ↦ hq (h'.imp_right And.left)⟩, ⟨σ', lines', hst, hnew⟩, hsv, hdf⟩

end

end ProverX64V3Clmul.Runtime
