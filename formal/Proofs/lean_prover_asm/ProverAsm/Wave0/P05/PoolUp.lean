import ProverAsm.Wave0.P05.Entry
import ProverAsm.Wave0.P05.Placement

/-!
# The pool's setup inside the build: one contract for its eight sites (`P05PoolUp`)

- `P05PoolUp`: the text of `drafts/glue/COLD-POOL.md`, section 5. `P05BuildColdSetup` with the direction flag clear at the return and the pool's placement;
- `p05_poolUp`: its proof, from `DfKept` and `PoolInitSpec`;
- `poolUp_premises`: in a process with no pool that is ready (`LeftReady`), the premises on the state, the dispatcher's line and `TABLES`' buffers hold together;
- `SetUp.inTask`, `SetUp.apart`: what else a site needs at the return. `IN_TASK` keeps its value, and the pool, the scratches and the threads have none of the
  program's bytes that were mapped before.
-/

namespace Wave0.Runtime

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)
open ProverX64V3Clmul.DispKit (SetupStop RunTo)

set_option Elab.async false

/-- **`POOL`'s setup in the build**, at the call of the initializer, the same at each of the eight sites. -/
def P05PoolUp [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ line T m,
    2 ≤ T → T < 2 ^ 64 → ImageLink proveImage tb → ColdAt proveImage rt σ tb off line m →
    SetupStack proveImage Si σ tb line m → TopologyAt T m.dmem →
    (∀ b ∈ gPowBlocks m.dmem, b ∈ σ.live) →
    (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks m.dmem) q) →
    Eventually (step1 Host.exe) (fun e =>
      (e.pc = retOf m ∧ rspOf e.data = rspOf m + 8#64 ∧ e.data.df = false ∧ ∃ σ' p wp,
        SetUp proveImage rt Si σ σ' tb off line T p wp m e.data ∧
        PoolPlacement σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) e.data.dmem) ∨
      (SetupStop e ∧ RunTo Host.exe ⟨m, Kraken.label! poolInitLabel⟩ e))
      ⟨m, Kraken.label! poolInitLabel⟩

theorem setupWrites_sub : Obj.static (poolLabel, 16) :: spawnObjs ⊆ setupObjs := by decide +kernel

theorem setupWrites_tables : ∀ x ∈ Obj.static (poolLabel, 16) :: spawnObjs, Obj.static (gPowTablesLabel, 56) ≠ x := by decide +kernel

section
variable [Kraken.Labels] {I : Image} {rt : Runtime} {S T off : Nat} {σ σ' : RtState} {tb p wp q : BitVec 64} {line : BitVec 64 × Nat}
  {m m' : MachineData}

/-- **`TABLES` names the same buffers after the setup.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.SetUp.tables_same (su : SetUp I rt S σ σ' tb off line T p wp m m') (h : ColdAt I rt σ tb off line m)
    (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m) (hI : setupImage.Sub I) (hS : HasStatics I) :
    gPowBlocks m'.dmem = gPowBlocks m.dmem := gPowBlocks_same fun i hi ↦ by
  have ho : (Obj.static (gPowTablesLabel, 56)).In I := hS.statics _ (by decide +kernel)
  have hq : InRange ((Obj.static (gPowTablesLabel, 56)).at tb).1 ((Obj.static (gPowTablesLabel, 56)).at tb).2
      (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
  obtain ⟨a, b, c⟩ := h.byte hs (Obj.region ho) hq
  exact su.kept.same _ a b c fun x hx hx' ↦ obj_disjoint hl ho (setupObj_in hI (setupWrites_sub hx)) (setupWrites_tables x hx) hq hx'

/-- **The setup keeps the dispatcher's `IN_TASK`.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.SetUp.inTask (su : SetUp I rt S σ σ' tb off line T p wp m m') (h : ColdAt I rt σ tb off line m)
    (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m) (hI : setupImage.Sub I) {v : Nat}
    (hv : ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 v) :
    ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 v :=
  hv.of_agree fun _ hi ↦ su.kept.obj h hl hs hI setupWrites_sub (o := .cell (inTaskDtpoffLabel, 1)) (by decide +kernel) (by decide +kernel)
    (ProverAsm.Runtime.inRange_add hi)

/-- **The pool that a setup made has none of the program's bytes**: a byte that was mapped and not the runtime's before the setup, off the dispatcher's
`SCRATCH` cell and line and its `WORKER_ID`, is in no part of the pool, of a scratch or of a thread. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.SetUp.apart (su : SetUp I rt S σ σ' tb off line T p wp m m') (hm : (m.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hc : ¬ InRange (scratchCell tb off) scratchCellBytes q) (hw : ¬ InRange (tb + addrOf workerIdDtpoffLabel) 8 q)
    (hl : ¬ InRange (lineBlock line).1 (lineBlock line).2 q) :
    ¬ (PoolMem p wp T m'.dmem q ∨ InRegions ((setUpScratches σ' off line).regions T) q ∨ (∃ i < T, ThreadWord σ'.tls i q) ∨
      2 ≤ T ∧ LateOwn σ' T σ'.tls q) := fun hq ↦ by
  rcases su.src q hq with (hx | hx) | hx | ⟨hx, -⟩
  · exact hc hx
  · exact hw hx
  · exact hl hx
  · exact not_taken hm ho hx

end

/-- **The premises of `P05PoolUp` on a ready process with no pool**, but for the call's stack and the topology: they hold together. -/
theorem poolUp_premises [Host] {rt : Runtime} {off : Nat} {σ : RtState} {tb : BitVec 64} {m : MachineData} {M : BitVec 64 → Prop}
    (h : LeftReady proveImage rt σ tb (tb + addrOf workerIdDtpoffLabel) off M m)
    (hc : PoolCold σ tb (tb + addrOf workerIdDtpoffLabel) off M m.dmem) :
    ∃ line, ColdAt proveImage rt σ tb off line m ∧ (∀ b ∈ gPowBlocks m.dmem, b ∈ σ.live) ∧
      ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks m.dmem) q := by
  obtain ⟨line, hsc, hM⟩ := hc.scratch
  exact ⟨line, ⟨h.run, hc.once, hc.std, hc.worker, hc.threads, hsc, h.ready.panic, h.ready.random, h.file, h.loader, h.image, h.hole⟩,
    ProverAsm.Contract.Layout.gPowBlocks_live h.ready.tables.2, fun q hq ↦ (hM q hq).2⟩

/-- **`POOL`'s setup in the build**, from its contract. -/
theorem p05_poolUp [Host] {rt : Runtime} {Si off : Nat} {tb : BitVec 64} (hdk : DfKept) (hspec : PoolInitSpec rt Si tb off) :
    P05PoolUp rt Si tb off := by
  intro σ line T m h2 hT hl hc hs ht hlive hoff
  refine (ProverX64V3Clmul.DispKit.eventually_runTo (Eventually.dfKept hdk (pool_setup hspec hl setup_sub_prove σ h2 hT m ⟨hc, hs, ht⟩))).mono
    fun st ⟨⟨h, hd⟩, hr⟩ ↦ ?_
  rcases h with ⟨hpc, hsp, σ', p, wp, su⟩ | h
  · have e := su.tables_same hc hl hs setup_sub_prove proveImage_statics
    exact .inl ⟨hpc, hsp, hd.trans hs.df, σ', p, wp, su,
      p05_freshPlacement rt Si tb off .prove σ σ' line T p wp m st.data hl hc su (by rwa [e]) (by rwa [e])⟩
  · exact .inr ⟨⟨h, poolInitLabel, List.mem_cons_of_mem _ List.mem_cons_self, m, hr⟩, hr⟩

#guard_axioms ProverAsm.Contract.Prove.EntryImage.SetUp.tables_same
#guard_axioms ProverAsm.Contract.Prove.EntryImage.SetUp.inTask
#guard_axioms ProverAsm.Contract.Prove.EntryImage.SetUp.apart
#guard_axioms poolUp_premises
#guard_axioms p05_poolUp

end Wave0.Runtime
