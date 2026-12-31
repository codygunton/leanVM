module

public import ProverAsm.Contract.Prove.StartAt118
import ProverAsm.Heavy

/-!
# What the build's end adds to its start at 118, and who supplies it

`BuildRest` has the facts at 118 that the runs to 1856 and to 2658 use beside the caller's plain clauses. `At118At.rest`
gives all of them for the state that the real run reaches, with a pool that is set up at the entry or with none.

The pool's clauses speak of each pool that memory can show. `ready_unique` says that there is only one.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.Shim.ProveExec (hF LayoutPre headRepr_run)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

@[expose] public section

/-- The image's clauses of the start at 118, for all that the build and the trace's drop read. -/
structure WideImage [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (m : MachineData) :
    Prop where
  link : ImageLink proveImageAll tb
  file : FileAt proveImageAll m.dmem
  loader : LoaderAt proveImageAll tlsOff m
  image : ∀ r ∈ imageList tb, Mapped m.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  imageOffFrame : RegionsApart (imageList tb) [(rspOf m - BitVec.ofNat 64 S, S + 2888)]

/-- The three objects of the caller that the build reads through its registers: the execution, the steps, the program.
-/
def callerObjs (m : MachineData) : List (BitVec 64 × Nat) :=
  [(proveBuildLoc.exec m, 296), (proveBuildLoc.blocks m, 24), (proveBuildLoc.program m, 24)]

/-- **What the runs from 118 use beside the caller's plain clauses.**
- `image`: the clauses on the image, for the whole list `proveImageAll`;
- `link`: the build's read-only data are apart from the two vtables of a thread's start (the linked file);
- `record`: if the dispatcher has a thread's record, the caller's three objects are off it;
- `objs`: the three objects are off what a run with a pool uses of the image, and off `TABLES`' buffers;
- `setup`: if this run sets the pool up, the three objects are off the whole image;
- `tables`: no buffer of `TABLES` is the program's block or one of the layout's;
- `layout`: no block of the layout is one that the build or the trace's drop frees;
- `threads`: a worker's thread-local bytes are off what the image fixes. -/
structure BuildRest [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs)
    (m : MachineData) : Prop where
  image : WideImage S σ tb tlsOff m
  link : BuildLink
  record : ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = tlsOff →
    PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem → 2 ≤ T →
    ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
    RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (callerObjs m)
  objs : ∀ q, InRegions (callerObjs m) q → ¬ InRegions (warmList tb) q ∧ ¬ InRegions (gPowBlocks m.dmem) q
  setup : PoolUninit m.dmem → ∀ T, TopologyAt T m.dmem → 2 ≤ T → RegionsApart (imageList tb) (callerObjs m)
  tables : ∀ b ∈ gPowBlocks m.dmem, b ≠ vecBlock m.dmem (proveBuildLoc.program m) 48 ∧
    b ∉ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)
  layout : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
    b ∉ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56)
  threads : ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = tlsOff →
    PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem →
    ∀ i, 0 < i → i < T → ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q

end

public section

/-- What the build reads through its registers is in what it reads. -/
theorem callerObjs_sub {m : MachineData} : ∀ r ∈ callerObjs m, r ∈ buildReads proveBuildLoc m := fun r hr ↦ by
  simp only [callerObjs, buildReads, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

section
variable [Kraken.Labels] {T T' : Nat} {d : DataMem} {σ : RtState} {pool pool' wp wp' cell : BitVec 64}
  {sc sc' : Scratches}

/-- One memory shows one count of threads. -/
theorem topology_one (h : TopologyAt T d) (h' : TopologyAt T' d) : T = T' := by
  obtain ⟨p, e, hp, he, -, rfl, -⟩ := h
  obtain ⟨p', e', hp', he', -, rfl, -⟩ := h'
  rw [hp.2.symm.trans hp'.2, he.2.symm.trans he'.2]

/-- **One memory shows one pool**: the count of threads, the pool's addresses, and the threads' blocks. -/
theorem ready_unique (h : PoolReady σ T pool wp cell sc d) (h' : PoolReady σ T' pool' wp' cell sc' d) :
    T = T' ∧ (2 ≤ T → pool = pool' ∧ wp = wp') ∧ ∀ i < T, sc.tbs i = sc'.tbs i := by
  obtain rfl := topology_one h.1.1 h'.1.1
  refine ⟨rfl, fun hT ↦ ?_, fun i hi ↦ ?_⟩
  · obtain ⟨a1, -, -, -, -, -, -, a2, -⟩ := (h.1.2.1 hT).pool
    obtain ⟨b1, -, -, -, -, -, -, b2, -⟩ := (h'.1.2.1 hT).pool
    obtain rfl := BitVec.eq_of_toNat_eq (a1.2.symm.trans b1.2)
    exact ⟨rfl, BitVec.eq_of_toNat_eq (a2.2.symm.trans b2.2)⟩
  · obtain ⟨-, -, -, -, e1, -⟩ := h.1.2.2.2.1 i hi
    obtain ⟨-, -, -, -, e2, -⟩ := h'.1.2.2.2.1 i hi
    exact e1.symm.trans e2

/-- With two threads or more, a pool that is ready is set up. -/
theorem ready_not_uninit (h : PoolReady σ T pool wp cell sc d) (hT : 2 ≤ T) : ¬ PoolUninit d := fun hx ↦ by
  obtain ⟨-, a1, -⟩ := (h.1.2.1 hT).pool
  exact absurd (a1.2.symm.trans hx.2) (by decide)

end

variable {cold : Option Nat} [Host] {rt : Runtime} {S T unit cap off : Nat} {σ σ1 : RtState}
  {pool wp cell tb buf : BitVec 64} {R : BitVec 64 → Prop} {sc : Scratches} {mx d m m1 : MachineData}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {ρ : Nat}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}

/-- **`BuildRest` from a start of the build.** `hnew`: no block of the layout is one of the trace's. `hset`: with no
pool, the pool's static says so, and the caller's three objects are off the whole image. -/
theorem WarmStartAt.rest (F : WarmStartAt cold rt S σ tb off prog img steps a T pool wp sc m)
    (hnew : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (Statement.Commit.off (proveBuildLoc.exec m) 56))
    (hset : ∀ n, cold = some n → PoolUninit m.dmem ∧ RegionsApart (imageList tb) (callerObjs m)) :
    BuildRest S σ tb off a m := by
  have hla := F.runtime.2.2.1
  have hpos : ∀ {b : BitVec 64 × Nat}, b ∈ σ.live → InRange b.1 b.2 b.1 := fun h ↦
    inRange_self (hla.2.2 _ h).2.2.2.2.1
  have hobj : ∀ {q}, InRegions (callerObjs m) q → InRegions (buildReads proveBuildLoc m) q :=
    fun ⟨r, hr, hq⟩ ↦ ⟨r, callerObjs_sub r hr, hq⟩
  have hreads : ∀ {q}, InRegions (buildReads proveBuildLoc m) q → InRegions (callerRegions a m) q :=
    fun ⟨r, hr, hq⟩ ↦ ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hq⟩
  have htab : ∀ b ∈ gPowBlocks m.dmem, InRange b.1 b.2 b.1 := fun b hb ↦ hpos (gPow_live F.tables hb)
  -- a pool of two threads or more that memory shows is the start's
  have hpool : ∀ {T' : Nat} {pool' wp' : BitVec 64} {sc' : Scratches},
      PoolReady σ T' pool' wp' (tb + addrOf workerIdDtpoffLabel) sc' m.dmem → 2 ≤ T' →
      PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem := fun h hT ↦ by
    have hr := F.ready
    rcases cold with _ | n
    · exact hr
    · exact absurd (hset n rfl).1 (ready_not_uninit h hT)
  refine {
    image := ⟨F.link, F.file, F.loader, F.image, F.imageOffFrame⟩
    link := F.buildLink
    record := fun T' pool' wp' sc' _ _ hr hT h0 q hq hx ↦ ?_
    objs := fun q hq ↦ ⟨fun hx ↦ F.readsOff q hx (hobj hq), fun hx ↦ F.tablesOff q hx (hreads (hobj hq))⟩
    setup := fun hu T' ht hT ↦ ?_
    tables := fun b hb ↦ ⟨fun he ↦ F.tablesOff b.1 ⟨b, hb, htab b hb⟩ (hreads ?_),
      fun hx ↦ F.tablesOff b.1 ⟨b, hb, htab b hb⟩ ⟨b, List.mem_append_right _ hx, htab b hb⟩⟩
    layout := fun b hb ht ↦ ?_
    threads := fun T' pool' wp' sc' _ ho hr i h0 hi q hq ↦ ?_ }
  · obtain ⟨rfl, hu, -⟩ := ready_unique (hpool hr hT) hr
    obtain ⟨-, rfl⟩ := hu hT
    exact F.thread hT h0 q hq (hobj hx)
  · have hr := F.ready
    rcases cold with _ | n
    · obtain rfl := topology_one hr.1.1 ht
      exact absurd hu (ready_not_uninit hr hT)
    · exact (hset n rfl).2
  · obtain ⟨p, ⟨cap, -, -, h2, -⟩, -⟩ := F.args.2.1
    refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), ?_⟩
    rw [he]
    refine inRange_self ?_
    rw [wordOf_usizeAt h2, F.rows.size]
    positivity
  · have h1 := hpos (F.owned b (List.mem_append_right _ hb))
    rcases List.mem_append.mp ht with ht | ht
    · exact F.layoutOffTaken b.1 ⟨b, hb, h1⟩ ⟨b, ht, h1⟩
    · exact hnew b hb ht
  · have hT : 2 ≤ T' := by omega
    obtain ⟨rfl, -, hu⟩ := ready_unique (hpool hr hT) hr
    refine F.tlsOffImage i hi q ?_
    unfold TlsByte ThreadWord at hq ⊢
    rwa [hu i hi, F.offEq.trans ho.symm]

section
variable {Block : Type} {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)}
  {ks : ProverAsm.Model.Orch.Blocks}

local notation "Hw" => warmHold σ tb T pool wp sc mx.dmem

/-- **`BuildRest` for the state that the real run reaches at 118**, whether or not the pool is set up at the entry. The
premises are those of `At118At.start`, and `PoolGiven`: what the caller knows of a pool that is not set up. -/
theorem At118At.rest [CallShape]
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (h1 : At118At cold rt Hw mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (F : WarmStartAt cold rt (S + 8) σ1 tb off prog img steps a T pool wp sc m1)
    (hlay : a.layout = proveLayoutOfLoc.layoutRs d)
    (hold : ∀ b ∈ traceBlocks m1.dmem (Statement.Commit.off (proveBuildLoc.exec m1) 56), b ∈ σ.live) :
    BuildRest (S + 8) σ1 tb off a m1 := by
  refine F.rest (h1.layout_new hlay h.1.1.1.2.2.1 hold) fun n hn ↦ ?_
  subst hn
  obtain ⟨-, line, rfl, hc, hcal⟩ := hG
  obtain rfl : T = 1 := W.poolReady.1
  have hX := headRepr_run Block
  have himg := image_stack W rfl
  refine ⟨(h1.coldAt hX h (fun r hr q hq ↦ ((himg r hr).2 q hq).2.2) hc F.link.prove).once, fun q hq ⟨r, hr, hx⟩ ↦ ?_⟩
  exact hcal.reads q hq (h1.reads_in hX h ⟨r, callerObjs_sub r hr, hx⟩)

end

end

#guard_axioms WarmStartAt.rest
#guard_axioms At118At.rest

end ProverAsm.Contract.Prove.EntryImage
