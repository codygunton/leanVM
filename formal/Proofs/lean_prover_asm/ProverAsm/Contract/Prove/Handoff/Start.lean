module

public import ProverAsm.Contract.Prove.Handoff.Defs
public import ProverAsm.Contract.Prove.EntryRest
public import ProverAsm.Contract.Prove.WarmStart
import ProverAsm.Heavy

/-!
# The build's start, from the caller's state at 118

- `WindowRest`: what a run to 1856 uses at 118 beside `Entry`; `BuildRest.window`: a part of `BuildRest`;
- `Entry.startAt`, `Entry.coldStart`: `WarmStartAt`, with a pool and without one;
- `WindowRest.warm_reads` to `WindowRest.pool`: the separations that these two ask.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul

@[expose] public section

/-- **What the run to the window (1856) uses at 118 beside `Entry`.** It is `BuildRest` without the clause on the trace's blocks:
- `image`, `link`: the clauses on the image, for the whole list `proveImageAll`, and the linked file's part;
- `record`: if the dispatcher has a thread's record, the caller's three objects are off it;
- `objs`, `setup`: the three objects are off the image that the run uses and off `TABLES`' buffers;
- `tables`: no buffer of `TABLES` is the program's block or one of the layout's;
- `layout`: no block of the layout is one that the build frees;
- `threads`: a worker's thread-local bytes are off what the image fixes. -/
structure WindowRest [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs)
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
    b ∉ a.taken
  threads : ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = tlsOff →
    PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem →
    ∀ i, 0 < i → i < T → ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q


end

public section

/-- `BuildRest` has it. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.BuildRest.window [Kraken.Labels] {S : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {a : BuildArgs} {m : MachineData}
    (R : BuildRest S σ tb tlsOff a m) : WindowRest S σ tb tlsOff a m :=
  ⟨R.image, R.link, R.record, R.objs, R.setup, R.tables, fun b hb h ↦ R.layout b hb (List.mem_append_left _ h), R.threads⟩

/-- The image's bytes for `proveImage`. -/
theorem fileAt_sub [Kraken.Labels] {d : DataMem} (h : FileAt proveImageAll d) : FileAt proveImage d := h.of_sub prove_sub_all

/-- The loader's words for `proveImage`. -/
theorem loaderAt_sub [Kraken.Labels] {o : Nat} {m : MachineData} (h : LoaderAt proveImageAll o m) :
    LoaderAt proveImage o m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨fun l hl ↦ h1 l (prove_sub_all.got hl), fun l hl ↦ h2 l (prove_sub_all.weak hl), fun l hl ↦
      h3 l (prove_sub_all.tls hl), h4, h5⟩

/-- Regions of a list are regions of a larger one. -/
theorem inRegions_sub {rs rs' : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InRegions rs q) (hs : ∀ r ∈ rs, r ∈ rs') :
    InRegions rs' q := let ⟨r, hr, hq⟩ := h; ⟨r, hs r hr, hq⟩

private theorem sub_list {α : Type} {x r : α} {rd tk tr ly hd sd : List α} (h : r ∈ x :: (rd ++ (tk ++ tr) ++ ly)) :
    r ∈ x :: (rd ++ tk ++ tr ++ ly ++ hd ++ sd) := by
  simp only [List.mem_cons, List.mem_append] at h ⊢
  tauto

/-- **The build's start as the build's proofs take it** (`WarmStartAt`), from `Entry` and a state of the pool. `n1` to `n8`: the separations that `Entry` does not say. -/
theorem Entry.startAt [Host] {cold : Option Nat} {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (h8 : 8 ≤ S) (hl : BuildLink)
    (hp : ProgramPowersAt σ m.dmem) {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff)
    (hready : PoolAtStart cold σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hplaces : 2 ≤ T → PoolPlaces σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hplaced : PoolPlaced σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hs : ScratchPre T sc ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hb : BlocksOffPool σ pool wp T sc.tbs m.dmem ((rspOf m - BitVec.ofNat 64 S, S + 2888) ::
      (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (n1 : RegionsApart (warmList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken)
    (n4 : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q)
    (n5 : 2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
      RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m))
    (n8 : WideImage S σ tb tlsOff m) :
    WarmStartAt cold rt S σ tb tlsOff x.prog img steps a T pool wp sc m := by
  have hsub : ∀ r ∈ frameRegion S m :: callerRegions a m, r ∈ (rspOf m - BitVec.ofNat 64 S, S + 2888) ::
      (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) :=
    fun _ hr ↦ sub_list hr
  have hassoc : argRegions a m = buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) := by
    unfold argRegions
    rw [List.append_assoc]
  exact {
    rows := F.rows
    counters := ⟨F.bytecodeCountSize.trans F.rows.size, F.bytecodeCounts⟩
    layout := F.layout
    admitted := F.admitted
    args := F.args.atStart F.runtime.2.2.1 fun b hb ↦
      F.owned b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
    liveIn := F.liveIn
    eight := h8
    frame := F.frame
    stackOffLive := F.stackOffLive
    align := F.align
    df := F.df
    runtime := F.runtime
    link := n8.link
    buildLink := hl
    file := n8.file
    loader := n8.loader
    image := n8.image
    imageOffFrame := n8.imageOffFrame
    hole := F.hole
    tables := F.tables
    built := hp.2.2
    tablesOff := fun q hq hx ↦ by
      obtain ⟨r, hr, hx⟩ := hx
      unfold callerRegions argRegions at hr
      simp only [List.mem_append] at hr
      rcases hr with (hr | hr) | hr
      · exact n2 q hq ⟨r, List.mem_append_left _ hr, hx⟩
      · exact F.holdOff q (inRegions_sub hq F.tablesOwned) ⟨r, List.mem_append.mpr hr, hx⟩
      · exact n2 q hq ⟨r, List.mem_append_right _ hr, hx⟩
    owned := fun b hb ↦ F.owned b (List.mem_append_left _ hb)
    layoutOffTaken := n3
    regions := hassoc ▸ F.regions
    frameOff := hassoc ▸ F.frameOff
    readsOff := fun q hq ↦ n1 q hq
    tbs := htb
    offEq := hoff
    ready := hready
    places := hplaces
    placed := hplaced
    inTask := F.inTask
    scratchOff := fun q hq hx ↦ hs q hq (inRegions_sub hx hsub)
    offPool := fun b hbm ↦ hb b (hsub b hbm)
    tlsOffImage := n4
    thread := n5 }

/-- **The start with no pool.** -/
theorem Entry.coldStart [Host] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (h8 : 8 ≤ S) (hpow : ProgramPowersAt σ m.dmem) (hl : BuildLink)
    {T : Nat} {line : BitVec 64 × Nat} (ht : TopologyAt T m.dmem) (hc : ColdAt proveImage rt σ tb tlsOff line m)
    (ho : RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line]
      ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (n1 : RegionsApart (warmList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken) (n8 : WideImage S σ tb tlsOff m) :
    WarmStartAt (some T) rt S σ tb tlsOff x.prog img steps a 1 0#64 0#64 (coldScratch tb tlsOff line) m := by
  have hlive : ∀ b ∈ gPowBlocks m.dmem, b ∈ σ.live := fun b hb ↦ F.owned b (List.mem_append_right _ (F.tablesOwned b hb))
  have hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks m.dmem) q := fun q hq ⟨r, hr, hx⟩ ↦
    ho q ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩ ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ (F.tablesOwned r hr))), hx⟩
  exact F.startAt (cold := some T) (T := 1) (pool := 0#64) (wp := 0#64) (sc := coldScratch tb tlsOff line) h8 hl hpow
    rfl rfl (hc.noPool F.link ht) (fun h ↦ absurd h (by decide)) (hc.placed F.link hlive hline) (scratchPre_cold ho) blocksOffPool_one n1 n2 n3
    (hc.tls_fixed n8.link) (fun h ↦ absurd h (by decide)) n8

/-! ## The separations, from the bundle -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData}
  (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (R : WindowRest S σ tb tlsOff a m)
include F

/-- What the build reads is in the caller's three objects or in the program's block, which is live. -/
theorem Entry.reads_cases {q : BitVec 64} (h : InRegions (buildReads proveBuildLoc m) q) : InRegions (callerObjs m) q ∨
    InRange (vecBlock m.dmem (proveBuildLoc.program m) 48).1 (vecBlock m.dmem (proveBuildLoc.program m) 48).2 q := by
  obtain ⟨r, hr, hq⟩ := h
  simp only [buildReads, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact .inl ⟨_, List.mem_cons_self, hq⟩
  · exact .inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  · exact .inl ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hq⟩
  · obtain ⟨p, ⟨cap, h0, -, h2, hle, -⟩, -⟩ := F.args.2.1
    refine .inr (Nat.lt_of_lt_of_le hq ?_)
    show 48 * _ ≤ 48 * _
    rw [wordOf_usizeAt h0, wordOf_usizeAt h2]
    omega

theorem Entry.program_live : vecBlock m.dmem (proveBuildLoc.program m) 48 ∈ σ.live :=
  F.owned _ (List.mem_append_right _ F.programOwned)

theorem Entry.tables_live {b : BitVec 64 × Nat} (h : b ∈ gPowBlocks m.dmem) : b ∈ σ.live :=
  F.owned _ (List.mem_append_right _ (F.tablesOwned b h))

include R

/-- What a run with a pool uses of the image is off what the build reads. -/
theorem WindowRest.warm_reads :
    RegionsApart (warmList tb) (buildReads proveBuildLoc m) := fun q hq hx ↦ by
  rcases F.reads_cases hx with hx | hx
  · exact (R.objs q hx).1 hq
  · obtain ⟨r, hr, hq⟩ := warmList_image hq
    exact ((R.image.image r hr).2 q hq).2 _ F.program_live hx

/-- The image is off what the build reads, if this run sets the pool up. -/
theorem WindowRest.image_reads (hu : PoolUninit m.dmem) {T : Nat} (ht : TopologyAt T m.dmem) (hT : 2 ≤ T) :
    RegionsApart (imageList tb) (buildReads proveBuildLoc m) := fun q hq hx ↦ by
  rcases F.reads_cases hx with hx | hx
  · exact R.setup hu T ht hT q hq hx
  · obtain ⟨r, hr, hq⟩ := hq
    exact ((R.image.image r hr).2 q hq).2 _ F.program_live hx

/-- `TABLES`' buffers are off what the build reads and off the layout. -/
theorem WindowRest.tables_reads : RegionsApart (gPowBlocks m.dmem)
    (buildReads proveBuildLoc m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) := fun q ⟨b, hb, hq⟩ hx ↦ by
  have hl := F.tables_live hb
  obtain ⟨h1, h2⟩ := R.tables b hb
  obtain ⟨r, hr, hx⟩ := hx
  rcases List.mem_append.mp hr with hr | hr
  · rcases F.reads_cases ⟨r, hr, hx⟩ with hx | hx
    · exact (R.objs q hx).2 ⟨b, hb, hq⟩
    · exact h1 (live_eq F.runtime.2.2.1 hl F.program_live hq hx)
  · exact h2 (live_eq F.runtime.2.2.1 hl (F.owned r (List.mem_append_left _ (List.mem_append_right _ hr))) hq hx ▸ hr)

/-- **The layout's blocks are off what the build frees.** -/
theorem WindowRest.layout_taken : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken :=
  fun _ ⟨b, hb, hq⟩ ⟨r, hr, hx⟩ ↦ R.layout b hb ((live_eq F.runtime.2.2.1
    (F.owned b (List.mem_append_left _ (List.mem_append_right _ hb)))
    (F.owned r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))) hq hx ▸ hr))

/-- The threads' part of a pool that is there. -/
theorem WindowRest.pool {T : Nat} {pool wp : BitVec 64} {sc : Scratches} (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff)
    (hready : PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hb : ∀ q, InRange (vecBlock m.dmem (proveBuildLoc.program m) 48).1
      (vecBlock m.dmem (proveBuildLoc.program m) 48).2 q → ¬ PoolLate σ pool wp T sc.tbs m.dmem q) :
    (∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q) ∧
      (2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
        RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m)) := by
  refine ⟨fun i hi q hq ↦ ?_, fun hT ho q hq hx ↦ ?_⟩
  · by_cases h0 : 0 < i
    · exact R.threads T pool wp sc htb hoff hready i h0 hi q hq
    · obtain rfl : i = 0 := by omega
      rintro ⟨r, hr, hin⟩
      rcases hq with hq | hq | ⟨h0, -⟩
      · rw [htb, hoff, scratchCell_obj R.image.loader.scratch] at hq
        exact obj_fixed R.image.link (setupObj_in setup_sub_proveAll scratch_obj) hr hin hq
      · rw [htb] at hq
        exact obj_fixed R.image.link (setupObj_in setup_sub_proveAll worker_obj) hr hin hq
      · omega
  · obtain ⟨r, hr, hq⟩ := hq
    obtain rfl := List.mem_singleton.mp hr
    have hlive := ((hready.1.2.2.2.2.2.2.1 hT).2.2.1 0 (by omega) ho).1
    rcases F.reads_cases hx with hx | hx
    · exact R.record T pool wp sc htb hoff hready hT ho q ⟨_, List.mem_singleton_self _, hq⟩ hx
    · have e := live_eq F.runtime.2.2.1 hlive F.program_live hq hx
      rw [← e] at hb
      have hp : InRange (threadOf m.dmem wp 0) threadBytes
          (threadOf m.dmem wp 0 + BitVec.ofNat 64 threadParker + BitVec.ofNat 64 0) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_offset (by decide)
      exact hb _ hp (.inl ⟨hT, .inr (.inr ⟨0, by omega, ho, inRange_offset (by decide)⟩)⟩)

end

end

#guard_axioms Entry.startAt
#guard_axioms Entry.coldStart

end ProverAsm.Contract.Prove.Handoff
