module

public import ProverAsm.Contract.Prove.ColdMovedStart
public import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Contract.Prove.LeftHeld
import ProverAsm.Contract.Layout.TraceFrame
import ProverAsm.Contract.Bus.LayoutMove
import ProverAsm.Heavy

/-!
# The build's start with `TOPOLOGY` set or not

`WarmStartCore` is `WarmStartAt` with `PoolCore` in the place of `PoolAtStart`: with no pool, `TOPOLOGY`'s bytes are
data memory, set or not.

- `WarmStartAt.core`, `WarmStartCore.toAt`: from and to `WarmStartAt`, the latter with `TOPOLOGY` set.
- `TopoW`: the bytes that `TOPOLOGY`'s setup writes, `TOPOLOGY`'s 24 and `topoStatics`.
- `WarmStartCore.topoSet`: the start with those bytes replaced, `TOPOLOGY` set with `T` threads, is a `WarmStartAt`.
- `ColdAt.topoSet`: and the process still has no pool there.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Layout.X64.Build
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Bus.Callees
open NativeRustcX64.Sym.Cfg (Unm)
open LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Parameters LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **`WarmStartAt` without `TOPOLOGY`'s counts**: its clauses with `PoolCore cold` in the place of `PoolAtStart cold`,
so that with no pool `TOPOLOGY` may be set or not. -/
structure WarmStartCore [Host] (cold : Option Nat) (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64)
    (tlsOff : Nat) (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (a : BuildArgs)
    (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (m : MachineData) : Prop where
  rows : RunRows prog img steps a
  counters : RunCounters prog.logSize a
  layout : a.layout = ProverAsm.Model.Layout.layoutOf prog.logSize κ (rowCounts prog img steps)
  admitted : a.layout.shape.mu ≤ Whir.maxLogStack
  args : a.AtStart proveBuildLoc m m.dmem
  liveIn : proveBuildLoc.liveIn m
  eight : 8 ≤ S
  frame : OwnFrame σ 2888 m
  stackOffLive : StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8)
  align : (rspOf m).toNat % 16 = 0
  df : m.df = false
  runtime : RtPre rt S σ m
  link : ImageLink proveImageAll tb
  buildLink : BuildLink
  file : FileAt proveImageAll m.dmem
  loader : LoaderAt proveImageAll tlsOff m
  image : ∀ r ∈ imageList tb, Mapped m.dmem r.1 r.2 ∧
    ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  imageOffFrame : RegionsApart (imageList tb) [frameRegion S m]
  hole : HoleUnmapped m.dmem
  tables : GPowTablesAt σ m.dmem
  built : TablesBuilt m.dmem
  tablesOff : RegionsApart (gPowBlocks m.dmem) (callerRegions a m)
  owned : ∀ b ∈ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
    layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∈ σ.live
  layoutOffTaken : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken
  regions : Regions σ m S (argRegions a m)
  frameOff : RegionsApart [(rspOf m, 2888)] (argRegions a m)
  readsOff : RegionsApart (warmList tb) (buildReads proveBuildLoc m)
  tbs : sc.tbs 0 = tb
  offEq : sc.off = tlsOff
  ready : PoolCore cold σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem
  places : 2 ≤ T → PoolPlaces σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem
  placed : PoolPlaced σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem
  inTask : ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  scratchOff : ScratchPre T sc (frameRegion S m :: callerRegions a m)
  offPool : BlocksOffPool σ pool wp T sc.tbs m.dmem (frameRegion S m :: callerRegions a m)
  tlsOffImage : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q
  thread : 2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
    RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m)

/-- The objects that `TOPOLOGY`'s setup writes: `TOPOLOGY` and `topoObjs`. -/
def topoWObjs : List Obj := .static (topologyLabel, 24) :: topoObjs

/-- **The bytes that `TOPOLOGY`'s setup writes**, the dispatcher's block of thread-local storage at `tb`: `TOPOLOGY`'s
24 and std's statics that it sets (`topoStatics`). -/
def TopoW [Kraken.Labels] (tb q : BitVec 64) : Prop := ∃ o ∈ topoWObjs, InRange (o.at tb).1 (o.at tb).2 q

end

public section

theorem topoW_sub : topoWObjs ⊆ setupObjs := by decide +kernel

/-- `TopoW`'s objects are none of the build's other objects. -/
theorem topoW_ne : ∀ o ∈ topoWObjs, o ≠ .cell (inTaskDtpoffLabel, 1) ∧ o ≠ .static (poolLabel, 16) ∧
    o ≠ .static (globalPanicCountLabel, 8) := by
  decide +kernel

private theorem tables_in : (Obj.static (gPowTablesLabel, 56)).In proveImageAll :=
  warmStatics_prove _ (by simp [warmStatics])

/-- The bytes of `TOPOLOGY`'s setup's result `G` with `σ.tls 0 = tb` are `TopoW`'s. -/
theorem topoW_of [Kraken.Labels] {tb q : BitVec 64}
    (h : InRange (addrOf topologyLabel) 24 q ∨ InStatics (topoStatics tb) q) : TopoW tb q := by
  rcases h with h | h
  · exact ⟨_, List.mem_cons_self, h⟩
  · obtain ⟨o, ho, hq⟩ := inStatics_objs (by rw [← topoStatics_eq]; exact h)
    exact ⟨o, List.mem_cons_of_mem _ ho, hq⟩

/-- `TopoW`'s bytes are `TOPOLOGY`'s 24 and `topoStatics`. -/
theorem topoW_iff [Kraken.Labels] {tb q : BitVec 64} (h : TopoW tb q) :
    InRange (addrOf topologyLabel) 24 q ∨ InStatics (topoStatics tb) q := by
  obtain ⟨o, ho, hq⟩ := h
  rcases List.mem_cons.mp ho with rfl | ho
  · exact .inl hq
  · exact .inr ⟨_, by rw [topoStatics_eq]; exact List.mem_map.mpr ⟨o, ho, rfl⟩, hq⟩

/-- With one worker, what a dispatch and the threads use does not depend on memory. -/
theorem shared_of_one [Kraken.Labels] {σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches} {d d' : DataMem}
    {q : BitVec 64} (h : Shared σ 1 pool wp cell sc d q) : Shared σ 1 pool wp cell sc d' q := by
  rcases h with (⟨h2, -⟩ | h) | (⟨i, hi, ⟨h2, -⟩ | h⟩ | ⟨h2, -⟩)
  · exact absurd h2 (by decide)
  · exact .inl (.inr h)
  · exact absurd h2 (by decide)
  · exact .inr (.inl ⟨i, hi, .inr h⟩)
  · exact absurd h2 (by decide)

/-- With one worker, the pool and its threads write nothing. -/
theorem not_late_one [Kraken.Labels] {σ : RtState} {pool wp : BitVec 64} {tbs : Nat → BitVec 64} {d : DataMem}
    {q : BitVec 64} : ¬ PoolLate σ pool wp 1 tbs d q := fun h ↦
  h.elim (fun h ↦ absurd h.1 (by decide)) fun h ↦ absurd h.1 (by decide)

variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {tb : BitVec 64} {off n T : Nat} {prog : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp : BitVec 64}
  {line : BitVec 64 × Nat} {sc : Scratches} {m : MachineData} {d : DataMem} {q : BitVec 64}

/-- **`WarmStartAt` is `WarmStartCore`.** -/
theorem WarmStartAt.core {cold : Option Nat} (F : WarmStartAt cold rt S σ tb off prog img steps a T pool wp sc m) :
    WarmStartCore cold rt S σ tb off prog img steps a T pool wp sc m :=
  { F with ready := F.ready.core }

/-- **With `TOPOLOGY` set, `WarmStartCore` is `WarmStartAt`.** -/
theorem WarmStartCore.toAt (F : WarmStartCore (some n) rt S σ tb off prog img steps a T pool wp sc m)
    (ht : TopologyAt n m.dmem) : WarmStartAt (some n) rt S σ tb off prog img steps a T pool wp sc m :=
  { F with ready := ⟨F.ready.1, ht, F.ready.2.2⟩ }

/-- **What the build reads at the start is the same with `TOPOLOGY`'s setup's bytes replaced**: the frame, the
arguments' regions and the live blocks keep their bytes, and so the places of the arguments and of the layout's blocks. -/
theorem WarmStartCore.topoSame {cold : Option Nat}
    (F : WarmStartCore cold rt S σ tb off prog img steps a T pool wp sc m)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m))
    (hd : ∀ q, ¬ TopoW tb q → d.get? q = m.dmem.get? q) :
    (∀ q, InRange (rspOf m) 2888 q → d.get? q = m.dmem.get? q) ∧
    (∀ r ∈ argRegions a m, ∀ q, InRange r.1 r.2 q → d.get? q = m.dmem.get? q) ∧
    (∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → d.get? q = m.dmem.get? q) ∧
    proveBuildLoc.exec { m with dmem := d } = proveBuildLoc.exec m ∧
    buildReads proveBuildLoc { m with dmem := d } = buildReads proveBuildLoc m ∧
    traceBlocks d (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) =
      traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ∧
    layoutBlocks a.layout d (proveBuildLoc.layout m) = layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ∧
    argRegions a { m with dmem := d } = argRegions a m ∧ callerRegions a { m with dmem := d } = callerRegions a m := by
  have hl := F.link
  have wIn : ∀ {o}, o ∈ topoWObjs → o.In proveImageAll := fun h ↦ setupObj_in setup_sub_proveAll (topoW_sub h)
  have wImg : ∀ {q}, TopoW tb q → ∃ r ∈ imageList tb, InRange r.1 r.2 q := fun ⟨o, ho, hq⟩ ↦
    ⟨_, Obj.region (wIn ho), hq⟩
  have wLive : ∀ {q}, TopoW tb q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun {q} hw ↦
    let ⟨r, hr, hq⟩ := wImg hw; ((F.image r hr).2 q hq).2
  have wFrame : ∀ {q}, TopoW tb q → ¬ InRange (frameRegion S m).1 (frameRegion S m).2 q := fun {q} hw hx ↦
    let ⟨r, hr, hq⟩ := wImg hw; F.imageOffFrame q ⟨r, hr, hq⟩ ⟨_, List.mem_singleton_self _, hx⟩
  have wReads : ∀ {r}, r ∈ buildReads proveBuildLoc m → ∀ {q}, InRange r.1 r.2 q → ¬ TopoW tb q := fun hr _ hq hw ↦
    let ⟨r', hr', hq'⟩ := wImg hw; hreads _ ⟨r', hr', hq'⟩ ⟨_, hr, hq⟩
  have rsp8 : ∀ {q}, InRange (rspOf m) 2888 q → InRange (frameRegion S m).1 (frameRegion S m).2 q := fun {q} hx ↦ by
    have h1 := F.runtime.1.1
    have h2 := F.frame.top
    unfold NoWrap at h2
    have e := Fragment.sub_toNat (x := rspOf m) (n := S) h1
    have hs : (rspOf m).toNat - S + (S + 2888) = (rspOf m).toNat + 2888 := by
      rw [← Nat.add_assoc, Nat.sub_add_cancel h1]
    show InRange (rspOf m - BitVec.ofNat 64 S) (S + 2888) q
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e, hs]; exact h2), e]
    rw [ProverX64V3Clmul.Runtime.inRange_iff h2] at hx
    omega
  have same : ∀ q, ¬ TopoW tb q → d.get? q = m.dmem.get? q := hd
  have frameSame : ∀ {o w : Nat}, o + w ≤ 2888 → ∀ i < w, d.get? (frameAt m o + BitVec.ofNat 64 i) = m.dmem.get?
      (frameAt m o + BitVec.ofNat 64 i) := fun {o w} ho i hi' ↦ by
    refine same _ fun hw ↦ wFrame hw ?_
    have hx : InRange (rspOf m) 2888 (rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
      rw [ProverAsm.Runtime.add_ofNat_add]; exact inRange_offset (by omega)
    have h1 := F.runtime.1.1
    have h2 := F.frame.top
    unfold NoWrap at h2
    have e := Fragment.sub_toNat (x := rspOf m) (n := S) h1
    have hs : (rspOf m).toNat - S + (S + 2888) = (rspOf m).toNat + 2888 := by
      rw [← Nat.add_assoc, Nat.sub_add_cancel h1]
    show InRange (rspOf m - BitVec.ofNat 64 S) (S + 2888) (rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e, hs]; exact h2), e]
    rw [ProverX64V3Clmul.Runtime.inRange_iff h2] at hx
    omega
  have rd : ∀ {r}, r ∈ buildReads proveBuildLoc m → r ∈ argRegions a m := fun h ↦ List.mem_append_left _ h
  have regSame : ∀ {r}, r ∈ argRegions a m → ∀ q, InRange r.1 r.2 q → d.get? q = m.dmem.get? q := fun hr q hq ↦ by
    rcases List.mem_append.mp hr with h | h
    · exact same q (wReads h hq)
    · exact same q fun hw ↦ wLive hw _ (F.owned _ (List.mem_append_left _ h)) hq
  have liveSame : ∀ {b}, b ∈ σ.live → ∀ q, InRange b.1 b.2 q → d.get? q = m.dmem.get? q := fun hb q hq ↦
    same q fun hw ↦ wLive hw _ hb hq
  have eExec : proveBuildLoc.exec { m with dmem := d } = proveBuildLoc.exec m := by
    show BitVec.ofNat 64 (wordOf d (frameAt m 192) 8) = BitVec.ofNat 64 (wordOf m.dmem (frameAt m 192) 8)
    rw [ProverAsm.Runtime.wordOf_congr fun i hi' ↦ frameSame (o := 192) (w := 8) (by decide) i hi']
  have progWord : ∀ o, o + 8 ≤ 24 → wordOf d (ProverAsm.Statement.Commit.off (proveBuildLoc.program m) o) 8 =
      wordOf m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.program m) o) 8 := fun o ho ↦
          ProverAsm.Runtime.wordOf_congr fun i hi' ↦ by
    refine regSame (r := (proveBuildLoc.program m, 24)) (rd (by simp [buildReads])) _ ?_
    show InRange (proveBuildLoc.program m) 24 (proveBuildLoc.program m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)
  have eReads : buildReads proveBuildLoc { m with dmem := d } = buildReads proveBuildLoc m := by
    unfold buildReads
    rw [eExec]
    show [_, _, _, (BitVec.ofNat 64 (wordOf d (ProverAsm.Statement.Commit.off (proveBuildLoc.program m) 8) 8),
      48 * wordOf d (ProverAsm.Statement.Commit.off (proveBuildLoc.program m) 16) 8)] = _
    rw [progWord 8 (by decide), progWord 16 (by decide)]
    rfl
  have eTrace : traceBlocks d (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) =
      traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) := by
    refine (F.args.1.2.2.2.2.2.1.congr fun q hq ↦ ?_).2
    rcases hq with hq | ⟨b, hb, hq⟩
    · refine regSame (r := (proveBuildLoc.exec m, 296)) (rd (by simp [buildReads])) q ?_
      obtain ⟨i, hi', rfl⟩ := range_offset hq
      show InRange (proveBuildLoc.exec m) 296 (proveBuildLoc.exec m + BitVec.ofNat 64 56 + BitVec.ofNat 64 i)
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact inRange_offset (by omega)
    · exact regSame (List.mem_append_right _ (List.mem_append_right _ hb)) q hq
  have eLayout : layoutBlocks a.layout d (proveBuildLoc.layout m) = layoutBlocks a.layout m.dmem
      (proveBuildLoc.layout m) := by
    refine layoutBlocks_move F.args.2.2.2.2 (fun i hi' ↦ frameSame (o := 2432) (w := 208) (by decide) i hi') fun q
        ⟨b, hb, hq⟩ ↦ ?_
    exact liveSame (F.owned b (List.mem_append_right _ hb)) q hq
  have eArgs : argRegions a { m with dmem := d } = argRegions a m := by
    unfold argRegions
    rw [eReads, eExec, eTrace]
  have eCaller : callerRegions a { m with dmem := d } = callerRegions a m := by
    unfold callerRegions
    rw [eArgs]
    exact congrArg _ eLayout
  exact ⟨fun q hq ↦ same q fun hw ↦ wFrame hw (rsp8 hq), fun r hr ↦ regSame hr, fun b hb q hq ↦ liveSame hb q hq,
    eExec, eReads,
    eTrace, eLayout, eArgs, eCaller⟩

/-- **The arguments' bytes are the same** with `TOPOLOGY`'s setup's bytes replaced (`onFoot`). -/
theorem WarmStartCore.foot_same {cold : Option Nat}
    (F : WarmStartCore cold rt S σ tb off prog img steps a T pool wp sc m)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m))
    (hd : ∀ q, ¬ TopoW tb q → d.get? q = m.dmem.get? q) : onFoot a { m with dmem := d } = onFoot a m := by
  obtain ⟨-, -, -, -, -, -, eLayout, eArgs, -⟩ := F.topoSame hreads hd
  have e : argFoot a { m with dmem := d } = argFoot a m := funext fun q ↦ propext
    (or_congr (Iff.of_eq (congrArg (InRegions · q) eArgs))
      (or_congr Iff.rfl (Iff.of_eq (congrArg (InRegions · q) eLayout))))
  show ({ a with inputs := argFoot a { m with dmem := d } } : BuildArgs) = { a with inputs := argFoot a m }
  rw [e]

/-- `TOPOLOGY`'s setup's bytes are data memory at the start. -/
theorem WarmStartCore.topoW_mapped {cold : Option Nat}
    (F : WarmStartCore cold rt S σ tb off prog img steps a T pool wp sc m) : ∀ q, TopoW tb q → (m.dmem.get? q).isSome :=
  fun _ ⟨_, ho, hq⟩ ↦ BarFix.mapped (F.image _ (Obj.region (setupObj_in setup_sub_proveAll (topoW_sub ho)))).1 hq

/-- **The start with `TOPOLOGY`'s setup's bytes replaced** (`TopoW`), `TOPOLOGY` set with `T` threads: a memory `d` that
is the start's off those bytes, and maps them. -/
theorem WarmStartCore.topoSet {n0 : Nat}
    (F : WarmStartCore (some n0) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m))
    (hd : ∀ q, ¬ TopoW tb q → d.get? q = m.dmem.get? q) (hm : ∀ q, TopoW tb q → (d.get? q).isSome)
    (ht : TopologyAt T d) :
    WarmStartAt (some T) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) { m with dmem := d } := by
  have hl := F.link
  have wIn : ∀ {o}, o ∈ topoWObjs → o.In proveImageAll := fun h ↦ setupObj_in setup_sub_proveAll (topoW_sub h)
  have inR : ∀ {rs : List (BitVec 64 × Nat)} {r : BitVec 64 × Nat} {q}, r ∈ rs → InRange r.1 r.2 q → InRegions rs q :=
      fun h hq ↦ ⟨_, h, hq⟩
  -- a byte of `TOPOLOGY`'s setup is a byte of the image
  have wImg : ∀ {q}, TopoW tb q → ∃ r ∈ imageList tb, InRange r.1 r.2 q := fun ⟨o, ho, hq⟩ ↦
    ⟨_, Obj.region (wIn ho), hq⟩
  have wOwn : ∀ {q}, TopoW tb q → ¬ σ.own q := fun {q} hw ↦
    let ⟨r, hr, hq⟩ := wImg hw; ((F.image r hr).2 q hq).1
  have wLive : ∀ {q}, TopoW tb q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun {q} hw ↦
    let ⟨r, hr, hq⟩ := wImg hw; ((F.image r hr).2 q hq).2
  have wSome : ∀ {q}, TopoW tb q → (m.dmem.get? q).isSome := fun {q} hw ↦
    let ⟨r, hr, hq⟩ := wImg hw; BarFix.mapped (F.image r hr).1 hq
  have wFrame : ∀ {q}, TopoW tb q → ¬ InRange (frameRegion S m).1 (frameRegion S m).2 q := fun {q} hw hx ↦
    let ⟨r, hr, hq⟩ := wImg hw; F.imageOffFrame q ⟨r, hr, hq⟩ ⟨_, List.mem_singleton_self _, hx⟩
  have wObj : ∀ {o' : Obj}, o'.In proveImageAll → o' ∉ topoWObjs → ∀ {q}, InRange (o'.at tb).1 (o'.at tb).2 q →
      ¬ TopoW tb q := fun ho' hn _ hq ⟨o, ho, hw⟩ ↦
    obj_disjoint hl (wIn ho) ho' (fun e ↦ hn (e ▸ ho)) hw hq
  have wFixed : ∀ {r}, r ∈ proveImageAll.fixed → ∀ {q}, InRange r.1 r.2 q → ¬ TopoW tb q :=
    fun hr _ hq ⟨o, ho, hw⟩ ↦ obj_fixed hl (wIn ho) hr hq hw
  have wReads : ∀ {r}, r ∈ buildReads proveBuildLoc m → ∀ {q}, InRange r.1 r.2 q → ¬ TopoW tb q := fun hr _ hq hw ↦
    let ⟨r', hr', hq'⟩ := wImg hw; hreads _ ⟨r', hr', hq'⟩ ⟨_, hr, hq⟩
  have wGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ TopoW tb (gotAddr l + BitVec.ofNat 64 i) := fun l hl' i hi ⟨o, ho, hw⟩ ↦
    hl.got (Obj.region (wIn ho)) l hl' i hi hw
  have kept : ∀ q, (m.dmem.get? q).isSome → (d.get? q).isSome := fun q h ↦ by
    by_cases hw : TopoW tb q
    · exact hm q hw
    · rw [hd q hw]; exact h
  obtain ⟨frame0, regSame0, liveSame0, eExec, eReads, eTrace, eLayout, eArgs, eCaller⟩ := F.topoSame hreads hd
  have regSame : ∀ {r}, r ∈ argRegions a m → ∀ q, InRange r.1 r.2 q → d.get? q = m.dmem.get? q := fun hr ↦
    regSame0 _ hr
  have same : ∀ q, ¬ TopoW tb q → d.get? q = m.dmem.get? q := hd
  have liveSame : ∀ {b}, b ∈ σ.live → ∀ q, InRange b.1 b.2 q → d.get? q = m.dmem.get? q := fun hb ↦ liveSame0 _ hb
  have frameSame : ∀ {o w : Nat}, o + w ≤ 2888 → ∀ i < w, d.get? (frameAt m o + BitVec.ofNat 64 i) = m.dmem.get?
      (frameAt m o + BitVec.ofNat 64 i) := fun {o w} ho i hi' ↦ frame0 _ (by
    show InRange (rspOf m) 2888 (rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [ProverAsm.Runtime.add_ofNat_add]; exact inRange_offset (by omega))
  have rd : ∀ {r}, r ∈ buildReads proveBuildLoc m → r ∈ argRegions a m := fun h ↦ List.mem_append_left _ h
  have progWord : ∀ o, o + 8 ≤ 24 → wordOf d (ProverAsm.Statement.Commit.off (proveBuildLoc.program m) o) 8 =
      wordOf m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.program m) o) 8 := fun o ho ↦
          ProverAsm.Runtime.wordOf_congr fun i hi' ↦ by
    refine regSame (r := (proveBuildLoc.program m, 24)) (rd (by simp [buildReads])) _ ?_
    show InRange (proveBuildLoc.program m) 24 (proveBuildLoc.program m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact inRange_offset (by omega)
  have tabOld : ∀ q, InRange (addrOf gPowTablesLabel) 56 q → d.get? q = m.dmem.get? q := fun q hq ↦
    same q (wObj tables_in (by decide +kernel) hq)
  have eTab : gPowBlocks d = gPowBlocks m.dmem := gPowBlocks_same fun i hi' ↦ tabOld _ (inRange_offset hi')
  have fixOld : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → d.get? q = m.dmem.get? q := fun r hr q hq ↦
    same q (wFixed hr hq)
  have objOld : ∀ {o : Obj}, o ∈ setupObjs → o ∉ topoWObjs → ∀ {q}, InRange (o.at tb).1 (o.at tb).2 q →
      d.get? q = m.dmem.get? q := fun ho hn _ hq ↦
    same _ (wObj (setupObj_in setup_sub_proveAll ho) hn hq)
  have rtAt : RtAt rt σ d := ProverX64V3Clmul.Runtime.RtAt.of_same (W := TopoW tb) ⟨F.runtime.2.1, F.runtime.2.2.1, F.runtime.2.2.2.2.1⟩
    kept hd (fun _ hw ↦ wOwn hw) wGot
  obtain ⟨hstk, -, -, hoff, -, hgot⟩ := F.runtime
  obtain ⟨rT, hT, hw, htls, hc, hn, hp, hnp, hg⟩ := F.ready
  have hcell : ∀ q, InRange (scratchCell tb off) scratchCellBytes q → d.get? q = m.dmem.get? q := fun q hq ↦ by
    rw [scratchCell_obj F.loader.scratch] at hq
    exact objOld scratch_obj (by decide +kernel) hq
  exact {
    rows := F.rows
    counters := F.counters
    layout := F.layout
    admitted := F.admitted
    args := by
      have h := at_foot F.args d fun q hq ↦ by
        rcases hq with ⟨r, hr, hq⟩ | hq | ⟨b, hb, hq⟩
        · exact regSame hr q hq
        · obtain ⟨i, hi', rfl⟩ := range_offset hq
          exact frameSame (o := 2432) (w := 208) (by decide) i hi'
        · exact liveSame (F.owned b (List.mem_append_right _ hb)) q hq
      show ExecAt d (proveBuildLoc.exec { m with dmem := d }) a ∧ _
      rw [eExec]
      exact h
    liveIn := by
      show wordOf d (frameAt m 112) 8 = wordOf d (ProverAsm.Statement.Commit.off (proveBuildLoc.program m) 16) 8
      rw [progWord 16 (by decide), ProverAsm.Runtime.wordOf_congr fun i hi' ↦ frameSame (o := 112) (w := 8)
        (by decide) i hi']
      exact F.liveIn
    eight := F.eight
    frame := { F.frame with map := fun i hi' ↦ kept _ (F.frame.map i hi') }
    stackOffLive := F.stackOffLive
    align := F.align
    df := F.df
    runtime := ⟨⟨hstk.1, hstk.2.1, fun i hi' ↦ kept _ (hstk.2.2 i hi')⟩, rtAt.1, rtAt.2.1, hoff, rtAt.2.2, hgot⟩
    link := F.link
    buildLink := F.buildLink
    file := F.file.of_same fixOld
    loader := F.loader.of_same fixOld
    image := fun r hr ↦ ⟨fun i hi' ↦ kept _ ((F.image r hr).1 i hi'), (F.image r hr).2⟩
    imageOffFrame := F.imageOffFrame
    hole := fun q hq ↦ by
      by_cases hw : TopoW tb q
      · have h1 := wSome hw
        rw [Option.isNone_iff_eq_none.mp (F.hole q hq)] at h1
        cases h1
      · rw [hd q hw]; exact F.hole q hq
    tables := gPowTables_carry F.tables (fun i hi' ↦
        ((F.image _ (Obj.region tables_in)).2 _ (inRange_offset hi')).1) (fun i hi' ↦ tabOld _ (inRange_offset hi'))
      (fun _ _ h ↦ h) fun b _ hbl q hq ↦ liveSame hbl q hq
    built := by
      show wordOf d (addrOf gPowTablesLabel + 48#64) 4 = 0
      rw [ProverAsm.Runtime.wordOf_congr fun i hi' ↦ tabOld _ (by
        rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
        exact inRange_offset (by omega))]
      exact F.built
    tablesOff := by
      show RegionsApart (gPowBlocks d) _
      rw [eTab, eCaller]
      exact F.tablesOff
    owned := fun b hb ↦ by
      rw [eExec] at hb
      rw [show traceBlocks ({ m with dmem := d } : MachineData).dmem _ = _ from eTrace,
        show layoutBlocks a.layout ({ m with dmem := d } : MachineData).dmem
            (proveBuildLoc.layout { m with dmem := d }) = _ from eLayout] at hb
      exact F.owned b hb
    layoutOffTaken := by
      show RegionsApart (layoutBlocks a.layout d (proveBuildLoc.layout m)) _
      rw [eLayout]
      exact F.layoutOffTaken
    regions := by rw [eArgs]; exact F.regions
    frameOff := by rw [eArgs]; exact F.frameOff
    readsOff := by rw [eReads]; exact F.readsOff
    tbs := F.tbs
    offEq := F.offEq
    ready := ⟨rT, ht, hw.of_agree fun i hi' ↦ objOld worker_obj (by decide +kernel)
        (ProverAsm.Runtime.inRange_add hi'),
      scratch_after htls F.runtime.2.2.1 hcell (fun q h _ ↦ kept q h) (fun _ h ↦ h) rfl (fun _ _ h ↦ h)
        fun _ hb hb' ↦ absurd hb hb', hc, hn,
      fun i hi' ↦ kept _ (hp i hi'),
      hnp.of_agree fun i hi' ↦ objOld panic_obj (by decide +kernel) (ProverAsm.Runtime.inRange_add hi'), hg⟩
    places := fun h ↦ absurd h (by decide)
    placed := ⟨fun q hq ↦ F.placed.scratch q (shared_of_one hq), fun h ↦ absurd h (by decide), F.placed.tables,
      fun q hq ↦ by
        have hq' : InRegions (gPowBlocks m.dmem) q := eTab ▸ hq
        exact ⟨fun h ↦ (F.placed.buffers q hq').1 (shared_of_one h), (F.placed.buffers q hq').2⟩⟩
    inTask := F.inTask.of_agree fun i hi' ↦ objOld inTask_obj (by decide +kernel) (ProverAsm.Runtime.inRange_add hi')
    scratchOff := by rw [eCaller]; exact F.scratchOff
    offPool := fun _ _ _ _ h ↦ not_late_one h
    tlsOffImage := F.tlsOffImage
    thread := fun h ↦ absurd h (by decide) }

/-- **The process has no pool at the start with `TOPOLOGY`'s setup's bytes replaced**: `d` the start's off `TopoW`,
`e`'s on it, `e` a memory where std's statics are usable (`StdUsable`, `ENV_LOCK` among them) and `getrandom`'s statics
hold their values (`RandomStatics`). -/
theorem ColdAt.topoSet (h : ColdAt proveImage rt σ tb off line m) (hl : ImageLink proveImage tb) {e : DataMem}
    (hd : ∀ q, ¬ TopoW tb q → d.get? q = m.dmem.get? q) (he : ∀ q, TopoW tb q → d.get? q = e.get? q)
    (hm : ∀ q, TopoW tb q → (d.get? q).isSome) (hstd : StdUsable tb e) (hrnd : RandomStatics e) :
    ColdAt proveImage rt σ tb off line { m with dmem := d } := by
  have wIn : ∀ {o}, o ∈ topoWObjs → o.In proveImage := fun h ↦ setupObj_in setup_sub_prove (topoW_sub h)
  have wObj : ∀ {o' : Obj}, o' ∈ setupObjs → o' ∉ topoWObjs → ∀ {q}, InRange (o'.at tb).1 (o'.at tb).2 q →
      ¬ TopoW tb q := fun ho' hn _ hq ⟨o, ho, hw⟩ ↦
    obj_disjoint hl (wIn ho) (setupObj_in setup_sub_prove ho') (fun e ↦ hn (e ▸ ho)) hw hq
  have objOld : ∀ {o : Obj}, o ∈ setupObjs → o ∉ topoWObjs → ∀ {q}, InRange (o.at tb).1 (o.at tb).2 q →
      d.get? q = m.dmem.get? q := fun ho hn _ hq ↦ hd _ (wObj ho hn hq)
  have objNew : ∀ {o : Obj}, o ∈ topoWObjs → ∀ {q}, InRange (o.at tb).1 (o.at tb).2 q → d.get? q = e.get? q :=
    fun ho _ hq ↦ he _ ⟨_, ho, hq⟩
  have wImg : ∀ {q}, TopoW tb q → InRegions (imageRegions proveImage tb) q := fun ⟨o, ho, hq⟩ ↦
    ⟨_, Obj.region (wIn ho), hq⟩
  have wOwn : ∀ {q}, TopoW tb q → ¬ σ.own q := fun {q} hw ↦
    let ⟨r, hr, hq⟩ := wImg hw; ((h.image r hr).2 q hq).1
  have wLive : ∀ {q}, TopoW tb q → ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := fun {q} hw ↦
    let ⟨r, hr, hq⟩ := wImg hw; ((h.image r hr).2 q hq).2
  have kept : ∀ q, (m.dmem.get? q).isSome → (d.get? q).isSome := fun q h' ↦ by
    by_cases hw : TopoW tb q
    · exact hm q hw
    · rw [hd q hw]; exact h'
  have wGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ TopoW tb (gotAddr l + BitVec.ofNat 64 i) := fun l hl' i hi ⟨o, ho, hw⟩ ↦
    hl.got (Obj.region (wIn ho)) l hl' i hi hw
  have fixOld : ∀ r ∈ proveImage.fixed, ∀ q, InRange r.1 r.2 q → d.get? q = m.dmem.get? q := fun r hr q hq ↦
    hd q fun ⟨o, ho, hw⟩ ↦ obj_fixed hl (wIn ho) hr hq hw
  have agreeOld : ∀ {o : Obj} {a : BitVec 64} {k v : Nat}, o ∈ setupObjs → o ∉ topoWObjs → (o.at tb).1 = a →
      k ≤ (o.at tb).2 → WordAt m.dmem a k v → WordAt d a k v := fun ho hn ha hk hw ↦
    hw.of_agree fun i hi ↦ objOld ho hn (by rw [ha]; exact ProverAsm.Runtime.inRange_add (by omega))
  have agreeNew : ∀ {o : Obj} {a : BitVec 64} {k v : Nat}, o ∈ topoWObjs → (o.at tb).1 = a →
      k ≤ (o.at tb).2 → WordAt e a k v → WordAt d a k v := fun ho ha hk hw ↦
    hw.of_agree fun i hi ↦ objNew ho (by rw [ha]; exact ProverAsm.Runtime.inRange_add (by omega))
  obtain ⟨s1, s2, s3, ⟨b, hb, s4⟩, s5⟩ := h.std
  obtain ⟨e1, -, -, -, -⟩ := hstd
  obtain ⟨⟨r1, hr1, r1'⟩, ⟨r2, hr2, r2'⟩, r3⟩ := hrnd
  exact {
    run := ProverX64V3Clmul.Runtime.RtAt.of_same (W := TopoW tb) h.run kept hd (fun _ hw ↦ wOwn hw) wGot
    once := h.once.of_agree fun i hi ↦ objOld (o := .static (poolLabel, 16)) (by decide +kernel) (by decide +kernel)
      (show InRange (addrOf poolLabel) 16 (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
        exact inRange_offset (by omega))
    std := ⟨agreeNew (o := .static (envLockLabel, 12)) (by decide +kernel) rfl (by simp [Obj.at]) e1,
      s2.imp (agreeOld (o := .static (minStackDlsymLabel, 8)) (by decide +kernel) (by decide +kernel) rfl (by simp [Obj.at]))
        (Or.imp (agreeOld (o := .static (minStackDlsymLabel, 8)) (by decide +kernel) (by decide +kernel) rfl (by simp [Obj.at]))
          (agreeOld (o := .static (minStackDlsymLabel, 8)) (by decide +kernel) (by decide +kernel) rfl (by simp [Obj.at]))),
      agreeOld (o := .cell (spawnHooksDtpoffLabel, 16)) (by decide +kernel) (by decide +kernel) rfl (by simp [Obj.at]) s3,
      ⟨b, hb, s4.of_agree fun i hi ↦ objOld (o := .cell (spawnHooksDtpoffLabel, 16)) (by decide +kernel)
        (by decide +kernel) (show InRange (tb + addrOf spawnHooksDtpoffLabel) 16 (spawnHooksCell tb + 8#64 +
          BitVec.ofNat 64 i) by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
        exact inRange_offset (by omega))⟩,
      s5.imp (agreeOld (o := .static (spawnMinLabel, 8)) (by decide +kernel) (by decide +kernel) rfl (by simp [Obj.at]))
        (agreeOld (o := .static (spawnMinLabel, 8)) (by decide +kernel) (by decide +kernel) rfl (by simp [Obj.at]))⟩
    worker := agreeOld worker_obj (by decide +kernel) rfl (by simp [Obj.at]) h.worker
    threads := h.threads
    scratch := scratch_after h.scratch h.run.2.1 (fun q hq ↦ by
        rw [scratchCell_obj h.loader.scratch] at hq
        exact objOld scratch_obj (by decide +kernel) hq) (fun q h' _ ↦ kept q h') (fun _ h ↦ h) rfl
      (fun _ _ h ↦ h) fun _ hb hb' ↦ absurd hb hb'
    panic := agreeOld panic_obj (by decide +kernel) rfl (by simp [Obj.at]) h.panic
    random := ⟨⟨r1, hr1, agreeNew (o := .static (hrkAvail, 1)) (by decide +kernel) rfl (by simp [Obj.at]) r1'⟩,
      ⟨r2, hr2, agreeNew (o := .static (hrkInsecure, 1)) (by decide +kernel) rfl (by simp [Obj.at]) r2'⟩,
      r3.imp (agreeNew (o := .static (hrkDevice, 8)) (by decide +kernel) rfl (by simp [Obj.at]))
        (agreeNew (o := .static (hrkDevice, 8)) (by decide +kernel) rfl (by simp [Obj.at]))⟩
    file := h.file.of_same fixOld
    loader := h.loader.of_same fixOld
    image := fun r hr ↦ ⟨fun i hi ↦ kept _ ((h.image r hr).1 i hi), (h.image r hr).2⟩
    hole := fun q hq ↦ by
      by_cases hw : TopoW tb q
      · obtain ⟨r, hr, hx⟩ := wImg hw
        have := BarFix.mapped (h.image r hr).1 hx
        rw [Option.isNone_iff_eq_none.mp (h.hole q hq)] at this
        cases this
      · rw [hd q hw]; exact h.hole q hq }

end

#guard_axioms WarmStartAt.core
#guard_axioms WarmStartCore.toAt
#guard_axioms WarmStartCore.topoSame
#guard_axioms WarmStartCore.foot_same
#guard_axioms WarmStartCore.topoSet
#guard_axioms ColdAt.topoSet

end ProverAsm.Contract.Prove.EntryImage
