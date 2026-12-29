module

public import ProverAsm.Contract.Prove.BuildStart
import ProverAsm.Layout.X64.Build.Shape
import ProverAsm.Heavy

/-!
# `BuildPre` where `layout::build` starts

- `StartFacts.buildPre`: at directive 118 the build's precondition holds, at the arguments of the run
  (`buildIn_of_at118`), from the warm set, the image and the frame.
- `hargs_of_run`: so `FrontLinks.build` of the assembly holds, and `ToOod.lean` uses it.

**Open.** `BuildLink`, on the linked file; `PoolPlaced` and `TablesBuilt`, on the warm state; `BuildCaller` and
`RunKnown`, on the caller of `prove_execution`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Contract.Layout (PoolAtStart BuildPreAt)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Statement.TranscriptTier (rcSize)
open ProverAsm.Commit.X64.Keep (dispatchStatics threadStatics)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF LayoutPre)
open ProverAsm.Model.Orch (Execution Blocks)

@[expose] public section

/-! ## Members of `BuildPre`'s lists -/

section
variable {cold : Option Nat}
variable {α : Type} {fr tk rd tr vt tl ts s : List α} {it rc gp pc tb x : α}

theorem mem_frameL (h : x ∈ fr ++ tk ++ [it] ++ rd ++ tr ++ (vt ++ (ts ++ [rc, gp])) ++ [tb]) :
    x ∈ fr ∨ x ∈ rd ++ [it] ++ tk ++ tr ∨ x ∈ vt ++ [rc] ++ (ts ++ [gp]) ∨ x = tb := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

theorem mem_rsL (h : x ∈ s ++ (vt ++ (ts ++ [rc, gp]))) : x ∈ s ∨ x ∈ vt ++ [rc] ++ (ts ++ [gp]) := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

theorem mem_backL (h : x ∈ vt ++ (ts ++ [rc, gp])) : x ∈ vt ++ [rc] ++ (ts ++ [gp]) := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

theorem mem_rdL (h : x ∈ ts ++ vt ++ [rc, gp, tb]) : x ∈ vt ++ [rc] ++ (ts ++ [gp]) ∨ x = tb := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

theorem mem_roL (h : x ∈ ts ++ vt ++ [rc, gp, pc, tb]) : x ∈ vt ++ [rc] ++ (ts ++ [gp]) ∨ x = pc ∨ x = tb := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

theorem mem_vtL (h : x ∈ vt ++ tl ++ [rc] ++ s) : x ∈ tl ∨ x ∈ vt ++ [rc] ++ s := by
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  tauto

end

section
variable {cold : Option Nat}
variable [Host] {rt : Runtime} {σ₀ σ σ1 : RtState} {m₀ mx m1 : MachineData} {tb pool wp cell buf : BitVec 64}
  {ofs n unit T S Sx cap : Nat} {R : BitVec 64 → Prop} {sc : Scratches} {a : BuildArgs} {q : BitVec 64}
  {r r' : BitVec 64 × Nat}

local notation "Hw" => warmHold σ₀ tb T pool wp sc m₀.dmem

/-- The regions that `BuildPre` lists before its read-only ones. -/
def startRs (a : BuildArgs) (tb : BitVec 64) (m1 : MachineData) : List (BitVec 64 × Nat) :=
  buildReads proveBuildLoc m1 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
    traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56)

namespace StartFacts
variable (F : StartFacts cold rt σ₀ σ σ1 m₀ mx m1 tb ofs n unit R buf cap T pool wp cell sc Sx S a)

/-- Those regions are the caller's and `IN_TASK`. -/
theorem mem_startRs (hr : r ∈ startRs a tb m1) :
    r ∈ argRegions a m1 ∨ r = (tb + addrOf inTaskDtpoffLabel, 1) := by
  unfold startRs at hr
  unfold argRegions
  simp only [List.mem_append, List.mem_singleton] at hr ⊢
  rcases hr with ((hr | hr) | hr) | hr
  · exact .inl (.inl hr)
  · exact .inr hr
  · exact .inl (.inr (.inl hr))
  · exact .inl (.inr (.inr hr))

include F

theorem startRs_in (hr : r ∈ startRs a tb m1) : RegIn S σ1 T pool wp cell sc m1 r := by
  rcases mem_startRs hr with hr | rfl
  · obtain ⟨h0, hn, hc⟩ := F.args.mine r hr
    exact F.caller_in h0 hn hc
  · exact F.it_in

theorem ro_in (hr : r ∈ buildVt ++ [(TranscriptTier.rcAddr, rcSize)] ++ buildRot) : RegIn S σ1 T pool wp cell sc m1 r :=
  F.fixed_in (buildRo_fixed hr).1 (buildRo_fixed hr).2

/-- The first regions are off the image's, `TABLES` and its buffers. -/
theorem startRs_not (hr : r ∈ startRs a tb m1) (hq : InRange r.1 r.2 q) :
    ¬ FixedByte q ∧ ¬ InRange (addrOf gPowTablesLabel) 56 q ∧ ¬ InRegions (gPowBlocks m1.dmem) q := by
  rcases mem_startRs hr with hr | rfl
  · have := F.caller_not ((F.args.mine r hr).2.2 q hq)
    exact ⟨this.1, this.2.2⟩
  · refine ⟨fun hx ↦ (F.fixed_not hx).1 hq, F.it_not_tables hq, fun hx ↦ F.buffer_not_flat hx (.inr (.inr (.inl hq)))⟩

theorem startRs_pair : (startRs a tb m1).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have hA := F.args.apart
  have hI : ∀ r ∈ argRegions a m1, Apart r.1 r.2 (tb + addrOf inTaskDtpoffLabel) 1 := fun r hr ↦ by
    obtain ⟨h0, hn, hc⟩ := F.args.mine r hr
    exact (F.caller_in h0 hn hc).1.apart F.it_in.1 fun q hq ↦ (F.caller_not (hc q hq)).2.1
  unfold argRegions at hA hI
  obtain ⟨p1, p2, p3⟩ := List.pairwise_append.mp hA
  unfold startRs
  rw [List.append_assoc]
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨p1, List.pairwise_singleton _ _, fun r hr r' hr' ↦ ?_⟩, p2,
    fun r hr r' hr' ↦ ?_⟩
  · obtain rfl := List.mem_singleton.mp hr'
    exact hI r (List.mem_append_left _ hr)
  · rcases List.mem_append.mp hr with hr | hr
    · exact p3 r hr r' hr'
    · obtain rfl := List.mem_singleton.mp hr
      exact Or.symm (hI r' (List.mem_append_right _ hr'))

/-- **The clause `RegionsRo`.** The read-only regions are the image's fixed bytes, and the others hold none of these. -/
theorem regionsRo : RegionsRo σ1 m1 S (startRs a tb m1)
    (buildVt ++ (tableRegions buildTs ++ [(TranscriptTier.rcAddr, rcSize), (addrOf gPowersConst, 16)])) := by
  have ok : ∀ r, RegIn S σ1 T pool wp cell sc m1 r →
      OffStack m1 S r.1 r.2 ∧ (∀ i < r.2, ¬ σ1.own (off r.1 i)) ∧ GotApart r.1 r.2 := fun r h ↦
    ⟨h.1.offStack F.args.rt.1, fun i hi ↦ h.1.own _ (inRange_offset hi), h.1.got⟩
  refine ⟨⟨fun r hr ↦ ok r (F.startRs_in hr), F.startRs_pair⟩, fun t ht ↦ ok t (F.ro_in (mem_backL ht)),
    fun t ht r hr ↦ ?_⟩
  have h := mem_backL ht
  exact (F.ro_in h).1.apart (F.startRs_in hr).1 fun q hq hx ↦ (F.startRs_not hr hx).1 ⟨t, (buildRo_fixed h).1, hq⟩

/-- The regions of `BuildPre`'s lists are regions of one of the kinds. -/
theorem all_in (hr : r ∈ startRs a tb m1 ∨ r ∈ buildVt ++ [(TranscriptTier.rcAddr, rcSize)] ++ buildRot ∨
    r = (addrOf gPowTablesLabel, 56)) : RegIn S σ1 T pool wp cell sc m1 r := by
  rcases hr with hr | hr | rfl
  · exact F.startRs_in hr
  · exact F.ro_in hr
  · exact F.tables_in

/-- **The enclosing frame with the build's regions.** -/
theorem frame_build : FragmentFrame σ1 pool wp cell T sc S proveBuildLoc.frameBytes
    (proveBuildLoc.frame m1 ++ a.taken ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ buildReads proveBuildLoc m1 ++
      traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56) ++
      (buildVt ++ (tableRegions buildTs ++ [(TranscriptTier.rcAddr, rcSize), (addrOf gPowersConst, 16)])) ++
      [(addrOf gPowTablesLabel, 56)]) m1 (tlsIndexRegions [addrOf inTaskTlsIndexLabel]) := by
  have h0 := F.frame0
  have hfr : ∀ r ∈ proveBuildLoc.frame m1, ∀ q, InRange r.1 r.2 q → Fragment.InFrag m1 2888 q := fun r hr q hx ↦ by
    obtain ⟨i, hi, rfl⟩ := range_offset hx
    simp only [proveBuildLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact inFrag_slot (o := 0) (n := 472) (by decide) hi
    · exact inFrag_slot (o := 480) (n := 2408) (by decide) hi
  refine frame_with h0 (fun q hq ⟨r, hr, hx⟩ ↦ ?_) fun hT q hq r hr hx ↦ ?_
  · rcases mem_frameL hr with hr | hr
    · exact (h0.sharedApart.2.2.2.1 q hq).2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hfr r hr q hx⟩
    · exact (F.all_in hr).1.shared q hx hq
  · have hf := threadRo_fixed hq
    rcases mem_frameL hr with hr | hr | hr | rfl
    · exact absurd ((h0.sharedApart.2.2.2.2.1 hT q hq).2.2.2.2 _ List.mem_cons_self (hfr r hr q hx)) List.not_mem_nil
    · exact ((F.startRs_not hr hx).1 hf).elim
    · exact (mem_vtL hr).elim id fun h ↦ (threadRo_build F.warm.image.link F.link hq h hx).elim
    · exact ((F.fixed_not hf).2 hx).elim

omit F in
/-- What `BuildPre`'s region lists hold, a held byte. -/
theorem ro_held (hr : r ∈ buildVt ++ [(TranscriptTier.rcAddr, rcSize)] ++ buildRot ∨
    r = (TranscriptTier.panicCountAddr, 8) ∨ r = (addrOf gPowTablesLabel, 56)) (hq : InRange r.1 r.2 q) : (Hw).F q := by
  rcases hr with hr | rfl | rfl
  · exact fixed_held ⟨r, (buildRo_fixed hr).1, hq⟩
  · exact .inr (.inl (warm_static (l := (globalPanicCountLabel, 8)) (by simp [warmStatics]) (Nat.le_refl _) hq))
  · exact .inr (.inl (tables_flat hq))

/-- **What the arguments are read from** is off all that `BuildPre` lists. -/
theorem inputs_off {ro : List (BitVec 64 × Nat)} (hro : ∀ r ∈ ro,
    r ∈ buildVt ++ [(TranscriptTier.rcAddr, rcSize)] ++ buildRot ∨
    r = (TranscriptTier.panicCountAddr, 8) ∨ r = (addrOf gPowTablesLabel, 56)) {p : BitVec 64} (hp : a.inputs p) :
    ¬ σ1.own p ∧ ¬ scratchRet m1 S p ∧
      (InRange (rspOf m1) proveBuildLoc.frameBytes p → InRange (proveBuildLoc.layout m1) 208 p) ∧
      ¬ PoolLate σ1 pool wp T sc.tbs m1.dmem p ∧ ¬ InRegions (sc.regions T) p ∧ GotApart p 1 ∧ ¬ InRegions ro p ∧
      ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 p := by
  have late : PoolLate σ1 pool wp T sc.tbs m1.dmem p → Shared σ1 T pool wp cell sc m1.dmem p := by
    rintro (hx | ⟨hT, hx | ⟨i, -, hi, hx⟩⟩)
    · exact .inl (.inl hx)
    · exact .inr (.inr ⟨hT, hx⟩)
    · exact .inr (.inl ⟨i, hi, .inr hx⟩)
  rcases F.args.inputs p hp with h | h
  · obtain ⟨h1, h2⟩ := F.off_stack h.stack
    obtain ⟨h3, h4⟩ := F.caller_off h
    exact ⟨h.own, h1, fun hx ↦ (h2 (rsp_frag hx)).elim, fun hx ↦ h3 (late hx), h4, h.got,
      fun ⟨r, hr, hx⟩ ↦ h.held (ro_held (hro r hr) hx), (F.caller_not h).2.1⟩
  · have hs := slot_ok F.frame0 F.args.rt.1 F.eight (o := 2432) (k := 208) (by decide) (by decide) (by decide)
    have hin : Fragment.InFrag m1 2888 p := F.frame0.inFrag_slot (o := 2432) (n := 208) (by decide) h
    refine ⟨hs.own p h, hs.stack p h, fun _ ↦ h, fun hx ↦ hs.shared p h (late hx), hs.scratch p h, byte_got hs.got h,
      fun ⟨r, hr, hx⟩ ↦ ?_, fun hx ↦ F.it_in.2 p hx hin⟩
    rcases hro r hr with hr | rfl | rfl
    · exact (F.ro_in hr).2 p hx hin
    · exact hs.shared p h (panic_shared hx)
    · exact F.tables_in.2 p hx hin

/-- `GLOBAL_PANIC_COUNT` is off the stack and off regions of the kinds. -/
theorem panic_free {rd : List (BitVec 64 × Nat)} (hrd : ∀ r ∈ rd, RegIn S σ1 T pool wp cell sc m1 r) :
    PanicFree S (rd ++ sc.regions T) m1 := by
  have hnw : NoWrap TranscriptTier.panicCountAddr 8 := F.warm.image.link.noWrap _ (List.mem_append_right _
    (List.mem_map.mpr ⟨(globalPanicCountLabel, 8), (by decide +kernel), rfl⟩))
  have hsh := F.frame0.sharedApart.2.2.2.1
  refine ⟨⟨hnw, Fragment.apart_of_disjoint (by decide) (Nat.succ_pos _) hnw ?_ fun q hq ↦
      (hsh q (panic_shared (sc := sc) (σ := σ1) hq)).1⟩, fun q ⟨r, hr, hx⟩ ⟨r', hr', hx'⟩ ↦ ?_⟩
  · have h0 := F.args.rt.1.1
    have h1 := F.args.rt.1.2.1
    unfold NoWrap
    rw [Fragment.sub_toNat h0]
    omega
  · obtain rfl := List.mem_singleton.mp hr
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact (hrd r' hr').1.shared q hx' (panic_shared hx)
    · exact (hsh q (panic_shared (sc := sc) (σ := σ1) hx)).2.2.2 ⟨r', List.mem_append_left _ hr', hx'⟩

omit F in
/-- The blocks of regions of the kinds are off the pool's memory. -/
theorem blocks_off {bs : List (BitVec 64 × Nat)} (h : ∀ r ∈ bs, RegIn S σ1 T pool wp cell sc m1 r) :
    BlocksOffPool σ1 pool wp T sc.tbs m1.dmem bs := fun b hb q hq hx ↦ by
  refine (h b hb).1.shared q hq ?_
  rcases hx with hx | ⟨hT, hx | ⟨i, -, hi, hx⟩⟩
  · exact .inl (.inl hx)
  · exact .inr (.inr ⟨hT, hx⟩)
  · exact .inr (.inl ⟨i, hi, .inr hx⟩)

theorem file118 : FileAt proveImageAll m1.dmem :=
  F.warm.image.file.of_same fun r hr q hq ↦ F.start.image.same q ⟨r, hr, hq⟩

/-- The regions `rs` of `BuildPre`. -/
def startAll (a : BuildArgs) (tb : BitVec 64) (m1 : MachineData) : List (BitVec 64 × Nat) :=
  startRs a tb m1 ++ (buildVt ++ (tableRegions buildTs ++ [(TranscriptTier.rcAddr, rcSize), (addrOf gPowersConst, 16)]))

theorem startAll_in (hr : r ∈ startAll a tb m1) : RegIn S σ1 T pool wp cell sc m1 r :=
  (mem_rsL hr).elim F.startRs_in F.ro_in

/-- A region of `rs` is off `TABLES` and its buffers. -/
theorem startAll_not (hr : r ∈ startAll a tb m1) (hq : InRange r.1 r.2 q) :
    ¬ InRange (addrOf gPowTablesLabel) 56 q ∧ ¬ InRegions (gPowBlocks m1.dmem) q := by
  rcases mem_rsL hr with h | h
  · exact (F.startRs_not h hq).2
  · have hf : FixedByte q := ⟨r, (buildRo_fixed h).1, hq⟩
    exact ⟨(F.fixed_not hf).2, fun hx ↦ F.buffer_not_flat hx (.inl hf)⟩

omit [Host] F in
/-- A byte of the frame, as a region. -/
theorem rsp_region [Kraken.Labels] (h : InRegions [(rspOf m1, proveBuildLoc.frameBytes)] q) :
    Fragment.InFrag m1 2888 q := by
  obtain ⟨r, hr, hx⟩ := h
  obtain rfl := List.mem_singleton.mp hr
  exact rsp_frag hx

theorem frame_apart : RegionsApart [(rspOf m1, proveBuildLoc.frameBytes)] (startAll a tb m1) :=
  fun q hq ⟨_, hr, hx⟩ ↦ (F.startAll_in hr).2 q hx (rsp_region hq)

theorem scratch_pre : ScratchPre T sc (startAll a tb m1 ++ [(addrOf gPowTablesLabel, 56)] ++ gPowBlocks m1.dmem) :=
  fun q hq ⟨r, hr, hx⟩ ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact (F.startAll_in hr).1.scratch q hx hq
      · obtain rfl := List.mem_singleton.mp hr
        exact F.tables_in.1.scratch q hx hq
    · exact (F.buffer_in hr).1.scratch q hx hq

theorem tables_at : TablesAt m1 S (buildTs ++ ProverAsm.Statement.Keccak.keccakFTables) := by
  have hm : ∀ t ∈ buildTs ++ ProverAsm.Statement.Keccak.keccakFTables, t ∈ proveImageAll.tables ∧ 0 < t.2.length := by
    intro t ht
    rcases List.mem_append.mp ht with h | h
    · exact ⟨buildTs_mem h, buildTs_pos t h⟩
    · refine ⟨keccakFTables_sub h, ?_⟩
      obtain rfl := List.mem_singleton.mp h
      show 0 < ProverAsm.Statement.Keccak.rcBytes.length
      rw [ProverAsm.Commit.X64.Keep.rcBytes_length]
      decide
  exact tablesAt_of F.args.rt.1 (fun t ht ↦ F.file118.table t (hm t ht).1)
    (fun t ht ↦ F.warm.image.link.noWrap _ (List.mem_append_left _ (table_fixed (hm t ht).1))) (fun t ht ↦ (hm t ht).2)
    fun t ht ↦ (F.fixed_in (table_fixed (hm t ht).1) (hm t ht).2).1.stack

theorem tables_apart : RegionsApart [(addrOf gPowTablesLabel, 56)]
    ((rspOf m1, proveBuildLoc.frameBytes) :: startAll a tb m1) := fun q ⟨r, hr, hx⟩ ⟨r', hr', hx'⟩ ↦ by
  obtain rfl := List.mem_singleton.mp hr
  rcases List.mem_cons.mp hr' with rfl | hr'
  · exact F.tables_in.2 q hx (rsp_frag hx')
  · exact (F.startAll_not hr' hx').1 hx

theorem buffers_apart : RegionsApart (gPowBlocks m1.dmem)
    ((rspOf m1, proveBuildLoc.frameBytes) :: (startAll a tb m1 ++ [(addrOf gPowTablesLabel, 56)])) :=
  fun q ⟨r, hr, hx⟩ ⟨r', hr', hx'⟩ ↦ by
    have hrx : InRegions (gPowBlocks m1.dmem) q := ⟨r, hr, hx⟩
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact (F.buffer_in hr).2 q hx (rsp_frag hx')
    · rcases List.mem_append.mp hr' with hr' | hr'
      · exact (F.startAll_not hr' hx').2 hrx
      · obtain rfl := List.mem_singleton.mp hr'
        exact F.buffer_not_flat hrx (tables_flat hx')

/-- The read-only regions with the panic counter and `TABLES`. -/
theorem rodata_safe : RodataSafe σ1 pool wp T m1.dmem (tableRegions buildTs ++ buildVt ++
    [(TranscriptTier.rcAddr, rcSize), (addrOf gPowersConst, 16), (TranscriptTier.panicCountAddr, 8),
      (addrOf gPowTablesLabel, 56)]) := fun r hr ↦ by
  have key : ∀ r, RegIn S σ1 T pool wp cell sc m1 r → Mapped m1.dmem r.1 r.2 ∧ ∀ i < r.2,
      ¬ σ1.own (r.1 + BitVec.ofNat 64 i) ∧ ¬ PoolMem pool wp T m1.dmem (r.1 + BitVec.ofNat 64 i) := fun r h ↦
    ⟨fun i hi ↦ h.1.some _ (inRange_offset hi), fun i hi ↦ ⟨h.1.own _ (inRange_offset hi), fun hx ↦
      h.1.shared _ (inRange_offset hi) (.inl (.inl hx))⟩⟩
  rcases mem_roL hr with h | rfl | rfl
  · exact key r (F.ro_in h)
  · refine ⟨F.start.ready.noPanic.1, fun i hi ↦ ⟨(F.frame0.sharedApart.2.2.2.1 _
      (panic_shared (sc := sc) (σ := σ1) (inRange_offset hi))).2.1, fun hx ↦ F.frame0.sharedApart.1 _ hx
        (.inr (.inr (.inr (inRange_offset hi))))⟩⟩
  · exact key _ F.tables_in

theorem built118 : TablesBuilt m1.dmem := by
  show wordOf m1.dmem (addrOf gPowTablesLabel + 48#64) 4 = 0
  rw [← show wordOf m₀.dmem (addrOf gPowTablesLabel + 48#64) 4 = 0 from F.built]
  refine ProverAsm.Runtime.wordOf_congr fun i hi ↦ F.held.same _ (.inr (.inl (tables_flat ?_)))
  rw [show (48#64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact inRange_offset (show 48 + i < 56 by omega)

/-- The `tls_index` of `IN_TASK`. -/
theorem index118 : Mapped m1.dmem (addrOf inTaskTlsIndexLabel) 16 ∧
    ProverAsm.Runtime.WordAt m1.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := by
  have hidx : (addrOf inTaskTlsIndexLabel, 16) ∈ proveImageAll.fixed := tls_fixed oodIndex_mem.1
  refine ⟨fun i hi ↦ (F.fixed_in hidx (show 0 < 16 by decide)).1.some _ (inRange_offset hi),
    (F.warm.image.loader.tls _ oodIndex_mem.1).of_agree fun i hi ↦ F.start.image.same _ ⟨_, hidx, ?_⟩⟩
  rw [show (8#64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
  exact inRange_offset (show 8 + i < 16 by omega)

/-- **The start at 118**, the pool ready or not set up. -/
theorem buildPre : BuildPreAt cold rt S σ1 T pool wp cell tb sc proveBuildLoc a m1 := by
  have hl := F.warm.image.link
  have hd := F.file118
  obtain ⟨v1, v3, v4⟩ := job_slots hl hd
  have v2 := table_slots hl hd
  have hrt := F.args.rt.1
  have hidx := F.index118
  have c1 := F.frame_build
  have c2 := F.regionsRo
  have c3 := F.frame_apart
  have c4 := F.scratch_pre
  have c5 := F.tables_at
  have c6 := F.tables_apart
  have c7 := F.panic_free (rd := tableRegions buildTs ++ buildVt ++ [(TranscriptTier.rcAddr, rcSize),
    (addrOf gPowersConst, 16), (addrOf gPowTablesLabel, 56)]) fun r hr ↦ (mem_rdL hr).elim F.ro_in fun h ↦
        h ▸ F.tables_in
  have c8 := F.rodata_safe
  have c9 := F.buffers_apart
  have c10 := fun p (hp : a.inputs p) ↦ F.inputs_off (ro := tableRegions buildTs ++ buildVt ++
    [(TranscriptTier.rcAddr, rcSize), (addrOf gPowersConst, 16), (TranscriptTier.panicCountAddr, 8),
      (addrOf gPowTablesLabel, 56)]) (fun r hr ↦ mem_roL hr) hp
  have c11 := F.tables_in.1.offStack hrt
  have c12 : BlocksOffPool σ1 pool wp T sc.tbs m1.dmem (gPowBlocks m1.dmem) := blocks_off fun _ hr ↦ F.buffer_in hr
  have c13 : BlocksOffPool σ1 pool wp T sc.tbs m1.dmem (traceBlocks m1.dmem (off (proveBuildLoc.exec m1) 56)) :=
    blocks_off fun _ hr ↦ F.startRs_in (List.mem_append_right _ hr)
  have c14 := fun b (hb : b ∈ gPowBlocks m1.dmem) ↦ (F.buffer_in hb).1.offStack hrt
  have c15 := fun p hp ↦ And.intro (F.args.place p hp).1 fun hx : InRange (rspOf m1) proveBuildLoc.frameBytes p ↦
    (F.off_stack (F.args.place p hp).2.stack).2 (rsp_frag hx)
  have c16 : Mapped m1.dmem (vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24).1
      (vecBlock m1.dmem (off (proveBuildLoc.layout m1) 72) 24).2 := fun i hi ↦
    (F.args.place _ (inRange_offset hi)).2.some
  exact ⟨F.args.df, F.args.align, c1, F.args.rt, F.start.ready, F.args.liveIn, hidx.1, hidx.2, F.start.inTask,
    F.args.atStart, F.args.at_, c10, F.args.live, c2, c3, c4, c5, (hd.table _ rc_mem).1,
    gPowersConst_word hd, gPowersConst_align hl, v1, v2, v3, v4, F.start.tables, c11, c6, c7, c8, F.args.rows.length,
    F.args.rows.lanes, c14, c9, F.tables_in.1.got, F.args.shifts, F.args.rows.vars, F.args.rows.carve,
    F.args.rows.window, F.args.rows.counts, F.args.rows.counters, fillRodata_placed hl, F.args.rows.rows, c12, c13, c16,
    F.args.placeWrap, c15, F.args.rows.keccak, F.built118, F.args.layoutOff,
    F.start.hole⟩

end StartFacts

/-- **The heights of the run's tables fit** (`TausFit`), from the layout of the rows and the `mu` that the check at 118
admitted. -/
theorem ArgsKnown.tausFit {H : HoldSet} {d me : MachineData} (hk : ArgsKnown H d σ1 m1 a)
    (h1 : At118At cold rt H me S σ T pool wp cell tb sc mx d σ1 m1) : TausFit a.layout := by
  obtain ⟨⟨prog, κ, img, steps, -, hl⟩, hr, -⟩ := hk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hmu⟩ := h1.layout
  rw [← hr, hl] at hmu
  rw [hl]
  exact ProverAsm.Layout.X64.Build.tausFit_of_layoutOf hmu

/-- **`FrontLinks.build`**, for a run of the executor: at 118 the build starts, at the arguments of the run. -/
theorem hargs_of_run {Block : Type} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
    {bl ebl kbl : List HeapBlock} {e : Execution (ProverAsm.Model.End.EntryTypes RunTrace Block)} {ks : Blocks}
        {ρ : Nat}
    (W : WarmBase σ₀ m₀ tb ofs n unit R buf cap T pool wp cell sc) (P : PoolPlaced σ₀ T pool wp cell sc m₀.dmem)
    (hla : LiveApart σ₀ m₀.dmem) (hT : GPowTablesAt σ₀ m₀.dmem) (hb : TablesBuilt m₀.dmem) (hc : BuildLink)
    (h : ProveExecutionHeldPre Hw shimRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx) (hrun : RunKnown e program ks) :
    ∀ d σ1 m1, At118 rt Hw m₀ (S + 8) σ T pool wp cell tb sc mx d σ1 m1 →
      ∃ a, ArgsKnown Hw d σ1 m1 a ∧ TausFit a.layout ∧
        BuildPreHeld rt (S + 8) σ1 T pool wp cell tb sc proveBuildLoc a m1 := by
  intro d σ1 m1 h1
  obtain ⟨a, hk, hI, hh⟩ := buildIn_of_at118 h1 h hL hC hrun
  have F : StartFacts none rt σ₀ σ σ1 m₀ mx m1 tb ofs n unit R buf cap T pool wp cell sc _ (S + 8) a :=
    ⟨W, P, hla, hT, hb, hc, h.2.1, h1.warm, h1.held, hI, by omega⟩
  exact ⟨a, hk, hk.tausFit h1, F.buildPre, hh⟩

end

end

#guard_axioms StartFacts.buildPre
#guard_axioms hargs_of_run

end ProverAsm.Contract.Prove.EntryImage
