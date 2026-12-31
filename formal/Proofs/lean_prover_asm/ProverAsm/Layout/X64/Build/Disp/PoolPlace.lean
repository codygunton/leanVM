module

public import ProverAsm.Layout.X64.Build.Disp.Cold
public import ProverX64V3Clmul.Runtime.DispKit.InitInv
import ProverAsm.Heavy

/-!
# The pool that the setup made is in its place

The setup's contract (`PoolInitSpec`, here as `PoolInitIn` with the stops `Gs`) gives a pool that is ready (`SetUp`).
The build also wants its
place (`PoolPlaced`): the scratches off what a dispatch reads and the threads use, and all of it off `TABLES` and its
buffers.

- `SetUp.placed`: `PoolPlaced` after the setup, if the buffers of `TABLES` were live before it and are off the
dispatcher's line;
- `poolUpAt_placed`: `PoolUpAt` with that place (`PlAt`), for each set of stops that the setup's contract has.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open ProverAsm.Runtime.X64.DispSite (PoolUpAt)
open ProverX64V3Clmul.DispKit (PoolInitIn)

set_option Elab.async false

public section

section
variable [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {S T off : Nat} {p wp cell tb : BitVec 64} {sc : Scratches} {d
    : DataMem}
  {q : BitVec 64} {line : BitVec 64 × Nat} {m m' : MachineData}

/-- A byte of a scratch's region is its cell's, or its line's, a live block. -/
theorem region_cases (h : PoolReady σ T p wp cell sc d) (hq : InRegions (sc.regions T) q) :
    ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q ∨
      lineBlock (sc.lines i) ∈ σ.live ∧ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  refine ⟨i, hi, ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl hin
  · obtain rfl := List.mem_singleton.mp hr
    exact .inr ⟨(h.1.2.2.2.1 i hi).2.1 (Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hin), hin⟩

/-- A worker's word is in no scratch. -/
theorem word_off (h : PoolReady σ T p wp cell sc d) {i : Nat} (hi : i < T) (hw : ThreadWord sc.tbs i q) :
    ¬ InRegions (sc.regions T) q := fun hr ↦ by
  obtain ⟨j, hj, hx | ⟨hl, hx⟩⟩ := region_cases h hr
  · exact ((h.1.2.2.2.1 i hi).2.2.2.2.2.1 q hw).2.2 j hj hx
  · exact (h.1.2.2.2.1 i hi).2.2.2.2.2.2 q (.inr hw) _ hl hx

/-- A live block that no line meets is in no scratch. -/
theorem block_off (h : PoolReady σ T p wp cell sc d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hq : InRange b.1 b.2 q)
    (hl : ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q) : ¬ InRegions
        (sc.regions T) q := fun hr ↦ by
  obtain ⟨j, hj, hx | ⟨-, hx⟩⟩ := region_cases h hr
  · exact (h.1.2.2.2.1 j hj).2.2.2.2.2.2 q (.inl hx) b hb hq
  · exact hl j hj hx

/-- **What a dispatch reads and the threads use is in no scratch**, from the places and the statics (`hst`). -/
theorem use_off (h : PoolReady σ T p wp cell sc d) (hp : PoolPlaces σ T p wp cell sc d)
    (hst : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)] ++ startStatics,
      InRange (addrOf l.1) l.2 q → ¬ InRegions (sc.regions T) q)
    (hq : DispatchReads p wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q) : ¬ InRegions (sc.regions T) q := by
  have hT : 0 < T := by obtain ⟨_, _, -, -, -, -, h1⟩ := h.1.1; exact h1
  have thr : 2 ≤ T → ∀ i, 0 < i → i < T → InRange (σ.thr i) threadBytes q → ¬ InRegions
      (sc.regions T) q := fun h2 i h0 hi hx ↦
    block_off h ((h.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).1 hx fun j hj hl ↦ (hp.lines j hj q hl).2 i h0 hi hx
  rcases hq with (hq | hq | hq | hq | hq) | ⟨i, hi, ⟨h2, h0, ho, hq⟩ | hq⟩ | ⟨h2, hq⟩
  · have hl : ∀ i < T, ¬ InRange (lineBlock (sc.lines i)).1 (lineBlock (sc.lines i)).2 q := fun i hi hx ↦
      (hp.lines i hi q hx).1 hq
    obtain ⟨h2, hq | hq | ⟨i, hi, ho, hq⟩⟩ := hq
    · exact block_off h (h.1.2.2.2.2.2.2.1 h2).1 hq hl
    · exact block_off h (h.1.2.2.2.2.2.2.1 h2).2.1 hq hl
    · exact block_off h ((h.1.2.2.2.2.2.2.1 h2).2.2.1 i hi ho).1
        (BarFix.sub hq (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^ 32 by decide)) hl
  · exact hst (topologyLabel, 24) (by simp) (Nat.lt_of_lt_of_le hq (by decide))
  · exact hst (poolLabel, 16) (by simp) (Nat.lt_of_lt_of_le hq (by decide))
  · rw [h.1.2.2.2.2.1] at hq
    exact word_off h hT (.inl hq)
  · exact hst (globalPanicCountLabel, 8) (by simp) hq
  · rw [((h.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2.1 ho] at hq
    exact thr h2 i h0 hi hq
  · exact word_off h hi (.inl hq)
  · rcases hq with ⟨i, h0, hi, hq | ⟨l, hl, hq⟩⟩ | ⟨l, hl, hq⟩
    · exact thr h2 i h0 hi hq
    · exact word_off h hi (.inr ⟨h0, l, hl, hq⟩)
    · exact hst l (List.mem_append_right _ hl) hq

/-- **The place of the pool after its setup.** `hg`, `hline`: the buffers of `TABLES` were live before it, and are off
the dispatcher's line. -/
theorem SetUp.placed (su : SetUp proveImage rt S σ σ' tb off line T p wp m m')
    (h : ColdAt proveImage rt σ tb off line m)
    (hl : ImageLink proveImage tb) (hg : ∀ b ∈ gPowBlocks m'.dmem, b ∈ σ.live)
    (hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks m'.dmem) q) :
    PoolPlaced σ' T p wp (tb + addrOf workerIdDtpoffLabel) (setUpScratches σ' off line) m'.dmem := by
  have hI := setup_sub_prove
  have hs := proveImage_statics
  have R := su.ready
  have hT : 0 < T := by obtain ⟨_, _, -, -, -, -, h1⟩ := R.1.1; exact h1
  -- a static of the image: in no live block, and in no scratch
  have img : ∀ {l : Label × Nat}, l ∈ proveImage.statics → ∀ {q}, InRange (addrOf l.1) l.2 q → ∀ b ∈ σ'.live,
      ¬ InRange b.1 b.2 q :=
    fun {l} hl' q hq ↦ ((su.image _ (Obj.region (tb := tb) (o := .static l) hl')).2 q hq).2
  have cell0 : Obj.cell (scratchDtpoffLabel, scratchCellBytes) ∈ setupObjs := by decide +kernel
  have work0 : Obj.cell (workerIdDtpoffLabel, 8) ∈ setupObjs := by decide +kernel
  have stat : ∀ {l : Label × Nat}, l ∈ proveImage.statics → ∀ {q}, InRange (addrOf l.1) l.2 q →
      ¬ InRegions ((setUpScratches σ' off line).regions T) q := fun {l} hl' q hq hr ↦ by
    have hin : (Obj.static l).In proveImage := hl'
    have hi := h.image _ (Obj.region (tb := tb) hin)
    rcases su.src q (.inr (.inl hr)) with (hx | hx) | hx | ⟨hx, -⟩
    · rw [scratchCell_obj h.loader.scratch] at hx
      exact obj_disjoint hl hin (setupObj_in hI cell0) nofun hq hx
    · exact obj_disjoint hl hin (setupObj_in hI work0) nofun hq hx
    · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hx
      exact (hi.2 q hq).2 _ ((h.scratch 0 Nat.one_pos).2.1 h0) hx
    · exact not_taken (BarFix.mapped hi.1 hq) (hi.2 q hq).1 hx
  have rs : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)] ++ startStatics,
      l ∈ proveImage.statics :=
    fun l hl' ↦ (List.mem_append.1 hl').elim (fun hl' ↦ hs.statics l ((by decide +kernel :
      ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)], l ∈ readyStatics) l hl')) (hs.starts l)
  refine ⟨fun q hq ↦ use_off R su.places (fun l hl' hx ↦ stat (rs l hl') hx) hq, fun _ ↦ su.places.start,
      fun i hi q hq hx ↦ ?_,
    fun q hq ↦ ⟨fun hu ↦ ?_, fun hr ↦ ?_⟩⟩
  · have hT' : (gPowTablesLabel, 56) ∈ readyStatics := by decide +kernel
    rcases hq with hq | hq
    · exact stat (hs.statics _ hT') hx ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
    · exact su.still_off h hl hI hs hg hline (.inr (.inr (.inl ⟨i, hi, hq⟩))) (.inr (.inl ⟨_, hT', hx⟩))
  · have hS : Still tb m'.dmem q := .inl hq
    have still := fun hx ↦ su.still_off h hl hI hs hg hline (q := q) hx hS
    obtain ⟨b, hb, hin⟩ := hq
    have hlv := su.kept.live b (hg b hb)
    have st : ∀ l ∈ [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8)] ++ startStatics,
        InRange (addrOf l.1) l.2 q → False := fun l hl' hx ↦ img (rs l hl') hx b hlv hin
    rcases hu with (hx | hx | hx | hx | hx) | ⟨i, hi, ⟨h2, h0, ho, hx⟩ | hx⟩ | ⟨h2, hx⟩
    · exact still (.inl hx)
    · exact st (topologyLabel, 24) (by simp) (Nat.lt_of_lt_of_le hx (by decide))
    · exact st (poolLabel, 16) (by simp) (Nat.lt_of_lt_of_le hx (by decide))
    · refine still (.inr (.inr (.inl ⟨0, hT, .inl ?_⟩)))
      rw [su.main]
      exact hx
    · exact st (globalPanicCountLabel, 8) (by simp) hx
    · rw [((R.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2.1 ho] at hx
      exact still (.inr (.inr (.inr ⟨h2, .inl ⟨i, h0, hi, .inl hx⟩⟩)))
    · exact still (.inr (.inr (.inl ⟨i, hi, .inl hx⟩)))
    · rcases hx with ⟨i, h0, hi, hx | ⟨l, hl', hx⟩⟩ | ⟨l, hl', hx⟩
      · exact still (.inr (.inr (.inr ⟨h2, .inl ⟨i, h0, hi, .inl hx⟩⟩)))
      · exact still (.inr (.inr (.inl ⟨i, hi, .inr ⟨h0, l, hl', hx⟩⟩)))
      · exact st l (List.mem_append_right _ hl') hx
  · exact su.still_off h hl hI hs hg hline (.inr (.inl hr)) (.inl hq)

omit [Kraken.Labels] in
private theorem writes_sub : Obj.static (poolLabel, 16) :: spawnObjs ⊆ setupObjs := by decide +kernel

omit [Kraken.Labels] in
private theorem writes_tables : ∀ x ∈ Obj.static (poolLabel, 16) :: spawnObjs, Obj.static (gPowTablesLabel,
    56) ≠ x := by
  decide +kernel

/-- **`TABLES` names the same buffers after the setup.** -/
theorem SetUp.tables_same (su : SetUp proveImage rt S σ σ' tb off line T p wp m m')
    (h : ColdAt proveImage rt σ tb off line m)
    (hl : ImageLink proveImage tb) (hs : SetupStack proveImage S σ tb line m) : gPowBlocks m'.dmem = gPowBlocks
        m.dmem :=
  gPowBlocks_same fun i hi ↦ by
    have ho : (Obj.static (gPowTablesLabel, 56)).In proveImage := proveImage_statics.statics _ (by decide +kernel)
    have hq : InRange ((Obj.static (gPowTablesLabel, 56)).at tb).1 ((Obj.static (gPowTablesLabel, 56)).at tb).2
        (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
    obtain ⟨a, b, c⟩ := h.byte hs (Obj.region ho) hq
    exact su.kept.same _ a b c fun x hx hx' ↦
      obj_disjoint hl ho (setupObj_in setup_sub_prove (writes_sub hx)) (writes_tables x hx) hq hx'

end

/-- **`POOL`'s setup in the build**, with the new pool in its place, from the setup's contract with the stops `Gs`. -/
theorem poolUpAt_placed [Host] {rt : Runtime} {Si off : Nat} {tb : BitVec 64} {Gs : MachineState → Prop}
    (hspec : PoolInitIn Gs rt Si tb off) : PoolUpAt rt Si tb off (PlAt tb off) Gs := by
  intro σ line T m h2 hT hl hc hs ht hlive hoff
  refine (hspec σ T m (poolPre_of_cold hc hl hs setup_sub_prove ht hT)).mono fun st h ↦ h.imp_left fun ⟨h1, h2', ⟨σ',
      p, wp, hq⟩, hd⟩ ↦ ?_
  have su : SetUp proveImage rt Si σ σ' tb off line T p wp m st.data := .of_post hc hl hs setup_sub_prove h2 ht hq
  have e := SetUp.tables_same su hc hl hs
  exact ⟨h1, h2', hd, σ', p, wp, su, SetUp.placed su hc hl (by rwa [e]) (by rwa [e])⟩

end

#guard_axioms poolUpAt_placed

end ProverAsm.Layout.X64.Build.Disp
