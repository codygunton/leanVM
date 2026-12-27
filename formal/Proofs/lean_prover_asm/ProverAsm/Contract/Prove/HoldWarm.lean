module

public import ProverAsm.Contract.Prove.HoldEntry
public import ProverAsm.Contract.Prove.HoldCommit
public import ProverAsm.Contract.Prove.ReturnsWarm
import ProverAsm.Heavy

/-!
# What a warm call of Prove holds up to its first dispatch

**The warm call only.** An earlier call has set the pool up (`PoolReady`, two threads or more, or one). The process's
first call, whose pool and `TOPOLOGY` are not set up, is NOT covered: its first dispatch sets them up, and no theorem of
the package runs that path. What a cold theorem must give to replace this one is `PoolReady` at the first dispatch.

`warmHold` is the set that the code before the first dispatch leaves alone:

- the read-only bytes of the image, the statics `TOPOLOGY`, `POOL`, `GLOBAL_PANIC_COUNT`, `TABLES` and those that the
  pool's threads write, the dispatcher's `IN_TASK`, and each worker's `SCRATCH` cell and thread-local words
  (`WarmFlat`): they are in no heap block;
- the heap blocks of the pool, of the scratches' lines and of `TABLES` (`WarmBlock`), which are hidden;
- the hole, which is unmapped.

`WarmStart` is the premise at the entry, and `WarmPre.start` gives it from the premise of a legal warm call.
`WarmStart.hold` gives `HoldEntry`, which `entry_held_spec` asks. `poolReady_held` and `gPowTables_held` give the pool
and `TABLES` ready at a later state from `Held` there.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions Scratches PoolReady)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Shim (EntryHyp frameSize staticRegions)

@[expose] public section

/-- The statics that the code before the first dispatch leaves alone. `bounded_dlog`'s `TABLE` is not one: the executor
builds it. -/
def warmStatics : List (Label × Nat) :=
  [(topologyLabel, 24), (poolLabel, 16), (globalPanicCountLabel, 8), (gPowTablesLabel, 56)] ++ startStatics

theorem warmStatics_prove : ∀ l ∈ warmStatics, l ∈ proveImage.statics := by decide +kernel

section
variable [Kraken.Labels] {σ σ' : RtState} {tb cell pool wp : BitVec 64} {off n unit T : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m : MachineData} {sc : Scratches} {d d' : DataMem} {q : BitVec 64}

/-- The held bytes that are in no heap block. -/
def WarmFlat (tb : BitVec 64) (T : Nat) (sc : Scratches) (q : BitVec 64) : Prop :=
  InRegions proveImage.fixed q ∨ InRegions (warmStatics.map fun l ↦ (addrOf l.1, l.2)) q ∨
    InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨ ∃ i < T, TlsByte sc i q

/-- The heap block `b` is the pool's, a scratch's lines or a buffer of `TABLES`, with the runtime at `σ` in `d`. -/
def WarmBlock (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (d : DataMem) (b : BitVec 64 × Nat) :
    Prop :=
  (2 ≤ T ∧ (b = (pool, poolBytes) ∨ b = (wp, workerBytes * T) ∨
      (∃ i < T, WordAt d (onceAddr wp i) 4 0 ∧ b = (threadOf d wp i, threadBytes)) ∨
      ∃ i, 0 < i ∧ i < T ∧ b = (σ.thr i, threadBytes))) ∨
    (∃ i < T, b = lineBlock (sc.lines i)) ∨ b ∈ gPowBlocks d

open Classical in
/-- **What a warm call holds up to its first dispatch**, from the memory `d` with the runtime at `σ`. -/
noncomputable def warmHold (σ : RtState) (tb : BitVec 64) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (d : DataMem) : HoldSet where
  F q := InHole q ∨ WarmFlat tb T sc q ∨ ∃ b ∈ σ.live, WarmBlock σ T pool wp sc d b ∧ InRange b.1 b.2 q
  L := σ.live.filter fun b ↦ decide (WarmBlock σ T pool wp sc d b)
  d₀ := d
  tls := σ.tls
  thr := σ.thr

theorem mem_warm {b : BitVec 64 × Nat} :
    b ∈ (warmHold σ tb T pool wp sc d).L ↔ b ∈ σ.live ∧ WarmBlock σ T pool wp sc d b := by
  classical
  simp [warmHold]

/-- **A flat byte** is data memory, none of the runtime's and in no live heap block. -/
theorem warmFlat_off (h : CallImage proveImage σ tb off n unit R buf cap m)
    (hP : PoolReady σ T pool wp cell sc m.dmem) (hq : WarmFlat tb T sc q) :
    (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
  rcases hq with ⟨r, hr, hq⟩ | ⟨r, hr, hq⟩ | hq | ⟨i, hi, hq⟩
  · obtain ⟨h1, h2⟩ := h.held.held r (List.mem_append_left _ hr)
    exact ⟨BarFix.mapped h1 hq, (h2 q hq).1, (h2 q hq).2.1⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2⟩ := h.held.held (addrOf l.1, l.2)
      (List.mem_append_right _ (List.mem_map.mpr ⟨l, warmStatics_prove l hl, rfl⟩))
    exact ⟨BarFix.mapped h1 hq, (h2 q hq).1, (h2 q hq).2.1⟩
  · obtain ⟨h1, h2⟩ := h.held.cells (tb + addrOf inTaskDtpoffLabel, 1)
      (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), by decide +kernel, rfl⟩)
    exact ⟨BarFix.mapped h1 hq, (h2 q hq).1, (h2 q hq).2.1⟩
  · obtain ⟨h1, h2⟩ := PoolReady.tlsByte hP hi hq
    exact ⟨h1, h2, (hP.1.2.2.2.1 i hi).2.2.2.2.2.2 q hq⟩

omit [Kraken.Labels] in
/-- Two live blocks with a common byte are the same. -/
theorem live_eq (hla : LiveApart σ d) {b b' : BitVec 64 × Nat} (hb : b ∈ σ.live) (hb' : b' ∈ σ.live)
    (hq : InRange b.1 b.2 q) (hq' : InRange b'.1 b'.2 q) : b = b' := by
  by_contra hne
  obtain ⟨i, hi, e⟩ := range_offset hq
  obtain ⟨j, hj, e'⟩ := range_offset hq'
  exact ProverX64V3Clmul.Shim.live_apart hla hb hb' hne hi hj (e ▸ e')

omit [Kraken.Labels] in
theorem live_isSome (hla : LiveApart σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (hq : InRange b.1 b.2 q) :
    (d.get? q).isSome := BarFix.mapped (hla.2.2 b hb).1 hq

omit [Kraken.Labels] in
theorem hole_isSome (hh : HoleUnmapped d) (hm : (d.get? q).isSome) : ¬ InHole q := fun h ↦ isNone_not_some (hh q h) hm

/-- **The set is held where it is made.** -/
theorem warmHold_held (h : CallImage proveImage σ tb off n unit R buf cap m) (hla : LiveApart σ m.dmem)
    (hP : PoolReady σ T pool wp cell sc m.dmem) (hh : HoleUnmapped m.dmem) :
    ProverAsm.Runtime.Held (warmHold σ tb T pool wp sc m.dmem) σ m.dmem where
  same _ _ := rfl
  mapped q hq hn := by
    rcases hq with hq | hq | ⟨b, hb, -, hq⟩
    · exact absurd hq hn
    · exact (warmFlat_off h hP hq).1
    · exact live_isSome hla hb hq
  hole q _ hq := hh q hq
  own q hq hn ho := by
    rcases hq with hq | hq | ⟨b, hb, -, hq⟩
    · exact hn hq
    · exact (warmFlat_off h hP hq).2.1 ho
    · obtain ⟨i, hi, rfl⟩ := range_offset hq
      exact hla.1 b hb i hi ho
  vis b hb hL i hi hq := by
    have hin := inRange_offset (a := b.1) hi
    rcases hq with hq | hq | ⟨b', hb', hw, hq⟩
    · exact hole_isSome hh (live_isSome hla hb hin) hq
    · exact (warmFlat_off h hP hq).2.2 b hb hin
    · exact hL (mem_warm.mpr ⟨hb, live_eq hla hb' hb hq hin ▸ hw⟩)
  hid b hb := by
    obtain ⟨hb, hw⟩ := mem_warm.mp hb
    refine ⟨hb, (hla.2.2 b hb).2, fun i hi ↦ ?_⟩
    have hin := inRange_offset (a := b.1) hi
    exact ⟨.inr (.inr ⟨b, hb, hw, hin⟩), hole_isSome hh (live_isSome hla hb hin)⟩
  disj := hla.2.1
  threads := ⟨rfl, rfl⟩

/-! ## The pool and `TABLES` at a later state -/

/-- **The pool is ready where the set is held.** -/
theorem poolReady_held (hla : LiveApart σ d) (hP : PoolReady σ T pool wp cell sc d)
    (ht : ProverAsm.Runtime.Held (warmHold σ tb T pool wp sc d) σ d)
    (h' : ProverAsm.Runtime.Held (warmHold σ tb T pool wp sc d) σ' d')
    (hla' : LiveApart σ' d') : PoolReady σ' T pool wp cell sc d' := by
  have hblk : ∀ b ∈ σ.live, WarmBlock σ T pool wp sc d b → b ∈ σ'.live := fun b hb hw ↦
    (h'.hid b (mem_warm.mpr ⟨hb, hw⟩)).1
  have hpool : ∀ {q}, PoolMem pool wp T d q → ∃ b ∈ σ.live, WarmBlock σ T pool wp sc d b ∧ InRange b.1 b.2 q := by
    rintro q ⟨hT, hq⟩
    obtain ⟨h1, h2, h3, -⟩ := hP.1.2.2.2.2.2.2.1 hT
    rcases hq with hq | hq | ⟨i, hi, ho, hq⟩
    · exact ⟨_, h1, .inl ⟨hT, .inl rfl⟩, hq⟩
    · exact ⟨_, h2, .inl ⟨hT, .inr (.inl rfl)⟩, hq⟩
    · exact ⟨_, (h3 i hi ho).1, .inl ⟨hT, .inr (.inr (.inl ⟨i, hi, ho, rfl⟩))⟩, inRange_parker hq⟩
  have htls : ∀ i < T, ∀ q, TlsByte sc i q → (warmHold σ tb T pool wp sc d).F q := fun i hi q hq ↦
    .inr (.inl (.inr (.inr (.inr ⟨i, hi, hq⟩))))
  have hT1 : 0 < T := by
    obtain ⟨_, _, -, -, -, -, h1⟩ := hP.1.1
    exact h1
  have hrd : ∀ q, PoolReads pool wp T cell sc.tbs sc.off d q → (warmHold σ tb T pool wp sc d).F q := by
    rintro q ((hq | hq | hq | hq | hq) | ⟨i, hi, hq⟩)
    · exact .inr (.inr (hpool hq))
    · exact .inr (.inl (.inr (.inl ⟨_, List.mem_map.mpr ⟨(topologyLabel, 24), by simp [warmStatics], rfl⟩,
        Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide)⟩)))
    · exact .inr (.inl (.inr (.inl ⟨_, List.mem_map.mpr ⟨(poolLabel, 16), by simp [warmStatics], rfl⟩,
        Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide)⟩)))
    · exact htls 0 hT1 q (.inr (.inl (hP.1.2.2.2.2.1 ▸ hq)))
    · exact .inr (.inl (.inr (.inl ⟨_, List.mem_map.mpr ⟨(globalPanicCountLabel, 8), by simp [warmStatics], rfl⟩, hq⟩)))
    · exact htls i hi q (.inl hq)
  have hsame : ∀ q, (warmHold σ tb T pool wp sc d).F q → d'.get? q = d.get? q := fun q hq ↦ h'.same q hq
  refine PoolReady.of_agree_lines hP h'.threads hla' (fun i hi q hq ↦ ?_) (fun q hq _ ↦ hsame q (hrd q hq))
    (fun i hi _ hb ↦ hblk _ hb (.inr (.inl ⟨i, hi, rfl⟩))) (fun b hb hp ↦ ?_) (fun q hq ho ↦ ?_) fun b hb ↦ ?_
  · rw [hsame q (htls i hi q (.inr hq))]
    exact (PoolReady.tlsByte hP hi (.inr hq)).1
  · rcases hp with ⟨q, hq, hp⟩ | ⟨i, h0, hi, rfl⟩
    · obtain ⟨b', hb', hw, hq'⟩ := hpool hp
      exact hblk b hb (live_eq hla hb' hb hq' hq ▸ hw)
    · exact hblk _ hb (.inl ⟨by omega, .inr (.inr (.inr ⟨i, h0, hi, rfl⟩))⟩)
  · have hF : (warmHold σ tb T pool wp sc d).F q ∧ (d.get? q).isSome := by
      rcases hq with hq | ⟨i, hi, hq⟩
      · obtain ⟨b, hb, hw, hin⟩ := hpool hq
        exact ⟨.inr (.inr ⟨b, hb, hw, hin⟩), live_isSome hla hb hin⟩
      · exact ⟨htls i hi q hq, (PoolReady.tlsByte hP hi hq).1⟩
    exact absurd ho (h'.own q hF.1 (ht.not_hole hF.1 hF.2))
  · by_cases hL : b ∈ (warmHold σ tb T pool wp sc d).L
    · exact .inl (ht.hid b hL).1
    · exact .inr fun i hi q hq hin ↦ h'.not_live hb hL (htls i hi q hq) hin

/-- **`TABLES` survives** a change of memory and of the runtime's state that keeps its 56 bytes and its buffers, the
buffers live. -/
theorem gPowTables_carry (h : GPowTablesAt σ d) (hown : ∀ i < 56, ¬ σ'.own (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (ha : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i))
    (hlive : ∀ b ∈ gPowBlocks d, b ∈ σ.live → b ∈ σ'.live)
    (hb : ∀ b ∈ gPowBlocks d, b ∈ σ.live → ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) : GPowTablesAt σ' d' := by
  obtain ⟨-, hmap, hnw, hal, hst⟩ := h
  have hw : ∀ k, ∀ i < 8, k + 8 ≤ 56 → d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := fun k i hi hk ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact ha _ (by omega)
  have h48 : ∀ v, ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 v →
      ProverAsm.Runtime.WordAt d' (addrOf gPowTablesLabel + 48#64) 4 v := fun _ hv ↦
    hv.of_agree fun i hi ↦ hw 48 i (by omega) (by omega)
  refine ⟨hown, fun i hi ↦ (ha i hi).symm ▸ hmap i hi, hnw, hal, ?_⟩
  rcases hst with h3 | ⟨h0, hv⟩
  · exact .inl (h48 3 h3)
  refine .inr ⟨h48 0 h0, fun k hk2 ↦ ?_⟩
  obtain ⟨bf, cp, hc, hp, hl, hle, hlv, hks⟩ := hv k hk2
  have hbuf : ((bf, 8 * cp) : BitVec 64 × Nat) ∈ gPowBlocks d := by
    have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
    have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    rw [gPowBlocks_built h0.2]
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk2, Prod.ext ?_ ?_⟩
    · exact (congrArg (BitVec.ofNat 64) e1).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    · exact congrArg (8 * ·) e2
  refine ⟨bf, cp, ProverAsm.Bus.X64.UsizeAt.of_eq hc fun i hi ↦ hw (24 * k) i hi (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hp fun i hi ↦ hw (24 * k + 8) i hi (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq hl fun i hi ↦ hw (24 * k + 16) i hi (by omega),
    hle, hlive _ hbuf hlv, hks.1, fun i hi ↦ (hb _ hbuf hlv _ (inRange_offset ?_)).trans (hks.2 i hi)⟩
  rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, List.length_map, List.length_range] at hi
  show i < 8 * cp
  omega

/-- **`TABLES` is ready where the set is held.** -/
theorem gPowTables_held (hT : GPowTablesAt σ d) (h : CallImage proveImage σ tb off n unit R buf cap m)
    (hP : PoolReady σ T pool wp cell sc m.dmem) (hd : d = m.dmem) (hla : LiveApart σ d)
    (h' : ProverAsm.Runtime.Held (warmHold σ tb T pool wp sc d) σ' d') : GPowTablesAt σ' d' := by
  have hflat : ∀ i < 56, WarmFlat tb T sc (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl ⟨_, List.mem_map.mpr ⟨(gPowTablesLabel, 56), by simp [warmStatics], rfl⟩, inRange_offset hi⟩)
  have h56 : ∀ i < 56, d'.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi ↦ h'.same _ (.inr (.inl (hflat i hi)))
  have hlive : ∀ b ∈ gPowBlocks d, b ∈ σ.live → b ∈ σ'.live := fun b hb hl ↦
    (h'.hid b (mem_warm.mpr ⟨hl, .inr (.inr hb)⟩)).1
  have hbuf : ∀ b ∈ gPowBlocks d, b ∈ σ.live → ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q := fun b hb hl q hq ↦
    h'.same q (.inr (.inr ⟨b, hl, .inr (.inr hb), hq⟩))
  exact gPowTables_carry hT (fun i hi ho ↦ by
    subst hd
    have hm := (warmFlat_off h hP (hflat i hi)).1
    refine h'.own _ (.inr (.inl (hflat i hi))) (fun hh ↦ ?_) ho
    exact isNone_not_some (h'.hole _ (.inr (.inl (hflat i hi))) hh) hm) h56 hlive hbuf

/-- **The bytes of the warm set that are not the image's**: the workers' thread-local bytes and the hidden blocks. -/
def WarmOwn (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (d : DataMem) (q : BitVec 64) : Prop :=
  (∃ i < T, TlsByte sc i q) ∨ ∃ b ∈ σ.live, WarmBlock σ T pool wp sc d b ∧ InRange b.1 b.2 q

/-- **The warm set is off a call's objects**, but for the hole: the image is (`HeldApart`), and `hcall` says it of the
rest. -/
theorem warm_call (h : CallImage proveImage σ tb off n unit R buf cap m)
    (hcall : ∀ q, CallByte n unit R buf cap m q → ¬ WarmOwn σ T pool wp sc m.dmem q)
    (hq : (warmHold σ tb T pool wp sc m.dmem).F q) (hh : ¬ InHole q) : ¬ CallByte n unit R buf cap m q := by
  intro hc
  rcases hq with hq | (⟨r, hr, hq⟩ | ⟨r, hr, hq⟩ | hq | hq) | hq
  · exact hh hq
  · exact ((h.held.held r (List.mem_append_left _ hr)).2 q hq).2.2 hc
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact ((h.held.held (addrOf l.1, l.2)
      (List.mem_append_right _ (List.mem_map.mpr ⟨l, warmStatics_prove l hl, rfl⟩))).2 q hq).2.2 hc
  · exact ((h.held.cells (tb + addrOf inTaskDtpoffLabel, 1)
      (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), by decide +kernel, rfl⟩)).2 q hq).2.2 hc
  · exact hcall q hc (.inl hq)
  · exact hcall q hc (.inr hq)

/-- **The warm set is off the GOT slots.** -/
theorem warm_got (h : CallImage proveImage σ tb off n unit R buf cap m) (hP : PoolReady σ T pool wp cell sc m.dmem)
    (hg : GotSlots σ m.dmem) (hh : HoleUnmapped m.dmem) : ∀ l ∈ runtimeSyms, ∀ i < 8,
      ¬ (warmHold σ tb T pool wp sc m.dmem).F (gotAddr l + BitVec.ofNat 64 i) := by
  intro l hl i hi hq
  rcases hq with hq | (⟨r, hr, hq⟩ | ⟨r, hr, hq⟩ | hq | ⟨j, hj, hq | hq⟩) | ⟨b, hb, -, hq⟩
  · exact hole_isSome hh ((hg.1 l hl).1.1 i hi) hq
  · exact h.link.got r (List.mem_append_left _ hr) l hl i hi hq
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact h.link.got (addrOf w.1, w.2) (List.mem_append_right _ (List.mem_map.mpr ⟨w, warmStatics_prove w hw, rfl⟩))
      l hl i hi hq
  · exact h.held.cellsGot (tb + addrOf inTaskDtpoffLabel, 1)
      (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), by decide +kernel, rfl⟩) l hl i hi hq
  · exact (hP.2.1 j hj).1 l hl i hi hq
  · exact (hP.2.1 j hj).2 _ hq l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)
  · exact hg.2.1 b hb l hl i hi hq

/-! ## `start`'s static data are the image's -/

theorem fixed_mapped (h : CallImage proveImage σ tb off n unit R buf cap m) {r : BitVec 64 × Nat}
    (hr : r ∈ proveImage.fixed) : Mapped m.dmem r.1 r.2 := (h.held.held r (List.mem_append_left _ hr)).1

omit [Kraken.Labels] in
/-- The jump tables of `startRo`, with their sizes. -/
theorem startJumps : ∀ j ∈ [(ProverX64V3Clmul.Shim.hintsJtLabel, 64), (".LJTI18_0", 64), (".LJTI18_1", 64),
    (".LJTI12_0", 64), (ProverX64V3Clmul.Shim.DecodeOp.tableLabel, 24)] ++
      ProverX64V3Clmul.Shim.ProgramNew.jumpTables.map (fun t ↦ (t.1, 4 * t.2.length)),
    ∃ k ∈ proveImage.jumps, k.1 = j.1 ∧ 4 * k.2.length = j.2 := by decide +kernel

omit [Kraken.Labels] in
theorem startTables : ∀ t ∈ [(ProverX64V3Clmul.Shim.utf8WidthLabel, 256),
    (ProverX64V3Clmul.Shim.emptyGroupLabel, 16)] ++
      (ProverX64V3Clmul.Shim.rehashPools ++ ProverX64V3Clmul.Shim.insertPools ++
        ProverX64V3Clmul.Shim.decodeHintPools ++ ProverAsm.Statement.Bus.clmulRodata ++
        ProverAsm.Statement.Keccak.keccakFTables).map (fun t ↦ (t.1, t.2.length)),
    ∃ k ∈ proveImage.tables, k.1 = t.1 ∧ k.2.length = t.2 := by decide +kernel

/-- **The static data that `start` reads are data memory.** -/
theorem startStatics_mapped (h : CallImage proveImage σ tb off n unit R buf cap m) :
    ∀ r ∈ staticRegions, Mapped m.dmem r.1 r.2 := by
  have hj : ∀ {l : Label} {k : Nat}, (l, k) ∈ [(ProverX64V3Clmul.Shim.hintsJtLabel, 64), (".LJTI18_0", 64),
      (".LJTI18_1", 64), (".LJTI12_0", 64), (ProverX64V3Clmul.Shim.DecodeOp.tableLabel, 24)] ++
        ProverX64V3Clmul.Shim.ProgramNew.jumpTables.map (fun t ↦ (t.1, 4 * t.2.length)) →
      Mapped m.dmem (Kraken.label! l).toBitVec k := fun {l k} hm ↦ by
    obtain ⟨j, hj, e1, e2⟩ := startJumps _ hm
    have := fixed_mapped h (jump_fixed hj)
    rw [e2] at this
    have e1 : j.1 = l := e1
    subst e1
    exact this
  have ht : ∀ {l : Label} {k : Nat}, (l, k) ∈ [(ProverX64V3Clmul.Shim.utf8WidthLabel, 256),
      (ProverX64V3Clmul.Shim.emptyGroupLabel, 16)] ++
        (ProverX64V3Clmul.Shim.rehashPools ++ ProverX64V3Clmul.Shim.insertPools ++
          ProverX64V3Clmul.Shim.decodeHintPools ++ ProverAsm.Statement.Bus.clmulRodata ++
          ProverAsm.Statement.Keccak.keccakFTables).map (fun t ↦ (t.1, t.2.length)) →
      Mapped m.dmem (Kraken.label! l).toBitVec k := fun {l k} hm ↦ by
    obtain ⟨j, hj, e1, e2⟩ := startTables _ hm
    have := fixed_mapped h (table_fixed hj)
    rw [e2] at this
    have e1 : j.1 = l := e1
    subst e1
    exact this
  intro r hr
  unfold staticRegions ProverX64V3Clmul.Shim.startRo at hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hj (by simp)
            · exact hj (by simp)
            · exact hj (by simp)
            · exact hj (by simp)
            · exact hj (by simp)
            · exact ht (by simp)
            · -- The empty table: its relocated word and its other three words.
              have h1 := fixed_mapped h (slot_fixed (s := (ProverX64V3Clmul.Shim.emptyTableLabel, 0,
                ProverX64V3Clmul.Shim.emptyGroupLabel)) (by decide +kernel))
              have h2 := fixed_mapped h (part_fixed (p := (ProverX64V3Clmul.Shim.emptyTableLabel, 8,
                List.replicate 24 0)) (by decide +kernel))
              intro i hi
              dsimp only at hi h1 h2 ⊢
              by_cases h8 : i < 8
              · have := h1 i h8
                rwa [ProverAsm.Runtime.add_ofNat_add, Nat.zero_add] at this
              · have := h2 (i - 8) (by rw [List.length_replicate]; omega)
                rwa [ProverAsm.Runtime.add_ofNat_add, show 8 + (i - 8) = i by omega] at this
            · exact ht (by simp)
          · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hr
            exact hj (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht', rfl⟩))
        · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hr
          refine ht (List.mem_append_right _ (List.mem_map.mpr ⟨t, ?_, rfl⟩))
          exact List.mem_append_left _ (List.mem_append_left _ ht')
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact (h.held.held (addrOf gPowTablesLabel, 56) (List.mem_append_right _ (List.mem_map.mpr
            ⟨(gPowTablesLabel, 56), by decide +kernel, rfl⟩))).1
        · exact fixed_mapped h (slot_fixed (s := (ProverAsm.Statement.Build.X64.gPowInitVtableLabel, 32,
            ProverAsm.Statement.Build.X64.gPowInitLabel)) (by decide +kernel))
    · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hr
      refine ht (List.mem_append_right _ (List.mem_map.mpr ⟨t, ?_, rfl⟩))
      exact List.mem_append_left _ (List.mem_append_right _ ht')
  · obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hr
    exact ht (List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_append_right _ ht', rfl⟩))

end

/-! ## At Prove's entry -/

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop}
  {tb cell pool wp : BitVec 64} {off T : Nat} {sc : Scratches}

/-- **The premise of a warm call at Prove's entry**, beside `EntryHyp`: the image, the pool that an earlier call left,
the dispatcher in no task, the hole unmapped; no object of the call is in the pool's or the threads' memory; no
thread-local
byte of a worker is one that the image fixes; and (`threads`) the dispatcher's `IN_TASK` is in no other thread's
`SCRATCH`: the thread-local blocks of two threads are apart. -/
structure WarmStart (b : ProverX64V3Clmul.Shim.Ctx) (R : BitVec 64 → Prop) (tb : BitVec 64) (off T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) : Prop where
  image : CallImage proveImage b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0
  poolReady : PoolReady b.σ₀ T pool wp cell sc b.m0.dmem
  tbs : sc.tbs 0 = tb
  offEq : sc.off = off
  inTask : ProverAsm.Runtime.WordAt b.m0.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  hole : HoleUnmapped b.m0.dmem
  call : ∀ q, CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q → ¬ WarmOwn b.σ₀ T pool wp sc b.m0.dmem q
  cells : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImage.fixed q
  threads : ∀ i, 0 < i → i < T →
    ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes (tb + addrOf inTaskDtpoffLabel)

/-- **A warm state** `m₀`, the runtime at `σ₀`, from which the assembly holds the warm set: `WarmStart` without the
facts on the call's objects. `m₀` is Prove's entry (`WarmStart.base`), or a later state, after code that dispatched
(`WarmRestart.lean`). `n` to `cap` are the image's names for the call at `m₀`. -/
structure WarmBase (σ₀ : RtState) (m₀ : MachineData) (tb : BitVec 64) (off n unit : Nat) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) : Prop where
  image : CallImage proveImage σ₀ tb off n unit R buf cap m₀
  poolReady : PoolReady σ₀ T pool wp cell sc m₀.dmem
  tbs : sc.tbs 0 = tb
  offEq : sc.off = off
  inTask : ProverAsm.Runtime.WordAt m₀.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  hole : HoleUnmapped m₀.dmem
  cells : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImage.fixed q
  threads : ∀ i, 0 < i → i < T →
    ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes (tb + addrOf inTaskDtpoffLabel)

theorem WarmStart.base {b : ProverX64V3Clmul.Shim.Ctx} {R : BitVec 64 → Prop} {tb : BitVec 64} {off T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches} (W : WarmStart b R tb off T pool wp cell sc) :
    WarmBase b.σ₀ b.m0 tb off (frameSize + b.S) 1 R b.buf b.cap T pool wp cell sc :=
  ⟨W.image, W.poolReady, W.tbs, W.offEq, W.inTask, W.hole, W.cells, W.threads⟩

/-- What a warm call of Prove holds from its entry. -/
noncomputable abbrev WarmStart.set (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (T : Nat) (pool wp : BitVec 64)
    (sc : Scratches) : HoldSet := warmHold b.σ₀ tb T pool wp sc b.m0.dmem

omit [Host] in
/-- The bytes of a list of words that lie in `R`. -/
theorem words_area {d : DataMem} {a : BitVec 64} {ws : List Nat} (h : ProverAsm.Statement.WordsAt R d a ws) {i : Nat}
    (hi : i < 8 * ws.length) : R (a + BitVec.ofNat 64 i) ∧ (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have hl : i % 8 < (ProverAsm.Statement.leBytes 8 (ws[i / 8]'(by omega))).length := by
    simp only [ProverAsm.Statement.leBytes, List.length_map, List.length_range]
    omega
  have h1 := (h.2 (i / 8) (by omega)).2.2 (i % 8) hl
  have h2 := (h.2 (i / 8) (by omega)).2.1 (i % 8) hl
  rw [ProverAsm.Statement.at', ProverAsm.Statement.at', ProverAsm.Runtime.add_ofNat_add, Nat.div_add_mod] at h1
  rw [ProverAsm.Statement.at', ProverAsm.Runtime.add_ofNat_add, Nat.div_add_mod] at h2
  exact ⟨h1, by rw [h2]; rfl⟩

/-- **The warm set is held at Prove's entry.** The premise `hR`: the input's areas have no byte of the hole. -/
theorem WarmStart.hold (W : WarmStart b R tb off T pool wp cell sc) (he : EntryHyp b x R)
    (hR : ∀ p, R p → ¬ InHole p) : HoldEntry b (WarmStart.set b tb T pool wp sc) R where
  mem := rfl
  held := warmHold_held W.image he.rt.2.2.1 W.poolReady W.hole
  got := warm_got W.image W.poolReady he.rt.2.2.2.2.1 W.hole
  statics := startStatics_mapped W.image
  areas p hp _ := hR p hp
  objs := by
    have hw : ∀ i < 192, R (b.inp + BitVec.ofNat 64 i) ∧ (b.m0.dmem.get? (b.inp + BitVec.ofNat 64 i)).isSome := by
      intro i hi
      obtain ⟨-, -, -, A, pI, pH, pA, pNB, pNL, pS, pE, pV, -, hw, -⟩ := he.input
      refine words_area hw ?_
      have h6 : (ProverAsm.Statement.publicInputWords x.input).length = 6 := rfl
      simp only [List.length_append, List.length_cons, List.length_nil, h6]
      exact hi
    intro o ho i hi hq
    simp only [ProverX64V3Clmul.Shim.Ctx.callObjs, List.mem_cons, List.not_mem_nil, or_false] at ho
    have hc : ∀ q, (b.m0.dmem.get? q).isSome → (WarmStart.set b tb T pool wp sc).F q →
        ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q :=
      fun q hm hq ↦ warm_call W.image W.call hq (hole_isSome W.hole hm)
    rcases ho with rfl | rfl | rfl | rfl
    · have hb : rspOf b.m0 - BitVec.ofNat 64 (frameSize + b.S) = b.base - BitVec.ofNat 64 b.S := by
        rw [ProverX64V3Clmul.Shim.Ctx.base, BitVec.ofNat_add, BitVec.sub_sub]
      refine hc _ ?_ hq (.inr (.inr (.inr ?_)))
      · have := he.stack.2.2 i (by omega)
        rwa [hb] at this
      · rw [scratchRet, hb, Nat.add_comm frameSize]
        exact inRange_offset hi
    · exact hc _ (hw i hi).2 hq (.inl (hw i hi).1)
    · refine hc _ ?_ hq (.inr (.inl (inRange_offset hi)))
      by_cases h16 : i < 16
      · exact (words_area he.output.2.2.1 (i := i) (by simpa using h16)).2
      · have := he.output.2.2.2.1 (i - 16) (by dsimp only at hi; omega)
        rwa [ProverAsm.Statement.at', ProverAsm.Runtime.add_ofNat_add, show 16 + (i - 16) = i by omega] at this
    · have hcap : b.cap ≠ 0 := by
        intro h0
        dsimp only at hi
        omega
      have hm := (he.output.2.2.2.2 hcap).2.2.1 i (by rw [Nat.one_mul]; exact hi)
      exact hc _ hm hq (.inr (.inr (.inl (by rw [Nat.one_mul]; exact inRange_offset hi))))

/-- **A legal warm call gives `WarmStart`** (`WarmPre`, `ReturnsWarm.lean`). The premise `hmain`: the thread record of
the calling thread, which the pool's array names, is in none of the call's objects. `WarmPre` says it of the other
workers' records only. `hthr` is `WarmStart.threads`. -/
theorem WarmPre.start {Sr Sw : Nat} {M : BitVec 64 → Prop} {retAddr : Int64}
    (h : WarmPre proveImage Sr Sw (frameSize + b.S) 1 x R b.buf b.cap b.m0 retAddr b.rt b.σ₀ tb cell off M
      (.warm T pool wp sc))
    (hmain : 2 ≤ T → ProverAsm.Runtime.WordAt b.m0.dmem (onceAddr wp 0) 4 0 → ∀ q,
      InRange (threadOf b.m0.dmem wp 0) threadBytes q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hthr : ∀ i, 0 < i → i < T →
      ¬ InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes (tb + addrOf inTaskDtpoffLabel)) :
    WarmStart b R tb off T pool wp cell sc := by
  obtain ⟨h1, h2, h3⟩ := h.pool
  refine ⟨h.image, h3, h1, h2, h.ready.inTask, h.entry.2.2.2.2.2.2.2.2.2.2, fun q hc hw ↦ ?_,
    fun i hi q hq ⟨r, hr, hin⟩ ↦ ?_, hthr⟩
  · have hM : ∀ q, PoolSt.mem b.σ₀ b.m0.dmem (.warm T pool wp sc) q →
        ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q :=
      fun q hq hc ↦ h.apart q hc (h.poolMem q hq)
    have hcell : ∀ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → InRegions (sc.regions T) q :=
      fun i hi hq ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
    rcases hw with ⟨i, hi, hq | hq⟩ | ⟨a, ha, hw, hq⟩
    · exact hM q (.inr (.inl (hcell i hi hq))) hc
    · by_cases h0 : 0 < i
      · exact hM q (.inr (.inr (.inl ⟨i, h0, hi, hq⟩))) hc
      · obtain rfl : i = 0 := by omega
        rcases hq with hq | hq
        · refine h.apart q hc (h.ready.thread q (.inr (.inl ?_)))
          rw [h3.1.2.2.2.2.1]
          exact hq
        · exact absurd hq.1 (Nat.lt_irrefl 0)
    · rcases hw with ⟨hT, rfl | rfl | ⟨i, hi, ho, rfl⟩ | ⟨i, h0, hi, rfl⟩⟩ | ⟨i, hi, rfl⟩ | hw
      · exact hM q (.inl ⟨hT, .inl hq⟩) hc
      · exact hM q (.inl ⟨hT, .inr (.inl hq)⟩) hc
      · by_cases h0 : 0 < i
        · have hthr := (((h3.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2 ho)
          exact hM q (.inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl (hthr ▸ hq)⟩⟩))) hc
        · obtain rfl : i = 0 := by omega
          exact hmain hT ho q hq hc
      · exact hM q (.inr (.inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl hq⟩⟩))) hc
      · exact hM q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
          List.mem_cons_of_mem _ List.mem_cons_self⟩,
          hq⟩)) hc
      · exact h.apart q hc (h.ready.tablesMem q ⟨a, hw, hq⟩)
  · have hMq : M q := by
      rcases hq with hq | hq
      · exact h.poolMem q (.inr (.inl ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩))
      · by_cases h0 : 0 < i
        · exact h.poolMem q (.inr (.inr (.inl ⟨i, h0, hi, hq⟩)))
        · obtain rfl : i = 0 := by omega
          rcases hq with hq | hq
          · refine h.ready.thread q (.inr (.inl ?_))
            rw [h3.1.2.2.2.2.1]
            exact hq
          · exact absurd hq.1 (Nat.lt_irrefl 0)
    exact (h.safe q hMq).2.2 ⟨r, List.mem_append_left _ hr, hin⟩

end

end

#guard_axioms warmHold_held
#guard_axioms poolReady_held
#guard_axioms gPowTables_held
#guard_axioms WarmStart.hold
#guard_axioms WarmPre.start

end ProverAsm.Contract.Prove.EntryImage
