module

public import ProverAsm.Contract.Prove.ColdPool
public import ProverAsm.Contract.Prove.WarmStart
import ProverAsm.Contract.Prove.ImageAll
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-!
# The start of the build in a process with no pool

`ColdAt` is the state at 118 where `POOL` is not set up. Here it gives what `WarmStartAt (some n)` asks of the pool,
with `n` threads
detected and one worker, the dispatcher: its block of thread-local storage at `tb`, its scratch `line` (`coldScratch`).
The addresses of the pool and of its workers are free, since no pool exists.

- `ColdAt.noPool`: `PoolAtStart (some n)`;
- `ColdAt.placed`: `PoolPlaced`, from the buffers of `TABLES`, which are live and off `line`;
- `scratchPre_cold`, `blocksOffPool_one`, `ColdAt.tls_fixed`: the regions of the caller and of the image.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64 (InRegions Scratches RegionsApart ScratchPre)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)

@[expose] public section

/-- The dispatcher's scratch alone. -/
def coldScratch (tb : BitVec 64) (off : Nat) (line : BitVec 64 × Nat) : Scratches := ⟨fun _ ↦ tb, off, fun _ ↦ line⟩

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {σ : RtState} {tb pool wp q : BitVec 64} {off n : Nat} {line : BitVec 64 × Nat}
    {m : MachineData}

/-- **With no pool the start is `PoolAtStart (some n)`.** -/
theorem ColdAt.noPool (h : ColdAt proveImage rt σ tb off line m) (hl : ImageLink proveImage tb)
    (ht : TopologyAt n m.dmem) :
    PoolAtStart (some n) σ 1 pool wp (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line) m.dmem := by
  have hw : Obj.at tb (.cell (workerIdDtpoffLabel, 8)) ∈ imageRegions proveImage tb :=
      Obj.region (setupObj_in setup_sub_prove worker_obj)
  have hs : Obj.at tb (.cell (scratchDtpoffLabel, scratchCellBytes)) ∈ imageRegions proveImage tb :=
    Obj.region (setupObj_in setup_sub_prove scratch_obj)
  have hp : Mapped m.dmem (addrOf poolLabel) 16 := (h.image _ (Obj.region (setupObj_in setup_sub_prove pool_obj))).1
  refine ⟨rfl, ht, h.worker, h.scratch, rfl, hl.noWrap hw, fun i hi ↦ hp i (Nat.lt_of_lt_of_le hi (by decide)), h.panic,
      fun i hi ↦ ⟨?_, fun q hq ↦ ?_⟩⟩
  · show GotApart (scratchCell tb off) scratchCellBytes
    rw [scratchCell_obj h.loader.scratch]
    exact hl.got hs
  · rcases hq with hq | ⟨h0, -⟩
    · exact (hl.got hw).at_byte hq
    · exact absurd h0 (by omega)

/-- What a dispatch and the threads use, with one worker: an object of the image, none of them the dispatcher's scratch
or `TABLES`. -/
theorem shared_one (h : Shared σ 1 pool wp (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line) m.dmem q) :
    ∃ o ∈ setupObjs, o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧ InRange (o.at tb).1 (o.at tb).2 q := by
  have n2 : ¬ 2 ≤ 1 := by decide
  rcases h with (hq | hq | hq | hq | hq) | ⟨i, hi, hq | hq⟩ | hq
  · exact absurd hq.1 n2
  · exact ⟨_, topology_obj, by decide, Nat.lt_of_lt_of_le hq (show topoBytes ≤ 24 by decide)⟩
  · exact ⟨_, pool_obj, by decide, Nat.lt_of_lt_of_le hq (show poolStaticBytes ≤ 16 by decide)⟩
  · exact ⟨_, worker_obj, by decide, hq⟩
  · exact ⟨_, panic_obj, by decide, hq⟩
  · exact absurd hq.1 n2
  · exact ⟨_, worker_obj, by decide, hq⟩
  · exact absurd hq.1 n2

omit [Kraken.Labels] in
/-- A byte of the dispatcher's scratch. -/
theorem region_one (hq : InRegions ((coldScratch tb off line).regions 1) q) :
    InRange (scratchCell tb off) scratchCellBytes q ∨ InRange (lineBlock line).1 (lineBlock line).2 q := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨i, -, hr⟩ := List.mem_flatMap.1 hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact .inl hin
  · obtain rfl := List.mem_singleton.1 hr
    exact .inr hin

/-- **No byte of an object of the image is in the dispatcher's scratch**, but its cell's own. -/
theorem ColdAt.obj_off (h : ColdAt proveImage rt σ tb off line m) (hl : ImageLink proveImage tb) {o : Obj}
    (ho : o.In proveImage)
    (hne : o ≠ .cell (scratchDtpoffLabel, scratchCellBytes)) (hq : InRange (o.at tb).1 (o.at tb).2 q) :
    ¬ InRegions ((coldScratch tb off line).regions 1) q := fun hx ↦ by
  rcases region_one hx with hx | hx
  · rw [scratchCell_obj h.loader.scratch] at hx
    exact obj_disjoint hl ho (setupObj_in setup_sub_prove scratch_obj) hne hq hx
  · have h0 : 0 < line.2 := Nat.pos_of_ne_zero fun h0 ↦ by simp [InRange, lineBlock, h0] at hx
    exact ((h.image _ (Obj.region ho)).2 q hq).2 _ ((h.scratch 0 Nat.one_pos).2.1 h0) hx

/-- **`PoolPlaced` with no pool.** `hg`, `hline`: the buffers of `TABLES` are live, and off the dispatcher's line. -/
theorem ColdAt.placed (h : ColdAt proveImage rt σ tb off line m) (hl : ImageLink proveImage tb) (hg : ∀ b ∈ gPowBlocks
    m.dmem, b ∈ σ.live)
    (hline : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ InRegions (gPowBlocks m.dmem) q) :
    PoolPlaced σ 1 pool wp (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line) m.dmem where
  scratch q hq := by
    obtain ⟨o, ho, hne, hin⟩ := shared_one hq
    exact h.obj_off hl (setupObj_in setup_sub_prove ho) hne hin
  starts hT := absurd hT (by decide)
  tables i hi q hq hx := by
    have ht : (Obj.static (gPowTablesLabel, 56)).In proveImage := by decide +kernel
    rcases hq with hq | hq | ⟨h0, -⟩
    · have hq : InRange (scratchCell tb off) scratchCellBytes q := hq
      rw [scratchCell_obj h.loader.scratch] at hq
      exact obj_disjoint hl (setupObj_in setup_sub_prove scratch_obj) ht nofun hq hx
    · exact obj_disjoint hl (setupObj_in setup_sub_prove worker_obj) ht nofun hq hx
    · omega
  buffers q hq := by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨o, ho, -, hin⟩ := shared_one hx
      obtain ⟨b, hb, hin'⟩ := hq
      exact ((h.image _ (Obj.region (setupObj_in setup_sub_prove ho))).2 q hin).2 b (hg b hb) hin'
    · rcases region_one hx with hx | hx
      · rw [scratchCell_obj h.loader.scratch] at hx
        obtain ⟨b, hb, hin'⟩ := hq
        exact ((h.image _ (Obj.region (setupObj_in setup_sub_prove scratch_obj))).2 q hx).2 b (hg b hb) hin'
      · exact hline q hx hq

/-- **No byte of the dispatcher's thread-local storage is one that the image fixes.** -/
theorem ColdAt.tls_fixed (h : ColdAt proveImage rt σ tb off line m) (hl : ImageLink proveImageAll tb) :
    ∀ i < 1, ∀ q, TlsByte (coldScratch tb off line) i q → ¬ InRegions proveImageAll.fixed q :=
        fun i hi q hq ⟨r, hr, hin⟩ ↦ by
  rcases hq with hq | hq | ⟨h0, -⟩
  · have hq : InRange (scratchCell tb off) scratchCellBytes q := hq
    rw [scratchCell_obj h.loader.scratch] at hq
    exact obj_fixed hl (setupObj_in setup_sub_proveAll scratch_obj) hr hin hq
  · exact obj_fixed hl (setupObj_in setup_sub_proveAll worker_obj) hr hin hq
  · omega

omit [Kraken.Labels] in
/-- The caller's regions `rs` off the dispatcher's cell and line. -/
theorem scratchPre_cold {rs : List (BitVec 64 × Nat)} (h : RegionsApart [(scratchCell tb off, scratchCellBytes),
    lineBlock line] rs) :
    ScratchPre 1 (coldScratch tb off line) rs := fun q hq ↦
  h q ((region_one hq).elim (fun hx ↦ ⟨_, List.mem_cons_self, hx⟩) fun hx ↦
      ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hx⟩)

/-- With one worker the pool has no memory. -/
theorem blocksOffPool_one {tbs : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)} : BlocksOffPool σ pool wp 1 tbs m.dmem
    rs := fun _ _ _ _ hx ↦
  hx.elim (fun hx ↦ absurd hx.1 (by decide)) fun hx ↦ absurd hx.1 (by decide)

end

end

#guard_axioms ColdAt.noPool
#guard_axioms ColdAt.placed

end ProverAsm.Contract.Prove.EntryImage
