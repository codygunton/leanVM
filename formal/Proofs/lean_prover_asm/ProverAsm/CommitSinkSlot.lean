module

public import ProverAsm.Commit.X64.Keep.EntrySource
public import ProverAsm.CommitImage
public import ProverAsm.Heavy

/-!
# The sink's `call` slot is apart from what `absorb` reads

`CommitEntry.sinkSlot` (`Contract/Commit/CommitEntry.lean`): the word at `40` of the sink's vtable, through which the
jobs call the sink, is apart from each of `absorb`'s tables, the round constants among them, and from the `call_mut`
slot of the vtable that `OnceLock::initialize` hands to `Once::call`.

`sinkSlot_apart` derives it from the loaded image: a read-only table and a relocated one are in sections of their own
(`ImageSafe`), and two relocated tables of different labels are apart (`RelroApart`). `ImageSafe` is a premise of the
end statements. `RelroApart` is not: a checked layout gives it (`relroApart_of_layout`), so it is a hypothesis here.
`commitEntry_of_image` puts it in `CommitEntry`: the entry facts from the call's objects and the loaded image.
-/

namespace ProverAsm.Statement.X64

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Statement

public section

/-- The sink's vtable is one of `CommitPre`'s, all of 48 bytes. -/
private theorem sink_mem : (Commit.X64.commitSinkVtableLabel, 48) ∈ commitVts := by
  decide +kernel

private theorem sink_ne_claim : Commit.X64.commitSinkVtableLabel ≠ Commit.X64.claimOnceVtableLabel := by
  decide +kernel

/-- `absorb`'s tables are the image's read-only tables, none empty. -/
theorem absorbTables_mem {t : Label × List UInt8} (h : t ∈ Commit.X64.absorbTables) :
    t ∈ proverRodata ∧ 0 < t.2.length := by
  have hpos : ∀ t ∈ Commit.X64.absorbTables, 0 < t.2.length := by decide +kernel
  refine ⟨?_, hpos t h⟩
  by_cases hl : t.1 = Keccak.rcLabel
  · have hrc : ∀ t ∈ Commit.X64.absorbTables, t.1 = Keccak.rcLabel → t = (Keccak.rcLabel, Keccak.rcBytes) := by
      decide +kernel
    rw [hrc t h hl]
    exact rcTable_mem
  · exact commitTables_mem (List.mem_append_right _ (List.mem_filter.mpr ⟨h, by simpa using hl⟩))

variable [Kraken.Labels] {σ : RtState} {d : DataMem}

omit [Kraken.Labels] in
/-- A word inside a range is apart from what the range is apart from. -/
private theorem word_apart {a x : BitVec 64} {n o k : Nat} (hnw : NoWrap a n) (ho : o + 8 ≤ n) (h : Apart a n x k) :
    Apart (a + BitVec.ofNat 64 o) 8 x k := by
  unfold NoWrap at hnw
  have e : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := NativeRustcX64.Sym.toNat_add_ofNat a o (by omega)
  unfold Apart at h ⊢
  omega

/-- **The word that holds the sink's `call` is apart from the read-only data `absorb` reads**, which is
`CommitEntry.sinkSlot`. -/
theorem sinkSlot_apart (hS : ImageSafe σ d) (hR : RelroApart) :
    ∀ t ∈ tableRegions Commit.X64.absorbTables ++ [Commit.X64.claimOnceSlot],
      Apart (addrOf Commit.X64.commitSinkVtableLabel + BitVec.ofNat 64 vtableCall) 8 t.1 t.2 := by
  have relroNw : ∀ {u : Label × List RelroItem}, u ∈ proverRelro → NoWrap (addrOf u.1) (relroBytes u) := fun hu ↦ by
    refine (hS.1 (_, _) ?_).2.1
    unfold imageRegions
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
      ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) hu))
  obtain ⟨u, hu, hul, hun⟩ := relro_of_has (List.all_eq_true.mp vts_check _ sink_mem)
  have hnw := relroNw hu
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · -- a table of `absorb`'s
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hs, h0⟩ := absorbTables_mem hs
    have h := table_relro_apart hS hs h0 hu (by rw [hun]; decide)
    rw [hul, hun] at h hnw
    exact word_apart hnw (by decide) (Or.symm h)
  · -- the `call_mut` slot
    obtain rfl := List.mem_singleton.mp ht
    obtain ⟨c, hc, hcl, hcn⟩ := relro_of_has claim_check
    have hcnw := relroNw hc
    have h := hR u hu c hc (by rw [hul, hcl]; exact sink_ne_claim)
    rw [hul, hun, hcl, hcn] at h
    rw [hul, hun] at hnw
    rw [hcl, hcn] at hcnw
    exact Or.symm (word_apart (o := 32) hcnw (by decide) (Or.symm (word_apart hnw (by decide) h)))

/-- **`commit_keeping`'s entry facts** (`CommitEntry`) at `prove_execution`'s site: `commitEntry_of_sources`, with the
sink's `call` slot from the loaded image. -/
theorem commitEntry_of_image {rt : Runtime} {S T : Nat} {pool wp cell : BitVec 64} {sc : Commit.X64.Scratches}
    {msg : List LeanVM.Parameters.K} {m : MachineData}
    (h : Commit.X64.CommitPre rt S σ T pool wp cell sc Commit.X64.proveCommitLoc msg m) {n : Nat}
    (hb : (Commit.X64.proveCommitLoc.msg m, n) ∈ σ.live) (hn : 8 * msg.length ≤ n)
    (hj : ProverAsm.Commit.X64.Keep.TableSource ProverAsm.Contract.Commit.TransformJobs.gatheredJt
      cell S σ T pool wp sc m)
    (hS : ImageSafe σ d) (hR : RelroApart) :
    ProverAsm.Contract.Commit.CommitEntry Commit.X64.proveCommitLoc ProverAsm.Contract.Commit.TransformJobs.gatheredJt
      cell S σ T pool wp sc msg m :=
  ProverAsm.Commit.X64.Keep.commitEntry_of_sources h hb hn hj (sinkSlot_apart hS hR)

#guard_axioms sinkSlot_apart
#guard_axioms commitEntry_of_image

end

end ProverAsm.Statement.X64
