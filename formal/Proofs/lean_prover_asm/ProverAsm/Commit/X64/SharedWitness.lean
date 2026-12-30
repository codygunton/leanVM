module

public import ProverAsm.Commit.X64.RegionsRoTables
public import XmssAsm.Witness.Mem
import ProverAsm.Heavy

/-! CHECK ONLY: `CommitPre`'s clause at the addresses of `wave0.elf` (sha256 f5710578a8ca...; `layout.json`), where 10 pairs of `commitTables` share all their bytes.

The labels are those of the clause: the 32 tables, the 7 vtables, the round constants and the GOT slots. `__tls_get_addr` has no slot in the file; here its slot is at 0x1000. The
message, the frame and the stack are places of this check, not of a run. -/

namespace ProverAsm.Statement.Commit.X64.Shared

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit

@[expose] public section

/-- The addresses in the file. -/
def fileAddrs : List (Label × Int64) :=
  [(".LCPI615_0", 0x1785c0), (".LCPI615_1", 0x1785e0), (".LCPI615_2", 0x178600), (".LCPI615_3", 0x178620), (".LCPI615_4", 0x178640),
    (".LCPI615_5", 0x178660), (".LCPI615_6", 0x178680), (".LCPI615_7", 0x1786a0), (".LCPI615_8", 0x1786c0), (".LCPI615_9", 0x1786e0),
    (".LCPI615_10", 0x178700), (".LCPI615_11", 0x178720), (".LCPI615_12", 0x1779e0), (".LCPI615_13", 0x1777a0), (".LCPI615_14", 0x1777d0),
    (".LCPI615_15", 0x1772f0), (".LCPI615_16", 0x177830), (".LCPI615_17", 0x1778d8), (".LCPI615_18", 0x177880), (".LCPI615_19", 0x1777c8),
    (".LCPI638_0", 0x1779e0), (".LCPI638_1", 0x1777d0), (".LCPI638_2", 0x177830), (".LCPI638_3", 0x1778d8), (".LCPI638_4", 0x177880),
    (".LCPI638_5", 0x1777c8), (".LCPI635_0", 0x178120), (".LCPI636_0", 0x178120), (".LCPI637_0", 0x178120), (".LCPI747_0", 0x1772f0),
    (".Lanon.8452a034753561ef8dfe2924a1481160.106", 0x177978), (".Lanon.8452a034753561ef8dfe2924a1481160.188", 0x1a2810),
    (".Lanon.8452a034753561ef8dfe2924a1481160.21", 0x1a1b40), (".Lanon.8452a034753561ef8dfe2924a1481160.28", 0x1a1c90),
    (".Lanon.8452a034753561ef8dfe2924a1481160.29", 0x1a1cc0), (".Lanon.8452a034753561ef8dfe2924a1481160.35", 0x1a1de0),
    (".Lanon.8452a034753561ef8dfe2924a1481160.33", 0x1a1d80), (".Lanon.8452a034753561ef8dfe2924a1481160.34", 0x1a1db0),
    (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.142", 0x1815a8), (frobeniusLabel, 0x17ed30), (gotLabel "malloc", 0x1a5e60), (gotLabel "calloc", 0x1a5f88),
    (gotLabel "realloc", 0x1a5fd0), (gotLabel "posix_memalign", 0x1a5e28), (gotLabel "free", 0x1a5ea0), (gotLabel "memcpy", 0x1a5ff0),
    (gotLabel "memmove", 0x1a5f50), (gotLabel "memset", 0x1a5e08), (gotLabel "bcmp", 0x1a5f20), (gotLabel "syscall", 0x1a5ee8),
    (gotLabel "log10", 0x1a5df0), (gotLabel "__cxa_thread_atexit_impl", 0x1a5ec0), (gotLabel "__tls_get_addr", 0x1000)]

/-- The labels of the file. -/
@[instance_reducible] def fileLabels : Kraken.Labels where label? l := some ((fileAddrs.lookup l).getD 0)

attribute [local instance] fileLabels

/-- A state with RSP at 0x20010000, and the bytes of the shared shuffle table. -/
def st : MachineData :=
  { regs := { rsp := 0x20010000 }, dmem := XmssAsm.Witness.storeBytes {} 0x178120 layersShuffleBytes }

/-- A runtime that owns nothing. -/
def rts : RtState := ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The message, the results at their slots of the frame, the vtables and the round constants. -/
def rw0 : List (BitVec 64 × Nat) :=
  [(0x30000000, 1024), (0x20010A80, 32), (0x20010AE8, nttBytes), (0x20010AA0, codewordBytes), (0x20010B40, 8), (0x20010B18, cutTreeBytes)] ++
    vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]

/-- The regions as numbers. -/
abbrev Num (r r' : BitVec 64 × Nat) : Prop := r.1.toNat + r.2 ≤ r'.1.toNat ∨ r'.1.toNat + r'.2 ≤ r.1.toNat

/-- A region that does not wrap, is off the stack's 4096 bytes and the return address, and is off the GOT slots. -/
abbrev Item (r : BitVec 64 × Nat) : Prop :=
  r.1.toNat + r.2 ≤ 2 ^ 64 ∧ Num r (0x2000F000, 4104) ∧ ∀ l ∈ runtimeSyms, (gotAddr l).toNat + 8 ≤ 2 ^ 64 ∧ Num r (gotAddr l, 8)

theorem item {r : BitVec 64 × Nat} (h : Item r) : OffStack st 4096 r.1 r.2 ∧ (∀ i < r.2, ¬ rts.own (off r.1 i)) ∧ GotApart r.1 r.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨h1, h2⟩, fun _ _ h ↦ h, fun l hl i hi hin ↦ ?_⟩
  obtain ⟨h4, h5⟩ := h3 l hl
  unfold InRange at hin
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at hin
  have := r.1.isLt
  have := (gotAddr l).isLt
  dsimp only [Num] at h5
  omega

/-- **The proposed clause of `CommitPre` holds at the file's addresses.** -/
theorem commit_ro : RegionsRo rts st 4096 rw0 (tableRegions commitTables) :=
  ⟨⟨fun r hr ↦ item ((show ∀ r ∈ rw0, Item r by decide +kernel) r hr), show rw0.Pairwise Num by decide +kernel⟩,
    fun t ht ↦ item ((show ∀ t ∈ tableRegions commitTables, Item t by decide +kernel) t ht), show ∀ t ∈ tableRegions commitTables, ∀ r ∈ rw0, Num t r by decide +kernel⟩

/-- **The present clause fails there**, for each list of other regions. -/
theorem commit_not {A B : List (BitVec 64 × Nat)} : ¬ Regions rts st 4096 (A ++ tableRegions commitTables ++ B) := fun h ↦
  (show ¬ (tableRegions commitTables).Pairwise Num by decide +kernel) (regions_iff_ro.mp h).2

/-- **The three shuffle tables hold their bytes there, in one memory.** -/
theorem shuffle_tables : TablesAt st 4096 [(".LCPI635_0", layersShuffleBytes), (".LCPI636_0", layersShuffleBytes), (".LCPI637_0", layersShuffleBytes)] := by
  have hb : BytesAt st.dmem 0x178120 layersShuffleBytes := XmssAsm.Witness.holdsAt_storeBytes _ _ _ (by decide +kernel)
  have ht : ∀ l ∈ [".LCPI635_0", ".LCPI636_0", ".LCPI637_0"], TableAt st 4096 (l, layersShuffleBytes) := fun l hl ↦ by
    have ha : (Kraken.label! l).toBitVec = 0x178120 := (show ∀ l ∈ [".LCPI635_0", ".LCPI636_0", ".LCPI637_0"], (Kraken.label! l).toBitVec = 0x178120 by decide +kernel) l hl
    refine ⟨⟨by rw [ha]; exact hb, (show ∀ l ∈ [".LCPI635_0", ".LCPI636_0", ".LCPI637_0"], (Kraken.label! l).toBitVec.toNat % tableAlign l = 0 by decide +kernel) l hl⟩, fun i hi ↦ ?_, ?_⟩
    · rw [ha, hb i hi]
      rfl
    · rw [ha]
      exact show (0x178120 + 32 ≤ 2 ^ 64) ∧ (0x178120 + 32 ≤ 0x2000F000 ∨ 0x2000F000 + 4104 ≤ 0x178120) by decide
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ht _ (by simp)

/-- **A writable region over the shared table is refused.** -/
theorem writable_refused {B : List (BitVec 64 × Nat)} : ¬ RegionsRo rts st 4096 ((0x178130, 8) :: B) (tableRegions commitTables) := fun h ↦
  h.not_shared List.mem_cons_self (List.mem_map.mpr ⟨(".LCPI636_0", layersShuffleBytes), by simp [commitTables, transformTables, runLayersTables], rfl⟩)
    (show InRange 0x178130 8 0x178130 by unfold InRange; decide +kernel) (show ((0x178130 : BitVec 64) - (Kraken.label! ".LCPI636_0").toBitVec).toNat < layersShuffleBytes.length by decide +kernel)

/-- **Two writable regions with a common byte are refused.** -/
theorem writables_refused {B ts : List (BitVec 64 × Nat)} : ¬ RegionsRo rts st 4096 ((0x30000000, 16) :: (0x30000008, 16) :: B) ts := fun h ↦
  h.not_shared_rw (.cons_cons _ (.cons_cons _ (List.nil_sublist _))) (show InRange 0x30000000 16 0x30000008 by unfold InRange; decide +kernel) (by unfold InRange; decide +kernel)

end

end ProverAsm.Statement.Commit.X64.Shared

#guard_axioms ProverAsm.Statement.Commit.X64.Shared.commit_ro
#guard_axioms ProverAsm.Statement.Commit.X64.Shared.commit_not
#guard_axioms ProverAsm.Statement.Commit.X64.Shared.shuffle_tables
#guard_axioms ProverAsm.Statement.Commit.X64.Shared.writable_refused
#guard_axioms ProverAsm.Statement.Commit.X64.Shared.writables_refused
