module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverAsm.Statement.Runtime.Setup
public import Bridge.ProverAsm.Statement.Runtime.Tls
public import ProverAsm.Contract.Prove.ImageLists
public import ProverAsm.Contract.Prove.ReadySharedPart
public import ProverAsm.Contract.Prove.ReadyStateDef
public import ProverX64V3Clmul.Hints.Contract
public import ProverAsm.Heavy

/-!
# Part of `HoldShared` (x86-64)

Declarations of `ProverAsm.Contract.Prove.HoldShared`:
`ready_listed`, `stat_image`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverX64V3Clmul.Hints (tableLabel tableBytes)

@[expose] public section

section
variable [Kraken.Labels] {tb q : BitVec 64}

omit [Kraken.Labels] in
theorem ready_listed : (∀ l ∈ readyStatics, l ∈ proveImage.statics) ∧ (∀ l ∈ startStatics, l ∈ proveImage.statics) ∧
    (statxStateLabel, 1) ∈ proveImage.statics ∧ (hrkOsFunctions, 8) ∈ proveImage.statics ∧
      (tableLabel, tableBytes) ∈ proveImage.statics ∧ (keysDtpoffLabel, 24) ∈ proveImage.locals ∧
        (spawnHooksDtpoffLabel, 16) ∈ proveImage.locals := by decide +kernel

/-- **The statics of the shared memory are the image's.** -/
theorem stat_image (h : StatByte tb q) : InRegions (proveImage.writable ++ proveImage.cells tb) q := by
  obtain ⟨l1, l2, l3, l4, -, l6, l7⟩ := ready_listed
  have st : ∀ {l : Label × Nat}, l ∈ proveImage.statics → InRange (addrOf l.1) l.2 q →
      InRegions (proveImage.writable ++ proveImage.cells tb) q := fun hl hx ↦
    ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨_, hl, rfl⟩), hx⟩
  have lc : ∀ {l : Label × Nat}, l ∈ proveImage.locals → InRange (tb + addrOf l.1) l.2 q →
      InRegions (proveImage.writable ++ proveImage.cells tb) q := fun hl hx ↦
    ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨_, hl, rfl⟩), hx⟩
  have rd : ∀ {l : Label × Nat}, l ∈ readyStatics → InRange (addrOf l.1) l.2 q →
      InRegions (proveImage.writable ++ proveImage.cells tb) q := fun hl ↦ st (l1 _ hl)
  rcases h with ⟨l, hl, hx⟩ | ⟨l, hl, hx⟩ | ⟨r, hr, hx⟩ | ⟨r, hr, hx⟩
  · exact rd hl hx
  · exact st (l2 l hl) hx
  · simp only [topoStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rd (l := (envLockLabel, 12)) (by simp [readyStatics]) hx
    · exact st l3 hx
    · exact lc l6 hx
    · exact st l4 hx
    · exact rd (l := (hrkDevice, 8)) (by simp [readyStatics]) hx
    · exact rd (l := (hrkAvail, 1)) (by simp [readyStatics]) hx
    · exact rd (l := (hrkInsecure, 1)) (by simp [readyStatics]) hx
  · rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact rd (l := (spawnMinLabel, 8)) (by simp [readyStatics]) hx
      · exact rd (l := (minStackDlsymLabel, 8)) (by simp [readyStatics]) hx
      · exact rd (l := (envLockLabel, 12)) (by simp [readyStatics]) hx
      · exact lc l7 hx
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
      exact st (l2 l hl) hx

end

end

end ProverAsm.Contract.Prove.EntryImage
