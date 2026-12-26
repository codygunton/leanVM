module

public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Heavy
public import ProverAsm.Runtime.Bytes

/-!
# The `tls_index`es at an entry, from `LoaderTls`

`LoaderTls` says that the offset word of each `tls_index` in `tlsIndexSyms` is `0`. With `ImageSafe`, which keeps the 16
bytes mapped and says that they do not wrap around, the `tls_index` is in place (`LoaderTls.index_at`), as the contracts
of the thread-local accesses, of the setups and of a dispatch ask it: `IN_TASK`'s, `WORKER_ID`'s, `SCRATCH`'s, `KEYS`',
`SPAWN_HOOKS`' and `CURRENT`'s. The premise holds again in memory that keeps these bytes (`LoaderTls.of_agree`).
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 ProverAsm.Runtime

public section

variable [Kraken.Labels] {m m' : MachineData} {σ : RtState} {l : Label}

/-- A `tls_index` that the pinned assembly names is one of the image's regions. -/
theorem tlsIndex_region (hl : l ∈ tlsIndexSyms) : (addrOf l, 16) ∈ imageRegions := by
  have h : (addrOf l, 16) ∈ tlsIndexRegions (tlsIndexSyms.map addrOf) :=
    List.mem_map.mpr ⟨addrOf l, List.mem_map.mpr ⟨l, hl, rfl⟩, rfl⟩
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

/-- **Each `tls_index` is in place**: 16 bytes of data memory that do not wrap around, the offset word `0`. -/
theorem LoaderTls.index_at (h : LoaderTls m) (hI : ImageSafe σ m.dmem) (hl : l ∈ tlsIndexSyms) :
    TlsIndexAt m.dmem (addrOf l) :=
  have hr := hI.1 _ (tlsIndex_region hl)
  ⟨hr.1, hr.2.1, h.1 l hl⟩

/-- `LoaderTls` in memory that agrees on the `tls_index`es' bytes: at a return, and at a next call. -/
theorem LoaderTls.of_agree (h : LoaderTls m) (hag : ∀ l ∈ tlsIndexSyms, ∀ i < 16,
    m'.dmem.get? (addrOf l + BitVec.ofNat 64 i) = m.dmem.get? (addrOf l + BitVec.ofNat 64 i)) : LoaderTls m' :=
  ⟨fun l hl ↦ ProverAsm.Runtime.WordAt.of_agree (h.1 l hl) fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag l hl (8 + i) (by omega), h.2⟩

end

end ProverAsm.Statement.X64

#guard_axioms ProverAsm.Statement.X64.LoaderTls.index_at
#guard_axioms ProverAsm.Statement.X64.LoaderTls.of_agree
