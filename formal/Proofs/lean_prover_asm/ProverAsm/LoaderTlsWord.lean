module

public import Bridge.ProverAsm.StatementX64.Prove
public import ProverAsm.Placement

/-!
# `IN_TASK`'s `tls_index` at an entry, from `LoaderTls`

`LoaderTls`'s first clause speaks of the program's thread-local accesses: wherever `tlsPair ld` sits in the
host's program, `ld`'s `tls_index` is in place. A placed function whose code holds the pair gives it for its
label (`LoaderTls.of_placed`), and `whir_fold_lsb` holds `IN_TASK`'s (`LoaderTls.inTask`, from `AllPlaced`): its
16 bytes data memory, not wrapping around, its offset word `0`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Statement ProverAsm.Statement.X64

public section

/-- **The `tls_index` of an access a placed function holds** is in place. -/
theorem LoaderTls.of_placed [Host] {m : MachineData} (h : LoaderTls m) {F : Program} {k : Nat}
    (hk : Placed F k) {j : Nat} {ld : Label} (hj : (F.drop j).take 2 = tlsPair ld) :
    TlsIndexAt m.dmem (Kraken.label! ld).toBitVec := by
  refine h.1 (k + j) ld ?_
  have hlen : ((F.drop j).take 2).length = 2 := by rw [hj]; rfl
  rw [List.length_take, List.length_drop] at hlen
  obtain ⟨t, ht⟩ := hk.1
  rw [← List.drop_drop, ← ht, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega), hj]

private theorem foldLsb_pair : ∃ j < 80,
    (ProverX64V3Clmul.Whir.WhirFoldLsb.code.drop j).take 2 = tlsPair inTaskTlsIndexLabel := by
  decide +kernel

/-- **`IN_TASK`'s `tls_index` is in place** at a state that meets `LoaderTls`, on a host that places the
ingested functions. -/
theorem LoaderTls.inTask [Host] {m : MachineData} (h : LoaderTls m) (hP : AllPlaced) :
    TlsIndexAt m.dmem (Kraken.label! inTaskTlsIndexLabel).toBitVec := by
  obtain ⟨k, hk⟩ := ProverAsm.Placement.Whir.placed_of_WhirFoldLsb hP
  obtain ⟨j, -, hj⟩ := foldLsb_pair
  exact h.of_placed hk hj

/-- Its offset word is `0` (`EntryRoOpen.tlsWord` asks it). -/
theorem LoaderTls.inTask_word [Host] {m : MachineData} (h : LoaderTls m) (hP : AllPlaced) :
    WordAt m.dmem ((Kraken.label! inTaskTlsIndexLabel).toBitVec + 8#64) 8 0 :=
  (h.inTask hP).2.2

end

end ProverAsm.Runtime
