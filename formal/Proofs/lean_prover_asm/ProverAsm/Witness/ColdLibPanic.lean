module

public import ProverAsm.Runtime.LibcWitness.NoReturn
public import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverAsm.Witness.Place.Entry
import ProverAsm.Witness.PlaceCells
import ProverAsm.Heavy
public meta import ProverAsm.Runtime.LibcWitness.NoReturn
public meta import ProverAsm.Runtime.X64.Hrk.Calls
public meta import ProverAsm.Witness.ColdLib
public meta import ProverAsm.Witness.Place.Rests
public meta import ProverAsm.Witness.SeqHost

/-!
# The model host with a `panic_fmt` that is `ud2` (x86-64)

`host2` (`Witness/ColdLib.lean`) has no code at `core::panicking::panic_fmt`, so nothing can be said of a run that comes there. `host3` is that host with `ud2` at this label after the library.
Each function and each data window is as on `host2`: `placed3`, `windows3`, `hostFacts3`. `cLib3`: the C library's contracts for the model runtime.
-/

namespace ProverAsm.Witness.ColdLib

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime.Hrk (panicFmtLabel)
open ProverAsm.Witness ProverAsm.Witness.CallHost ProverAsm.Witness.Place ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Entry ProverAsm.Witness.Place.Rests
open ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost ProverAsm.Witness.CallLabels ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells

@[expose] public section

/-- The library with `panic_fmt`. -/
def lib3 : Program := lib2 ++ panicCode

end

public section

theorem lib3_size : bytes lib3 ≤ 2 ^ 20 := by heavy_decide

private theorem panic_rest : Nat.mod (ownOf panicFmtLabel) M ∉ allRests := by heavy_decide

private theorem panic_lib : labelKey panicFmtLabel ∉ (progLabels lib2).map labelKey := by heavy_decide

private theorem panic_data : labelKey panicFmtLabel ∉ callLabels.map labelKey := by heavy_decide

private theorem panic_labels : progLabels panicCode = [panicFmtLabel] := rfl

private theorem lib3_labels {l : Label} (h : l ∈ progLabels lib3) : l ∈ progLabels lib2 ∨ l = panicFmtLabel := by
  unfold lib3 at h
  rw [progLabels_append, panic_labels] at h
  exact (List.mem_append.mp h).imp_right fun h ↦ List.mem_singleton.mp h

private theorem nodup3 : (progLabels lib3).Nodup := by
  unfold lib3
  rw [progLabels_append, panic_labels]
  refine List.pairwise_append.mpr ⟨nodup2, List.pairwise_singleton _ _, fun a ha b hb e ↦ ?_⟩
  rw [e, List.mem_singleton.mp hb] at ha
  exact panic_lib (List.mem_map_of_mem ha)

private theorem code3 (l : Label) (hl : l ∈ progLabels lib3) : ownOf l ∉ codes.flatMap (·.own) := by
  rcases lib3_labels hl with h | h
  · exact code2 l h
  · rw [h]
    exact fun hm ↦ panic_rest (own_rests hm)

private theorem off3 (l : Label) (hl : l ∈ progLabels lib3) : l ∉ callLabels := by
  rcases lib3_labels hl with h | h
  · exact off2 l h
  · rw [h]
    exact fun hm ↦ panic_data (List.mem_map_of_mem hm)

/-- **The labels of the host are different**, and no function has a label of the library. -/
theorem labels3 : LibOk codes callLabels lib3 := ⟨labels_ok.own, labels_ok.data, nodup3, code3, off3⟩

/-- The host. -/
@[expose, instance_reducible]
def host3 : Host := libHost codes callLabels lib3 (Nat.le_trans (joined_bytes codes) size_ok) few_ok lib3_size

/-- **Each pinned function is placed.** -/
theorem placed3 {f : Fn} (hf : f ∈ functions) : ∃ k, @NativeRustcX64.Placed host3 f.code k :=
  lib_fn _ _ _ labels3 (List.mem_append_right _ hf)

theorem lib3_part {F : List Directive} {j : Nat} (hj : F.IsInfixAt lib3 j) : ∃ k, @NativeRustcX64.Placed host3 F k :=
  ⟨_, lib_part _ _ _ labels3 hj⟩

/-- **`panic_fmt` is `ud2`.** -/
theorem panic3 : ∃ k, @NativeRustcX64.Placed host3 panicCode k := lib3_part (infix_right (self_infix _))

attribute [local instance high] host3
attribute [local instance high] instLabelsOfHost

/-- **Each label of the image has its window.** -/
theorem windows3 : CallWindows := fun _ hl ↦ lib_data _ _ _ labels3 hl

theorem cells3 {l : Label} {k : Nat} (h : (l, k) ∈ cellsAt) : addrOf l = BitVec.ofNat 64 k :=
  lib_cell (cells := Place.Cells.fns) (rest := functions) _ _ _ labels3 (by decide +kernel) h

private theorem in3 {l : Label} (h : l ∈ progLabels lib2) : l ∈ progLabels lib3 := by
  unfold lib3
  rw [progLabels_append]
  exact List.mem_append_left _ h

theorem near3 {l : Label} (h : l ∈ progLabels (joined functions) ∨ l ∈ progLabels lib3) : (addrOf l).toNat < 2 ^ 31 := by
  refine lib_near _ _ _ labels3 labels_len ?_
  rw [progLabels_append]
  refine h.elim (fun h ↦ List.mem_append_left _ (labels_code ?_)) fun h ↦ List.mem_append_right _ h
  unfold codes
  rw [joined_append, progLabels_append]
  exact List.mem_append_right _ h

/-- **The host has all addresses that the entry needs.** -/
theorem hostFacts3 : EntryProve.HostFacts slotOf (startOf cellsAt) where
  data l hl := (windows3 l (prove_mem hl)).trans (congrArg _ (idx_prove hl))
  few := prove_few
  slot l hl := ⟨cells3 (slots_in l hl).1, (slots_in l hl).2⟩
  slots := slots_total
  cell c hc := ⟨cells3 (locals_in.1 c hc), locals_low c hc⟩
  cells := locals_in.2
  near j hj l hl := by
    obtain ⟨l', hl', e⟩ := List.mem_map.mp (targets_all j hj l hl)
    obtain rfl := labelKey_inj e
    exact near3 ((List.mem_append.mp hl').imp (targets_in l') fun h ↦ in3 (stubs2_in l' h))
  cxa h := by
    have h1 := lib_after (Nat.le_trans (joined_bytes codes) size_ok) few_ok lib3_size labels3 (in3 cxa2_in)
    rw [show addrOf "__cxa_thread_atexit_impl" = 0 from h] at h1
    exact absurd h1 (by decide)

/-- **`__tls_get_addr`'s contract and its PLT entry**, for the model runtime. -/
theorem tls3 (B S : Nat) : TlsGetAddrSpec (wrt B) S (BitVec.ofNat 64 tlsBase) ∧ PltJmp "__tls_get_addr" := by
  obtain ⟨_, h1⟩ := lib3_part (F := libcOf libNames) (infix_left (infix_left (infix_left (self_infix _))))
  obtain ⟨_, h2⟩ := lib3_part (F := Common.Memcpy.code) (infix_left (infix_left (infix_right (self_infix _))))
  obtain ⟨_, h3⟩ := lib3_part (F := Common.Memset.code) (infix_left (infix_right (infix_left (self_infix _))))
  have h := cContracts (B := B) (S := S) h1 lib_flags h2 h3
  exact ⟨h.tls, h.plt⟩

end

#guard_axioms labels3
#guard_axioms hostFacts3
#guard_axioms tls3

end ProverAsm.Witness.ColdLib
