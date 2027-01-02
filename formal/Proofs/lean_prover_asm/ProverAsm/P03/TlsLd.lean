import ProverAsm.P03.Cert
import ProverAsm.P03.Model
import ProverAsm.P03.Stub
import ProverAsm.Runtime.X64.Spawn.TlsLdImage

/-!
# The linked test file for the route through `__tls_get_addr`, at the entry of a first call

The structure `TlsLdFacts` of `ProverAsm/Runtime/X64/Spawn/TlsLdImage.lean` names what a loaded instance must supply for one worker. `tlsLd_entry` proves
it **for the calling thread (worker 0) at the entry**, from `P03C`, the certificate and premises on the model's state alone.

- `module`, `moduleWord`: **of the file's header, and not of a thread-local module.** The linker removed each `tls_index`, and the layout puts their labels
  at the address 0, so the word there is the ELF magic. The number of the module that the loader gives is in no `tls_index` of this file.
- Nothing here is for another worker: at the entry of a first call the process has one thread. A worker's block comes from `pthread_create`.
-/

set_option maxRecDepth 100000

namespace ProverAsm.P03.Cert

open NativeRustc.ElfWitness NativeRustc.Binary.Elf64 NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce Wave.L

/-- The first eight bytes of an ELF file for this machine, as a number. -/
def elfWord : Nat := 0x00010102464c457f

theorem header_ok : partAt S.C 0 [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0] = true := by
  decide +kernel

theorem index_zero : (proveImageAll.tls.all fun l ↦ lk (labelKey l) == some 0) = true := by
  decide +kernel

theorem first_values : valuesK (staticWordK S.C S.ph lk proveImageAll) (cellWordK S.C S.ph lk 160 proveImageAll) proveImageAll = true := by
  decide +kernel

theorem first_statics : proveImageAll.statics.all (staticK S.C S.ph lk) = true := by
  decide +kernel

theorem first_cells : (proveImageAll.locals.all fun s ↦ (cellWordK S.C S.ph lk 160 proveImageAll s.1 0 s.2).isSome) = true := by
  decide +kernel

/-- **The file's first values are those that a first call asks.** The thread's block has 160 bytes. -/
theorem first_ok : ProverAsm.Runtime.X64.firstOk file (layoutAddr (specOf fs ts) (layOf fs ts) Xs) 160 proveImageAll = true := by
  rw [show layoutAddr (specOf fs ts) (layOf fs ts) Xs = adrOf lk from funext _root_.Cert.address]
  exact firstOk_of_fast file_tab file_phdrs first_values first_statics first_cells

/-- The slots of two imports are apart, by their addresses. -/
noncomputable def slotPair (l l' : Kraken.Label) : Bool :=
  match lk (labelKey (gotLabel l)), lk (labelKey (gotLabel l')) with
  | some a, some b => (Nat.ble (a + 8) b || Nat.ble (b + 8) a) && Nat.ble (a + 8) (2 ^ 63) && Nat.ble (b + 8) (2 ^ 63)
  | _, _ => false

theorem slots_apart : runtimeSyms.Pairwise fun l l' ↦ slotPair l l' = true := by
  decide +kernel

theorem scratch_at : ∃ off, lk (labelKey scratchDtpoffLabel) = some off ∧ (off + 160) % 2 ^ 64 + scratchCellBytes ≤ 160 := by
  refine ⟨(lk (labelKey scratchDtpoffLabel)).getD 0, ?_, ?_⟩ <;> decide +kernel

theorem stub_only : Xs.filter P02CertSrc.hasCode = [Code.stubSec] := by
  kernel_rfl

/-- **The stub of `__tls_get_addr` jumps through its slot**, in each host of the certified layout. -/
theorem plt {lib : List (FlatSec Instr ConstExpr)} {Lb Rf tp} (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
    PltJmp "__tls_get_addr" := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
  have hs : Code.stubSec ∈ Xs := (List.mem_filter.mp (stub_only ▸ List.mem_singleton_self Code.stubSec)).1
  obtain ⟨k, hP, -⟩ := X64ElfLayout.structuralOkExt_addrOf hX
    (List.mem_append_right ((layOf fs ts).rawSections (specOf fs ts)) (List.mem_append_left lib hs))
  exact pltJmp_of_placed (k := k) hP

/-- **The stub of `__tls_get_addr` is one step**, in each host of the certified layout: the stub is placed, and from a state at its label whose GOT slot holds `v`, one step reads only the slot's 8 bytes, writes
nothing, and goes to `v` (`plt_step`). -/
theorem plt_one_step {lib : List (FlatSec Instr ConstExpr)} {Lb Rf tp} (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
    ∀ {m : MachineData} {v : Nat}, ProverAsm.Runtime.WordAt m.dmem (gotAddr "__tls_get_addr") 8 v →
      NativeRustcX64.Sym.step1Acc (fun q ↦ InRange (gotAddr "__tls_get_addr") 8 q) (fun _ ↦ False) Host.exe ⟨m, Kraken.label! "__tls_get_addr@PLT"⟩
        fun st ↦ st = ⟨m, Int64.ofBitVec (BitVec.ofNat 64 v)⟩ := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
  have hs : Code.stubSec ∈ Xs := (List.mem_filter.mp (stub_only ▸ List.mem_singleton_self Code.stubSec)).1
  obtain ⟨k, hP, -⟩ := X64ElfLayout.structuralOkExt_addrOf hX
    (List.mem_append_right ((layOf fs ts).rawSections (specOf fs ts)) (List.mem_append_left lib hs))
  exact fun {_ _} hw ↦ plt_step (k := k) hP hw

/-- **`TlsLdFacts` for the calling thread at the entry `m`.** `module` and `moduleWord` are of the ELF magic. Premises beside `P03C`: the model's library is at the bound
addresses (`LibAt`), the model's memory is the process's (`ModelOf`, and no address more than it has mapped), and, of the runtime's state `σ`, where it has
the thread's block, that it owns none of the image's slots and cells and has no live block over a slot. -/
theorem tlsLd_entry {lib : List (FlatSec Instr ConstExpr)} {Lb Rf tp} (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true) {e : Entry} {run : EntryRun}
    {site size top S' : Nat} (h : P03C e file fs ts Xs lib hX run site 160 size top) {m : MachineData} {σ : RtState} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
    let tb := run.fsBase - BitVec.ofNat 64 run.image.base
    LibAt run → ModelOf file (staticsAt (layoutAddr (specOf fs ts) (layOf fs ts) Xs) proveImageAll)
        (cellsIn (layoutAddr (specOf fs ts) (layOf fs ts) Xs) 160 proveImageAll) (loaderNames.map gotAddr) (BitVec.ofNat 64 run.image.base)
        (run.fsBase - BitVec.ofNat 64 160) run.fsBase run.initial.state.data.dmem m.dmem →
      (∀ q, (m.dmem.get? q).isSome → ∃ v ∈ run.initial.maps, v.contains (q + BitVec.ofNat 64 run.image.base).toNat) →
      top + S' ≤ (rspOf m).toNat → (rspOf m).toNat + 8 ≤ 2 ^ 64 → 160 ≤ size →
      σ.tls 0 = tb → (∀ l ∈ runtimeSyms, ∀ i < 8, ¬ σ.own (gotAddr l + BitVec.ofNat 64 i)) → (∀ b ∈ σ.live, GotApart b.1 b.2) →
      (∀ off, ScratchDtpoff off → ∀ q, InRange (scratchCell tb off) scratchCellBytes q → ¬ σ.own q) →
      ∃ off, ScratchDtpoff off ∧ TlsLdFacts proveImageAll σ 0 off elfWord S' m := by
  let : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
  intro tb N M hm h1 h2 hsz ht ho hl hsc
  have hadr' := own_host (Lb := Lb) (Rf := Rf) (tp := tp) hX
  have hadr : ∀ l a, lk (labelKey l) = some a → addrOf l = BitVec.ofNat 64 a := fun l a h ↦
    addr_ofNat hadr' ((_root_.Cert.address l).trans h)
  obtain ⟨hL, -, hB, htb, hne, -, -⟩ := loaded_model (parse_file rfl) h N M
  obtain ⟨off, o1, o2⟩ := scratch_at
  have o1' : layoutAddr (specOf fs ts) (layOf fs ts) Xs scratchDtpoffLabel = some off := (_root_.Cert.address _).trans o1
  have hoff : ScratchDtpoff off := (hadr _ _ o1).symm
  refine ⟨off, hoff, by decide, fun l hl' ↦ ?_, ht ▸ hne, gotSlots_of_loaded h N M ho hl ?_, plt hX, errnoSlot_of_loaded h N M h1 h2, ?_, hole_of_loaded h hm⟩
  · have := wordAt_bytes (bytesAt_of_file (hL file (parse_file rfl)) (partAt_eq file_tab header_ok))
    rw [hadr l 0 (beq_iff_eq.mp (List.all_eq_true.mp index_zero l hl'))]
    exact this
  · refine slots_apart.imp fun {l l'} h ↦ ?_
    unfold slotPair at h
    split at h
    · next a b ha hb' =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
      have ea : gotAddr l = BitVec.ofNat 64 a := hadr _ _ ha
      have eb : gotAddr l' = BitVec.ofNat 64 b := hadr _ _ hb'
      unfold Apart
      rw [ea, eb, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · cases h
  · rw [ht]
    refine ⟨scratchEmpty, scratch_of_loaded h first_ok o1' M ?_, fun h ↦ absurd h (by decide), fun q hq ↦ ?_⟩
    · have hv : tlsOff (layoutAddr (specOf fs ts) (layOf fs ts) Xs) 160 scratchDtpoffLabel = some ((off + 160) % 2 ^ 64) := by
        unfold tlsOff
        rw [o1']
        rfl
      have := cell_nat hadr' htb hB hv (by omega : (off + 160) % 2 ^ 64 + scratchCellBytes ≤ size)
      have hf' := hB.fits
      unfold scratchCell NoWrap
      rw [show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from hoff, this]
      omega
    · rcases hq with hq | hq
      · exact hsc off hoff q hq
      · exact absurd hq (Nat.not_lt_zero _)

#guard_axioms first_ok
#guard_axioms plt
#guard_axioms tlsLd_entry

end ProverAsm.P03.Cert
