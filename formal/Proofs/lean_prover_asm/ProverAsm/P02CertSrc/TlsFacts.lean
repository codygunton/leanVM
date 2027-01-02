module

public import ProverAsm.P02CertSrc.TlsOld
public import ProverAsm.P02CertSrc.P02Fixed
import ProverAsm.Heavy

/-!
# The thread-local clauses of `P02`, from the certificate

`tls_of_facts` is `h_tls` (`LinkedTlsLayout`) and `scratch_of_facts` is `h_scratch` (`linkedScratchOff`) of `P02Fixed`, in main's host. Each takes the one fact that no test of the file can give: that each of the nine `@DTPOFF` labels of the
thread-locals (and the one of `SCRATCH`) has an address in the layout, which a kernel test on the literals shows (`Cert.tls_labels`).

What is proved: the old checker's segment (read from the bytes) is the one the certificate's `tlsBlock` found; each symbol of the nine is the one symbol of that name in `.symtab`, read by bytes; and its label's address is its thread-pointer
offset, `a` modulo `2 ^ 64`, which is what the host's `label?` returns (`Int64.ofNat a`).
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Statement.X64 ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)} {k top : Nat} {f : File}

/-- The offset `t` and the address `a`, equal modulo `2 ^ 64`, are the same `Int64`. -/
theorem int64_ofInt_of_mod {t : Int} {a : Nat} (h : a % 2 ^ 64 = (t % (2 ^ 64 : Int)).toNat) : Int64.ofInt t = Int64.ofNat a := by
  apply Int64.toBitVec_inj.mp
  have e : (Int64.ofNat a).toBitVec = BitVec.ofNat 64 a := rfl
  rw [Int64.toBitVec_ofInt, e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  simpa using h.symm

theorem mem_secLabels_of_layoutAddr {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)} {l : Label} {a : Nat}
    (h : layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some a) : l ∈ secLabels ((layOf fs ts).rawSectionsExt (specOf fs ts) Xs) := by
  obtain ⟨⟨s, hs, j, hj, -⟩, -⟩ := layoutAddr_at h
  refine List.mem_flatMap.mpr ⟨s, hs, ?_⟩
  exact List.mem_filterMap.mpr ⟨.label l, List.mem_of_getElem? hj, rfl⟩

/-- **A thread-local of the layout.** -/
theorem tls_label (F : LinkedFileFacts bs fs ts Xs k top) {sym : String} (hsym : sym ≠ "") {a : Nat}
    (h : layoutAddr (specOf fs ts) (layOf fs ts) Xs (sym ++ "@DTPOFF") = some a) :
    ∃ va memsz al v, OldElf.x64TlsSegment bs = some (va, memsz, al) ∧ (al ≤ 1 ∨ va % al = 0) ∧ OldElf.x64TlsSymValue bs sym = some v ∧
      a < 2 ^ 64 ∧ a % 2 ^ 64 = ((OldElf.x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat := by
  obtain ⟨f, hf, -⟩ := F.parse
  obtain ⟨a', ha', -, hb⟩ := F.bound hf (mem_secLabels_of_layoutAddr h)
  obtain rfl : a' = a := Option.some.inj (ha'.symm.trans h)
  have ht : isTls (sym ++ "@DTPOFF") = true := endsWith_iff.mpr ⟨sym, rfl⟩
  unfold NameBinding at hb
  simp only [ht, ite_true] at hb
  obtain ⟨va, memsz, al, v, h1, h2, h3, h4⟩ := tls_sym hf (parse_named hf).1 hsym hb
  exact ⟨va, memsz, al, v, h1, h2, h3, (layoutAddr_at h).2, h4⟩

theorem tlsSyms_ne : ∀ ld ∈ OldElf.tlsIndexSyms, OldElf.tlsSymOf ld ≠ "" := by decide +kernel

/-- **`h_tls`**: the file's one thread-local segment, and each of the nine thread-locals at its offset from the thread pointer. `hl`: each `@DTPOFF` label of the nine is in the layout (`Cert.tls_labels`). -/
theorem tls_of_facts (F : LinkedFileFacts bs fs ts Xs k top) {Lb Rf tp} (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true)
    (hl : ∀ ld ∈ OldElf.tlsIndexSyms, (layoutAddr (specOf fs ts) (layOf fs ts) Xs (OldElf.dtpoffLabelOf ld)).isSome = true) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    OldElf.LinkedTlsLayout bs := by
  obtain ⟨f, hf, -⟩ := F.parse
  obtain ⟨va, memsz, al, hseg, hal, -⟩ := seg_of_block hf (F.block f hf)
  refine ⟨va, memsz, al, hseg, hal, fun ld hld ↦ ?_⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hl ld hld)
  obtain ⟨va', memsz', al', v, h1, -, h3, h4, h5⟩ := tls_label F (tlsSyms_ne ld hld) (a := a) ha
  have hh := Option.some.inj (h1.symm.trans hseg)
  simp only [Prod.mk.injEq] at hh
  obtain ⟨rfl, rfl, rfl⟩ := hh
  refine ⟨v, h3, ?_⟩
  rw [label_of_layout hX _ _ ha]
  exact congrArg some (int64_ofInt_of_mod h5).symm

/-- **`h_scratch`**: `SCRATCH`'s offset from the thread pointer, of the file and of the host. -/
theorem scratch_of_facts (F : LinkedFileFacts bs fs ts Xs k top) {Lb Rf tp} (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true)
    (hl : (layoutAddr (specOf fs ts) (layOf fs ts) Xs ProverAsm.Runtime.scratchDtpoffLabel).isSome = true) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    OldElf.linkedScratchOff bs = some Frozen.hostScratchOff := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hl
  have e : ProverAsm.Runtime.scratchDtpoffLabel = ProverAsm.Runtime.scratchLabel ++ "@DTPOFF" := by decide
  have ne : ProverAsm.Runtime.scratchLabel ≠ "" := by decide
  rw [e] at ha
  obtain ⟨va, memsz, al, v, h1, -, h3, h4, h5⟩ := tls_label F ne ha
  have hv : OldElf.linkedScratchOff bs = some (((OldElf.x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat) := by
    unfold OldElf.linkedScratchOff
    rw [h1, h3]
    rfl
  rw [hv]
  unfold Frozen.hostScratchOff addrOf
  rw [e, Kraken.Labels.label!_of_label? (label_of_layout hX _ _ ha)]
  show _ = some (a % 2 ^ 64)
  rw [h5]

end

end ProverAsm.P02CertSrc
