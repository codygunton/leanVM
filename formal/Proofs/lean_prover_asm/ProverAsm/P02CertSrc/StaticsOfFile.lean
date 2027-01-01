module

public import ProverAsm.P02CertSrc.LinkedFile
public import ProverAsm.P02CertSrc.ListsOfFile
public import ProverAsm.Runtime.X64.Eprint.Calls
public import ProverAsm.Contract.Prove.InTaskOff
import ProverAsm.Runtime.X64.ProverLayout
import ProverAsm.Heavy

/-!
# Two premises on static addresses, for the linked file

- `LinkedFileFacts.staticsGot`, `LinkedFileFacts.staticsGot_lib`: the certificate gives `StaticsGot` (the statics that a dispatch uses are off the runtime's GOT slots), on the file's own host and on the one with the C library.
- `writerImage_of_test`: `WriterImage` (the words and the constant that the writer of a message on `stderr` reads) from the test `writerOk` on the addresses of four labels. The kernel runs the test on the
  certificate's addresses (`Cert.writer_ok`).

Both speak of the addresses in the file, not of a process.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Runtime.Eprint (adapterVtable writeZeroLabel writerWords WriterImage)
open ProverAsm.Transcript.X64Tier.Grind (StaticsGot)

public section

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs lib : List (FlatSec Instr ConstExpr)} {k top : Nat}

/-- **`StaticsGot` on the linked file's host.** -/
theorem LinkedFileFacts.staticsGot (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) {Lb Rf tp} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    StaticsGot :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
  (proverLayout_facts hX F.layout.2.1).2.2.1.link.staticsGot proveImageAll_statics

/-- **The same on the host with the C library.** -/
theorem LinkedFileFacts.staticsGot_lib (F : LinkedFileFacts bs fs ts Xs k top) (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true) {Lb Rf tp} :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
    StaticsGot :=
  letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX Lb Rf tp
  (proverLayout_facts hX F.layout_lib).2.2.1.link.staticsGot proveImageAll_statics

/-- The label `l` has an address, and the `n` bytes from there do not wrap around. -/
@[expose] def endsOk (adr : Label → Option Nat) (l : Label) (n : Nat) : Bool := (adr l).any fun a ↦ Nat.ble (a + n) (2 ^ 64)

/-- **The test of the writer's addresses**: its vtable, std's table and the two GOT slots do not wrap around, and the constant is at a multiple of `4` and not at `0`. -/
@[expose] def writerOk (adr : Label → Option Nat) : Bool :=
  endsOk adr adapterVtable 48 && endsOk adr hrkOsTable 24 && endsOk adr (gotLabel "write") 8 && endsOk adr (gotLabel "__errno_location") 8 &&
    (adr writeZeroLabel).any fun a ↦ Nat.blt 0 a && Nat.beq (a % 4) 0

/-- **`WriterImage` from the test**, on each host that has the labels at the addresses `adr`. -/
theorem writerImage_of_test [Kraken.Labels] {adr : Label → Option Nat} (hadr : ∀ l a, adr l = some a → (addrOf l).toNat = a) (h : writerOk adr = true) :
    WriterImage := by
  simp only [writerOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have ends : ∀ {l : Label} {n : Nat}, endsOk adr l n = true → (addrOf l).toNat + n ≤ 2 ^ 64 := fun {l n} h ↦ by
    obtain ⟨a, ha, h⟩ := any_some h
    rw [hadr l a ha]
    exact Nat.le_of_ble_eq_true h
  have at_ : ∀ {l : Label} {n o : Nat}, endsOk adr l n = true → o + 8 ≤ n → NoWrap (addrOf l + BitVec.ofNat 64 o) 8 := fun {l n o} h ho ↦ by
    have := ends h
    unfold NoWrap
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨a, ha, h5⟩ := any_some h5
  obtain ⟨h0, hm⟩ := Bool.and_eq_true_iff.mp h5
  have h0 := Nat.blt_eq.mp h0
  have e := hadr _ a ha
  refine ⟨fun w hw ↦ ?_, by rw [e]; exact Nat.eq_of_beq_eq_true hm, fun hz ↦ ?_⟩
  · simp only [writerWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact at_ h1 (by decide)
    · exact at_ h1 (by decide)
    · exact at_ h1 (by decide)
    · exact ends h3
    · exact ends h4
    · exact at_ h2 (by decide)
  · rw [hz] at e
    exact absurd e (by simpa using Nat.ne_of_lt h0)

end

end ProverAsm.P02CertSrc

#guard_axioms ProverAsm.P02CertSrc.LinkedFileFacts.staticsGot
#guard_axioms ProverAsm.P02CertSrc.LinkedFileFacts.staticsGot_lib
#guard_axioms ProverAsm.P02CertSrc.writerImage_of_test
