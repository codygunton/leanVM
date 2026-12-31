module

public import ProverAsm.P02CertSrc.GapAddr
public import ProverAsm.P02CertSrc.NamesPart
public import ProverAsm.Runtime.X64.LoadedStops
import ProverAsm.Heavy

/-!
# The library in its gap

The prover's code calls 62 functions of the C library, through slots that the loader fills. A process puts the library's sections at addresses that differ from run to run; the model has them at the
loader's addresses less the load address of the image. `LibAddrs imps wk E lib` is the premise that holds the recording: `E` has one entry for each import (its address, or `none` for a weak name without
a function), and `lib` is a list of sections that has each name at its entry's address, in the gap `[libLo, libHi)` above the image's pages, apart from one another. **The code of the sections is free**: nothing is said
of what the library's functions do.

- `gap_of_addrs`: the layout with the library in its gap is structurally right (`structuralOkExt`).
- `import_addr`: in the host of that layout, each import is at its entry's address.

The prover's side is two tests on the certificate's trees (`hS`: each section of the prover's part ends below the gap or starts above it; `hnew`: no import is a label of the prover's part).
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime.X64 ProverAsm.Runtime

@[expose] public section

/-- The end of the image's pages: the library lies above it. -/
def libLo : Nat := 0x1A7000

/-- The thread-locals' offsets are empty sections just below `2 ^ 64`: the library lies below. -/
def libHi : Nat := 2 ^ 64 - 4096

/-- The most directives of the library's sections. -/
def libRoom : Nat := 16384

/-- A section of the prover's part ends at `libLo` or below, or starts at `libHi` or above. -/
def secOut (e : Nat × Nat × Nat) : Bool := Nat.ble e.2.2 libLo || Nat.ble libHi (e.1 / shift)

/-- The label with this number is no label of the tree. -/
def newK (A : KTree) (k : Nat) : Bool := (A.get k).isNone

/-- **`E` is the loader's list, and `lib` has it.** -/
structure LibNamed (imps wk : List Kraken.Label) (E : List (Kraken.Label × Option Nat)) (lib : List (FlatSec Instr ConstExpr)) : Prop where
  /-- Each import has exactly one entry, and no other name has one. -/
  once : (E.map (·.1)).Perm imps
  /-- The name is a label of `lib` at this address. -/
  here : ∀ l a, (l, some a) ∈ E → (labelKey l, a) ∈ codeTab lib
  /-- Only a weak name can have no function. -/
  weak : ∀ l, (l, none) ∈ E → l ∈ wk ∧ l ∉ secLabels lib

/-- **The premise on the library, from a recording**: the loader's list `E`, and sections `lib` for it, by facts on names, places and sizes. -/
structure LibAddrs (imps wk : List Kraken.Label) (E : List (Kraken.Label × Option Nat)) (lib : List (FlatSec Instr ConstExpr)) : Prop extends
    LibNamed imps wk E lib where
  /-- No label twice; each is an import. -/
  distinct : (secLabels lib).Nodup
  known : ∀ l ∈ secLabels lib, l ∈ imps
  /-- No other label is at the address of `abort` or of `_Unwind_Resume`. -/
  alone : ∀ s ∈ importedStops, ∀ a, (s, some a) ∈ E → ∀ e ∈ codeTab lib, e.2 = a → e.1 = labelKey s
  /-- Each section has bytes, off the image's pages; no two meet. -/
  place : ∀ s ∈ lib, 0 < s.byteLen ∧ libLo ≤ s.vaddr ∧ s.vaddr + s.byteLen < libHi
  apart : lib.Pairwise fun s t ↦ s.vaddr + s.byteLen ≤ t.vaddr ∨ t.vaddr + t.byteLen ≤ s.vaddr
  /-- The sections' own numbers agree. -/
  own : ∀ s ∈ lib, ownOk s = true
  size : dirCount lib ≤ libRoom

variable {imps wk : List Kraken.Label} {E : List (Kraken.Label × Option Nat)} {lib : List (FlatSec Instr ConstExpr)}

private theorem new_entry {A : KTree} (hnew : imps.all (fun l ↦ newK A (labelKey l)) = true) (h : LibAddrs imps wk E lib) {e : Nat × Nat}
    (he : e ∈ codeTab lib) : A.get e.1 = none := by
  obtain ⟨⟨l, hl, e1⟩, -⟩ := codeTab_entry h.own he
  have := List.all_eq_true.mp hnew l (h.known l hl)
  unfold newK at this
  rw [e1]
  exact Option.isNone_iff_eq_none.mp this

theorem LibAddrs.nodup_keys (h : LibAddrs imps wk E lib) : ((codeTab lib).map (·.1)).Nodup := by
  obtain ⟨S', A', hf⟩ := structFast_exists h.own (Nat.le_trans h.size (by decide)) h.distinct (fun s hs ↦ (h.place s hs).1) h.apart
  unfold structFast at hf
  exact isTab_nodup (Bool.and_eq_true_iff.mp hf).2

variable {fs : List FnAt} {ts : List TabAt} {X : List (FlatSec Instr ConstExpr)} {S A : KTree} {i j n : Nat}

/-- **The layout with the library in its gap is structurally right.** -/
theorem gap_of_addrs (hP : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n) (hl : lastOk S A i j n = true)
    (hS : S.entries.all secOut = true) (hnew : imps.all (fun l ↦ newK A (labelKey l)) = true) (hn : n + libRoom ≤ shift)
    (h : LibAddrs imps wk E lib) : (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ lib) = true := by
  obtain ⟨S', A', hf⟩ := structFast_exists h.own (Nat.le_trans h.size (by decide)) h.distinct (fun s hs ↦ (h.place s hs).1) h.apart
  refine structural_gap hP hl (S' := S') (A' := A') (lo := libLo) (hi := libHi) ?_
  unfold gapOk
  rw [hf, show Nat.ble (n + dirCount lib) shift = true from Nat.ble_eq.mpr (Nat.le_trans (Nat.add_le_add_left h.size _) hn),
    show S.entries.all (fun e ↦ Nat.ble e.2.2 libLo || Nat.ble libHi (e.1 / shift)) = true from hS]
  rw [List.all_eq_true.mpr fun s hs ↦ ?_, List.all_eq_true.mpr fun e he ↦ ?_]
  · rfl
  · exact Option.isNone_iff_eq_none.mpr (new_entry hnew h he)
  · have hp := h.place s hs
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
    omega

/-- **In the host of that layout, each import is at its entry's address.** -/
theorem import_addr (hP : Part S A (fs.map fnSec ++ (ts.map tabSec ++ X)) 0 i 0 j n)
    (hnew : imps.all (fun l ↦ newK A (labelKey l)) = true) (h : LibAddrs imps wk E lib)
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ lib) = true) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX
    ∀ l a, (l, some a) ∈ E → (ProverAsm.Runtime.addrOf l).toNat = a := by
  intro l a hm
  have hc := h.here l a hm
  have hr := raw_gap (fs := fs) (ts := ts) (X := X) (Y := lib)
  have hs : ∀ e ∈ codeTab lib, e.2 < 2 ^ 64 := fun e he ↦ by
    obtain ⟨-, s, hs, -, h2⟩ := codeTab_entry h.own he
    have := h.place s hs
    have : (2 : Nat) ^ 64 > libHi := by unfold libHi; omega
    omega
  exact gap_addr hX hr hP.labels (fun e he ↦ new_entry hnew h he) h.nodup_keys hc (hs _ hc)

/-- **What the library's addresses give**: the layout with the library in its gap is structurally right, and in the host of that layout each import is at its entry's address. -/
def LibraryFacts (fs : List FnAt) (ts : List TabAt) (X : List (FlatSec Instr ConstExpr)) (E : List (Kraken.Label × Option Nat))
    (lib : List (FlatSec Instr ConstExpr)) : Prop :=
  ∃ hX : (layOf fs ts).structuralOkExt (specOf fs ts) (X ++ lib) = true,
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (X ++ lib) hX
    ∀ l a, (l, some a) ∈ E → (ProverAsm.Runtime.addrOf l).toNat = a

end

end ProverAsm.P02CertSrc
