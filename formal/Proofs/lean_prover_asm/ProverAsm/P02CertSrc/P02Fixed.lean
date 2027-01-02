module

public import ProverAsm.P02CertSrc.FrozenP02
import ProverAsm.P02CertSrc.FrozenPlaced
import ProverAsm.P02CertSrc.CodeUse
import ProverAsm.Heavy

/-!
# `P02` with main's file check in the place of the old checker

`P02Fixed` is the frozen `P02` (`Frozen.P02`, `FrozenP02.lean`) with two changes:

1. **The old checker is gone.** Its four clauses (the search `checkLinkedElfX64`, the verifier `verifyX64Elf`, the edges to outside functions, the import slots) are one field, `file : LinkedFileFacts`, main's checks of the parsed file on the layout `fs`, `ts`, `Xs` of the certificate.
2. The host is main's `mkX64HostExt` on that layout, and each address is the certificate's address of its label (`layoutAddr`). There is no second layout.

Every other clause is the frozen one, on the same pinned lists (`pinnedSpec`). **What it says less than the frozen text:** that a program finds this layout by itself. **What it says more:** each label of the layout is resolved, not only those of the old checker's table; and the names of `file`, each bound to the one symbol of
that name in the file.

**Facts added to the frozen text, and where each is shown** (at the prover's own call: the theorem; or "not shown"):

- `file` (main's checks of the parsed file: its sections, names, bindings, the code and the tables byte for byte, the targets and statics, coverage, places apart): for the pinned test file `wave0.elf`, `Cert.linked_file`. That the bytes of a run are those of this file, and that this file is the one that ships: not shown (the premise `hb` of the theorems).
- `labels` (each label of the layout is resolved, not only the old checker's): `label_of_layout`, in the host of the layout.
- `relocated`, `threadLocals`, `scratch`: `PlacesFacts.places_of_facts`, `Cert.h_tls`, `Cert.h_scratch`. Their frozen forms, in the old checker's host, are not shown.
- `aliasCode`, `aliasTables`, `aliasRelocated`: `Cert.relro_alias` and the fields of `file`.
- Symbol versions (`.gnu.version`): neither this text nor the old checker's search looks at them. Not shown.

**No new assumption on the process.** All fields are facts on the file `bs`; none speaks of a call, a stack, a thread pointer or a process. The old checker's search and its test are replaced by `file`: what this says less is that a program finds this layout by itself; what it says more is the list above.

**The example of the whole text is the pinned test file:** `Cert.p02_fixed` shows `P02Fixed` for it with no hypothesis, so the structure is not empty. It speaks of that file only.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.P02CertSrc.Frozen (Entry CallSite pinnedSpec)

@[expose] public section

/-- **`P02` on main's names.** `bs`: the linked file. `fs`, `ts`, `Xs`: the layout (functions, tables, other sections). `calls`: the two sites that call the entries. -/
structure P02Fixed (bs : ByteArray) (fs : List FnAt) (ts : List TabAt) (Xs : List (FlatSec Instr ConstExpr)) (k top : Nat) (calls : Entry → CallSite)
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) : Prop where
  /-- **In the place of the old checker's four clauses.** It has `PinnedEntries`, `ET_DYN`, immediate binding, `PT_INTERP`. -/
  file : LinkedFileFacts bs fs ts Xs k top
  /-- Frozen `CodePlacedAt`: each pinned function is in the program at its address, each instruction with its size in the file. -/
  placed : ∀ Lb Rf tp, letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    ∀ g ∈ fs, ∃ m, Placed g.1.2 m ∧ _root_.Host.addrOf m = Int64.ofNat g.2.1 ∧
      ∀ j (hj : j < g.1.2.length), sizedByLayout g.1.2[j] = true → _root_.Host.layout.size (m + j) = (instrSizeList g.1.2 g.2.2).getD j 0
  /-- Frozen `LinkedPlaces`: the relocated tables and the statics of the pinned lists. -/
  relocated : ∀ Lb Rf tp, letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    Frozen.LinkedPlaces
  /-- Frozen `LinkedTlsLayout`: the file's one thread-local segment, and each thread-local's offset from the thread pointer. -/
  threadLocals : ∀ Lb Rf tp, letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    OldElf.LinkedTlsLayout bs
  /-- The constant of `place_value` at a multiple of 32, the table of `bounded_dlog` at a multiple of 8. -/
  aligned : ∀ Lb Rf tp, letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    ExecutePlaceValueAligned 0 ∧ ExecuteTableAligned 0
  /-- The table of `bounded_dlog` is a pinned static of 664 bytes, in the layout. -/
  table : ∃ t ∈ pinnedSpec.dataSecs, t.1 = ExecuteTableLabel ∧ (t.2.map OldElf.RelroItem.size).sum = 664 ∧ (layoutAddr (specOf fs ts) (layOf fs ts) Xs t.1).isSome = true
  /-- `SCRATCH`'s offset from the thread pointer, of the file and of the host. -/
  scratch : ∀ Lb Rf tp, letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    OldElf.linkedScratchOff bs = some Frozen.hostScratchOff
  /-- Each label of the layout is resolved, at its address. The frozen text has it for the old checker's table. -/
  labels : ∀ Lb Rf tp, letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    ∀ l v, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some v → Kraken.Labels.label? l = some (Int64.ofNat v)
  /-- No writable segment has the file bytes of a function, of a read-only table or of a relocated table; each table has an address. -/
  aliasCode : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ g ∈ fs, Frozen.NoFileAlias f g.2.1 g.2.2.sum
  aliasTables : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ t ∈ pinnedSpec.rodataSecs,
    ∃ v, layoutAddr (specOf fs ts) (layOf fs ts) Xs t.1 = some v ∧ Frozen.NoFileAlias f v t.2.length
  aliasRelocated : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ t ∈ pinnedSpec.relroSecs,
    ∃ v, layoutAddr (specOf fs ts) (layOf fs ts) Xs t.1 = some v ∧ Frozen.NoFileAlias f v (t.2.map OldElf.RelroItem.size).sum
  /-- There is a pinned access to `SCRATCH`, and at each pinned thread-local access the file has the linker's 12 bytes. -/
  pairs : ∀ Lb Rf tp, letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    (∃ m, Frozen.PinnedTlsPair m ProverAsm.Runtime.scratchTlsIndexLabel) ∧
      ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ m ld, Frozen.PinnedTlsPair m ld →
        ∃ bytes, f.vaddrToSlice (_root_.Host.addrOf m).toBitVec.toNat 12 = some bytes ∧ OldElf.x64RelaxedTlsAt bytes 0 = true
  /-- The two entries are called at two different places of the file. -/
  sites : calls .prove ≠ calls .execute
  entryCalls : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ e : Entry, EntryCall f (layOf fs ts) (specOf fs ts) e.label (calls e).caller (calls e).pc

end

public section

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)} {k top : Nat}

private theorem fn_sec {g : FnAt} (hg : g ∈ fs) : fnSec g ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) Xs := by
  rw [raw_secs]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)

private theorem main_places {Lb Rf tp} (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    Frozen.FnsPlaced fs := fun g hg ↦ by
  obtain ⟨m, hP, ha, -⟩ := X64ElfLayout.structuralOkExt_addrOf_size hX (fn_sec hg)
  exact ⟨m, hP, ha⟩

/-- **Each label of the layout is resolved in its host.** -/
theorem label_of_layout {Lb Rf tp} (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    ∀ l v, layoutAddr (specOf fs ts) (layOf fs ts) Xs l = some v → Kraken.Labels.label? l = some (Int64.ofNat v) := by
  intro l v hv
  let host : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
  obtain ⟨⟨s, hs, j, hj, rfl⟩, -⟩ := layoutAddr_at hv
  obtain ⟨m, hP, ha⟩ := X64ElfLayout.structuralOkExt_addrOf hX hs
  obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hj
  have h := hP.2 j hlt
  rw [e] at h
  have hk : _root_.Host.prog.findIdx? (·.isLabel l) = some (m + j) := by
    rw [← show _root_.Host.prog.findIdx? (· = .label l) = some (m + j) from h]
    congr 1
    funext d
    exact Bool.eq_iff_iff.mpr (by simp [Kraken.Directive.isLabel_iff])
  exact (Kraken.label?_eq_some_addrOf hk).trans (congrArg some (ha j (Nat.le_of_lt hlt)))

/-- **`P02Fixed` from the certificate.** `F`: `Cert.linked_file`. `hw`: `Code.pairs_whole`, a test of the pinned code alone. `hcalls`, `hdist`: `Cert.calls_entry`, `Cert.calls_distinct`. **Four clauses are hypotheses here**, each a decidable fact on the shipped file:
none is shown yet. `relroAlias_of_fast` below gives `h_alias_relro` from one test on the certificate's literals, which the generator does not write yet. -/
theorem p02Fixed_of_facts (F : LinkedFileFacts bs fs ts Xs k top) (calls : Entry → CallSite)
    (hw : ∀ g ∈ fs, TlsPair.pairsWhole g.1.2 = true)
    (hcalls : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ e : Entry, EntryCall f (layOf fs ts) (specOf fs ts) e.label (calls e).caller (calls e).pc)
    (hdist : calls .prove ≠ calls .execute)
    (h_places : ∀ Lb Rf tp, letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs F.layout.1 Lb Rf tp
      Frozen.LinkedPlaces)
    (h_tls : ∀ Lb Rf tp, letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs F.layout.1 Lb Rf tp
      OldElf.LinkedTlsLayout bs)
    (h_scratch : ∀ Lb Rf tp, letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs F.layout.1 Lb Rf tp
      OldElf.linkedScratchOff bs = some Frozen.hostScratchOff)
    (h_alias_relro : ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → ∀ t ∈ pinnedSpec.relroSecs,
      ∃ v, layoutAddr (specOf fs ts) (layOf fs ts) Xs t.1 = some v ∧ Frozen.NoFileAlias f v (t.2.map OldElf.RelroItem.size).sum) :
    P02Fixed bs fs ts Xs k top calls F.layout.1 where
  file := F
  placed Lb Rf tp g hg := by
    obtain ⟨m, hP, ha, hs⟩ := X64ElfLayout.structuralOkExt_addrOf_size F.layout.1 (fn_sec hg)
    refine ⟨m, hP, ?_, fun j hj hd ↦ ?_⟩
    · have := ha 0 (Nat.zero_le _)
      rw [secOffset_zero] at this
      exact this
    · have hj' : j < (instrSizeList g.1.2 g.2.2).length := by rw [ProverAsm.Runtime.X64.len_sizes]; exact hj
      exact (hs j hj hj').trans (Frozen.sized_getD _ _ j hj hj' hd)
  relocated := h_places
  threadLocals := h_tls
  aligned Lb Rf tp := (F.places.choose_spec Lb Rf tp).2
  table := by
    obtain ⟨t, ht, e1, e2⟩ := Frozen.table664_mem
    obtain ⟨f, hf, -⟩ := F.parse
    obtain ⟨a, ha, -⟩ := F.bound hf (Frozen.table_label F)
    exact ⟨t, ht, e1, e2, by rw [e1, ha]; rfl⟩
  scratch := h_scratch
  labels _ _ _ := label_of_layout F.layout.1
  aliasCode _ hf _ hg := Frozen.alias_code F hf hg
  aliasTables _ hf _ ht := Frozen.alias_rodata F hf ht
  aliasRelocated := h_alias_relro
  pairs Lb Rf tp := by
    let host : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs F.layout.1 Lb Rf tp
    refine ⟨?_, fun f hf ↦ Frozen.pair_bytes F hf hw (main_places F.layout.1)⟩
    obtain ⟨g, hg, e⟩ := List.mem_map.mp (show _ ∈ fs.map (·.1) by rw [F.functions]; exact Frozen.scratch_fn)
    obtain ⟨m, hP, -⟩ := main_places F.layout.1 g hg
    rw [e] at hP
    exact ⟨m + 14, _, Frozen.scratch_fn, m, 14, hP, rfl, rfl⟩
  sites := hdist
  entryCalls := hcalls

/-! ## The relocated tables' file bytes, for the kernel -/

/-- The segment with the `n` bytes at `a`, in the program headers `ph` of a file of `N` bytes. -/
@[expose] def segOf (ph : List Phdr) (N a n : Nat) : Option Phdr :=
  (ph.filter fun p ↦ p.pType == PT_LOAD).find? fun p ↦ decide (p.pVaddr ≤ a) && decide (a + n ≤ p.pVaddr + p.pFilesz) && decide (p.pOffset + (a - p.pVaddr) + n ≤ N)

/-- **The test**: the `n` bytes at `a` are in a segment, and each other writable segment is off their file bytes. -/
@[expose] def aliasK (ph : List Phdr) (N a n : Nat) : Bool :=
  match segOf ph N a n with
  | none => false
  | some p => (ph.filter fun p ↦ p.pType == PT_LOAD).all fun q ↦ q.pFlags &&& PF_W == 0 || decide (q = p) ||
      Nat.ble (p.pOffset + (a - p.pVaddr) + n) q.pOffset || Nat.ble (q.pOffset + q.pFilesz) (p.pOffset + (a - p.pVaddr))

/-- The test of all relocated tables of the pinned lists, `lk` the look-up of a label's number. -/
@[expose] def relroAliasK (ph : List Phdr) (N : Nat) (lk : Nat → Option Nat) : Bool :=
  (pinnedRelro ++ pinnedTargets).all fun t ↦ (lk (labelKey t.1)).any fun a ↦ aliasK ph N a (t.2.map PItem.size).sum

theorem alias_of_test {f : File} {ph : List Phdr} (hp : f.phdrs = ph) {a n : Nat} (h : aliasK ph f.bytes.size a n = true) : Frozen.NoFileAlias f a n := by
  subst hp
  unfold aliasK at h
  cases e : segOf f.phdrs f.bytes.size a n with
  | none => rw [e] at h; cases h
  | some p =>
    rw [e] at h
    have e' : f.findLoadSegment a n = some p := e
    refine ⟨p.pOffset + (a - p.pVaddr), ?_, fun q hq hw hne ↦ ?_⟩
    · unfold segOf at e
      unfold vaddrToFileOff
      dsimp only
      rw [e]
    · have h := List.all_eq_true.mp h q hq
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.ble_eq] at h
      rcases h with ((h | h) | h) | h
      · exact absurd h hw
      · subst h
        exact absurd e' hne
      · exact .inl h
      · exact .inr h

/-- **The hypothesis `h_alias_relro`, from the test.** -/
theorem relroAlias_of_fast {f : File} {ph : List Phdr} {lk : Nat → Option Nat} {adr : Label → Option Nat} (hp : f.phdrs = ph) (ha : ∀ l, adr l = lk (labelKey l))
    (h : relroAliasK ph f.bytes.size lk = true) :
    ∀ t ∈ pinnedSpec.relroSecs, ∃ v, adr t.1 = some v ∧ Frozen.NoFileAlias f v (t.2.map OldElf.RelroItem.size).sum := by
  intro t ht
  obtain ⟨a, h1, h2⟩ := any_some (List.all_eq_true.mp h t ht)
  exact ⟨a, (ha _).trans h1, alias_of_test hp h2⟩

end

#guard_axioms p02Fixed_of_facts
#guard_axioms relroAlias_of_fast

end ProverAsm.P02CertSrc
