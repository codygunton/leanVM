import ProverAsm.Wave0.P02
import ProverAsm.Wave0.StopsApart

/-!
# P.03: `LinkedRuntimeInstance` from an executed check

`LinkedRuntimeInstance` is false of the pinned spec for an image whose `.symtab` lacks a name of `proverExtern` that no
other class of its fifth clause covers (`NoInstance.lean`, H4). `InstanceExcept E` is the same with the names `E`
allowed there; nothing else changes, and `E = []` is the original (`instanceExcept_nil`).

`instanceCheck` is its executable form for one file, layout, extension `X`, load bias and binding of the loader's
symbols. `instance_of_check`: it gives `InstanceExcept E`. The bias and the binding are the captured ones of one process:
that the loader did bind so is the statement's own trust assumption (`LoaderImage`).
-/

namespace Wave0.Instance

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host W0P02

/-- `LinkedRuntimeInstance`, but the names of `E` may be labels of `X` that `.symtab` does not define. -/
def InstanceExcept (E : List Label) (bs : ByteArray) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr))
    (hX : lay.structuralOkExt pinnedSpec X = true) (bias : Nat) (loaded : Label → Option Nat) : Prop :=
  letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  x64ExtEdgesOk pinnedSpec bs lay = true ∧
  x64GotEvidenceOk pinnedSpec bs lay = true ∧
  (∀ l ∈ proverLinkedExtLabels, l ∈ proverCheckedLabels lay ∨ l ∈ extensionLabels X) ∧
  (∀ l ∈ proverLinkedExtLabels, l ∈ extensionLabels X → ∀ a,
    x64ExtTargets bs l = some a → a < 2 ^ 63 ∧ Kraken.Labels.label? l = some (Int64.ofNat a)) ∧
  (∀ l ∈ proverLinkedExtLabels, l ∈ extensionLabels X → x64ExtTargets bs l = none →
    l ∈ E ∨ l ∈ proverLoaderSyms ∨ l ∈ proverPltLabels ∨ l ∈ runtimeSyms ∨ l ∈ proverModelOnlyLabels) ∧
  LoaderBounds bs bias loaded ∧
  (∀ l ∈ proverLoaderSyms, Kraken.Labels.label? l = some (Int64.ofNat (boundWord bias (loaded l)))) ∧
  (∀ l ∈ proverGotSyms, ∃ s, x64LoaderSlot bs l = some s ∧ lay.lookupGot l = some s ∧
    Kraken.Labels.label? (gotLabel l) = some (Int64.ofNat s)) ∧
  (∀ l ∈ setupLoaderSyms, ∃ s, x64LoaderSlot bs l = some s ∧
    Kraken.Labels.label? (gotLabel l) = some (Int64.ofNat s)) ∧
  (∃ p s, x64PltStub bs "_Unwind_Resume" = some p ∧ x64LoaderSlot bs "_Unwind_Resume" = some s ∧
    pltStubSec "_Unwind_Resume" p ∈ X ∧
    Kraken.Labels.label? (gotLabel "_Unwind_Resume") = some (Int64.ofNat s) ∧
    Int64.ofNat p ≠ Kraken.label! "_Unwind_Resume") ∧
  StopsApart (lay.sortedSectionsExt pinnedSpec X)

variable {bs : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **With no exempted name it is the statement's `LinkedRuntimeInstance`.** -/
theorem instanceExcept_nil {hX : lay.structuralOkExt pinnedSpec X = true} {bias : Nat} {loaded : Label → Option Nat} :
    InstanceExcept [] bs lay X hX bias loaded ↔ LinkedRuntimeInstance bs lay X hX bias loaded := by
  simp only [InstanceExcept, LinkedRuntimeInstance, List.not_mem_nil, false_or]

/-! ## The check -/

def slotOf (elf : File) (l : Label) : Option Nat :=
  match elf.loaderSlotCheck l with
  | .ok s => some s
  | .error _ => none

/-- `LoaderBounds` and the loader's labels: each symbol is bound (a weak one may be missing), its slot does not wrap
around, and its label is at the bound address. -/
def loaderCheck (elf : File) (secs : List (FlatSec Instr ConstExpr)) (bias : Nat) (loaded : Label → Option Nat) : Bool :=
  decide (bias < 2 ^ 64) && proverWeakSyms.all (fun l => loaded l != some bias) &&
    proverLoaderSyms.all fun l =>
      ((loaded l).isSome || proverWeakSyms.contains l) && (loaded l).all (fun a => decide (a < 2 ^ 64)) &&
        (slotOf elf l).any (fun s => decide (s + bias + 8 ≤ 2 ^ 64)) &&
        headAddr secs l == some (boundWord bias (loaded l))

/-- The class of each label of `X`. -/
def classCheck (E : List Label) (elf : File) (secs X : List (FlatSec Instr ConstExpr)) : Bool :=
  (extensionLabels X).all fun l => !proverLinkedExtLabels.contains l ||
    match elf.definedSymAddr? l with
    | some a => decide (a < 2 ^ 63) && headAddr secs l == some a
    | none => E.contains l || proverLoaderSyms.contains l || proverPltLabels.contains l || runtimeSyms.contains l ||
        proverModelOnlyLabels.contains l

/-- The slots and the stub that `X` or the layout places. -/
def slotCheck (elf : File) (lay : X64ElfLayout) (secs X : List (FlatSec Instr ConstExpr)) (resume : Nat) : Bool :=
  proverGotSyms.all (fun l => (slotOf elf l).any fun s =>
    lay.lookupGot l == some s && headAddr secs (gotLabel l) == some s) &&
  setupLoaderSyms.all (fun l => (slotOf elf l).any fun s => headAddr secs (gotLabel l) == some s) &&
  match elf.pltStubCheck "_Unwind_Resume", slotOf elf "_Unwind_Resume" with
  | .ok p, some s =>
    let stub := pltStubSec "_Unwind_Resume" p
    X.any (fun t => t.vaddr == stub.vaddr && t.byteLen == stub.byteLen && t.dirSizes == stub.dirSizes &&
      decide (t.prog = stub.prog)) &&
      headAddr secs (gotLabel "_Unwind_Resume") == some s && decide (p < 2 ^ 64) && p != resume
  | _, _ => false

/-- **The executable form of `InstanceExcept E`**, beside what the checker's acceptance gives. -/
def instanceCheck (E : List Label) (elf : File) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (bias : Nat)
    (loaded : Label → Option Nat) : Bool :=
  let secs := lay.rawSectionsExt pinnedSpec X
  proverLinkedExtLabels.all (fun l => (headAddr secs l).isSome) &&
  classCheck E elf secs X &&
  loaderCheck elf secs bias loaded &&
  slotCheck elf lay secs X (boundWord bias (loaded "_Unwind_Resume")) &&
  stopsCheck secs

/-! ## Its soundness -/

theorem label?_of_headAddr (hX : lay.structuralOkExt pinnedSpec X = true) {l : Label} {v : Nat}
    (h : headAddr (lay.rawSectionsExt pinnedSpec X) l = some v) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    Kraken.Labels.label? l = some (Int64.ofNat v) := by
  obtain ⟨s, hs, hh, rfl⟩ := sec_of_headAddr h
  obtain ⟨rest, e⟩ := headOf_eq hh
  exact label?_headSec hX hs e

theorem mem_progLabels {p : Program} {l : Label} (h : (.label l : Directive) ∈ p) : l ∈ progLabels p :=
  List.mem_filterMap.mpr ⟨_, h, rfl⟩

/-- A label that starts a section is a checked one or one of `X`. -/
theorem checked_or_ext {l : Label} (h : (headAddr (lay.rawSectionsExt pinnedSpec X) l).isSome = true) :
    l ∈ proverCheckedLabels lay ∨ l ∈ extensionLabels X := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨s, hs, hh, -⟩ := sec_of_headAddr hv
  obtain ⟨rest, e⟩ := headOf_eq hh
  have hl : (.label l : Directive) ∈ s.prog := by rw [e]; exact List.mem_cons_self
  rcases List.mem_append.mp hs with hs | hs
  · left
    obtain ⟨m, hm, es⟩ := List.mem_iff_getElem.mp ((mem_sortByVaddr _ _).mpr hs)
    have hin := flat_isInfixAt (ConstExpr.int64 0) (sortByVaddr (lay.rawSections pinnedSpec)) m hm
    rw [es] at hin
    exact mem_progLabels (List.mem_of_mem_drop (hin.mem hl))
  · right
    exact mem_progLabels (List.mem_flatMap.mpr ⟨s, hs, hl⟩)

theorem slotOf_eq {elf : File} (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf) (l : Label) :
    x64LoaderSlot bs l = slotOf elf l := by
  simp only [x64LoaderSlot, slotOf, hp, bind, Except.bind]
  cases elf.loaderSlotCheck l <;> rfl

theorem of_any {o : Option Nat} {p : Nat → Bool} (h : o.any p = true) : ∃ s, o = some s ∧ p s = true := by
  cases o with
  | none => cases h
  | some s => exact ⟨s, rfl, h⟩

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : Int64.ofNat a ≠ Int64.ofNat b :=
  fun e => h (ofNat_inj ha hb e)

theorem boundWord_lt {bias : Nat} (o : Option Nat) : boundWord bias o < 2 ^ 64 := by
  cases o with
  | none => simp [boundWord]
  | some a => exact Nat.mod_lt _ (by decide)

/-- **`InstanceExcept E` from two executed checks**, the acceptance and `instanceCheck`. -/
theorem instance_of_check {E : List Label} {elf : File} {bias : Nat} {loaded : Label → Option Nat}
    (hok : verifyX64Elf pinnedSpec bs lay = .ok ()) (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf)
    (hX : lay.structuralOkExt pinnedSpec X = true) (hc : instanceCheck E elf lay X bias loaded = true) :
    InstanceExcept E bs lay X hX bias loaded := by
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  simp only [instanceCheck, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨hd, hcl⟩, hl⟩, hs⟩, hst⟩ := hc
  have hslot := slotOf_eq hp
  have htgt : ∀ l, x64ExtTargets bs l = elf.definedSymAddr? l := fun l => by simp only [x64ExtTargets, hp]
  have hcls : ∀ l ∈ proverLinkedExtLabels, l ∈ extensionLabels X → _ := fun l h h' => by
    have h2 := List.all_eq_true.mp hcl l h'
    simp only [List.contains_eq_mem, h, decide_true, Bool.not_true, Bool.false_or] at h2
    exact h2
  simp only [loaderCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, Bool.or_eq_true,
    List.contains_eq_mem, beq_iff_eq] at hl
  obtain ⟨⟨hbias, hweak⟩, hsym⟩ := hl
  simp only [slotCheck, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨hgot, hset⟩, hplt⟩ := hs
  refine ⟨extEdgesOk_of_verify hok pinned_checkExt, gotEvidenceOk_of_verify hok,
    fun l h => checked_or_ext (List.all_eq_true.mp hd l h), fun l h h' a ha => ?_, fun l h h' ha => ?_,
    ⟨fun l h hn => ?_, fun _ => hweak, hbias, fun l h => ⟨fun a ha => ?_, ?_⟩⟩,
    fun l h => label?_of_headAddr hX (hsym l h).2, fun l h => ?_, fun l h => ?_, ?_, stopsApart_of_check hX hst⟩
  · have h2 := hcls l h h'
    rw [← htgt, ha] at h2
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
    exact ⟨h2.1, label?_of_headAddr hX h2.2⟩
  · have h2 := hcls l h h'
    rw [← htgt, ha] at h2
    simpa [or_assoc] using h2
  · have h2 := (hsym l h).1.1.1
    rw [hn] at h2
    simpa using h2
  · have h2 := (hsym l h).1.1.2
    rw [ha] at h2
    simpa using h2
  · obtain ⟨s, hs, h2⟩ := of_any (hsym l h).1.2
    exact ⟨s, (hslot l).trans hs, by simpa using h2⟩
  · obtain ⟨s, hs, h2⟩ := of_any (hgot l h)
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨s, (hslot l).trans hs, h2.1, label?_of_headAddr hX h2.2⟩
  · obtain ⟨s, hs, h2⟩ := of_any (hset l h)
    exact ⟨s, (hslot l).trans hs, label?_of_headAddr hX (by simpa using h2)⟩
  · split at hplt
    · next p s hp' hs' =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hplt
      obtain ⟨⟨⟨hin, hg⟩, hlt⟩, hne⟩ := hplt
      obtain ⟨t, ht, h2⟩ := List.any_eq_true.mp hin
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h2
      have et : t = pltStubSec "_Unwind_Resume" p := by
        obtain ⟨a, b, c, d⟩ := t
        simp only at h1 h2 h3 h4
        rw [h1, h2, h3, h4]
      have hr : "_Unwind_Resume" ∈ proverLoaderSyms := by simp [proverLoaderSyms, proverImportedStops]
      refine ⟨p, s, ?_, (hslot _).trans hs', et ▸ ht, label?_of_headAddr hX hg, ?_⟩
      · simp only [x64PltStub, hp, bind, Except.bind, hp']
      · rw [Kraken.Labels.label!_of_label? (label?_of_headAddr hX (hsym _ hr).2)]
        exact ofNat_ne hlt (boundWord_lt _) hne
    · cases hplt

/-- **`LinkedRuntimeInstance` from the two checks**, for a spec and file that need no exempted name. -/
theorem linkedRuntimeInstance_of_check {elf : File} {bias : Nat} {loaded : Label → Option Nat}
    (hok : verifyX64Elf pinnedSpec bs lay = .ok ()) (hp : NativeRustc.Binary.Elf64.parse bs = .ok elf)
    (hX : lay.structuralOkExt pinnedSpec X = true) (hc : instanceCheck [] elf lay X bias loaded = true) :
    LinkedRuntimeInstance bs lay X hX bias loaded :=
  instanceExcept_nil.mp (instance_of_check hok hp hX hc)

/-! ## The extension of one process -/

def labelSec (l : Label) (a : Nat) : FlatSec Instr ConstExpr :=
  { vaddr := a, prog := [.label l], dirSizes := [1], byteLen := 0 }

/-- **The extension sections of a process** (`X`), every one at an address that the file or the loader gives:

- each external label that the layout does not define at its one `.symtab` address, else at the loader's address less the
  load bias; a label with neither is left out (`instanceCheck` then fails);
- the loader's slots that the layout lacks, `__tls_get_addr`'s among them, and the two checked stubs;
- `windows`: 16 zero bytes of the file for each `tls_index` label. The process has no `tls_index` (the linker relaxed
  every access), so these labels name zero bytes that the image has for another reason (`Joint.lean`). -/
def extSecs (elf : File) (lay : X64ElfLayout) (bias : Nat) (loaded : Label → Option Nat) (windows : List Nat) :
    List (FlatSec Instr ConstExpr) :=
  let stubs := ["_Unwind_Resume", "__tls_get_addr"]
  let have' := (lay.rawSections pinnedSpec).filterMap headOf ++ stubs.map (· ++ "@PLT")
  let names := (proverLinkedExtLabels ++ proverLoaderSyms ++ runtimeSyms).eraseDups.filter (!have'.contains ·)
  names.filterMap (fun l => (elf.definedSymAddr? l <|> (loaded l).map (modelAddr bias)).map (labelSec l)) ++
  (setupLoaderSyms ++ stubs).filterMap (fun l => (slotOf elf l).map (x64GotFlatSec l)) ++
  stubs.filterMap (fun l => (elf.pltStubCheck l).toOption.map (pltStubSec l)) ++
  (tlsIndexSyms.zip windows).map fun (l, a) =>
    { vaddr := a, prog := [.label l, .byteArray ⟨Array.replicate 16 0⟩], dirSizes := [1, 1], byteLen := 16 }

#print axioms instance_of_check
#print axioms linkedRuntimeInstance_of_check

end Wave0.Instance
