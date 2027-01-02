module

public import ProverAsm.Runtime.X64.LoadedFile
public import ProverAsm.Runtime.X64.ProverLayout
public import ProverAsm.Contract.Prove.CallImage
import ProverAsm.Heavy

/-!
# The file and the layout together, and what stays for the process

- `layoutAddr spec lay X`: the address of each label in the layout. The data labels are in the same table as in
  `linkedOk` (`labelTab (dataSecs spec lay X)`); the labels of a function's blocks, the targets of the jump tables, are
  in `codeTab`. `layoutAddr_host`: these are the host's addresses.
- `proverFileOk spec lay X bs`: **the one check on the file.** The checker accepts it, the layout passes
  `proverLayoutOk`, and the file has the read-only objects of both images at the layout's addresses.
- `BytesLoaded bs d`: the loader's rule (`FileLoaded`) for the file `bs`.
- `proverFile_facts`: with these, `FileAt` and "mapped" for both images.
- `ProcessAt`: what no file gives, for the image `I` and the further read-only objects `J`.
  `callImage_of_process`, `objects_of_process`: with it, `CallImage I`, and the last two premises on `J`.

`verifyX64Elf` compares the bytes of the specification's functions and tables. The data of `X` is compared here where an
image lists it. **The code of `X` is not compared with the file**, by neither.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (execOnly)

@[expose] public section

/-! ## The addresses of the layout -/

/-- The labels of a section and their addresses, from the address `a`, the labels after an instruction too. -/
def codeLabels : Program → List Nat → Nat → List (Nat × Nat)
  | .label l :: ds, _ :: ns, a => (labelKey l, a) :: codeLabels ds ns a
  | d :: ds, n :: ns, a => codeLabels ds ns (a + directiveBytes d n)
  | _, _, _ => []

/-- The addresses of all labels of the sections. -/
def codeTab (secs : List (FlatSec Instr ConstExpr)) : List (Nat × Nat) :=
  secs.flatMap fun s ↦ codeLabels s.prog s.dirSizes s.vaddr

/-- The address of the label with the number `k`: `addrIn`, with the number given once. -/
def keyIn (tab : List (Nat × Nat)) (k : Nat) : Option Nat := (tab.find? fun e ↦ Nat.beq k e.1).map (·.2)

/-- The address of `l` in the first table that has it. -/
def addrTab (tab code : List (Nat × Nat)) (l : Label) : Option Nat :=
  let k := labelKey l
  match keyIn tab k with
  | some a => if a < 2 ^ 64 then some a else none
  | none => match keyIn code k with
    | some a => if a < 2 ^ 64 then some a else none
    | none => none

/-- **The address of a label in the layout.** -/
def layoutAddr (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) : Label → Option Nat :=
  addrTab (labelTab (dataSecs spec lay X)) (codeTab (lay.rawSectionsExt spec X))

/-! ## The check on the file -/

/-- The file has the read-only objects of both images at the layout's addresses. -/
def imagesOk (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (f : File) : Bool :=
  let tab := labelTab (dataSecs spec lay X)
  let code := codeTab (lay.rawSectionsExt spec X)
  imageOk f (addrTab tab code) proveImageAll && imageOk f (addrTab tab code) execOnly

/-- **The one check on the file `bs` and the layout**, beside `structuralOkExt`. -/
def proverFileOk (spec : X64ElfSpec) (lay : X64ElfLayout) (X : List (FlatSec Instr ConstExpr)) (bs : ByteArray) : Bool :=
  (match verifyX64Elf spec bs lay with
    | .ok () => true
    | .error _ => false) &&
    proverLayoutOk spec lay X &&
    match NativeRustc.Binary.Elf64.parse bs with
    | .ok f => imagesOk spec lay X f
    | .error _ => false

/-- **The loader's rule for the file `bs`**, a hypothesis on the process, at base 0: `FileLoaded` says what is open on
the process's own load base. -/
def BytesLoaded (bs : ByteArray) (d : DataMem) : Prop :=
  ∀ f, NativeRustc.Binary.Elf64.parse bs = .ok f → FileLoaded f d

/-! ## What stays for the process -/

/-- **What neither the file nor the loader's rule for its bytes gives**, at the entry `m`, for the image `I` and the
further read-only objects `J`:

- `loader`: the functions that the loader bound, and the offset words of the `tls_index`es;
- `words`: the `tls_index`es and the writable statics are data memory (`loader` gives it for the GOT slots);
- `offRun`: no object is the runtime's, the heap's or the call's;
- `cells`, `cellsNoWrap`, `cellsGot`, `cellsOff`, `cellsApart`: the thread-locals, as in `HeldApart`, and off `J`. -/
structure ProcessAt [Host] (I J : Image) (σ : RtState) (tb : BitVec 64) (off n unit : Nat)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop where
  loader : LoaderAt I off m
  words : ∀ r ∈ (I.tls.map fun l ↦ (addrOf l, 16)) ++ I.writable, Mapped m.dmem r.1 r.2
  offRun : ∀ r ∈ I.fixed ++ I.writable ++ J.readOnly, ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q
  cells : ∀ r ∈ I.cells tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q
  cellsNoWrap : ∀ r ∈ I.cells tb, NoWrap r.1 r.2
  cellsGot : ∀ r ∈ I.cells tb, GotApart r.1 r.2
  cellsOff : ∀ r ∈ I.fixed ++ I.writable ++ J.readOnly, ∀ c ∈ I.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q
  cellsApart : ∀ a ∈ I.locals, ∀ b ∈ I.locals, a ≠ b →
    ∀ q, InRange (tb + addrOf a.1) a.2 q → ¬ InRange (tb + addrOf b.1) b.2 q

end

public section

variable {spec : X64ElfSpec} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-! ## The host's addresses -/

private theorem codeLabels_sound : ∀ {ds : Program} {ns : List Nat} {a k v : Nat}, (k, v) ∈ codeLabels ds ns a →
    ∃ j l, ds[j]? = some (.label l) ∧ k = labelKey l ∧ v = a + ((ds.zipWith directiveBytes ns).take j).sum
  | [], _, _, _, _, h => by simp [codeLabels] at h
  | d :: ds, [], _, _, _, h => by cases d <;> simp [codeLabels] at h
  | d :: ds, n :: ns, a, k, v, h => by
    have step : (k, v) ∈ codeLabels ds ns (a + directiveBytes d n) →
        ∃ j l, (d :: ds)[j]? = some (.label l) ∧ k = labelKey l ∧
          v = a + (((d :: ds).zipWith directiveBytes (n :: ns)).take j).sum := fun h ↦ by
      obtain ⟨j, l, h1, h2, h3⟩ := codeLabels_sound h
      refine ⟨j + 1, l, by simpa using h1, h2, ?_⟩
      rw [List.zipWith_cons_cons, List.take_succ_cons, List.sum_cons, h3, Nat.add_assoc]
    cases d with
    | label l =>
      rcases List.mem_cons.mp h with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        exact ⟨0, l, rfl, rfl, by simp⟩
      · exact step h
    | _ => exact step h

theorem codeTab_at {l : Label} {a : Nat} (h : addrIn (codeTab (lay.rawSectionsExt spec X)) l = some a) :
    LabelAt spec lay X l a := by
  obtain ⟨⟨k, v⟩, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hk : Nat.beq (labelKey l) k = true := List.find?_some (p := fun e : Nat × Nat ↦ Nat.beq (labelKey l) e.1) hf
  obtain ⟨s, hm, hv⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hf)
  obtain ⟨j, l', h1, h2, h3⟩ := codeLabels_sound hv
  obtain rfl := labelKey_inj ((Nat.eq_of_beq_eq_true hk).trans h2)
  exact ⟨s, hm, j, h1, h3⟩

/-- **The addresses of the layout are the host's.** -/
theorem layoutAddr_host {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    ∀ l a, layoutAddr spec lay X l = some a → (addrOf l).toNat = a := by
  intro l a h
  unfold layoutAddr addrTab at h
  dsimp only at h
  split at h
  · next b hb =>
    split at h
    · next hlt =>
      obtain rfl := Option.some.inj h
      exact labelAt_addr hX (addrIn_at dataSecs_sub hb) hlt
    · cases h
  · split at h
    · next b hb =>
      split at h
      · next hlt =>
        obtain rfl := Option.some.inj h
        exact labelAt_addr hX (codeTab_at hb) hlt
      · cases h
    · cases h

/-! ## The images -/

/-- The layout's part of the check. -/
theorem proverFile_layout {bs : ByteArray} (h : proverFileOk spec lay X bs = true) : proverLayoutOk spec lay X = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

/-- **The read-only objects of both images are in memory**, from the one check and the loader's rule. -/
theorem proverFile_facts {Lb Rf tp} (hX : lay.structuralOkExt spec X = true) {bs : ByteArray}
    (h : proverFileOk spec lay X bs = true) {d : DataMem} (hL : BytesLoaded bs d) :
    letI : Host := mkX64HostExt spec lay X hX Lb Rf tp
    FileAt proveImageAll d ∧ (∀ r ∈ proveImageAll.readOnly, Mapped d r.1 r.2) ∧
      FileAt execOnly d ∧ ∀ r ∈ execOnly.readOnly, Mapped d r.1 r.2 := by
  let : Host := mkX64HostExt spec lay X hX Lb Rf tp
  have h := (Bool.and_eq_true_iff.mp h).2
  split at h
  · next f hf =>
    obtain ⟨hP, hE⟩ := Bool.and_eq_true_iff.mp h
    have hL := hL f hf
    have ha := layoutAddr_host (Lb := Lb) (Rf := Rf) (tp := tp) hX
    exact ⟨fileAt_of_check hL ha hP, mapped_of_check hL ha hP, fileAt_of_check hL ha hE, mapped_of_check hL ha hE⟩
  · cases h

/-! ## With the process -/

section
variable [Host] {I J : Image} {σ : RtState} {tb : BitVec 64} {off n unit : Nat} {R : BitVec 64 → Prop}
  {buf : BitVec 64} {cap : Nat} {m : MachineData}

/-- **The image at a call**, from the linked addresses, the file and the process. -/
theorem callImage_of_process (hl : LinkOk I) (hf : FileAt I m.dmem) (hm : ∀ r ∈ I.readOnly, Mapped m.dmem r.1 r.2)
    (P : ProcessAt I J σ tb off n unit R buf cap m) : CallImage I σ tb off n unit R buf cap m where
  link := hl
  file := hf
  loader := P.loader
  held := by
    refine ⟨fun r hr ↦ ⟨?_, P.offRun r (List.mem_append_left _ hr)⟩, P.cells, P.cellsNoWrap, P.cellsGot,
      fun r hr ↦ P.cellsOff r (List.mem_append_left _ hr), P.cellsApart⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hm r hr
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
        exact (List.mem_append.mp hl).elim (fun h ↦ (P.loader.got l h).1) fun h ↦ (P.loader.weak l h).elim (·.1) (·.1)
      · exact P.words r (List.mem_append_left _ hr)
    · exact P.words r (List.mem_append_right _ hr)

/-- **The further read-only objects** at the entry: the body of `ObjectsAt.held`, and that they are off the
thread-locals. -/
theorem objects_of_process (hm : ∀ r ∈ J.readOnly, Mapped m.dmem r.1 r.2)
    (P : ProcessAt I J σ tb off n unit R buf cap m) :
    (∀ r ∈ J.readOnly, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ n unit R buf cap m q) ∧
      ∀ r ∈ J.readOnly, ∀ c ∈ I.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange c.1 c.2 q :=
  ⟨fun r hr ↦ ⟨hm r hr, P.offRun r (List.mem_append_right _ hr)⟩,
    fun r hr ↦ P.cellsOff r (List.mem_append_right _ hr)⟩

end

end

#guard_axioms layoutAddr_host
#guard_axioms proverFile_facts
#guard_axioms callImage_of_process
#guard_axioms objects_of_process

end ProverAsm.Runtime.X64
