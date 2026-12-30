import ProverAsm.Wave0.Cert.LoadKeys
import ProverAsm.Wave0.Cert.FinStruct
import ProverAsm.Wave0.Cert.P02Proposed

/-!
# H4 for the image, in the kernel: the frozen P.03 has no witness on `wave0`

`LinkedRuntimeInstance` asks that each name of `proverExtern` is a checked label or a label of `X` (its third clause), and
that a label of `X` without a `.symtab` address is the loader's, a stub's, the runtime's or a model-only one (its fifth).
An assembler does not write a `.L…` name to `.symtab`. `proverExtern` has 1,029 of them, and each one refutes the
predicate for this image, whatever the layout, the extension `X`, the load bias and the loader's bindings are
(`no_instance_local`). So `P03` is false for the image (`no_P03`), and so is the proposed `P03P` (`no_P03P`).

`w0-p02/x/NoInstance.lean` had this from an executed premise. Here the kernel checks the file's symbols and the labels.
-/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

-- Closed for the elaborator, which shall not evaluate the image or the literals. The kernel is not affected.
attribute [local irreducible] elf0 imgTree wave0 r0 st0 dy0 sy0 dy0K rl0 rt0 labels0 ext0 roLit gotLit relLit daLit dtLit pltLit
  codeLit runLit code0 sizes0 rodata0 got0 relro0 data0 dtpoff0 lay0 plt0 P.scanRipJmpsAux P.decodeX64Instr

variable {lay : X64ElfLayout}

theorem ext_get {l : Label} (h : l ∈ proverExtern) : ∃ v, ext0.get (labelKey l) = some v := by
  have e := congrFun (ext_facts extAll ext_count).1 l
  rw [List.contains_iff_mem.mpr h] at e
  exact Option.isSome_iff_exists.mp e

/-- **The image's `.symtab` defines no assembler-local name.** -/
theorem dot_undefined {l : Label} (h : dotK (labelKey l) = true) : x64ExtTargets wave0 l = none := by
  have e : definedK sy0 (labelKey l) = none := by
    unfold definedK
    rw [List.filter_eq_nil_iff.mpr]
    · rfl
    · intro k hk hb
      simp only [Bool.and_eq_true] at hb
      have hn := List.all_eq_true.mp sy_nodot k hk
      rw [Nat.eq_of_beq_eq_true hb.1.1.1, h] at hn
      cases hn
  exact (extTargets_of parse0 l).trans ((defined_key sym0_key l).trans e)

/-- **No layout of the image that the checker accepts places an assembler-local name of `proverExtern`.** -/
theorem dot_unplaced {l : Label} (he : l ∈ proverExtern) (hd : dotK (labelKey l) = true)
    (hok : verifyX64Elf pinnedSpec wave0 lay = .ok ()) : l ∉ proverCheckedLabels lay := by
  obtain ⟨⟨i, x⟩, hg⟩ := ext_get he
  have hf := allNodes_get ext_free hg
  unfold freeN at hf
  rw [hd, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hf
  intro h
  rcases checked_name lens_code.1 lens_code.2 lens_ro lens_rel lens_da
    (windows_unique tls_ne (verifyX64Elf_tlsCheck hok) tls0) h with ⟨s, rfl⟩ | ⟨a, ha⟩
  · rw [last_got] at hf
    exact absurd hf.2 Bool.false_ne_true
  · have hm : (l, a) ∈ table0 := List.mem_append_left _ ha
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hm
    have hg := tableOk_get table_ok j hj
    rw [e] at hg
    rw [hg] at hf
    exact absurd hf.1 Bool.false_ne_true

/-- **Each assembler-local name of `proverExtern` refutes every instance on the image**; there are 1,029 (`ext_dots`). -/
theorem no_instance_local {l : Label} (he : l ∈ proverExtern) (hd : dotK (labelKey l) = true)
    (hok : verifyX64Elf pinnedSpec wave0 lay = .ok ()) (X : List (FlatSec Instr ConstExpr))
    (hX : lay.structuralOkExt pinnedSpec X = true) (bias : Nat) (loaded : Label → Option Nat) :
    ¬ LinkedRuntimeInstance wave0 lay X hX bias loaded := by
  have hl : l ∈ proverLinkedExtLabels := by
    unfold proverLinkedExtLabels
    simp only [List.mem_append]
    exact .inl (.inl (.inl (.inl he)))
  rintro ⟨-, -, hdef, -, hcls, -⟩
  have hc := hcls l hl ((hdef l hl).resolve_left (dot_unplaced he hd hok)) (dot_undefined hd)
  have hn := List.all_eq_true.mp class_nodot l (by simpa only [classes, List.mem_append] using hc)
  rw [hd] at hn
  cases hn

/-! ## The frozen P.03 on the image -/

theorem held_extern : heldLocal ∈ proverExtern := by
  have e := congrFun (ext_facts extAll ext_count).1 heldLocal
  exact List.contains_iff_mem.mp (e.symm.trans held_in)

theorem no_instance0 (hok : verifyX64Elf pinnedSpec wave0 lay = .ok ()) (X : List (FlatSec Instr ConstExpr))
    (hX : lay.structuralOkExt pinnedSpec X = true) (bias : Nat) (loaded : Label → Option Nat) :
    ¬ LinkedRuntimeInstance wave0 lay X hX bias loaded :=
  no_instance_local held_extern held_dot hok X hX bias loaded

/-- **The proposed P.03 has no witness on the image.** -/
theorem no_P03P {e : Entry} {calls : Entry → CallSite} {X : List (FlatSec Instr ConstExpr)}
    {hX : lay.structuralOkExt pinnedSpec X = true} {run : LoadedRun} {S n : Nat} {rt : Runtime} {σ : RtState}
    {L : ScratchList} {M Lv R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} :
    ¬ Proposed.P03P e wave0 lay calls X hX run S n rt σ L M Lv R buf cap :=
  fun h => no_instance0 h.1.2.2.1 X hX _ _ h.2.2.1

/-- **The frozen P.03 has no witness on the image**: no layout, call sites, extension, process, runtime or model state. -/
theorem no_P03 {e : Entry} {calls : Entry → CallSite} {X : List (FlatSec Instr ConstExpr)}
    {hX : lay.structuralOkExt pinnedSpec X = true} {run : LoadedRun} {S n : Nat} {rt : Runtime} {σ : RtState}
    {L : ScratchList} {M Lv R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} :
    ¬ P03 e wave0 lay calls X hX run S n rt σ L M Lv R buf cap :=
  fun h => no_P03P (Proposed.P03P_of_P03 h)

#print axioms no_instance_local
#print axioms no_P03P
#print axioms no_P03

end

end Wave0.Cert
