import ProverAsm.Wave0.Host
import ProverAsm.Wave0.P02Gen
import ProverAsm.Wave0.P02Pin
import ProverAsm.LinkedLoader

/-!
# P.02 from the checker's acceptance and one executable check

`p02_of_checks`: `checkLinkedElfX64` accepts the file for the pinned spec, and `p02Check` is true of the same bytes and
layout. Then `Wave0.Host.P02` holds, for every `X` that `structuralOkExt` accepts. Both premises are results of
executions on one file: no proof evaluates the image.
-/

namespace W0P02

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

/-- The executable part of P.02 beside the checker's acceptance. -/
def p02Check (bs : ByteArray) (lay : X64ElfLayout) (calls : Entry → CallSite) : Bool :=
  match NativeRustc.Binary.Elf64.parse bs with
  | .error _ => false
  | .ok elf =>
    imageCheck pinnedSpec elf lay &&
    entryCallOk pinnedSpec elf lay Entry.prove.label (calls .prove).caller (calls .prove).pc &&
    entryCallOk pinnedSpec elf lay Entry.execute.label (calls .execute).caller (calls .execute).pc &&
    !decide ((calls .prove).pc = (calls .execute).pc) &&
    staticOk pinnedSpec lay ExecuteTableLabel 664 8

/-- The two wrappers of the pinned assembly are the spec's entries. -/
theorem pinnedEntries : PinnedEntries := by
  unfold PinnedEntries
  rw [show pinnedSpec.codeFns = proverFunctions from pinned_code]
  constructor
  · exact List.mem_flatten.mpr ⟨proveFns, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 10) rfl⟩
  · exact List.mem_flatten.mpr ⟨proveFns, List.mem_of_getElem? (i := 9) rfl, List.mem_of_getElem? (i := 5) rfl⟩

/-- Each checked function begins with a label. -/
theorem head_label {i : Nat} (hi : i < pinnedSpec.codeFns.length) :
    ∃ l rest, pinnedSpec.codeFns[i].2 = .label l :: rest := by
  have hm : pinnedSpec.codeFns[i] ∈ proverFunctions := by
    rw [← pinned_code]
    exact List.getElem_mem hi
  exact pinned_head hm

variable {bs : ByteArray} {lay : X64ElfLayout} {X : List (FlatSec Instr ConstExpr)}

/-- **The code's places** (`CodePlacedAt`), from the structural check alone. -/
theorem codePlacedAt (hX : lay.structuralOkExt pinnedSpec X = true) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    CodePlacedAt lay := by
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  intro i hi
  obtain ⟨l, rest, hh⟩ := head_label hi
  obtain ⟨k, hP, haddr, hsz⟩ := code_placed hX hi hh
  refine ⟨k, hP, ?_, hsz⟩
  have h := haddr 0 (Nat.zero_le _)
  rwa [codeOffset_zero] at h

/-- **`SCRATCH`'s offset in the file is the host's.** -/
theorem scratchOff_of_layout [Kraken.Labels] (h : LinkedTlsLayout bs) : linkedScratchOff bs = some hostScratchOff := by
  obtain ⟨va, memsz, al, v, hseg, hv, hl⟩ := scratch_label_of_layout h
  have e : hostScratchOff = ((x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat := by
    unfold hostScratchOff addrOf
    rw [Kraken.Labels.label!_of_label? hl, Int64.toBitVec_ofInt, BitVec.toNat_ofInt]
    norm_cast
  simp [linkedScratchOff, hseg, hv, e]

/-- **The pinned code has a thread-local access of `SCRATCH`**: `transpose_lane_major`'s closure, directive 13. -/
theorem exists_scratchPair (hX : lay.structuralOkExt pinnedSpec X = true) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    ∃ k, PinnedTlsPair k scratchTlsIndexLabel := by
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  have hf : (ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.entryLabel,
      ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code) ∈ proverFunctions := List.mem_flatten.mpr
    ⟨nttFns, List.mem_of_getElem? (i := 7) rfl, List.mem_of_getElem? (i := 27) rfl⟩
  obtain ⟨k, hP⟩ := pinned_allPlaced hX _ hf
  exact ⟨k + 13, _, by rw [show pinnedSpec.codeFns = proverFunctions from pinned_code]; exact hf, k, 13, hP, rfl, rfl⟩

/-- **The relaxed bytes at every pinned pair.** -/
theorem pinnedPair_relaxed {elf : File} (hok : verifyX64Elf pinnedSpec bs lay = .ok ())
    (hX : lay.structuralOkExt pinnedSpec X = true)
    (hw : ((pinnedSpec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).all
      (fun q => tlsWalk elf q.1.2 q.1.1.2 q.2) = true) :
    letI : _root_.Host := mkX64HostExt pinnedSpec lay X hX
    ∀ k ld, PinnedTlsPair k ld →
      ∃ bytes, elf.vaddrToSlice (_root_.Host.addrOf k).toBitVec.toNat 12 = some bytes ∧
        NativeRustc.Binary.X64.x64RelaxedTlsAt bytes 0 = true := by
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  rintro k ld ⟨f, hf, base, j, hP, rfl, ht⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
  obtain ⟨l, rest, hh⟩ := head_label hi
  unfold tlsPair at ht
  match hd : pinnedSpec.codeFns[i].2.drop j, ht with
  | x :: y :: ds', ht =>
    simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at ht
    obtain ⟨rfl, rfl⟩ := ht
    exact relaxed_of_walk hok hX hw hi hh hd rfl base hP
  | [x], ht => simp at ht
  | [], ht => simp at ht

/-- **P.02 from two executed checks of one file.** -/
theorem p02_of_checks {calls : Entry → CallSite}
    (hacc : checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true) = .ok lay)
    (hc : p02Check bs lay calls = true) (hX : lay.structuralOkExt pinnedSpec X = true) : P02 bs lay calls X hX := by
  have hok := checkLinkedElfX64_verify hacc
  obtain ⟨elf, hp⟩ := parse_of_verify hok
  simp only [p02Check, hp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨⟨⟨⟨hi, h1⟩, h2⟩, hne⟩, hs⟩ := hc
  obtain ⟨hdyn, hnow, hint, hac, har, hal, hw⟩ := imageCheck_sound hi
  refine ⟨pinnedEntries, hacc, hok, extEdgesOk_of_verify hok pinned_checkExt,
    gotEvidenceOk_of_verify hok, elf, hp, hdyn, hnow, hint, ?_⟩
  let _ : _root_.Host := mkX64HostExt pinnedSpec lay X hX
  have hT : LinkedTlsLayout bs := linkedTlsLayout_of_verify hok hX
  obtain ⟨t, v, ht, hl, hsz, ha, hw64, hv⟩ := staticOk_sound hs (by decide) hX
  have hv : (addrOf ExecuteTableLabel).toNat = v := hv
  refine ⟨codePlacedAt hX, pinned_linkedPlaces hok hX, hT, ?_, ?_, ⟨t, v, ht, hl, hsz⟩, scratchOff_of_layout hT,
    fun l v h => labelTable_label? hok hX h, fun i h => aliasOk_sound (hac i h),
    fun t v h => aliasOk_sound (har _ h), fun t v h => aliasOk_sound (hal _ h), exists_scratchPair hX,
    pinnedPair_relaxed hok hX hw, fun h => hne (by rw [h]), fun e => ?_⟩
  · unfold ExecutePlaceValueAligned
    rw [Nat.zero_add]
    exact placeValue_aligned hok hX
  · unfold ExecuteTableAligned
    rw [hv]
    dsimp only
    omega
  cases e with
  | prove => exact entryCallOk_sound h1
  | execute => exact entryCallOk_sound h2

/-- With no further section: the checked sections alone. The runtime's sections are P.03's (`LinkedRuntimeInstance`). -/
theorem p02_of_checks_nil {calls : Entry → CallSite}
    (hacc : checkLinkedElfX64 pinnedSpec bs [] (foldRodata := true) = .ok lay)
    (hc : p02Check bs lay calls = true) : ∃ hX : lay.structuralOkExt pinnedSpec [] = true, P02 bs lay calls [] hX :=
  have hX : lay.structuralOkExt pinnedSpec [] = true :=
    (lay.structuralOkExt_nil pinnedSpec).trans (verifyX64Elf_structuralOk (checkLinkedElfX64_verify hacc))
  ⟨hX, p02_of_checks hacc hc hX⟩

#print axioms p02_of_checks
#print axioms p02_of_checks_nil

end W0P02
