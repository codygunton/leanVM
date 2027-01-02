import ProverX64V3Clmul.Runtime.Threads.Examples.MemList
import ProverX64V3Clmul.Runtime.Threads.Start.Statement

/-!
# The start's facts on the labels, by their numbers (threads, the examples)

Example (a1) of the start (C12.09) needs facts on the program's labels: the image's words it reads apart and below the
threads' memory, std's `DTORS` word apart from the other image words, the start's thread-local cells apart, and
`thread_start` at none of the stops' entries. They are checked at a host by ONE boolean, `a1Check f`, over the labels'
addresses as numbers `f` (at the recorded host, `P03Rec.placeOf`, by `decide +kernel`); this file gives what it means
on any host whose labels `f` gives (`hf`):

- `LabRegion`, `LabRegion.at`: a region named by a label, an offset and a width, and its place;
- `at_of_low`, `apart_of_B`, `ne_of_B`, `cell_of_B`: what `lowB`, `apartLB`, `neB` and `cellB` say;
- `imgLs`, `startImageLs`, `startImage_mem`: the image's words the start reads, as such regions;
- `stopLs`, `endStop_pc`, `startEnd_pc`: the entries of the stops and of the start's ends by their places.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start

/-- A region named by a label: the label, an offset from its address, a width. -/
abbrev LabRegion := Label × Nat × Nat

/-- The region's first byte at the host's labels. -/
def LabRegion.at [Kraken.Labels] (e : LabRegion) : BitVec 64 := addrOf e.1 + BitVec.ofNat 64 e.2.1

/-- The region's first byte by `f`, the labels' addresses as numbers. -/
def numAt (f : Label → Option Nat) (e : LabRegion) : Option Nat := (f e.1).map (· + e.2.1)

/-- The region ends at or below `top`. -/
def lowB (f : Label → Option Nat) (top : Nat) (e : LabRegion) : Bool := (numAt f e).any (· + e.2.2 ≤ top)

/-- Two regions apart. -/
def apartLB (f : Label → Option Nat) (x y : LabRegion) : Bool :=
  match numAt f x, numAt f y with
  | some a, some b => decide (a + x.2.2 ≤ b) || decide (b + y.2.2 ≤ a)
  | _, _ => false

/-- Two labels at two addresses. -/
def neB (f : Label → Option Nat) (x y : Label) : Bool :=
  match f x, f y with
  | some a, some b => a != b
  | _, _ => false

/-- Two labels at one address. -/
def eqB (f : Label → Option Nat) (x y : Label) : Bool :=
  match f x, f y with
  | some a, some b => a == b
  | _, _ => false

/-- Two thread-local cells (offsets from the block, and widths) apart at every block. -/
def cellB (f : Label → Option Nat) (x y : Label × Nat) : Bool :=
  match f x.1, f y.1 with
  | some a, some b => decide (x.2 ≤ (b + 2 ^ 64 - a) % 2 ^ 64) && decide (y.2 ≤ (a + 2 ^ 64 - b) % 2 ^ 64)
  | _, _ => false

/-- Cells apart at every block, from their offsets' differences. -/
theorem cell_core {A B tb q : BitVec 64} {n m : Nat} (h1 : n ≤ (B - A).toNat) (h2 : m ≤ (A - B).toNat)
    (hq : InRange (tb + A) n q) : ¬ InRange (tb + B) m q := by
  unfold InRange at *
  bv_omega

section
variable [Kraken.Labels] {f : Label → Option Nat} (hf : ∀ l a, f l = some a → (addrOf l).toNat = a)
include hf

/-- **A region below `top`**, by its numbers. -/
theorem at_of_low {top : Nat} (ht : top < 2 ^ 64) {e : LabRegion} (h : lowB f top e = true) :
    ∃ a, numAt f e = some a ∧ e.at.toNat = a ∧ a + e.2.2 ≤ top := by
  unfold lowB numAt at h
  cases hfe : f e.1 with
  | none => simp [hfe] at h
  | some a =>
    simp only [hfe, Option.map_some, Option.any_some, decide_eq_true_eq] at h
    refine ⟨a + e.2.1, by simp [numAt, hfe], ?_, h⟩
    unfold LabRegion.at
    rw [BitVec.toNat_add, hf _ _ hfe, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show e.2.1 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]

/-- **Two regions apart**, by their numbers. -/
theorem apart_of_B {top : Nat} (ht : top < 2 ^ 64) {x y : LabRegion} (hx : lowB f top x = true)
    (hy : lowB f top y = true) (h : apartLB f x y = true) : ∀ q, InRange x.at x.2.2 q → ¬ InRange y.at y.2.2 q := by
  obtain ⟨a, ha, ea, hla⟩ := at_of_low hf ht hx
  obtain ⟨b, hb, eb, hlb⟩ := at_of_low hf ht hy
  unfold apartLB at h
  rw [ha, hb] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  exact apart_nat (by omega) (by omega) (by omega)

/-- **Two labels at two addresses.** -/
theorem ne_of_B {x y : Label} (h : neB f x y = true) : Kraken.label! x ≠ Kraken.label! y := by
  unfold neB at h
  cases hx : f x with
  | none => simp [hx] at h
  | some a =>
    cases hy : f y with
    | none => simp [hx, hy] at h
    | some b =>
      simp only [hx, hy, bne_iff_ne, ne_eq] at h
      intro e
      have h1 := hf _ _ hx
      have h2 := hf _ _ hy
      unfold addrOf at h1 h2
      rw [e] at h1
      exact h (h1.symm.trans h2)

/-- **Two labels at one address.** -/
theorem eq_of_B {x y : Label} (h : eqB f x y = true) : addrOf x = addrOf y := by
  unfold eqB at h
  cases hx : f x with
  | none => simp [hx] at h
  | some a =>
    cases hy : f y with
    | none => simp [hx, hy] at h
    | some b =>
      simp only [hx, hy, beq_iff_eq] at h
      exact BitVec.eq_of_toNat_eq ((hf _ _ hx).trans (h.trans (hf _ _ hy).symm))

/-- **Two thread-local cells apart at every block.** -/
theorem cell_of_B {x y : Label × Nat} (h : cellB f x y = true) (tb : BitVec 64) :
    ∀ q, InRange (blockOf tb (addrOf x.1)) x.2 q → ¬ InRange (blockOf tb (addrOf y.1)) y.2 q := by
  unfold cellB at h
  cases hx : f x.1 with
  | none => simp [hx] at h
  | some a =>
    cases hy : f y.1 with
    | none => simp [hx, hy] at h
    | some b =>
      simp only [hx, hy, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := hf _ _ hx
      have h2 := hf _ _ hy
      refine fun q hq ↦ cell_core ?_ ?_ hq
      · rw [BitVec.toNat_sub, h1, h2]
        have := (addrOf x.1).isLt
        rw [show 2 ^ 64 - a + b = b + 2 ^ 64 - a by omega]
        exact h.1
      · rw [BitVec.toNat_sub, h1, h2]
        have := (addrOf y.1).isLt
        rw [show 2 ^ 64 - b + a = a + 2 ^ 64 - b by omega]
        exact h.2

end

/-- **The image's words that the example's memory holds**: the GOT slots the start reads, the worker closure's vtable
(32 bytes), the handle closure's vtable slot, the `tls_index` the start reads (ONE for the three variables: the
linker makes one index for all local-dynamic accesses of the module, `a1Check`'s last clause) and std's `DTORS` with
its destructor word. -/
def imgLs : List LabRegion :=
  (threadSyms ++ startRtSyms).map (fun l ↦ (gotLabel l, 0, 8)) ++
    [(startVtableLabel, 0, 32), (handleVtableLabel, 32, 8)] ++ [(currentTlsIndexLabel, 0, 16)] ++
    [(dtorsKeyLabel, 0, 16)]

/-- **The image's words the start reads** (`StartImage`) as regions: those of `imgLs` but `DTORS`' own word. -/
def startImageLs : List LabRegion :=
  (threadSyms ++ startRtSyms).map (fun l ↦ (gotLabel l, 0, 8)) ++
    [(startVtableLabel, 0, 32), (handleVtableLabel, 32, 8)] ++ threadTlsIndexes.map (fun l ↦ (l, 0, 16)) ++
    [(dtorsKeyLabel, 8, 8)]

/-- `DTORS`' word as a region. -/
def dtorsR : LabRegion := (dtorsKeyLabel, 0, 8)

/-- The entries of the stops a thread of the example must not stand at: `AbortStop`'s, `FatalStop`'s
(`abort`, one of `abortEntries`), `Spawn.StartRefused`'s and `StartEnd.alloc`'s (`handle_alloc_error`, one of
`abortEntries`). -/
def stopLs : List Label := abortEntries ++ [rawVecHandleErrorLabel, Spawn.keyFailLabel, Spawn.stderrFmtLabel]

/-- `thread_start`'s entry as a region of no bytes. -/
def threadStartR : LabRegion := (threadStartLabel, 0, 0)

/-- **The example's facts on the labels, as one boolean** over their addresses `f`: the image's words of `imgLs` below
`0x40000000` and apart; those of `StartImage` below it and apart from `DTORS`' word; the start's thread-local cells
apart (`StartWordsApart.cells`, `.std`); `thread_start` at none of `stopLs`; the `tls_index`es the start reads at
one address. -/
def a1Check (f : Label → Option Nat) : Bool :=
  imgLs.all (lowB f 0x40000000) && startImageLs.all (lowB f 0x40000000) && lowB f 0x40000000 dtorsR &&
    decide (imgLs.Pairwise fun x y ↦ apartLB f x y = true) && startImageLs.all (apartLB f dtorsR) &&
    startTlsCells.all (fun a ↦ startTlsCells.all fun b ↦ a == b || cellB f a b) &&
    startTlsStd.all (fun a ↦ startTlsWords.all fun b ↦ a == b || cellB f a b) &&
    stopLs.all (neB f threadStartLabel) && threadTlsIndexes.all (eqB f · currentTlsIndexLabel)

section
variable [Kraken.Labels]

/-- **A byte of the image the start reads** is in a region of `startImageLs`. -/
theorem startImage_mem {q : BitVec 64} (h : StartImage q) : ∃ x ∈ startImageLs, InRange x.at x.2.2 q := by
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ by simp
  have g : ∀ l, LabRegion.at (gotLabel l, 0, 8) = gotAddr l := fun l ↦ z _
  rcases h with ⟨l, hl, hq⟩ | ⟨l, hl, hq⟩ | hq | hq | ⟨l, hl, hq⟩ | hq
  · exact ⟨(gotLabel l, 0, 8), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun l ↦ (gotLabel l, 0, 8)) (List.mem_append_left _ hl)))), by rw [g]; exact hq⟩
  · exact ⟨(gotLabel l, 0, 8), List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun l ↦ (gotLabel l, 0, 8)) (List.mem_append_right _ hl)))), by rw [g]; exact hq⟩
  · exact ⟨(startVtableLabel, 0, 32), by simp [startImageLs], by simpa [LabRegion.at, z] using hq⟩
  · exact ⟨(handleVtableLabel, 32, 8), by simp [startImageLs], by simpa [LabRegion.at] using hq⟩
  · exact ⟨(l, 0, 16), List.mem_append_left _ (List.mem_append_right _
      (List.mem_map_of_mem (f := fun l ↦ (l, 0, 16)) hl)), by simpa [LabRegion.at, z] using hq⟩
  · exact ⟨(dtorsKeyLabel, 8, 8), by simp [startImageLs], by simpa [LabRegion.at] using hq⟩

/-- **A stop is at one of `stopLs`.** -/
theorem endStop_pc {lib : Int64 → Prop} {st : MachineState} (h : EndStop lib st) :
    ∃ l ∈ stopLs, st.pc = Kraken.label! l := by
  have hab : "abort" ∈ stopLs := by decide
  rcases h with ((⟨l, hl, e⟩ | ⟨e, -⟩) | ⟨e, -⟩) | (e | ⟨e, -⟩ | e)
  · exact ⟨l, List.mem_append_left _ hl, e⟩
  · exact ⟨rawVecHandleErrorLabel, by decide, e⟩
  · exact ⟨_, hab, e⟩
  · exact ⟨Spawn.keyFailLabel, by decide, e⟩
  · exact ⟨Spawn.stderrFmtLabel, by decide, e⟩
  · exact ⟨_, hab, e⟩

end

/-- **An end of the start is at one of `stopLs`, or has RSP `sp - 376`** (`ready`). -/
theorem startEnd_pc [Host] {lib : Int64 → Prop} {sp tb p wp t : BitVec 64} {x0 num : Nat} {st : MachineState}
    (h : StartEnd lib sp tb p wp t x0 num st) :
    (∃ l ∈ stopLs, st.pc = Kraken.label! l) ∨ rspOf st.data = sp - 376#64 := by
  cases h with
  | refused h => exact .inl (endStop_pc (lib := lib) (.inr h))
  | fatal h => exact .inl ⟨"abort", by decide, h.1⟩
  | alloc h => exact .inl ⟨handleAllocErrorLabel, by decide, h⟩
  | ready _ _ hr => exact .inr hr

end ProverAsm.Threads.Examples
