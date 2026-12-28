module

public import ProverX64V3Clmul.Hash.Ctx

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: windows

Every cut's regions are the five of `base5` (the frame, the header, the GOT slots, the pool) and
windows into the tables (`born`). `LabG g`: the label regions' ghosts are their labels' addresses.
`Win c d b n`: a window of `n` bytes at `b`, data memory in `d`, not wrapping, each byte outer
memory or not data memory at the entry, apart from the base regions, in a live block. `fresh_win`: a cut's windows
are fresh (`Fresh2`) when each is a `Win` and two of them, one written, are apart.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier

@[expose] public section

variable {C : Copy}

/-- The label regions' ghosts: the GOT slots of `free` and `memmove`, the pool. -/
def LabG (C : Copy) [Kraken.Labels] (g : Nat → BitVec 64) : Prop :=
  g 18 = gotAddr "free" ∧ g 19 = gotAddr "memmove" ∧ g 20 = poolAddr C

/-- The base regions at the entry: the frame, the header, the GOT slots, the pool. -/
def baseRegs [Kraken.Labels] (c : Ctx C) : List Region :=
  [(c.base, 120), (c.hdr, 32), (gotAddr "free", 8), (gotAddr "memmove", 8), (poolAddr C, 16)]

/-- **A window** of `n` bytes at `b` in `d`: data memory, not wrapping, each byte outer memory or
not data memory at the entry, apart from the base regions, and in a live block. -/
structure Win [Kraken.Labels] (c : Ctx C) (d : MachineData) (b : BitVec 64) (n : Nat) : Prop where
  mapped : Mapped d.dmem b n
  noWrap : NoWrap b n
  born : ∀ i < n, Out c (b + BitVec.ofNat 64 i) ∨ c.m0.dmem.get? (b + BitVec.ofNat 64 i) = none
  apart : ∀ q ∈ baseRegs c, Apart b n q.1 q.2
  live : ∃ σ', c.rt.Inv σ' d.dmem ∧ LiveApart σ' d.dmem ∧ ∀ i < n, InRegions σ'.live (b + BitVec.ofNat 64 i)

end

public section

variable [Kraken.Labels] {C : Copy} {c : Ctx C}

/-- A cut's base regions at ghosts placing them. -/
theorem base_regions {B : Cut2} {ws : List (Nat × Nat)} (hrs : B.rs = base5 ++ ws)
    {g : Nat → BitVec 64} (h17 : g 17 = c.base) (h5 : g 5 = c.hdr) (hl : LabG C g) {r : Nat}
    (hr : r < 5) : (B.regions g)[r]? = (baseRegs c)[r]? := by
  obtain ⟨h18, h19, h20⟩ := hl
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [base5]; omega)]
  match r, hr with
  | 0, _ => simp [base5, baseRegs, h17]
  | 1, _ => simp [base5, baseRegs, h5]
  | 2, _ => simp [base5, baseRegs, h18]
  | 3, _ => simp [base5, baseRegs, h19]
  | 4, _ => simp [base5, baseRegs, h20]

/-- **A cut's windows are fresh**: each a `Win`, two of them apart unless both read-only. -/
theorem fresh_win {d : MachineData} {B : Cut2} {ws : List (Nat × Nat)} (hrs : B.rs = base5 ++ ws)
    (hborn : ∀ r, 5 ≤ r → r < B.rs.length → r ∈ B.born) {g : Nat → BitVec 64}
    (h17 : g 17 = c.base) (h5 : g 5 = c.hdr) (hl : LabG C g)
    (hwin : ∀ r b n, 5 ≤ r → (B.regions g)[r]? = some (b, n) → Win c d b n)
    (happ : ∀ r r2 b n b2 n2, 5 ≤ r → 5 ≤ r2 → r ≠ r2 → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) :
    Fresh2 c.m0 d (Out c) B g 5 := by
  intro r hr b n hb
  have hw := hwin r b n hr hb
  have hlen : r < B.rs.length := by
    have := regions_lt (B := B.toCut) hb
    simpa [Cut.regions] using this
  refine ⟨hw.mapped, hw.noWrap, fun r2 b2 n2 hne hb2 hro => ?_, fun h => absurd (hborn r hr hlen) h,
    fun _ => hw.born⟩
  rcases Nat.lt_or_ge r2 5 with h2 | h2
  · rw [base_regions hrs h17 h5 hl h2] at hb2
    exact hw.apart _ (List.mem_of_getElem? hb2)
  · exact happ r r2 b n b2 n2 hr h2 (Ne.symm hne) hb hb2 hro

end

end ProverX64V3Clmul.Hash
