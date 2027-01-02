module

public import ProverX64V3Clmul.Shim.StartK.PhaseA

/-!
# `start`'s phase B: the names, in the model

On the input `InputWith` spells, `start`'s model runs its eight `area` checks to `pure ()`
(`areas_eq`) and decodes the names to the input's (`decodeNames_eq`), so its run through the names
(`toNames`) consumes one oracle answer, the names' `Vec`'s allocation: `true` gives the names
(`toNames_true`), `false` the status `ALLOC_FAILED` (`toNames_false`). `start` is `toNames`, then
`afterNames` on the names (`start_names`).
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open ProverAsm.Model.Shim ProverAsm.Model.Execute ProverAsm.Model.End

@[expose] public section

/-- **`start` past the names**: the instructions' `Vec`, the instructions, their `pc`s' check, the
map's `Vec`, the hint lists, then the rest (`restF`). -/
def afterNames (hd : Header) (ct : Contents) (names : List String) : Dec ProverAsm.Model.Shim.Program := do
  reserve
  let prog ← (ct.instructions.mapM decodeOp : Except Nat (List Op))
  let lists ← checkPcs prog.length ct.hints none 0
  reserve
  let _ := lists
  let r ← groupHints names [] ct.hints ct.armSizes ct.hints.length
  restF hd ct names prog r

/-- **`start` in two**: through the names, then past them. -/
theorem start_names (hd : Header) (ct : Contents) :
    start hd ct = toNames hd ct >>= afterNames hd ct := by
  rw [start_eq]
  unfold toGroup toOps afterNames
  simp only [bind_assoc, pure_bind]

/-- An `area` check that passes. -/
theorem area_pass {p n al : Nat} (hn : n < 2 ^ 32) (hp : n ≠ 0 → p ≠ 0 ∧ p % al = 0) :
    area p n al = pure () := by
  unfold area
  by_cases h0 : n = 0
  · simp [h0]
  · have := hp h0
    have h32 : ¬ 4294967296 ≤ n := by omega
    simp [h32, h0, this.1, this.2]

section
variable [Host] {c : SC}

/-- Area `j`'s check passes, its alignment `1` for the names' bytes (area `3`), else `8`. -/
theorem area_j (h : SHyp c) {j : Nat} (hj : j < 8) (al : Nat) (h3 : j = 3 → al = 1)
    (h8 : j ≠ 3 → al = 8) : area (c.ptr j) (c.cnt j) al = pure () := by
  obtain ⟨h1, h2⟩ := area_ok h hj
  refine area_pass h1 fun h0 ↦ ⟨(h2 h0).1, ?_⟩
  by_cases e : j = 3
  · rw [h3 e]
    exact Nat.mod_one _
  · rw [h8 e]
    exact (h2 h0).2 e

/-- **The eight `area` checks pass** on the input. -/
theorem areas_eq (h : SHyp c) : areas c.hd = pure () := by
  have a0 : area c.pI c.A.instructions.length 8 = pure () :=
    area_j h (j := 0) (by decide) 8 (by decide) fun _ ↦ rfl
  have a1 : area c.pH c.A.hints.length 8 = pure () :=
    area_j h (j := 1) (by decide) 8 (by decide) fun _ ↦ rfl
  have a2 : area c.pA c.A.armSizes.length 8 = pure () :=
    area_j h (j := 2) (by decide) 8 (by decide) fun _ ↦ rfl
  have a3 : area c.pNB (ProverAsm.Statement.nameBytes c.A.names).length 1 = pure () :=
    area_j h (j := 3) (by decide) 1 (fun _ ↦ rfl) (by decide)
  have a4 : area c.pNL c.A.names.length 8 = pure () :=
    area_j h (j := 4) (by decide) 8 (by decide) fun _ ↦ rfl
  have a5 : area c.pS c.A.streams.length 8 = pure () :=
    area_j h (j := 5) (by decide) 8 (by decide) fun _ ↦ rfl
  have a6 : area c.pE c.A.entries.length 8 = pure () :=
    area_j h (j := 6) (by decide) 8 (by decide) fun _ ↦ rfl
  have a7 : area c.pV c.A.values.length 8 = pure () :=
    area_j h (j := 7) (by decide) 8 (by decide) fun _ ↦ rfl
  simp only [areas, SC.hd, Header.ofInput, a0, a1, a2, a3, a4, a5, a6, a7, pure_bind]

/-- The names decode from the input's byte counts and bytes. -/
theorem decodeNames_ct (c : SC) :
    decodeNames c.ct.nameLengths c.ct.nameBytes [] = Pure.pure c.A.names := by
  have := decodeNames_eq c.A.names []
  rw [List.nil_append] at this
  exact this

/-- **Through the names, the allocation granted**: the input's names. -/
theorem toNames_true (h : SHyp c) : Consumes (toNames c.hd c.ct) [true] (.ok c.A.names) := by
  unfold toNames
  rw [areas_eq h, pure_bind, decodeNames_ct c]
  exact Consumes.bind Consumes.reserve_true (Consumes.pure _)

/-- **Through the names, the allocation refused**: `ALLOC_FAILED`. -/
theorem toNames_false (h : SHyp c) : Consumes (toNames c.hd c.ct) [false] (.error allocFailed) := by
  unfold toNames
  rw [areas_eq h, pure_bind]
  exact Consumes.bind_error Consumes.reserve_false

/-- **The names' allocation refused**: `start` fails with `ALLOC_FAILED`. -/
theorem leads_names_fail (h : SHyp c) : Leads (start c.hd c.ct) [false] (fail allocFailed) :=
  fun rest ↦ by
    rw [start_names]
    exact (Consumes.bind_error (f := afterNames c.hd c.ct) (toNames_false h)) rest

/-- **The names' allocation granted**: `start` leads to `afterNames` on the input's names. -/
theorem leads_names (h : SHyp c) :
    Leads (start c.hd c.ct) [true] (afterNames c.hd c.ct c.A.names) := by
  rw [start_names]
  exact Leads.bind (toNames_true h)

end

/-! ## The machine's names -/

/-- The names' byte counts. -/
abbrev SC.sizes (c : SC) : List Nat := c.A.names.map (·.toUTF8.size)

/-- The bytes of the first `j` names. -/
def SC.off (c : SC) (j : Nat) : Nat := (c.sizes.take j).sum

/-- Name `j`'s byte count. -/
def SC.sz (c : SC) (j : Nat) : Nat := c.sizes.getD j 0

/-- The names' bytes. -/
abbrev SC.tot (c : SC) : Nat := (ProverAsm.Statement.nameBytes c.A.names).length

theorem length_flatMap_names (l : List String) :
    (l.flatMap (·.toUTF8.toList)).length = (l.map (·.toUTF8.size)).sum := by
  rw [List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro x _
  exact length_toUTF8_toList x

/-- The bytes of the first `j + 1` names: the first `j`'s and name `j`'s. -/
theorem SC.off_succ (c : SC) {j : Nat} (hj : j < c.A.names.length) :
    c.off (j + 1) = c.off j + c.sz j := by
  have hl : j < c.sizes.length := by simpa using hj
  unfold SC.off SC.sz
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hl, List.getD_eq_getElem _ _ hl]
  simp

/-- The bytes of the first `j` names and of the others: all of them. -/
theorem SC.off_add_drop (c : SC) (j : Nat) : c.off j + (c.sizes.drop j).sum = c.tot := by
  unfold SC.off SC.tot ProverAsm.Statement.nameBytes
  rw [List.sum_take_add_sum_drop, length_flatMap_names]

theorem SC.off_len (c : SC) : c.off c.A.names.length = c.tot := by
  have := c.off_add_drop c.A.names.length
  rw [List.drop_of_length_le (by simp)] at this
  simpa using this

theorem SC.off_sz_le (c : SC) {j : Nat} (hj : j < c.A.names.length) : c.off j + c.sz j ≤ c.tot := by
  rw [← c.off_succ hj, ← c.off_add_drop (j + 1)]
  omega

theorem SC.sz_eq (c : SC) {j : Nat} (hj : j < c.A.names.length) :
    c.sz j = c.A.names[j].toUTF8.toList.length := by
  unfold SC.sz
  rw [List.getD_eq_getElem _ _ (by simpa using hj), length_toUTF8_toList]
  simp

/-- **Name `j`'s bytes in the names' bytes**, from the bytes of the first `j`. -/
theorem nameBytes_get (c : SC) {j t : Nat} (hj : j < c.A.names.length)
    (ht : t < c.A.names[j].toUTF8.toList.length) :
    (ProverAsm.Statement.nameBytes c.A.names)[c.off j + t]? = c.A.names[j].toUTF8.toList[t]? := by
  have hoff : ((c.A.names.take j).flatMap (·.toUTF8.toList)).length = c.off j := by
    rw [length_flatMap_names, List.map_take]
    rfl
  have e : ProverAsm.Statement.nameBytes c.A.names =
      (c.A.names.take j).flatMap (·.toUTF8.toList) ++
        (c.A.names[j].toUTF8.toList ++ (c.A.names.drop (j + 1)).flatMap (·.toUTF8.toList)) := by
    unfold ProverAsm.Statement.nameBytes
    conv_lhs => rw [← List.take_append_drop j c.A.names]
    rw [List.flatMap_append, List.drop_eq_getElem_cons hj, List.flatMap_cons]
  rw [e, List.getElem?_append_right (by omega), hoff, Nat.add_sub_cancel_left,
    List.getElem?_append_left ht]

section
variable [Host]

/-- **The names' loop at name `j`**: the buffer's capacity the names' count, room for it; `j`
(ghost 120, also the length), `16 j`, `8 (n - j)` (ghosts 121, 122), the bytes' pointer past the
first `j` names (124); the first `j` names stored, their bytes the input's, data memory at the
entry. -/
def NamesJ (c : SC) (d : DataMem) (g : Nat → BitVec 64) (j : Nat) : Prop :=
  (g 30).toNat = c.A.names.length ∧ 16 * c.A.names.length + 8 ≤ 2 ^ 63 ∧
    g 120 = BitVec.ofNat 64 j ∧ g 121 = BitVec.ofNat 64 (16 * j) ∧
    g 122 = BitVec.ofNat 64 (8 * (c.A.names.length - j)) ∧
    g 124 = BitVec.ofNat 64 (c.aptr 3 + c.off j) ∧ NamesAt d (g 31) (c.A.names.take j) ∧
    ∀ i (h : i < (c.A.names.take j).length), ∀ t < (c.A.names.take j)[i].toUTF8.size,
      c.R (BitVec.ofNat 64 (fieldOf d (g 31 + BitVec.ofNat 64 (16 * i)) 0) + BitVec.ofNat 64 t) ∧
        (c.m0.dmem.get? (BitVec.ofNat 64 (fieldOf d (g 31 + BitVec.ofNat 64 (16 * i)) 0) +
          BitVec.ofNat 64 t)).isSome

/-- **After `finish_grow`** (`fgR`): the names' count `n` not zero; the result's tag (ghost 125)
the error `1`, no block, or `0` and the block of `16 n` bytes (ghost 126). -/
def PFgR (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.A.names.length ≠ 0 ∧ GA c 8 8 g ∧ ∃ new : List HeapBlock, SBase c new d ∧
    ((g 125 = 1#64 ∧ new = [] ∧ Host.refuses) ∨
      (g 125 = 0#64 ∧ 16 * c.A.names.length + 8 ≤ 2 ^ 63 ∧
        new = [(g 126, 16 * c.A.names.length)]))

/-- **At the names' loop's head** (`l44`, and `x43` before it): name `j` next, the bytes left past
the first `j` names (ghost 123). -/
def PL44 (c : SC) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  j < c.A.names.length ∧ SBase c (vecBlock 16 c.A.names.length (g 31).toNat) d ∧
    NamesJ c d.dmem g j ∧ g 123 = BitVec.ofNat 64 (c.tot - c.off j) ∧ GA c 8 8 g

/-- **After `from_utf8`** (`u8R`): name `j`'s byte count (ghost 129), the bytes left past it (133),
`from_utf8`'s `Ok` and the name's `&str` (130 to 132). -/
def PU8R (c : SC) (j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  j < c.A.names.length ∧ SBase c (vecBlock 16 c.A.names.length (g 31).toNat) d ∧
    NamesJ c d.dmem g j ∧ g 129 = BitVec.ofNat 64 (c.sz j) ∧
    g 133 = BitVec.ofNat 64 (c.tot - c.off j - c.sz j) ∧ g 130 = 0#64 ∧
    g 131 = BitVec.ofNat 64 (c.aptr 3 + c.off j) ∧ g 132 = BitVec.ofNat 64 (c.sz j) ∧ GA c 8 8 g

/-- **Phase C's start** (`c56`): the names' `Vec` holding the input's names, its buffer `start`'s. -/
def PC56 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  SBase c (vecBlock 16 (g 30).toNat (g 31).toNat) d ∧ NamesVec c d.dmem g c.A.names ∧ GA c 8 8 g

end

end

end ProverX64V3Clmul.Shim.StartK
