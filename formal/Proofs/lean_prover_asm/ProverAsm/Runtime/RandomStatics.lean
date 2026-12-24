module

public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.Ranges

/-!
# `hashmap_random_keys`' state between calls (untrusted)

`RandomInit`, `hashmap_random_keys`' entry state, has a part a call writes and a part it only reads:

- `RandomStatics` (the two flags and `DEVICE`'s `Once` word) holds at the program's start
  (`randomStatics_of_fresh`), survives any change that keeps the three statics' bytes
  (`RandomStatics.of_agree`), and a return gives it again (`HrkPost`).
- `RandomWords`, the read-only words a call reads (`DEVICE`'s vtable slot, std's `is_interrupted` slot,
  the GOT slots of `hrkLibcSyms`), lies outside `hrkWrites` (`RandomInit`'s `Pairwise`), none of the
  runtime's memory and off the call's stack, so a return keeps it (`randomWords_of_post`).

`RandomInit.of_parts` assembles a next call's `RandomInit` from the two and the next caller's own stack
and ownership clauses.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

variable [Kraken.Labels]

/-! ## The statics -/

/-- At the program's start (`Fresh`: the image's bytes, `Rodata.lean`'s `proverData`) `hashmap_random_keys`'
statics are valid: both flags `1`, `DEVICE`'s `Once` word `3`. -/
theorem randomStatics_of_fresh {d : DataMem}
    (ha : ProverAsm.Statement.X64.Fresh d hrkAvail) (hi : ProverAsm.Statement.X64.Fresh d hrkInsecure)
    (hd : ProverAsm.Statement.X64.Fresh d hrkDevice) : RandomStatics d := by
  have at0 : ∀ (a : BitVec 64) (i : Nat), a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 0 + BitVec.ofNat 64 (0 + i) :=
    fun a i ↦ by rw [add_ofNat_add, Nat.zero_add, Nat.zero_add]
  refine ⟨⟨1, Nat.le_refl 1, ?_⟩, ⟨1, Nat.le_refl 1, ?_⟩, .inl ?_⟩
  · have hr := ha (hrkAvail, [NativeRustcX64.BinaryBridge.RelroItem.bytes [1]])
      (List.mem_of_getElem? (i := 8) rfl) rfl 0 (by decide)
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    rw [at0]
    refine (hr (0 + i) (by simp; omega)).trans ?_
    match i, hi with
    | 0, _ => rfl
  · have hr := hi (hrkInsecure, [NativeRustcX64.BinaryBridge.RelroItem.bytes [1]])
      (List.mem_of_getElem? (i := 9) rfl) rfl 0 (by decide)
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    rw [at0]
    refine (hr (0 + i) (by simp; omega)).trans ?_
    match i, hi with
    | 0, _ => rfl
  · have hr := hd (hrkDevice, [NativeRustcX64.BinaryBridge.RelroItem.bytes [3, 0, 0, 0, 0, 0, 0, 0]])
      (List.mem_of_getElem? (i := 10) rfl) rfl 0 (by decide)
    refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    rw [at0]
    refine (hr (0 + i) (by simp; omega)).trans ?_
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl

/-- **The statics survive** a change of memory that keeps their bytes (`getrandomStatics`). -/
theorem RandomStatics.of_agree {d d' : DataMem} (h : RandomStatics d)
    (hag : ∀ r ∈ getrandomStatics, ∀ i < r.2,
      d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i)) :
    RandomStatics d' := by
  obtain ⟨⟨a, ha, hwa⟩, ⟨b, hb, hwb⟩, hd⟩ := h
  have hD := hag _ List.mem_cons_self
  have hA := hag _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hI := hag _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨⟨a, ha, WordAt.of_agree hwa hA⟩, ⟨b, hb, WordAt.of_agree hwb hI⟩, ?_⟩
  have hD4 : ∀ i < 4, d'.get? ((Kraken.label! hrkDevice).toBitVec + BitVec.ofNat 64 i) =
      d.get? ((Kraken.label! hrkDevice).toBitVec + BitVec.ofNat 64 i) :=
    fun i hi ↦ hD i (show i < 8 by omega)
  exact hd.imp (fun h ↦ WordAt.of_agree h hD4) (fun h ↦ WordAt.of_agree h hD4)

/-! ## The read-only words -/

/-- The regions `hashmap_random_keys` reads and does not write (`hrkRegions` after `hrkWrites`). -/
def hrkReads : List (BitVec 64 × Nat) :=
  [((Kraken.label! hrkDeviceVtable).toBitVec + 32#64, 8), ((Kraken.label! hrkOsTable).toBitVec, 24)] ++
    hrkLibcSyms.map fun l ↦ (gotAddr l, 8)

theorem hrkRegions_eq : hrkRegions = hrkWrites ++ hrkReads := by
  unfold hrkRegions hrkReads
  rw [List.append_assoc]

/-- **The read-only words** `RandomInit` asks of a call: `DEVICE`'s vtable slot, std's `is_interrupted`
slot, and the GOT slots of `hrkLibcSyms`. -/
def RandomWords (d : DataMem) : Prop :=
  WordAt d ((Kraken.label! hrkDeviceVtable).toBitVec + 32#64) 8
      (Kraken.label! hrkDeviceClosure).toBitVec.toNat ∧
    WordAt d ((Kraken.label! hrkOsTable).toBitVec + 16#64) 8
      (Kraken.label! hrkIsInterrupted).toBitVec.toNat ∧
    ∀ l ∈ hrkLibcSyms, WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat

/-- The words of `RandomWords`: `DEVICE`'s vtable slot, std's `is_interrupted` slot (at `16` of `hrkOsTable`)
and the GOT slots of `hrkLibcSyms`. -/
def hrkWords : List (BitVec 64 × Nat) :=
  [((Kraken.label! hrkDeviceVtable).toBitVec + 32#64, 8), ((Kraken.label! hrkOsTable).toBitVec + 16#64, 8)] ++
    hrkLibcSyms.map fun l ↦ (gotAddr l, 8)

/-- `RandomWords` survives a change of memory outside `X`, when no byte of `hrkWords` is in `X`. -/
theorem RandomWords.of_sameOutside {d d' : DataMem} {X : BitVec 64 → Prop} (h : RandomWords d)
    (hs : SameOutside d d' X) (hX : ∀ r ∈ hrkWords, ∀ i < r.2, ¬ X (r.1 + BitVec.ofNat 64 i)) :
    RandomWords d' := by
  obtain ⟨hv, ho, hg⟩ := h
  exact ⟨WordAt.of_agree hv fun i hi ↦ hs _ (hX _ List.mem_cons_self i hi),
    WordAt.of_agree ho fun i hi ↦ hs _ (hX _ (List.mem_cons_of_mem _ List.mem_cons_self) i hi),
    fun l hl ↦ WordAt.of_agree (hg l hl) fun i hi ↦
      hs _ (hX _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun l ↦ (gotAddr l, 8)) hl)) i hi)⟩

/-- `RandomInit` is its statics, its read-only words, and its places (`RandomInit`'s last two clauses). -/
theorem RandomInit.of_parts {S : Nat} {σ : RtState} {m : MachineData} (hs : RandomStatics m.dmem)
    (hw : RandomWords m.dmem) (hpw : hrkRegions.Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2))
    (hloc : ∀ r ∈ hrkRegions, NoWrap r.1 r.2 ∧
      ∀ i < r.2, ¬ scratchRet m S (r.1 + BitVec.ofNat 64 i) ∧ ¬ σ.own (r.1 + BitVec.ofNat 64 i)) :
    RandomInit S σ m :=
  ⟨hs, hw.1, hw.2.1, hw.2.2, hpw, hloc⟩

theorem RandomInit.words {S : Nat} {σ : RtState} {m : MachineData} (h : RandomInit S σ m) :
    RandomWords m.dmem :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- **A return keeps the read-only words**: `hashmap_random_keys` from a `RandomInit` state to a return
meeting `HrkPost` leaves `RandomWords` and `RandomStatics` holding. Each read-only byte is mapped, none
of the runtime's (`RandomInit`), off the scratch stack (off `scratchRet`), and in no region of
`hrkWrites` (`RandomInit`'s `Pairwise`), so `RtPost`'s frame keeps it. -/
theorem randomWords_of_post {rt : Runtime} {S : Nat} {σ : RtState} {m m' : MachineData}
    (hI : RandomInit S σ m) (hP : HrkPost rt S σ m m') :
    RandomWords m'.dmem ∧ RandomStatics m'.dmem := by
  obtain ⟨⟨σ', hpost, -, -, -, hrs⟩, -⟩ := hP
  refine ⟨RandomWords.of_sameOutside hI.words hpost.2.2.2.1 fun r hr i hi ↦ ?_, hrs⟩
  obtain ⟨-, hv, ho, hg, hpw, hloc⟩ := hI
  rw [hrkRegions_eq] at hpw hloc
  -- a mapped byte of a region of `hrkReads` is outside `RtPost`'s frame
  have keep : ∀ R ∈ hrkReads, ∀ j < R.2, ∀ q, q = R.1 + BitVec.ofNat 64 j →
      (m.dmem.get? q).isSome → ¬ (σ.own q ∨ scratch m S q ∨ (∃ r' ∈ hrkWrites, InRange r'.1 r'.2 q) ∨
        (m.dmem.get? q).isNone) := by
    intro R hR j hj q hq hmap
    subst hq
    obtain ⟨hnw, hb⟩ := hloc R (List.mem_append_right _ hR)
    rintro (h | h | ⟨r', hr', h⟩ | h)
    · exact (hb j hj).2 h
    · refine (hb j hj).1 ?_
      unfold scratch InRange at h
      unfold scratchRet InRange
      omega
    · exact not_both_of_apart ((List.pairwise_append.mp hpw).2.2 r' hr' R hR)
        (hloc r' (List.mem_append_left _ hr')).1 hnw h (inRange_add hj)
    · rw [Option.isNone_iff_eq_none.mp h] at hmap
      cases hmap
  simp only [hrkWords, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hr
  rcases hr with (rfl | rfl) | ⟨l, hl, rfl⟩
  · exact keep _ List.mem_cons_self i hi _ rfl (hv.1 i hi)
  · exact keep _ (List.mem_cons_of_mem _ List.mem_cons_self) (16 + i) (show 16 + i < 24 by omega) _
      (add_ofNat_add _ 16 i) (ho.1 i hi)
  · exact keep _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun l ↦ (gotAddr l, 8)) hl)) i hi _ rfl
      ((hg l hl).1 i hi)

/-! ## The separations the image gives -/

/-- **What `hashmap_random_keys` writes is pairwise apart**, from the image's sections being apart
(`ImageSectionsApart`: the statics, `proverData`'s regions, pairwise apart). `DEVICE`, the two flags and
`OS_FUNCTIONS` are `proverData`'s entries `10`, `8`, `9` and `3`. -/
theorem hrkWrites_pairwise (h : ProverAsm.Statement.X64.ImageSectionsApart) :
    hrkWrites.Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) := by
  have hD := h.2.2.2
  have A : ∀ (i j : Nat) (r r' : BitVec 64 × Nat), (ProverAsm.Statement.X64.relroRegions ProverAsm.Statement.X64.proverData)[i]? = some r →
      (ProverAsm.Statement.X64.relroRegions ProverAsm.Statement.X64.proverData)[j]? = some r' → i < j →
      Apart r.1 r.2 r'.1 r'.2 := by
    intro i j r r' hi hj hij
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hj
    exact List.pairwise_iff_getElem.mp hD i j hi' hj' hij
  have os_av := A 3 8 _ _ rfl rfl (by decide)
  have os_in := A 3 9 _ _ rfl rfl (by decide)
  have os_dv := A 3 10 _ _ rfl rfl (by decide)
  have av_in := A 8 9 _ _ rfl rfl (by decide)
  have av_dv := A 8 10 _ _ rfl rfl (by decide)
  have in_dv := A 9 10 _ _ rfl rfl (by decide)
  unfold hrkWrites getrandomStatics
  simp only [List.cons_append, List.nil_append]
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact av_dv.symm
    · exact in_dv.symm
    · exact os_dv.symm
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact av_in
    · exact os_av.symm
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl
    exact os_in.symm

end

end ProverAsm.Runtime
