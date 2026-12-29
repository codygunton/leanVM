import ProverAsm.Wave0.PairSize
import Bridge.Elf.X64.BinaryBridge

/-!
# Program headers and slices of an ELF file

- `parse_headers`: an accepted file's `phdrs` are those that `parseEhdr` and `parsePhdrsAux` read from its bytes. These
  two do not read the dynamic section, so they also decode a library that `parse` rejects.
- `loadSegments_unique`: with page-disjoint `PT_LOAD` segments, an address is in one segment only.
- `slice_agree`: two slices of a file agree on each address that both hold.
-/

namespace Wave0.LoadBind

open NativeRustc.ElfWitness NativeRustcX64 NativeRustc.Binary.X64 NativeRustc.Binary.Elf64
open NativeRustcX64.BinaryBridge

theorem ite_ok {α : Type} {c : Prop} {inst : Decidable c} {a b x : α} (h : @ite α c inst a b = x) :
    (c ∧ a = x) ∨ (¬ c ∧ b = x) := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; exact .inl ⟨hc, h⟩
  · rw [ite_eq_right hc] at h; exact .inr ⟨hc, h⟩

theorem pure_ok {α : Type} {a b : α} (h : (pure a : Except String α) = .ok b) : a = b := Except.ok.inj h

/-- **The program headers of a file, decoded from its bytes alone.** -/
def Headers (f : File) : Prop :=
  parseEhdr f.bytes = .ok f.ehdr ∧ (0 < f.ehdr.ePhnum → 56 ≤ f.ehdr.ePhentsize) ∧
    f.ehdr.ePhoff + f.ehdr.ePhnum * f.ehdr.ePhentsize ≤ f.bytes.size ∧
    parsePhdrsAux f.bytes f.ehdr.ePhoff f.ehdr.ePhentsize f.ehdr.ePhnum 0 [] = .ok f.phdrs

theorem parse_tail {bs : ByteArray} {eh : Ehdr} {phdrs : List Phdr} {shdrs : List Shdr} {f : File}
    (h : (do
      let symtab ← collectSymtab bs shdrs
      let (dynsym, relas) ← parseDynamic bs eh phdrs shdrs
      for r in relas do
        if (relaWidth eh.eMachine dynsym r).isNone then
          throw s!"unsupported dynamic relocation type {r.rType} at {hexNat r.offset}"
      pure ({ bytes := bs, ehdr := eh, phdrs, shdrs, symtab, dynsym, relas } : File)) = Except.ok f) :
    f.bytes = bs ∧ f.ehdr = eh ∧ f.phdrs = phdrs := by
  obtain ⟨symtab, -, h⟩ := bind_ok h
  obtain ⟨⟨dynsym, relas⟩, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain rfl := pure_ok h
  exact ⟨rfl, rfl, rfl⟩

/-- **`parse` reads the program headers with `parseEhdr` and `parsePhdrsAux`.** -/
theorem parse_headers {bs : ByteArray} {f : File} (h : NativeRustc.Binary.Elf64.parse bs = .ok f) :
    f.bytes = bs ∧ Headers f := by
  unfold NativeRustc.Binary.Elf64.parse at h
  obtain ⟨eh, h1, h⟩ := bind_ok h
  obtain ⟨-, h⟩ | ⟨-, h⟩ := ite_ok h
  · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
  obtain ⟨-, h⟩ | ⟨he, h⟩ := ite_ok h
  · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
  obtain ⟨-, h⟩ | ⟨hs, h⟩ := ite_ok h
  · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
  obtain ⟨phdrs, h2, h⟩ := bind_ok h
  have key : f.bytes = bs ∧ f.ehdr = eh ∧ f.phdrs = phdrs := by
    clear h1 h2 he hs
    obtain ⟨-, h⟩ | ⟨-, h⟩ := ite_ok h
    · obtain ⟨_, -, h⟩ := bind_ok h
      exact parse_tail h
    obtain ⟨-, h⟩ | ⟨-, h⟩ := ite_ok h
    · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
    obtain ⟨-, h⟩ | ⟨-, h⟩ := ite_ok h
    · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
    obtain ⟨raw, -, h⟩ := bind_ok h
    dsimp only at h
    generalize raw[eh.eShstrndx]? = o at h
    cases o with
    | none =>
      obtain ⟨_, -, h⟩ := bind_ok h
      exact parse_tail h
    | some _ =>
      obtain ⟨_, -, h⟩ := bind_ok h
      exact parse_tail h
  obtain ⟨rfl, rfl, rfl⟩ := key
  refine ⟨rfl, h1, fun h0 => ?_, by omega, h2⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt] at he
  exact he h0

theorem alignDown_le (x : Nat) : pageAlignDown x PAGE_SIZE ≤ x := by
  unfold pageAlignDown PAGE_SIZE
  omega

theorem le_alignUp (x : Nat) : x ≤ pageAlignUp x PAGE_SIZE := by
  unfold pageAlignUp PAGE_SIZE
  omega

theorem loadSegment_bounds {f : File} (hd : f.loadSegmentsDisjoint = true) {p : Phdr} (hp : p ∈ f.loadSegments) :
    p.pFilesz ≤ p.pMemsz ∧ p.pOffset + p.pFilesz ≤ f.bytes.size ∧ p.pVaddr + p.pMemsz < 2 ^ 64 := by
  unfold File.loadSegmentsDisjoint at hd
  simp only [Bool.and_eq_true] at hd
  have h := List.all_eq_true.mp hd.1 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have := le_alignUp (p.pVaddr + p.pMemsz)
  omega

/-- **An address is in one `PT_LOAD` segment only.** -/
theorem loadSegments_unique {f : File} (hd : f.loadSegmentsDisjoint = true) {p q : Phdr} (hp : p ∈ f.loadSegments)
    (hq : q ∈ f.loadSegments) {x : Nat} (h1 : p.pVaddr ≤ x) (h2 : x < p.pVaddr + p.pMemsz) (h3 : q.pVaddr ≤ x)
    (h4 : x < q.pVaddr + q.pMemsz) : p = q := by
  unfold File.loadSegmentsDisjoint at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  by_cases hij : i = j
  · subst hij; rfl
  have h := List.all_eq_true.mp (List.all_eq_true.mp hd.2 i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [beq_iff_eq, hij, ite_false, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    decide_eq_true_eq] at h
  have a1 := alignDown_le (f.loadSegments[i]).pVaddr
  have a2 := alignDown_le (f.loadSegments[j]).pVaddr
  have b1 := le_alignUp ((f.loadSegments[i]).pVaddr + (f.loadSegments[i]).pMemsz)
  have b2 := le_alignUp ((f.loadSegments[j]).pVaddr + (f.loadSegments[j]).pMemsz)
  omega

theorem readU8_some {bs : ByteArray} {i : Nat} (h : i < bs.size) : readU8 bs i = some bs[i] := by
  unfold readU8
  rw [dite_eq_left h]
  rfl

theorem sliceBytes_read {bs s : ByteArray} {a n : Nat} (h : sliceBytes bs a n = some s) :
    s.size = n ∧ ∀ i < n, readU8 s i = readU8 bs (a + i) := by
  unfold sliceBytes at h
  split at h
  · rename_i hle
    cases h
    have hsz : (bs.extract a (a + n)).size = n := by
      rw [ByteArray.size_extract]
      omega
    refine ⟨hsz, fun i hi => ?_⟩
    rw [readU8_some (by omega), readU8_some (by omega), ByteArray.getElem_extract]
  · cases h

/-- **What a slice holds**: the bytes of one `PT_LOAD` segment's file range. -/
theorem slice_segment {f : File} {V N : Nat} {s : ByteArray} (h : f.vaddrToSlice V N = some s) :
    s.size = N ∧ ∃ p ∈ f.loadSegments, p.pVaddr ≤ V ∧ V + N ≤ p.pVaddr + p.pFilesz ∧
      ∀ i < N, readU8 s i = readU8 f.bytes (p.pOffset + (V + i - p.pVaddr)) := by
  unfold File.vaddrToSlice at h
  split at h
  · cases h
  · rename_i p hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hsz, hr⟩ := sliceBytes_read h
    refine ⟨hsz, p, hm, hp.1.1, hp.1.2, fun i hi => ?_⟩
    rw [hr i hi]
    congr 1
    omega

/-- **Two slices agree on an address that both hold.** -/
theorem slice_agree {f : File} (hd : f.loadSegmentsDisjoint = true) {V N W M : Nat} {s t : ByteArray}
    (hs : f.vaddrToSlice V N = some s) (ht : f.vaddrToSlice W M = some t) {x : Nat} (h1 : V ≤ x) (h2 : x < V + N)
    (h3 : W ≤ x) (h4 : x < W + M) : readU8 s (x - V) = readU8 t (x - W) := by
  obtain ⟨-, p, hp, p1, p2, pr⟩ := slice_segment hs
  obtain ⟨-, q, hq, q1, q2, qr⟩ := slice_segment ht
  have bp := loadSegment_bounds hd hp
  have bq := loadSegment_bounds hd hq
  have e : p = q := loadSegments_unique hd hp hq (x := x) (by omega) (by omega) (by omega) (by omega)
  subst e
  rw [pr _ (by omega), qr _ (by omega)]
  congr 2
  omega

/-- An accepted file's segments are page-disjoint, and each code function's slice matches its program. -/
theorem verify_code {spec : X64ElfSpec} {elfBytes : ByteArray} {lay : X64ElfLayout}
    (hok : verifyX64Elf spec elfBytes lay = .ok ()) :
    ∃ elf, NativeRustc.Binary.Elf64.parse elfBytes = .ok elf ∧ elf.loadSegmentsDisjoint = true ∧
      ∀ i (hi : i < spec.codeFns.length), ∃ slice lk,
        elf.vaddrToSlice (lay.codeAddrs.getD i 0) ((lay.instrSizes.getD i []).foldl (· + ·) 0) = some slice ∧
        matchX64Program slice (lay.codeAddrs.getD i 0) spec.codeFns[i].2 lk spec.allowExt =
          .ok (lay.instrSizes.getD i []) := by
  have h := verifyX64Elf_bytes hok
  unfold verifyX64ElfBytes at h
  obtain ⟨elf, hp, h⟩ := bind_ok h
  obtain ⟨_, hh, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, hc, -⟩ := bind_ok h
  refine ⟨elf, hp, ?_, fun i hi => ?_⟩
  · unfold x64HeaderCheck at hh
    obtain ⟨-, hh⟩ | ⟨-, hh⟩ := ite_ok hh
    · obtain ⟨_, ht, -⟩ := bind_ok hh; cases ht
    obtain ⟨-, hh⟩ | ⟨hd, -⟩ := ite_ok hh
    · obtain ⟨_, ht, -⟩ := bind_ok hh; cases ht
    simpa using hd
  · have hst' := verifyX64Elf_structuralOk hok
    simp only [X64ElfLayout.structuralOk, Bool.and_eq_true, decide_eq_true_eq] at hst'
    obtain ⟨⟨⟨⟨⟨⟨⟨hlenC, hlenS⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hst'
    have hiZ : i < ((spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes).length := by
      simp [hlenC, hlenS, hi]
    have h := x64CodeSecsCheck_ok hc _ (List.getElem_mem hiZ)
    simp only [List.getElem_zip] at h
    have hgetC : lay.codeAddrs.getD i 0 = lay.codeAddrs[i] := by
      simp [List.getD, show i < lay.codeAddrs.length by omega]
    have hgetS : lay.instrSizes.getD i [] = lay.instrSizes[i] := by
      simp [List.getD, show i < lay.instrSizes.length by omega]
    rw [hgetC, hgetS]
    unfold x64CodeSecCheck at h
    simp only at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · next slice hsl =>
      obtain ⟨dec, hm, h⟩ := bind_ok h
      refine ⟨slice, _, hsl, hm.trans ?_⟩
      split at h
      · cases h
      · next hne =>
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
        rw [hne]
    · cases h

end Wave0.LoadBind
