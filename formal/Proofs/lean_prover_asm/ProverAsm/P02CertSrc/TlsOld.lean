module

public import ProverAsm.P02CertSrc.TlsBridge
public import ProverAsm.P02CertSrc.OldChecker
public import ProverAsm.P02CertSrc.OldNames
public import ProverAsm.P02CertSrc.LoadedNames
public import ProverAsm.P02CertSrc.OldGot
import ProverAsm.Heavy

/-!
# The old checker's TLS segment, from the certificate's `tlsBlock`

`seg_of_block`: for a parsed file with `tlsBlock f = some k`, the old checker's `x64TlsSegment` (which reads the program headers from the bytes, `x64PhdrTypeVaMemAlign`) is the one `PT_TLS` header with its address, size and alignment,
the alignment is `0`, `1` or divides the address, and `k` is the size rounded up to the alignment (`x64TlsAlignUp`). It uses `parse_phdrs`, bridge (a).
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 ProverAsm.Runtime.X64

public section

/-- What `tlsBlock f = some k` says, unfolded. -/
theorem block_inv {f : File} {k : Nat} (hk : tlsBlock f = some k) :
    ∃ i p u, (List.range f.phdrs.length).filter (fun i ↦ f.phdrs[i]?.any (·.pType == 7)) = [i] ∧ f.phdrs[i]? = some p ∧
      readU64LE f.bytes (f.ehdr.ePhoff + f.ehdr.ePhentsize * i + 48) = some u ∧
      (u.toNat ≤ 1 ∨ (u.toNat &&& (u.toNat - 1) = 0 ∧ p.pVaddr % u.toNat = 0)) ∧
      k = (if u.toNat ≤ 1 then p.pMemsz else (p.pMemsz + u.toNat - 1) / u.toNat * u.toNat) ∧
      p.pFilesz ≤ p.pMemsz ∧ k < 2 ^ 31 ∧
      (f.ehdr.eType == ET_EXEC || f.ehdr.eType == ET_DYN &&
        Option.any (fun x => x.any fun e => e.1 == DT_FLAGS_1 && e.2 &&& DF_1_PIE != 0) f.dynEntries) = true := by
  unfold tlsBlock at hk
  split at hk
  · next i hi =>
    obtain ⟨p, hp, hk⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨u, hu, hk⟩ := Option.bind_eq_some_iff.mp hk
    dsimp only at hk
    split_ifs at hk with h1 h2 h3
    · obtain rfl := Option.some.inj hk
      simp only [Bool.and_eq_true] at h2
      obtain ⟨⟨⟨hexe, -⟩, hfs⟩, hk31⟩ := h2
      exact ⟨i, p, u, hi, hp, hu, .inl h1, by simp [h1], Nat.ble_eq.mp hfs, by simpa [h1] using Nat.blt_eq.mp hk31, hexe⟩
    · obtain rfl := Option.some.inj hk
      simp only [Bool.and_eq_true] at h3
      obtain ⟨⟨⟨hexe, hal⟩, hfs⟩, hk31⟩ := h3
      refine ⟨i, p, u, hi, hp, hu, ?_, by simp [h1], Nat.ble_eq.mp hfs, by simpa [h1] using Nat.blt_eq.mp hk31, hexe⟩
      simp only [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true, beq_iff_eq] at hal
      rcases hal with h | h
      · exact absurd h h1
      · exact .inr h
  · cases hk


private theorem filterMap_filter {α β : Type} (g : α → Option β) (Q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, Q a = false → g a = none) → l.filterMap g = (l.filter Q).filterMap g
  | [], _ => rfl
  | a :: r, hz => by
    have ih := filterMap_filter g Q r fun b hb ↦ hz b (List.mem_cons_of_mem _ hb)
    rw [List.filterMap_cons, List.filter_cons]
    cases hq : Q a
    · simp [hz a List.mem_cons_self hq, ih]
    · simp only [ite_true, List.filterMap_cons]
      cases g a <;> simp [ih]

/-- **The old checker's TLS segment is the one that `tlsBlock` found.** -/
theorem seg_of_block {bs : ByteArray} {f : File} {k : Nat} (hf : parse bs = .ok f) (hk : tlsBlock f = some k) :
    ∃ va memsz al, OldElf.x64TlsSegment bs = some (va, memsz, al) ∧ (al ≤ 1 ∨ va % al = 0) ∧ OldElf.x64TlsAlignUp memsz al = k := by
  obtain ⟨hb, hlen, hgood⟩ := parse_phdrs hf
  unfold GoodPh at hgood
  obtain ⟨i, p, u, hi, hp, hu, hal, hkv, hfs, hk31, hexe⟩ := block_inv hk
  rw [hb] at hu
  have hlt : i < f.phdrs.length := (List.getElem?_eq_some_iff.mp hp).1
  have hi' : i ∈ (List.range f.phdrs.length).filter (fun i ↦ f.phdrs[i]?.any (·.pType == 7)) := by rw [hi]; simp
  have h7 : p.pType == 7 := by
    have := (List.mem_filter.mp hi').2
    simpa [hp] using this
  obtain ⟨p', hp', r1, r2, r3⟩ := hgood i hlt
  obtain rfl : p = p' := Option.some.inj (hp.symm.trans hp')
  obtain ⟨x, hx, hx2⟩ := Option.map_eq_some_iff.mp r2
  obtain ⟨y, hy, hy2⟩ := Option.map_eq_some_iff.mp r3
  have e : OldElf.x64PhdrTypeVaMemAlign bs f i = some (p.pType, p.pVaddr, p.pMemsz, u.toNat) := by
    unfold OldElf.x64PhdrTypeVaMemAlign
    have hu' : readU64LE bs (f.ehdr.ePhoff + i * f.ehdr.ePhentsize + 48) = some u := by rwa [Nat.mul_comm i]
    simp only [r1, hx, hy, hu', hx2, hy2, bind, Option.bind, pure]
  have hz : ∀ i' ∈ List.range f.ehdr.ePhnum, (f.phdrs[i']?.any (·.pType == 7)) = false →
      (match OldElf.x64PhdrTypeVaMemAlign bs f i' with
        | some (t, va, msz, al) => if t == OldElf.PT_TLS then some (va, msz, al) else none
        | none => none) = none := by
    intro i' hm hq
    have hl : i' < f.phdrs.length := by rw [hlen]; exact List.mem_range.mp hm
    obtain ⟨p', hp', t1, -, -⟩ := hgood i' hl
    cases hh : OldElf.x64PhdrTypeVaMemAlign bs f i' with
    | none => rfl
    | some r =>
      obtain ⟨t, va, msz, al⟩ := r
      have ht : t = p'.pType := by
        unfold OldElf.x64PhdrTypeVaMemAlign at hh
        dsimp only at hh
        obtain ⟨t', ht', hr⟩ := Option.bind_eq_some_iff.mp hh
        obtain ⟨_, _, hr2⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨_, _, hr3⟩ := Option.bind_eq_some_iff.mp hr2
        obtain ⟨_, _, hr4⟩ := Option.bind_eq_some_iff.mp hr3
        have := (Prod.mk.inj (Option.some.inj hr4)).1
        rw [← this]
        exact Option.some.inj (ht'.symm.trans t1)
      simp only [hp', Option.any_some] at hq
      simp [ht, OldElf.PT_TLS, hq]
  unfold OldElf.x64TlsSegment
  rw [hf]
  dsimp only
  rw [← hlen, filterMap_filter _ _ _ (by rw [hlen]; exact hz), hi]
  simp only [List.filterMap_cons, List.filterMap_nil, e]
  have h7' : (p.pType == OldElf.PT_TLS) = true := h7
  simp only [h7', ite_true]
  refine ⟨p.pVaddr, p.pMemsz, u.toNat, rfl, ?_, ?_⟩
  · rcases hal with h | ⟨-, h⟩
    · exact .inl h
    · exact .inr h
  · rw [hkv]
    unfold OldElf.x64TlsAlignUp
    rfl


/-- **A thread-local of the file, by the old checker's reads.** `hb`: the label `sym@DTPOFF` at `a` is the file's binding of `sym`
(`TlsBinding`). Then `x64TlsSegment` and `x64TlsSymValue` (bridges (a) and (b): the old checker reads the headers from the bytes and compares the names as bytes) give the segment and the value, and `a` is the thread-pointer offset
modulo `2 ^ 64`. -/
theorem tls_sym {bs : ByteArray} {f : File} {a : Nat} {sym : String} (hf : parse bs = .ok f) (hN : ∀ s ∈ f.symtab, Named s) (hsym : sym ≠ "")
    (hb : TlsBinding f (sym ++ "@DTPOFF") a) :
    ∃ va memsz al v, OldElf.x64TlsSegment bs = some (va, memsz, al) ∧ (al ≤ 1 ∨ va % al = 0) ∧ OldElf.x64TlsSymValue bs sym = some v ∧
      a % 2 ^ 64 = ((OldElf.x64TlsTpoff v memsz al) % (2 ^ 64 : Int)).toNat := by
  obtain ⟨s, p, k, hl, hfilt, i1, i2, i3, hph, hmem, hk, hmod⟩ := hb
  obtain ⟨va, memsz, al, hseg, hal, hk2⟩ := seg_of_block hf hk
  refine ⟨va, memsz, al, s.value, hseg, hal, ?_, ?_⟩
  · unfold OldElf.x64TlsSymValue
    rw [hf]
    dsimp only
    have hfe : f.symtab.filter (·.nameBytes == sym.toUTF8.data.toList) = f.symtab.filter (fun t ↦ t.name ++ "@DTPOFF" == sym ++ "@DTPOFF") :=
      List.filter_congr fun t ht ↦ by rw [named_beq (hN t ht) hsym, append_beq]
    rw [hfe, hfilt]
    have : OldElf.x64SymIsDefinedTls s = true := by
      simp only [OldElf.x64SymIsDefinedTls, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq]
      exact ⟨⟨i1, i2⟩, i3⟩
    simp [this]
  · unfold OldElf.x64TlsTpoff
    rw [hk2, ← hmod]
    omega

end

end ProverAsm.P02CertSrc
