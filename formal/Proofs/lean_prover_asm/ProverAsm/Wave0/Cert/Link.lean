import Elf.X64.Ud2Size

/-!
# From the parts to the trusted checker's result

- `checkLinked_iff`: what `checkLinkedElfX64` returns is the layout that the discovery finds, and `verifyX64Elf` accepts
  it. So a check of a supplied layout gives `verifyX64Elf` alone; the discovery is a second fact.
- `verify_of_parts`: `verifyX64Elf` from its eight checks.
- `codeSecs_of`, `codeSec_of`: the code check from one certificate for each function.
-/

namespace Wave0.Cert

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge

theorem checkLinked_iff {spec : X64ElfSpec} {bs : ByteArray} {hints : List (String × Nat)} {fold : Bool}
    {lay : X64ElfLayout} : checkLinkedElfX64 spec bs hints fold = .ok lay ↔
      (∃ d, discoverX64ElfLayout spec bs hints = .ok d ∧ lay = { d with rodataFold := fold }) ∧
        verifyX64Elf spec bs lay = .ok () := by
  unfold checkLinkedElfX64
  constructor
  · intro h
    obtain ⟨d, hd, h⟩ := bind_ok h
    obtain ⟨⟨⟩, hv, h⟩ := bind_ok h
    cases h
    exact ⟨⟨d, hd, rfl⟩, hv⟩
  · rintro ⟨⟨d, hd, rfl⟩, hv⟩
    rw [hd]
    simp only [bind, Except.bind, hv]
    rfl

theorem verify_of_parts {spec : X64ElfSpec} {bs : ByteArray} {lay : X64ElfLayout} (h0 : lay.structuralOk spec = true)
    (h1 : x64TlsLayoutCheck spec bs lay = .ok ()) (h2 : x64RodataCheck spec bs lay = .ok ())
    (h3 : x64RelroPlaceCheck spec lay = .ok ()) (h4 : x64ImageBaseCheck spec bs = .ok ())
    (h5 : x64DataAlignCheck spec lay = .ok ()) (h6 : x64StaticExtCheck spec bs lay = .ok ())
    (h7 : x64Low31Check spec lay = .ok ()) (h8 : verifyX64ElfBytes spec bs lay = .ok ()) :
    verifyX64Elf spec bs lay = .ok () := by
  unfold verifyX64Elf
  rw [h0]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind, h1, h2, h3, h4, h5, h6, h7, h8]

theorem codeSecs_of {spec : X64ElfSpec} {elf : File} {lay : X64ElfLayout} {lk : Label → Option Nat}
    (h : ∀ x ∈ (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes,
      x64CodeSecCheck spec elf lk x.1.1.1 x.1.1.2 x.1.2 x.2 = .ok ()) : x64CodeSecsCheck spec elf lay lk = .ok () := by
  unfold x64CodeSecsCheck
  generalize (spec.codeFns.zip lay.codeAddrs).zip lay.instrSizes = xs at h ⊢
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨⟨name, prog⟩, va⟩, szs⟩ := x
    have h1 := h _ List.mem_cons_self
    dsimp only at h1
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.forIn_cons, bind, Except.bind, h1, pure, Except.pure] at h2 ⊢
    exact h2

theorem codeSec_of {spec : X64ElfSpec} {elf : File} {lk : Label → Option Nat} {name : String} {prog : Program}
    {va n : Nat} {szs : List Nat} {s : ByteArray} (hn : szs.foldl (· + ·) 0 = n) (ha : va % functionAlign = 0)
    (hx : elf.isExecNonWritable va n = true) (hr : elf.noRelasInRange va n = true)
    (hs : elf.vaddrToSlice va n = some s) (hm : matchX64Program s va prog lk spec.allowExt = .ok szs) :
    x64CodeSecCheck spec elf lk name prog va szs = .ok () := by
  unfold x64CodeSecCheck
  simp only [hn, ha, hx, hr, hs, hm, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind]
  rfl

end Wave0.Cert
