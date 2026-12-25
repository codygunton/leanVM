module

public import Bridge.Elf.X64.BinaryBridge

/-!
# The dynamic loader's GOT slots are apart

`x64LoaderSlot_apart`: where the ELF check finds the loader's slot of two symbols (`File.loaderSlotCheck`), the two
slots share no byte. The check accepts a slot only with one relocation on its 8 bytes, and that one names the symbol.
-/

public section

namespace NativeRustcX64.BinaryBridge

open NativeRustc.Binary NativeRustc.Binary.Elf64

/-- Whether the relocation `r` of `f` is a `GLOB_DAT` or `JUMP_SLOT` one of the symbol `sym`. -/
private abbrev named (f : File) (sym : String) (r : Rela) : Bool :=
  (r.rType == R_X86_64_GLOB_DAT || r.rType == R_X86_64_JUMP_SLOT) &&
    (f.dynsym[r.symIdx.toNat]?.any (·.nameBytes == sym.toUTF8.data.toList))

/-- An accepted slot has one relocation of its symbol, at its address, and one relocation on its 8 bytes. -/
private theorem loaderSlotCheck_relas {f : File} {sym : String} {s : Nat} (h : f.loaderSlotCheck sym = .ok s) :
    ∃ r r0, f.relas.filter (named f sym) = [r] ∧ r.offset = s ∧ f.relas.filter (f.relaTouches s 8) = [r0] := by
  unfold File.loaderSlotCheck at h
  dsimp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (obtain rfl := Except.ok.inj h
       rename_i _ r h1 _ _ _ r0 h2 _ _ _ _
       exact ⟨r, r0, h1, rfl, h2⟩)
    | exact absurd h (by simp)

/-- A `GLOB_DAT` or `JUMP_SLOT` relocation at `o` touches each range of 8 bytes that meets `[o, o + 8)`. -/
private theorem named_touches {f : File} {sym : String} {r : Rela} (h : named f sym r = true) {s : Nat}
    (h1 : r.offset < s + 8) (h2 : s < r.offset + 8) : f.relaTouches s 8 r = true := by
  have ht : r.rType = R_X86_64_GLOB_DAT ∨ r.rType = R_X86_64_JUMP_SLOT := by
    simp only [named, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact h.1
  have hw : relaWidth f.ehdr.eMachine f.dynsym r = some 8 ∨ relaWidth f.ehdr.eMachine f.dynsym r = none := by
    unfold relaWidth
    dsimp only
    rcases ht with ht | ht <;> rw [ht] <;> split
    · exact .inl rfl
    · split <;> exact .inr rfl
    · exact .inl rfl
    · split <;> exact .inr rfl
  unfold File.relaTouches
  rcases hw with hw | hw <;> rw [hw]
  simp only [Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- **The loader's slots of two symbols are apart**: each slot's 8 bytes have one relocation, and it names one symbol. -/
theorem x64LoaderSlot_apart {elfBytes : ByteArray} {l l' : Label} {s s' : Nat} (hl : x64LoaderSlot elfBytes l = some s)
    (hl' : x64LoaderSlot elfBytes l' = some s') (hne : l ≠ l') : s + 8 ≤ s' ∨ s' + 8 ≤ s := by
  unfold x64LoaderSlot at hl hl'
  rcases hp : NativeRustc.Binary.Elf64.parse elfBytes with e | f
  · rw [hp] at hl
    exact absurd hl (by simp [bind, Except.bind])
  · rw [hp] at hl hl'
    have key : ∀ {l : Label} {s : Nat},
        (match (Except.ok f : Except String File) >>= fun elf ↦ elf.loaderSlotCheck l with
        | .ok slot => some slot
        | .error _ => none) = some s → f.loaderSlotCheck l = .ok s := by
      intro l s h
      change (match f.loaderSlotCheck l with
        | .ok slot => some slot
        | .error _ => none) = some s at h
      split at h
      · rename_i heq
        rw [heq, Option.some.inj h]
      · exact absurd h (by simp)
    obtain ⟨r, r0, h1, rfl, h2⟩ := loaderSlotCheck_relas (key hl)
    obtain ⟨r', -, h1', rfl, -⟩ := loaderSlotCheck_relas (key hl')
    have m := List.mem_filter.mp (h1 ▸ List.mem_singleton_self r)
    have m' := List.mem_filter.mp (h1' ▸ List.mem_singleton_self r')
    refine Decidable.byContradiction fun hc ↦ hne ?_
    have t : r ∈ f.relas.filter (f.relaTouches r.offset 8) :=
      List.mem_filter.mpr ⟨m.1, named_touches m.2 (by omega) (by omega)⟩
    have t' : r' ∈ f.relas.filter (f.relaTouches r.offset 8) :=
      List.mem_filter.mpr ⟨m'.1, named_touches m'.2 (by omega) (by omega)⟩
    rw [h2] at t t'
    obtain rfl : r = r' := (List.mem_singleton.mp t).trans (List.mem_singleton.mp t').symm
    have n := m.2
    have n' := m'.2
    simp only [named, Bool.and_eq_true] at n n'
    obtain ⟨y, hy, hn⟩ := (Option.any_eq_true _ _).mp n.2
    obtain ⟨y', hy', hn'⟩ := (Option.any_eq_true _ _).mp n'.2
    obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
    have e := (beq_iff_eq.mp hn).symm.trans (beq_iff_eq.mp hn')
    exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp e))

end NativeRustcX64.BinaryBridge
