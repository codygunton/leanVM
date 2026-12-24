module

public import Elf.X64.Linear
public import Bridge.Elf.X64.Ud2

/-!
# The size of a `ud2` in an accepted layout (DecoderUd2 part 2, in progress)

`matchGo_ud2`: the sizes that `matchX64Program` returns give each `ud2` directive of the program the
size 2 under `instrSizeList` (from `decodeX64Instr_ud2` and `x64InstrMatches_ud2`). The size at the
actual verified placement (`verifyX64Elf_ud2Size`) also needs that an accepted ELF's
`matchX64Program` returned the layout's sizes; that step is not here yet.
-/

namespace NativeRustcX64.BinaryBridge

open Kraken NativeRustc.ElfWitness NativeRustcX64 NativeRustc.Binary.X64 NativeRustc.Binary.Elf64

@[expose] public section

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem instrSizeList_unsized {I C : Type} (d : Directive I C) (hd : sizedByLayout d = false)
    (ds : Program I C) (t : List Nat) : instrSizeList (d :: ds) t = 1 :: instrSizeList ds t := by
  cases t <;> simp [instrSizeList, hd]

theorem instrSizeList_sized {I C : Type} (d : Directive I C) (hd : sizedByLayout d = true)
    (ds : Program I C) (s : Nat) (t : List Nat) :
    instrSizeList (d :: ds) (s :: t) = max 1 s :: instrSizeList ds t := by
  simp [instrSizeList, hd]

/-- The sizes that `matchX64Program` returns give each `ud2` of the program the size 2. -/
theorem matchGo_ud2 (bytes : ByteArray) (vaddr : Nat) (lk : _root_.Label → Option Nat)
    (ae : _root_.Label → Bool) :
    ∀ (ds : _root_.Program) (off idx : Nat) (acc res : List Nat),
      matchX64Program.go bytes vaddr lk ae off idx acc ds = .ok res →
      ∃ tail, res = acc.reverse ++ tail ∧
        ∀ j : Nat, ds[j]? = some (Directive.instr (Instr.regular .W64 .W64 Operation.ud2) : _root_.Directive) →
          (instrSizeList ds tail)[j]? = some 2
  | [], off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], by simp [h], fun j hj => by simp at hj⟩
    · cases h
  | d :: ds, off, idx, acc, res, h => by
    rw [matchX64Program.go.eq_def] at h
    simp only at h
    split at h
    · next heq => cases heq
    · next l ds' heq =>
      cases heq
      obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae ds off (idx + 1) acc res h
      refine ⟨tail, hres, fun j hj => ?_⟩
      cases j with
      | zero => simp at hj
      | succ j => rw [instrSizeList_unsized _ rfl]; simpa using hq j (by simpa using hj)
    · next a ds' heq =>
      cases heq
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae ds _ (idx + 1) _ res h
          refine ⟨(a - (vaddr + off) % a) % a :: tail, by simp [hres], fun j hj => ?_⟩
          rw [instrSizeList_sized _ rfl]
          cases j with
          | zero => simp at hj
          | succ j => simpa using hq j (by simpa using hj)
    · next e ds' heq =>
      cases heq
      obtain ⟨⟨dec, len⟩, hdec, h⟩ := bind_ok h
      simp only at h
      split at h
      · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
      · split at h
        · obtain ⟨_, ht, -⟩ := bind_ok h; cases ht
        · next hm =>
          obtain ⟨tail, hres, hq⟩ := matchGo_ud2 bytes vaddr lk ae ds (off + len) (idx + 1) (len :: acc) res h
          refine ⟨len :: tail, by simp [hres], fun j hj => ?_⟩
          rw [instrSizeList_sized _ rfl]
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Directive.instr.injEq] at hj
            subst hj
            have hm' : x64InstrMatches (.regular .W64 .W64 .ud2) dec (vaddr + off) (vaddr + off + len) lk ae = true := by
              simpa using hm
            have hd := x64InstrMatches_ud2 hm'
            subst hd
            obtain ⟨-, -, rfl⟩ := decodeX64Instr_ud2 hdec
            rfl
          | succ j => simpa using hq j (by simpa using hj)
    · cases h

end

end NativeRustcX64.BinaryBridge
