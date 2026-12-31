module

public import ProverAsm.P02CertSrc.NamesFast
public import ProverAsm.Runtime.X64.Decoder.Reader
public import ProverAsm.Runtime.X64.LayoutShards
import all ProverAsm.P02CertSrc.NamesFast
import ProverAsm.Heavy

/-!
# A call of an entry, for the kernel

`EntryCall f lay spec label caller pc`: the layout has the entry `label` at some address `v`, and in the parsed file `f` the five bytes at `pc` are a decoded `call` of `v`: in code of the function `caller`
(a function symbol of the file whose range holds the five bytes), that can be executed and not written, and that no relocation touches.
`entryCall_of_fast`: tests on the literals (`siteK`) and the decoder's answer on the five bytes give it. The entry is the first label of the function number `i` of the layout.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime
open ProverAsm.Runtime.X64 Kraken.X64

@[expose] public section

/-- **A call of the entry `label` by the function `caller`, at `pc`.** A decoded call, not a tail jump; the named function of the file contains all five bytes. -/
def EntryCall (f : File) (lay : X64ElfLayout) (spec : X64ElfSpec) (label caller : Label) (pc : Nat) : Prop :=
  ∃ v, (label, v) ∈ lay.labelTable spec ∧
    ∃ s ∈ f.symtab, s.name = caller ∧ s.shndx ≠ SHN_UNDEF ∧ s.info &&& 0xF = 2 ∧ s.value ≤ pc ∧ pc + 5 ≤ s.value + s.size ∧
      f.isExecNonWritable pc 5 = true ∧ f.noRelasInRange pc 5 = true ∧
      ∃ bytes, f.vaddrToSlice pc 5 = some bytes ∧
        decodeX64Instr bytes 0 pc = .ok (.regular .W64 .W64 (.call (.rel (.int64 (Int64.ofNat v)))), 5)

/-- The function begins with the label with the number `k` and is at `v`. -/
def headAt (k v : Nat) (g : FnAt) : Bool :=
  match g.1.2 with
  | .label l :: _ => Nat.beq (labelKey l) k && Nat.beq g.2.1 v
  | _ => false

/-- A function symbol with the name `k` has the five bytes at `pc`. -/
def callerK (N : ProverAsm.Runtime.X64.Names) (k pc : Nat) : Bool :=
  (symsOf N k).any fun s ↦ !Nat.beq (shndxOf s) 0 && Nat.beq (infoOf s % 16) 2 && Nat.ble (valueOf s) pc && Nat.ble (pc + 5) (valueOf s + sizeOf' s)

/-- **The tests of `EntryCall`**: the entry `k` is at `v`, the five bytes at `pc` are at `o` in the file, in code of the caller, not relocated. -/
def siteK (C : ProverAsm.Runtime.X64.Ctx) (N : ProverAsm.Runtime.X64.Names) (fs : List FnAt) (k v i ck pc o : Nat) : Bool :=
  (fs[i]?).any (headAt k v) && callerK N ck pc && (match codeAt C pc 5 with
    | some o' => Nat.beq o' o
    | none => false) && (C.rels.hit pc 5).isEmpty

theorem any_some {α : Type} {p : α → Bool} : ∀ {o : Option α}, o.any p = true → ∃ a, o = some a ∧ p a = true
  | some a, h => ⟨a, rfl, h⟩

theorem labelKey_eq' {a b : Label} (h : labelKey a = labelKey b) : a = b :=
  beq_iff_eq.mp ((name_beq a b).trans (Nat.beq_eq ▸ h))

/-- **A number in `symsOf` is a symbol of the file.** -/
theorem sym_of {f : File} {C : ProverAsm.Runtime.X64.Ctx} {N : ProverAsm.Runtime.X64.Names} (h : NameTab f C N) {l : Label} {v : Nat} (hv : v ∈ symsOf N (labelKey l)) :
    ∃ s ∈ f.symtab, s.name = l ∧ infoOf v = s.info.toNat ∧ shndxOf v = s.shndx.toNat ∧ sizeOf' v = s.size ∧ valueOf v = s.value := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ((vals_perm h _).mem_iff.mpr hv)
  obtain ⟨hs, hn⟩ := List.mem_filter.mp hs
  exact ⟨s, hs, labelKey_eq' (Nat.eq_of_beq_eq_true hn), info_pack s, shndx_pack s, size_pack (h.sizes s hs)⟩

theorem and_info (x : UInt8) : (x &&& 0xF).toNat = x.toNat % 16 := by
  rw [UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

variable {f : File} {C : ProverAsm.Runtime.X64.Ctx} {N : ProverAsm.Runtime.X64.Names} {fs : List FnAt} {ts : List TabAt}

/-- The first label of a function is in the checker's table. -/
theorem head_table {g : FnAt} {l : Label} {ds : Program} (hg : g ∈ fs) (hl : g.1.2 = .label l :: ds) :
    (l, g.2.1) ∈ (layOf fs ts).labelTable (specOf fs ts) := by
  have h1 : ∀ l : List FnAt, ((l.map (·.1)).zip (l.map (·.2.1))).zip (l.map (·.2.2)) = l.map fun f ↦ ((f.1, f.2.1), f.2.2) :=
    fun l ↦ by induction l <;> simp_all
  unfold X64ElfLayout.labelTable specOf layOf
  dsimp only
  rw [h1, List.flatMap_map]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨g, hg, ?_⟩))
  dsimp only
  rw [hl]
  exact List.mem_cons_self

/-- **`EntryCall`, from the tests.** -/
theorem entryCall_of_fast (h : NameTab f C N) {label caller : Label} {pc v i o : Nat}
    (hs : siteK C N fs (labelKey label) v i (labelKey caller) pc o = true)
    (hd : decodeX64Instr ⟨((List.range 5).map fun j ↦ imgByte C.t (o + j)).toArray⟩ 0 pc =
      .ok (.regular .W64 .W64 (.call (.rel (.int64 (Int64.ofNat v)))), 5)) :
    EntryCall f (layOf fs ts) (specOf fs ts) label caller pc := by
  unfold siteK at hs
  simp only [Bool.and_eq_true] at hs
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hs
  refine ⟨v, ?_, ?_⟩
  · obtain ⟨g, hg, hh⟩ := any_some s1
    unfold headAt at hh
    split at hh
    · next l ds hl =>
      simp only [Bool.and_eq_true, Nat.beq_eq] at hh
      rw [← labelKey_eq' hh.1, ← hh.2]
      exact head_table (List.mem_of_getElem? hg) hl
    · cases hh
  · obtain ⟨x, hx, hc⟩ := List.any_eq_true.mp s2
    obtain ⟨s, hm, e1, e2, e3, e4, e5⟩ := sym_of h hx
    rw [e2, e3, e4, e5] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq, Nat.beq_eq] at hc
    split at s3
    · next o' ho =>
      obtain rfl := Nat.eq_of_beq_eq_true s3
      obtain ⟨c1, c2, c3⟩ := codeAt_ok h.toFileTab ho
      refine ⟨s, hm, e1, fun c ↦ hc.1.1.1 (congrArg UInt16.toNat c), UInt8.toNat_inj.mp ((and_info _).trans hc.1.1.2), hc.1.2, hc.2, c1,
        h.toFileTab.free_of s4, _, c2, ?_⟩
      have : f.bytes.extract o' (o' + 5) = ⟨((List.range 5).map fun j ↦ imgByte C.t (o' + j)).toArray⟩ := by
        rw [← h.toFileTab.extract_eq c3]
      rw [this]
      exact hd
    · cases s3

end

#guard_axioms entryCall_of_fast

end ProverAsm.P02CertSrc
