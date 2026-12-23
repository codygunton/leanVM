module

public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): a `Krow`'s fields

`rowFields_keccak_mem`: a field of a `KECCAK` step's row (`rowFields`) is a placed fill, a count,
the fill, the pc, `fp` or the bytecode count, at its offset. `krow_fields`: the words a `Krow` push
leaves at its row make the step's `rowFields`, for the counts and bytecode count the row holds
(`counts_exist`, by induction on the count over an opaque value function, so the kernel never
evaluates a list of `wordOf` terms).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Row

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (sub_mapped)
open ProverAsm.Model.Trace (Emit)

@[expose] public section

/-- **A `Krow`'s field**: of a step `e` whose instruction is a `KECCAK`, with counts `cs` and
bytecode count `br`, a field of its row is placed fill `i < 4` at `8 i`, count `i` at `32 + 4 i`,
the fill at `152`, the pc and `fp` at `160`, `164`, or the bytecode count at `168`. -/
theorem rowFields_keccak_mem {e : Emit} {cs : List Nat} {br : Nat}
    (hk : ∃ a b c' d' g h' i', e.ins = .keccak a b c' d' g h' i') {f : Nat × Nat × Nat}
    (hf : f ∈ rowFields e cs br) :
    (∃ i < 4, f = (8 * i, 8, (e.placed[i]!).toNat)) ∨
      (∃ i < cs.length, f = (32 + 4 * i, 4, cs.getD i 0)) ∨ f = (152, 8, e.fill.toNat) ∨
      f = (160, 4, e.pc.toNat) ∨ f = (164, 4, e.fp.toNat) ∨ f = (168, 4, br) := by
  obtain ⟨a, b, c', d', g, h', i', hI⟩ := hk
  simp only [rowFields, hI, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false] at hf
  rcases hf with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | rfl | rfl | rfl | rfl)
  · exact .inl ⟨i, hi, rfl⟩
  · exact .inr (.inl ⟨i, hi, rfl⟩)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr (.inl rfl))))
  · exact .inr (.inr (.inr (.inr (.inr rfl))))

/-- A mapped word holds its own value (`wordOf`). Used so that no concrete `wordOf` term sits in a
list the kernel would evaluate. -/
theorem wordAt_self {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) :
    WordAt d a n (wordOf d a n) := ⟨h, rfl⟩

/-- **`N` values as a list**: if `P i (v i)` for every `i < N`, some list of length `N` has
`P i` at each index. `v` stays opaque, so the kernel never evaluates the list. -/
theorem counts_exist (P : Nat → Nat → Prop) (v : Nat → Nat) :
    ∀ N, (∀ i < N, P i (v i)) → ∃ cs : List Nat, cs.length = N ∧ ∀ i < N, P i (cs.getD i 0)
  | 0, _ => ⟨[], rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | N + 1, hm => by
    obtain ⟨cs, hl, hw⟩ := counts_exist P v N fun i hi ↦ hm i (by omega)
    refine ⟨cs ++ [v N], by rw [List.length_append, hl]; rfl, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact hw i hi
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]
      exact hm i hi

/-- **A `Krow`'s fields** (`rowFields`, table `5`): at a mapped row whose words hold the placed
fills at `8 i`, the fill at `152`, the pc and `fp` at `160`, `164`, some counts and bytecode count
make the step `e`'s fields. -/
theorem krow_fields {d : DataMem} {row : BitVec 64} {e : Emit} (htab : tableOf e.ins = 5)
    (hmap : Mapped d row 176)
    (hpl : ∀ i < 4, WordAt d (row + BitVec.ofNat 64 (8 * i)) 8 (e.placed[i]!).toNat)
    (hf : WordAt d (row + BitVec.ofNat 64 152) 8 e.fill.toNat)
    (hpc : WordAt d (row + BitVec.ofNat 64 160) 4 e.pc.toNat)
    (hfp : WordAt d (row + BitVec.ofNat 64 164) 4 e.fp.toNat) :
    ∃ (cs : List Nat) (br : Nat), cs.length = countsOf e.ins ∧
      ∀ f ∈ rowFields e cs br, WordAt d (row + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
  have hk : ∃ a b c' d' g h' i', e.ins = .keccak a b c' d' g h' i' := by
    revert htab; cases e.ins <;> simp [tableOf]
  have hN : countsOf e.ins = 30 := by
    obtain ⟨a, b, c', d', g, h', i', hI⟩ := hk
    rw [hI]; rfl
  obtain ⟨cs, hl, hw⟩ := counts_exist
    (fun i w ↦ WordAt d (row + BitVec.ofNat 64 (32 + 4 * i)) 4 w)
    (fun i ↦ wordOf d (row + BitVec.ofNat 64 (32 + 4 * i)) 4) (countsOf e.ins)
    fun i hi ↦ wordAt_self (sub_mapped hmap (by omega))
  refine ⟨cs, wordOf d (row + BitVec.ofNat 64 168) 4, hl, fun f hf' ↦ ?_⟩
  rcases rowFields_keccak_mem hk hf' with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl
  · exact hpl i hi
  · exact hw i (by omega)
  · exact hf
  · exact hpc
  · exact hfp
  · exact wordAt_self (sub_mapped (o := 168) (n := 4) hmap (by decide))

end

#guard_axioms krow_fields

end ProverX64V3Clmul.Execute.WalkMem.E5.Row
