module

public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverX64V3Clmul.Execute.WalkMem.E3.Common
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Entry
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): a `Krow`'s fields

`rowFields_keccak_mem`: a field of a `KECCAK` step's row (`rowFields`) is a placed fill, a count,
the fill, the pc, `fp` or the bytecode count, at its offset. `krow_fields`: the words a `Krow` push
leaves at its row make the step's `rowFields` for the counts and bytecode count they hold;
`krow_count`: a count, the `u32` half of the staged word it sits in (`wordAt_u32`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Row

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (sub_mapped)
open ProverAsm.Model.Trace (Emit countsOf)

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

/-- **A `u32` of a word**: the `o`th four bytes (`o < 2`) of an 8-byte word `v` hold
`v / 2^(32 o) % 2^32`. -/
theorem wordAt_u32 {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) {o : Nat}
    (ho : o < 2) : WordAt d (a + BitVec.ofNat 64 (4 * o)) 4 (v / 2 ^ (32 * o) % 2 ^ 32) := by
  rcases (show o = 0 ∨ o = 1 by omega) with rfl | rfl
  · have := E5.Pre.wordAt_low (n := 4) (m := 4) h
    simpa using this
  · have hv : v < 2 ^ 64 := by have := E1.wordAt_lt h; simpa using this
    have := E5.Pre.wordAt_high (n := 4) (m := 4) h
    rw [show (256 : Nat) ^ 4 = 2 ^ (32 * 1) by norm_num] at this
    rwa [Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega)]

/-- **A `Krow`'s count field from its staged word**: the row's word `4 + i / 2` (at `8 (4 + i / 2)`)
holding `v`, its `u32` at `32 + 4 i` is `v`'s half `i % 2`. -/
theorem krow_count {d : DataMem} {row : BitVec 64} {v i : Nat}
    (h : WordAt d (row + BitVec.ofNat 64 (8 * (4 + i / 2))) 8 v) :
    WordAt d (row + BitVec.ofNat 64 (32 + 4 * i)) 4 (v / 2 ^ (32 * (i % 2)) % 2 ^ 32) := by
  have := wordAt_u32 h (o := i % 2) (Nat.mod_lt _ (by decide))
  rwa [E5.Pre.off_add, show 8 * (4 + i / 2) + 4 * (i % 2) = 32 + 4 * i by omega] at this

/-- A step on table `5` (`KECCAK`) holds `30` counts. -/
theorem countsOf_tab5 {e : Emit} (h : tableOf e.ins = 5) : countsOf e.ins = 30 := by
  revert h
  cases e.ins <;> simp only [tableOf, countsOf] <;> intro h <;> first | omega | rfl

/-- **A `Krow`'s fields** (`rowFields`, table `5`) for the counts `cs` (`30`) and the bytecode count
`br`: at a row whose words hold the placed fills at `8 i`, the counts at `32 + 4 i`, the fill at
`152`, the pc and `fp` at `160`, `164`, `br` at `168`. -/
theorem krow_fields {d : DataMem} {row : BitVec 64} {e : Emit} {cs : List Nat} {br : Nat}
    (htab : tableOf e.ins = 5) (hcs : cs.length = 30)
    (hpl : ∀ i < 4, WordAt d (row + BitVec.ofNat 64 (8 * i)) 8 (e.placed[i]!).toNat)
    (hcn : ∀ i < 30, WordAt d (row + BitVec.ofNat 64 (32 + 4 * i)) 4 (cs.getD i 0))
    (hf : WordAt d (row + BitVec.ofNat 64 152) 8 e.fill.toNat)
    (hpc : WordAt d (row + BitVec.ofNat 64 160) 4 e.pc.toNat)
    (hfp : WordAt d (row + BitVec.ofNat 64 164) 4 e.fp.toNat)
    (hbr : WordAt d (row + BitVec.ofNat 64 168) 4 br) :
    ∀ f ∈ rowFields e cs br, WordAt d (row + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
  have hk : ∃ a b c' d' g h' i', e.ins = .keccak a b c' d' g h' i' := by
    revert htab; cases e.ins <;> simp [tableOf]
  intro f hf'
  rcases rowFields_keccak_mem hk hf' with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl
  · exact hpl i hi
  · exact hcn i (by omega)
  · exact hf
  · exact hpc
  · exact hfp
  · exact hbr

end

#guard_axioms krow_fields

end ProverX64V3Clmul.Execute.WalkMem.E5.Row
