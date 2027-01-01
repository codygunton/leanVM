module

public import ProverX64V3Clmul.Whir.BasisTerms.Blocks

/-!
# `Terms::lift`'s blocks: the patterns' tables, weights and sums

- `planar_byte`: a byte of a packed table is one of a limb of an entry.
- `Dat.tab`, `Dat.wt`: a pattern's table and its weight on a block. `tab_at`: a word of its table. `gs_at`: the weights.
- `pat_succ`, `pat_skip`: one more pattern in the sum of an element, and one whose weight is zero.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Contract.Whir (planar8 limbOf)
open ProverAsm.Statement.Whir (EsAt)

@[expose] public section

/-- Pattern `i`'s table, and its weight on block `h`. -/
def Dat.tab (D : Dat) (i : Nat) : Array E := D.tabs.getD i #[]
def Dat.wt (D : Dat) (h i : Nat) : E := D.gs.getD (D.tabs.length * h + i) 0

end

public section

/-! ## The sums -/

theorem pat_zero (D : Dat) (h x : Nat) : D.pat h x 0 = 0 := rfl

theorem pat_succ (D : Dat) (h x i : Nat) : D.pat h x (i + 1) = D.pat h x i + D.wt h i * (D.tab i).getD x 0 := by
  simp only [Dat.pat, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

theorem pat_skip {D : Dat} {h i : Nat} (hz : D.wt h i = 0) (x : Nat) : D.pat h x (i + 1) = D.pat h x i := by rw [pat_succ, hz, zero_mul, add_zero]

/-! ## The packed tables -/

theorem limbOf_bytes (x : E) {l o : Nat} (hl : l < 3) (ho : o < 8) : (limbOf x l).toBytes.getD o 0 = byteOf (limb x l) o := by
  rw [kBytes_get _ ho]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rfl

theorem planar_length (t : Array E) : (planar8 t).length = 192 * (t.size / 8) := by
  simp [planar8, List.length_flatMap, length_kBytes, List.sum_replicate, Nat.mul_comm]

/-- **A byte of a packed table.** -/
theorem planar_byte (t : Array E) {k e l o : Nat} (hk : k < t.size / 8) (he : e < 8) (hl : l < 3) (ho : o < 8) :
    (planar8 t).getD (192 * k + (96 * (e / 4) + 32 * l + 8 * (e % 4) + o)) 0 = byteOf (limb (t.getD (8 * k + e) 0) l) o := by
  unfold planar8
  rw [flat_get _ 192 (fun _ ↦ by simp [List.length_flatMap, length_kBytes]) _ k hk _ (by omega),
    show 96 * (e / 4) + 32 * l + 8 * (e % 4) + o = 96 * (e / 4) + (32 * l + (8 * (e % 4) + o)) by omega,
    flat_get _ 96 (fun _ ↦ by simp [List.length_flatMap, length_kBytes]) _ (e / 4) (by omega) _ (by omega),
    flat_get _ 32 (fun _ ↦ by simp [List.length_flatMap, length_kBytes]) _ l hl _ (by omega),
    flat_get _ 8 (fun _ ↦ length_kBytes _) _ (e % 4) (by omega) _ ho, show 8 * k + 4 * (e / 4) + e % 4 = 8 * k + e by omega]
  exact limbOf_bytes _ hl ho

/-! ## The patterns' memory -/

variable [Kraken.Labels] {A : BasisTermsAt} {D : Dat} {nB : Nat} {N : New} {c : Claim} {m : MachineData} {S h i : Nat} {d : DataMem}

theorem mem_gs : ((A.gb, D.gs.flatMap E.toBytes) : BitVec 64 × List UInt8) ∈ blks A D :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem mem_tb (hi : i < D.tabs.length) : ((A.tb i, planar8 (D.tab i)) : BitVec 64 × List UInt8) ∈ blks A D :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

theorem mem_pp (hi : i < D.tabs.length) : ((A.pp + BitVec.ofNat 64 (120 * i + 56), [(A.tb i).toNat, 128]) : BitVec 64 × List Nat) ∈ objs A D :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))

/-- The weights, as an array of elements. -/
theorem gs_at (hs : (jobN A D nB N).Src d) : EsAt d A.gb D.gs := by
  obtain ⟨h1, h2⟩ := hs.2.1 _ (mem_gs (A := A) (D := D))
  have hl : (D.gs.flatMap E.toBytes).length = 24 * D.gs.length := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
  simp only [hl] at h1
  exact ⟨h1, h2⟩

theorem wt_lt (hs : (jobN A D nB N).Src d) (hh : h < nB) (hi : i < D.tabs.length) : D.tabs.length * h + i < D.gs.length := by
  rw [hs.2.2.2.2.gs, Nat.mul_comm nB]
  calc _ < D.tabs.length * h + D.tabs.length := by omega
    _ = D.tabs.length * (h + 1) := (Nat.mul_succ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ hh

/-- **A word of pattern `i`'s table.** -/
theorem tab_at (hs : (jobN A D nB N).Src d) (hi : i < D.tabs.length) {k e l : Nat} (hk : k < 128) (he : e < 8) (hl : l < 3) :
    WordAt d (A.tb i + BitVec.ofNat 64 (192 * k + (96 * (e / 4) + 32 * l + 8 * (e % 4)))) 8 (limb ((D.tab i).getD (8 * k + e) 0) l).toNat := by
  obtain ⟨-, h2⟩ := hs.2.1 _ (mem_tb (A := A) hi)
  have hz : (D.tab i).size = 1024 := hs.2.2.2.2.tabs i hi
  have hl' : (planar8 (D.tab i)).length = 24576 := by rw [planar_length, hz]
  have h2 : BytesAt d (A.tb i) (planar8 (D.tab i)) := h2
  refine wordAt_of_bytes fun o ho ↦ ?_
  have hlt : 192 * k + (96 * (e / 4) + 32 * l + 8 * (e % 4)) + o < (planar8 (D.tab i)).length := by omega
  rw [add_ofNat_add, h2 _ hlt, ← planar_byte (D.tab i) (k := k) (by omega) he hl ho, ← List.getD_eq_getElem _ 0 hlt, Nat.add_assoc (192 * k)]

end

end ProverX64V3Clmul.Whir.BasisTerms
