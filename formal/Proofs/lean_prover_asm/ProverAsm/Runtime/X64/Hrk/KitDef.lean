module

public import ProverAsm.Runtime.Word
public import ProverX64V3Clmul.KeccakGkr.Frame
public import Elf.X64.Sym

/-!
# Part of `Kit` (x86-64)

Declarations of `ProverAsm.Runtime.X64.Hrk.Kit`:
`wordAt_self`, `bytes`, `wordAt_of_bytes`, `load_word`, `wordOf_eq_ofBytes`, `not_inRange_of_apart`, `apart_of_off`, `wfRo_split`, `inRange_at`, `word_written`, `inRange_off`, `scratchRet_down`.
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le toNat_add_of_lt scratchRet_iff)

public section

/-- A byte of a range is an offset in it. -/
theorem inRange_off {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ i < n, p = a + BitVec.ofNat 64 i :=
  ⟨(p - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- The `i`th byte of a range that does not wrap around is in it. -/
theorem inRange_at {a : BitVec 64} {n i : Nat} (hn : NoWrap a n) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hn
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hi

/-- Two ranges with no byte in common are apart. -/
theorem apart_of_off {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h : ∀ i < n, ¬ InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  refine Classical.byContradiction fun hc ↦ ?_
  by_cases hle : a.toNat ≤ b.toNat
  · refine h (b.toNat - a.toNat) (by omega) ?_
    rw [Sym.inRange_iff hb, toNat_add_of_lt (by omega)]
    omega
  · refine h 0 hn ?_
    rw [Sym.inRange_iff hb, toNat_add_of_lt (by omega)]
    omega

/-- A byte of a range is not in a range apart from it. -/
theorem not_inRange_of_apart {a b p : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (h : Apart a n b k) (hp : InRange a n p) : ¬ InRange b k p := fun hq ↦ by
  rw [Sym.inRange_iff ha] at hp
  rw [Sym.inRange_iff hb] at hq
  unfold Apart at h
  omega

/-- The `n` bytes from `a`, read as `wordOf` reads them, are their little-endian number. -/
private theorem wordOf_eq_ofBytes (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a n = Nat.ofBytes ((List.range n).map fun i ↦ (d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hw : wordOf d a n = ((List.range n).map fun i ↦
        ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum := rfl
    rw [wordOf, List.range_succ, List.map_append, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [natOfBytes_append_single, List.length_map, List.length_range, ← hw, ih, Nat.mul_comm]

/-- A load of a word of the environment's memory. -/
theorem load_word {env : Env} {r off n v : Nat} {a : BitVec 64} (ha : env.base r + BitVec.ofNat 64 off = a)
    (h : WordAt env.mem0 a n v) : env.load r off n = BitVec.ofNat 64 v := by
  rw [← h.2, ← ha, Env.load, ofBytes_natCast, BitVec.ofInt_natCast, wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- A word holds its number. -/
theorem wordAt_self {d : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) : WordAt d a n (wordOf d a n) :=
  ⟨h, rfl⟩

/-- A word of a changed memory, from a write's bytes. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64} {n : Nat} (hn : x.toNat < 256 ^ n)
    (h : ∀ i < n, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : WordAt d a n x.toNat :=
  wordAt_of_digits hn fun i hi ↦ by rw [h i hi, byteOf, Nat.pow_mul]

/-- The bytes of a word, as a walk's state names them. -/
theorem _root_.ProverAsm.Runtime.WordAt.bytes {d : DataMem} {b x : BitVec 64} {o n : Nat}
    (h : WordAt d (b + BitVec.ofNat 64 o) n x.toNat) :
    ∀ i < n, d.get? (b + BitVec.ofNat 64 (o + i)) = some (byteOf x i) := fun i hi ↦ by
  rw [← addr_add, h.byte hi, byteOf, Nat.pow_mul]

/-- The word a walk leaves where it wrote `v`. -/
theorem word_written [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) {r o n : Nat}
    {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (hle : o + n ≤ sz) {v : Sym}
    (hw : ∀ i < n, findWrite r (o + i) S.mem = some (v, i)) (hv : (v.eval env).toNat < 256 ^ n) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) n (v.eval env).toNat :=
  wordAt_of_bytes hv fun i hi ↦ by
    have := hm.bytesAt_write hb hle hw i (by simpa using hi)
    simpa only [List.getElem_map, List.getElem_range] using this

/-- The stack of a state whose RSP is `j` bytes lower lies in the entry's. -/
theorem scratchRet_down {m0 m : MachineData} {S j S' : Nat} (h0 : StackOk m0 S) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j)
    (hj : j + S' ≤ S) {p : BitVec 64} (hp : scratchRet m S' p) : scratchRet m0 S p := by
  have h1 := h0.1
  have h2 := h0.2.1
  have hn : (rspOf m).toNat = (rspOf m0).toNat - j := by rw [hr, toNat_sub_of_le (by omega)]
  rw [scratchRet_iff (by omega) (by omega), hn] at hp
  rw [scratchRet_iff h1 h2]
  omega

/-- **The environment of a walk**: its regions are the written ones `Ws`, pairwise apart, then the read-only ones
`Rs`, each apart from those. -/
theorem wfRo_split {env : Env} (Ws Rs : List (BitVec 64 × Nat)) (hr : env.regions = Ws ++ Rs)
    (hro : env.roRegions = List.range' Ws.length Rs.length)
    (hm : ∀ r ∈ Ws ++ Rs, Mapped env.mem0 r.1 r.2 ∧ NoWrap r.1 r.2)
    (hw : Ws.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (hwr : ∀ w ∈ Ws, ∀ r ∈ Rs, Apart w.1 w.2 r.1 r.2) :
    env.WFRo where
  noWrap r b n hb := (hm (b, n) (hr ▸ List.mem_of_getElem? hb)).2
  mapped r b n hb := (hm (b, n) (hr ▸ List.mem_of_getElem? hb)).1
  disjointOf r r' b b' n n' hr1 hne hb hb' := by
    rw [hr] at hb hb'
    have hlt : r < Ws.length := by
      refine Classical.byContradiction fun hc ↦ hr1 ?_
      obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.mp hb
      rw [List.length_append] at h
      rw [hro, List.mem_range'_1]
      omega
    rw [List.getElem?_append_left hlt] at hb
    obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.mp hb
    by_cases hlt' : r' < Ws.length
    · rw [List.getElem?_append_left hlt'] at hb'
      obtain ⟨_, he'⟩ := List.getElem?_eq_some_iff.mp hb'
      rw [List.pairwise_iff_getElem] at hw
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := hw r r' hlt hlt' h
        rw [he, he'] at this
        exact this
      · have := hw r' r hlt' hlt h
        rw [he, he'] at this
        exact this.symm
    · rw [List.getElem?_append_right (by omega)] at hb'
      exact hwr _ (List.mem_of_getElem? hb) _ (List.mem_of_getElem? hb')

end

end ProverAsm.Runtime.Hrk
