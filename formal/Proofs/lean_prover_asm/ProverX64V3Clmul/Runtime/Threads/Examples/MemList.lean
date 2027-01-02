import ProverX64V3Clmul.Runtime.Threads.Examples.MemOf

/-!
# Memories from a list of words (threads, the examples)

`memOf ws` is the memory holding each word `(a, v, n)` of `ws` (the `n` bytes from `a` hold `v`, little-endian), the
first word of the list winning where two overlap. With the words' regions apart (`WsApart`):

- `memOf_get_in`: a byte of a word's region holds the word's byte;
- `memOf_word`: a word inside one word of the list, at offset `o` and width `w`, holds `v / 256 ^ o % 256 ^ w`;
- `memOf_isSome`: every byte of a word's region is mapped (no apartness needed);
- `memOf_cons_out`: a byte off the first word's region is the rest's;
- `inRange_nat`, `apart_nat`: regions that do not wrap, by their numbers.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 ProverAsm.Runtime

/-- **The memory of a list of words** `(a, v, n)`: the `n` bytes from `a` hold `v`; the first word wins. -/
def memOf : List (BitVec 64 × Nat × Nat) → DataMem
  | [] => ∅
  | e :: ws => fillW e.1 (byteOf e.2.1) e.2.2 (memOf ws)

/-- **The words' regions are apart** and none is longer than the address space. -/
def WsApart (ws : List (BitVec 64 × Nat × Nat)) : Prop :=
  ws.Pairwise (fun x y ↦ ∀ q, InRange x.1 x.2.2 q → ¬ InRange y.1 y.2.2 q) ∧ ∀ e ∈ ws, e.2.2 ≤ 2 ^ 64

theorem memOf_cons_get (e : BitVec 64 × Nat × Nat) (ws : List (BitVec 64 × Nat × Nat)) (he : e.2.2 ≤ 2 ^ 64)
    (q : BitVec 64) :
    (memOf (e :: ws)).get? q =
      if (q - e.1).toNat < e.2.2 then some (byteOf e.2.1 (q - e.1).toNat) else (memOf ws).get? q :=
  fillW_get e.1 (byteOf e.2.1) (memOf ws) e.2.2 he q

/-- A byte off the first word's region is the rest's. -/
theorem memOf_cons_out {e : BitVec 64 × Nat × Nat} {ws : List (BitVec 64 × Nat × Nat)} (he : e.2.2 ≤ 2 ^ 64)
    {q : BitVec 64} (hq : ¬ InRange e.1 e.2.2 q) : (memOf (e :: ws)).get? q = (memOf ws).get? q := by
  have hq' : ¬ (q - e.1).toNat < e.2.2 := hq
  simp only [memOf_cons_get e ws he q, hq', ↓reduceIte]

/-- **A byte of a word's region holds the word's byte.** -/
theorem memOf_get_in : ∀ {ws : List (BitVec 64 × Nat × Nat)}, WsApart ws → ∀ {e}, e ∈ ws → ∀ {q}, InRange e.1 e.2.2 q →
    (memOf ws).get? q = some (byteOf e.2.1 (q - e.1).toNat)
  | [], _, _, he, _, _ => absurd he List.not_mem_nil
  | x :: ws, ⟨hp, hn⟩, e, he, q, hq => by
    rcases List.mem_cons.mp he with rfl | he'
    · have hq' : (q - e.1).toNat < e.2.2 := hq
      simp only [memOf_cons_get e ws (hn e List.mem_cons_self) q, hq', ↓reduceIte]
    · have hx : ¬ InRange x.1 x.2.2 q := fun h ↦ (List.pairwise_cons.mp hp).1 e he' q h hq
      rw [memOf_cons_out (hn x List.mem_cons_self) hx]
      exact memOf_get_in ⟨(List.pairwise_cons.mp hp).2, fun y hy ↦ hn y (List.mem_cons_of_mem _ hy)⟩ he' hq

/-- **Every byte of a word's region is mapped.** -/
theorem memOf_isSome : ∀ {ws : List (BitVec 64 × Nat × Nat)}, (∀ e ∈ ws, e.2.2 ≤ 2 ^ 64) → ∀ {e}, e ∈ ws →
    ∀ {q}, InRange e.1 e.2.2 q → ((memOf ws).get? q).isSome
  | [], _, _, he, _, _ => absurd he List.not_mem_nil
  | x :: ws, hn, e, he, q, hq => by
    by_cases hx : (q - x.1).toNat < x.2.2
    · simp only [memOf_cons_get x ws (hn x List.mem_cons_self) q, hx, ↓reduceIte, Option.isSome_some]
    · rw [memOf_cons_out (hn x List.mem_cons_self) hx]
      rcases List.mem_cons.mp he with rfl | he'
      · exact absurd hq hx
      · exact memOf_isSome (fun y hy ↦ hn y (List.mem_cons_of_mem _ hy)) he' hq

theorem byteOf_div (v o i : Nat) : byteOf (v / 256 ^ o) i = byteOf v (o + i) := by
  simp only [byteOf, Nat.div_div_eq_div_mul, ← Nat.pow_add]

/-- A byte at `a + o + i` of a region from `a` of `n ≤ 2 ^ 64` bytes, `o + i < n`. -/
theorem inRange_off {a : BitVec 64} {n o i : Nat} (hn : n ≤ 2 ^ 64) (h : o + i < n) :
    InRange a n (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i - a).toNat = o + i := by
  have e : (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i - a).toNat = o + i := by
    rw [show a + BitVec.ofNat 64 o + BitVec.ofNat 64 i - a = BitVec.ofNat 64 (o + i) by
      rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by unfold InRange; rw [e]; exact h, e⟩

/-- **A word inside one word of the list**: at offset `o`, width `w`. -/
theorem memOf_word {ws : List (BitVec 64 × Nat × Nat)} (hA : WsApart ws) {e : BitVec 64 × Nat × Nat} (he : e ∈ ws)
    {o w : Nat} (hw : o + w ≤ e.2.2) :
    WordAt (memOf ws) (e.1 + BitVec.ofNat 64 o) w (e.2.1 / 256 ^ o % 256 ^ w) := by
  refine wordAt_of_bytes fun i hi ↦ ?_
  obtain ⟨hin, e'⟩ := inRange_off (a := e.1) (hA.2 e he) (show o + i < e.2.2 by omega)
  rw [memOf_get_in hA he hin, e', byteOf_div]

/-- **A word inside one word of the rest**, none of its bytes in the first word's region. -/
theorem memOf_word_tail {x : BitVec 64 × Nat × Nat} {ws : List (BitVec 64 × Nat × Nat)} (hx : x.2.2 ≤ 2 ^ 64)
    (hA : WsApart ws) {e : BitVec 64 × Nat × Nat} (he : e ∈ ws) {o w : Nat} (hw : o + w ≤ e.2.2)
    (hout : ∀ i < w, ¬ InRange x.1 x.2.2 (e.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) :
    WordAt (memOf (x :: ws)) (e.1 + BitVec.ofNat 64 o) w (e.2.1 / 256 ^ o % 256 ^ w) := by
  refine wordAt_of_bytes fun i hi ↦ ?_
  obtain ⟨hin, e'⟩ := inRange_off (a := e.1) (hA.2 e he) (show o + i < e.2.2 by omega)
  rw [memOf_cons_out hx (hout i hi), memOf_get_in hA he hin, e', byteOf_div]

/-- **A word inside the first word** of the list. -/
theorem memOf_head_word {x : BitVec 64 × Nat × Nat} {ws : List (BitVec 64 × Nat × Nat)} (hx : x.2.2 ≤ 2 ^ 64)
    {o w : Nat} (hw : o + w ≤ x.2.2) :
    WordAt (memOf (x :: ws)) (x.1 + BitVec.ofNat 64 o) w (x.2.1 / 256 ^ o % 256 ^ w) := by
  refine wordAt_of_bytes fun i hi ↦ ?_
  obtain ⟨-, e'⟩ := inRange_off (a := x.1) hx (show o + i < x.2.2 by omega)
  have hoi : o + i < x.2.2 := by omega
  simp only [memOf_cons_get x ws hx, e', hoi, ↓reduceIte, byteOf_div]

/-- A byte `i < n` from `a` is in the region of `n` bytes from `a`. -/
theorem inRange_add {a : BitVec 64} {n i : Nat} (hn : n ≤ 2 ^ 64) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  have := (inRange_off (a := a) (o := 0) hn (show 0 + i < n by omega)).1
  rwa [show a + BitVec.ofNat 64 0 = a by simp] at this

/-- A word of the list itself. -/
theorem memOf_word0 {ws : List (BitVec 64 × Nat × Nat)} (hA : WsApart ws) {e : BitVec 64 × Nat × Nat} (he : e ∈ ws)
    (hv : e.2.1 < 256 ^ e.2.2) : WordAt (memOf ws) e.1 e.2.2 e.2.1 := by
  have h := memOf_word hA he (o := 0) (w := e.2.2) (by omega)
  simp only [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hv] at h
  rwa [show e.1 + BitVec.ofNat 64 0 = e.1 by simp] at h

/-- Bytes all `0` hold the word `0`. -/
theorem wordAt_zero {d : DataMem} {a : BitVec 64} {w : Nat}
    (h : ∀ i < w, d.get? (a + BitVec.ofNat 64 i) = some 0) : WordAt d a w 0 := by
  have := wordAt_of_bytes (v := 0) (n := w) (d := d) (a := a) fun i hi ↦ by
    rw [h i hi]; simp [byteOf]
  simpa using this

/-- **A region by its numbers**: a byte of a region that does not wrap is between its ends. -/
theorem inRange_nat {a q : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64) (h : InRange a n q) :
    a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := by
  unfold InRange at h
  rw [BitVec.toNat_sub] at h
  have := q.isLt
  have := a.isLt
  by_cases hq : a.toNat ≤ q.toNat
  · rw [show 2 ^ 64 - a.toNat + q.toNat = (q.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- A byte between a region's ends is in it. -/
theorem inRange_of_nat {a q : BitVec 64} {n : Nat} (h1 : a.toNat ≤ q.toNat) (h2 : q.toNat < a.toNat + n) :
    InRange a n q := by
  unfold InRange
  rw [BitVec.toNat_sub, show 2 ^ 64 - a.toNat + q.toNat = (q.toNat - a.toNat) + 2 ^ 64 by have := a.isLt; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by have := q.isLt; omega)]
  omega

/-- **Regions apart by their numbers.** -/
theorem apart_nat {a b : BitVec 64} {n m : Nat} (ha : a.toNat + n ≤ 2 ^ 64) (hb : b.toNat + m ≤ 2 ^ 64)
    (h : a.toNat + n ≤ b.toNat ∨ b.toNat + m ≤ a.toNat) : ∀ q, InRange a n q → ¬ InRange b m q := fun q h1 h2 ↦ by
  have := inRange_nat ha h1
  have := inRange_nat hb h2
  omega

/-- **A region by its numbers, at given numbers** `A` (its first byte) and `N` (its width). -/
theorem inR {a q : BitVec 64} {n : Nat} (A N : Nat) (h : InRange a n q) (ha : a.toNat = A := by decide)
    (hn : n = N := by decide) (hw : A + N ≤ 2 ^ 64 := by decide) : A ≤ q.toNat ∧ q.toNat < A + N := by
  subst ha hn
  exact inRange_nat hw h

/-- A region whose first and last bytes are in a region that does not wrap, above its own width, does not wrap. -/
theorem noWrap_of_in {a b : BitVec 64} {n m : Nat} (hn : 0 < n) (hb : b.toNat + m ≤ 2 ^ 64) (hnb : n ≤ b.toNat)
    (h0 : InRange b m a) (h1 : InRange b m (a + BitVec.ofNat 64 (n - 1))) : a.toNat + n ≤ 2 ^ 64 := by
  have k0 := inRange_nat hb h0
  have k1 := inRange_nat hb h1
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega)] at k1
  by_contra hc
  rw [show a.toNat + (n - 1) = (a.toNat + (n - 1) - 2 ^ 64) + 2 ^ 64 by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)] at k1
  omega

/-- An address plus two offsets, not wrapping, by its number. -/
theorem toNat_add3 {a : BitVec 64} {o i : Nat} (h : a.toNat + o + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = a.toNat + o + i := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show a.toNat + o < 2 ^ 64 by omega), Nat.mod_eq_of_lt h]

/-- A byte of a region is its first byte when the region has one byte. -/
theorem eq_of_inRange1 {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  unfold InRange at h
  bv_omega

/-- A region of some bytes holds its first byte. -/
theorem inRange_self {a : BitVec 64} {n : Nat} (hn : 0 < n) : InRange a n a := by
  unfold InRange
  simpa using hn

/-- Byte `j` of `0`. -/
theorem byteOf_zero (j : Nat) : byteOf 0 j = 0 := by simp [byteOf]

/-- **Regions of two lists apart**, each list's bytes between its bounds, the bounds apart. -/
theorem sep {x y : List (BitVec 64 × Nat)} {a b c d : Nat}
    (hx : ∀ r ∈ x, ∀ q, InRange r.1 r.2 q → a ≤ q.toNat ∧ q.toNat < b)
    (hy : ∀ r ∈ y, ∀ q, InRange r.1 r.2 q → c ≤ q.toNat ∧ q.toNat < d) (h : b ≤ c ∨ d ≤ a) :
    ∀ r ∈ x, ∀ r' ∈ y, ∀ q, InRange r.1 r.2 q → ¬ InRange r'.1 r'.2 q := fun r hr r' hr' q h1 h2 ↦ by
  have := hx r hr q h1
  have := hy r' hr' q h2
  omega

/-- **Words apart by their numbers**: their regions pairwise apart as intervals, none wrapping. -/
theorem wsApart_of_nat {ws : List (BitVec 64 × Nat × Nat)}
    (hp : ws.Pairwise fun x y ↦ x.1.toNat + x.2.2 ≤ y.1.toNat ∨ y.1.toNat + y.2.2 ≤ x.1.toNat)
    (hn : ∀ e ∈ ws, e.1.toNat + e.2.2 ≤ 2 ^ 64) : WsApart ws :=
  ⟨List.Pairwise.imp_of_mem (fun {x y} hx hy h ↦ apart_nat (hn x hx) (hn y hy) h) hp,
    fun e he ↦ by have := hn e he; omega⟩

end ProverAsm.Threads.Examples
