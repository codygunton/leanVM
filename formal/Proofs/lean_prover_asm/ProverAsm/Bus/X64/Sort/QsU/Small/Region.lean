module

public import ProverAsm.Bus.X64.Sort.QsU.Small.Walks
public import ProverAsm.Bus.X64.Sort.QsU.Small.Facts
public import ProverAsm.Bus.X64.Sort.QsU.TurnStep
public import ProverAsm.Bus.X64.Sort.QsU.Small.Ret
public import ProverAsm.Bus.X64.Sort.SmallP.Lists

/-!
# `small_sort_network`'s regions

`cur` (`n` elements, from `2` to `32`) is presorted and insertion-sorted in one region, all of it below `18` elements,
else its halves in turn (`w`: the second). A region's elements (`src`) start at `rlo n w` in `cur`, `rln n w` of them.
At a region's cut (`Rg`) the slice holds `pre`, the first half sorted (`A`, when at the second), the region's
current elements and the rest of `cur`; the frame `h`, `v`, `v + 8 h`, `n`, `n - h`, the region's base ghost 24.

`to_c`: a leaf into a small sort's cut, its only region beyond the GOT slot inside the slice. `region_put`: a leaf
writing the frame and region 2 (`m` words at element `j` of the slice) changes the slice's words there alone.
-/

namespace ProverAsm.Bus.X64.Sort.QsU.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.Sort.QsU (F Le labels0 got_keep got_regOk got_apart_sl len_bound)
open ProverAsm.Bus.X64.Sort.QsL (σOf limOf)
open ProverAsm.Bus.X64.Sort.SmallP (Ins)
open ProverAsm.Model.Sort.Net (MM run)

set_option Elab.async false

@[expose] public section

/-- A region's first element in `cur`: `0`, or `h` for the second half (`w`). -/
def rlo (n : Nat) (w : Bool) : Nat := if w then n / 2 else 0

/-- A region's length: all of `cur` below `18` elements, else a half. -/
def rln (n : Nat) (w : Bool) : Nat := if n < 18 then n else if w then n - n / 2 else n / 2

/-- A region's elements. -/
def src (cur : List Nat) (w : Bool) : List Nat := (cur.drop (rlo cur.length w)).take (rln cur.length w)

theorem rlo_rln {n : Nat} {w : Bool} (hw : w = true → 18 ≤ n) : rlo n w + rln n w ≤ n := by
  unfold rlo rln; cases w <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> simp_all <;> omega

theorem src_length {cur : List Nat} {w : Bool} (hw : w = true → 18 ≤ cur.length) :
    (src cur w).length = rln cur.length w := by
  have := rlo_rln hw; simp only [src, List.length_take, List.length_drop]; omega

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData)

/-- **At a region's cut**: the slice `pre ++ A ++ R ++ rest`, `A` the first half sorted when at the second (`w`),
`R` the region's elements now, `rest` `cur`'s after the region; the small sort's ghosts. -/
structure Rg (g : Nat → BitVec 64) (d : MachineData) (w : Bool) (pre cur A R : List Nat) : Prop where
  now : ∃ σc, RtNow 8 rt S σ xs m0 σc d
  df : d.df = false
  perm : (pre ++ cur).Perm xs
  done : Model.Sort.Done Le pre cur
  n2 : 2 ≤ cur.length
  n32 : cur.length ≤ 32
  w18 : w = true → 18 ≤ cur.length
  left : w = true → A.Perm (cur.take (cur.length / 2)) ∧ A.Pairwise Le
  leftN : w = false → A = []
  rlen : R.length = rln cur.length w
  mem : ElemsAt UsizeAt 8 d.dmem (reg m0 .rdi) (pre ++ A ++ R ++ cur.drop (rlo cur.length w + rln cur.length w))
  v : g 20 = off (reg m0 .rdi) (8 * pre.length)
  n : g 21 = BitVec.ofNat 64 cur.length
  h40 : g 40 = BitVec.ofNat 64 (cur.length / 2)
  h41 : g 41 = off (reg m0 .rdi) (8 * (pre.length + cur.length / 2))
  h42 : g 42 = BitVec.ofNat 64 (cur.length - cur.length / 2)
  base : g 24 = off (reg m0 .rdi) (8 * (pre.length + rlo cur.length w))

end

/-- `A`'s length: the region's first element. -/
theorem Rg.alen [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
    {g : Nat → BitVec 64} {d : MachineData} {w : Bool} {pre cur A R : List Nat}
    (h : Rg rt S σ xs m0 g d w pre cur A R) : A.length = rlo cur.length w := by
  cases hw : w
  · rw [h.leftN hw]; rfl
  · rw [(h.left hw).1.length_eq]; simp [rlo]; have := h.w18 hw; omega

/-- The slice's length. -/
theorem Rg.len [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
    {g : Nat → BitVec 64} {d : MachineData} {w : Bool} {pre cur A R : List Nat}
    (h : Rg rt S σ xs m0 g d w pre cur A R) : pre.length + cur.length = xs.length := by
  simpa using h.perm.length_eq

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **A leaf into a small sort's cut** `B`: the frame, the GOT slot and, beyond, at most region 2 inside the slice. -/
theorem to_c (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 8 F k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8))
    (hAl : A.labels = labels0) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ' : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} {p : Nat} (hok : edgeOk2 σ' A B p Sy lim = true)
    (hl : LimOk 8 F xs m0 A g lim) (hB0 : B.rs[0]? = some (17, F + 8)) (hB1 : B.rs[1]? = some (18, 8))
    (hBl : B.labels = labels0) (hBd : B.dirty = [(0, 0, F)]) (hBb : 1 ∉ B.born) (hBbd : B.bounds = [])
    (h2 : ∀ r b n, 2 ≤ r → (B.regions (gOf σ' (A.envAt k g st.data)))[r]? = some (b, n) →
      r = 2 ∧ 2 ∈ B.born ∧ 0 < n ∧ InSl 8 xs m0 b n)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ' (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf σ' (A.envAt k g st.data)) st'.data)
    (hp : 1 ≤ p := by decide) : AtQ 8 F k S σ xs m0 B P' (gOf σ' (A.envAt k g st.data)) st' := by
  have h17 : gOf σ' (A.envAt k g st.data) 17 = g 17 := by
    show (sv _ 17).eval _ = _; rw [QsL.sv_low2 hok (by decide)]; rfl
  have h18 := got_keep hA hA1 hAl hok hB1 hBl
  have r1 : (B.regions (gOf σ' (A.envAt k g st.data)))[1]? = some (gotAddr "memcpy", 8) := by
    rw [Cut.regions_get, hB1, Option.map_some, h18]
  have one : ∀ {b n}, (B.regions (gOf σ' (A.envAt k g st.data)))[1]? = some (b, n) →
      b = gotAddr "memcpy" ∧ n = 8 := fun hb => by
    rw [r1] at hb; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb); exact ⟨rfl, rfl⟩
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl hB0 hBd h17 (fun r hr b n hb => ?_)
    (fun r r2 b n b2 n2 hr hr2 hne hb hb2 _ => ?_) hal (fun q hq => by rw [hBbd] at hq; cases hq) hP hp
  · rcases (by omega : r = 1 ∨ 2 ≤ r) with rfl | hr2
    · obtain ⟨rfl, rfl⟩ := one hb; exact got_regOk hpre hBb
    · obtain ⟨rfl, hb2, hn, hin⟩ := h2 r b n hr2 hb; exact regOk_of_sl hpre hin hn hb2
  · rcases (by omega : r = 1 ∨ 2 ≤ r) with rfl | h1 <;> rcases (by omega : r2 = 1 ∨ 2 ≤ r2) with rfl | h1'
    · exact absurd rfl hne
    · obtain ⟨rfl, rfl⟩ := one hb
      obtain ⟨-, -, hn, hin⟩ := h2 _ _ _ h1' hb2
      exact got_apart_sl hpre hn hin
    · obtain ⟨rfl, rfl⟩ := one hb2
      obtain ⟨-, -, hn, hin⟩ := h2 _ _ _ h1 hb
      exact Or.symm (got_apart_sl hpre hn hin)
    · obtain ⟨rfl, -⟩ := h2 _ _ _ h1 hb
      obtain ⟨rfl, -⟩ := h2 _ _ _ h1' hb2
      exact absurd rfl hne

/-- **A leaf writing the frame and region 2**, `m` words at element `Pl.length` of the slice `Pl ++ X ++ Q`: the slice
`Pl ++ Y ++ Q`, given `Y` at the region after it. -/
theorem region_put (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {m : Nat}
    (hw : writesWithin Sy [(0, 0, F), (2, 0, 8 * m)] = true) {Pl X Q Y : List Nat}
    (hr2 : (A.envAt k g st.data).regions[2]? = some (off (reg m0 .rdi) (8 * Pl.length), 8 * m))
    (hX : X.length = m) (hL : (Pl ++ X ++ Q).length = xs.length)
    (hv : ElemsAt UsizeAt 8 st.data.dmem (reg m0 .rdi) (Pl ++ X ++ Q))
    (hy : ElemsAt UsizeAt 8 st'.data.dmem (off (reg m0 .rdi) (8 * Pl.length)) Y) (hY : Y.length = m) :
    ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (Pl ++ Y ++ Q) := by
  have hend := slice_end hpre.1.1
  set v := reg m0 .rdi with hv0
  have hso := hm.sameOutside_within hA.wf hw
  have hL' : Pl.length + m + Q.length = xs.length := by simp only [List.length_append, hX] at hL; omega
  have keep : ∀ t, t < 8 * xs.length → (t < 8 * Pl.length ∨ 8 * Pl.length + 8 * m ≤ t) →
      st'.data.dmem.get? (v + BitVec.ofNat 64 t) = st.data.dmem.get? (v + BitVec.ofNat 64 t) := by
    intro t ht ho
    have at' : (v + BitVec.ofNat 64 t).toNat = v.toNat + t := toNat_add_ofNat _ _ (by omega)
    refine hso _ fun ⟨q, hq, b, n, hb, hq1, hq2⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have hfr := fr_of hpre hS hA hA0 rfl le_rfl hb hq1 hq2
      have hsl : Sl 8 xs m0 (v + BitVec.ofNat 64 t) := by
        unfold Sl; rw [← hv0, inRange_iff (by omega), at']; omega
      exact (sl_byte hpre hsl).2.2 (scratch_scratchRet' (fr_scratch hpre hS hfr))
    · rw [hr2] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      simp only at hq1 hq2
      have ab : (v + BitVec.ofNat 64 (8 * Pl.length)).toNat = v.toNat + 8 * Pl.length :=
        toNat_add_ofNat _ _ (by omega)
      rw [off, ab, at'] at hq1 hq2
      omega
  have h1 := (ElemsAt.append (A := Pl ++ X) (B := Q)).mp hv
  have h2 := (ElemsAt.append (A := Pl) (B := X)).mp h1.1
  have hP : ElemsAt UsizeAt 8 st'.data.dmem v Pl :=
    ElemsAt.of_eq usizeAt_local h2.1 fun t ht => keep t (by omega) (.inl ht)
  have hQ : ElemsAt UsizeAt 8 st'.data.dmem (off v (8 * (Pl ++ Y).length)) Q := by
    have hQ0 := h1.2
    rw [show (Pl ++ X).length = (Pl ++ Y).length by simp [hX, hY]] at hQ0
    refine ElemsAt.of_eq usizeAt_local hQ0 fun t ht => ?_
    rw [off, addr_add]
    exact keep _ (by simp [hY] at ht ⊢; omega) (.inr (by simp [hY]; omega))
  exact ElemsAt.append.mpr ⟨ElemsAt.append.mpr ⟨hP, hy⟩, hQ⟩

end


/-! ## The cuts' facts -/

/-- The values of a network's cut, ghosts `26` on. -/
def gv (g : Nat → BitVec 64) (n : Nat) : List Nat := (List.range n).map fun i => (g (26 + i)).toNat

/-- The network `net`'s first `j + 1` stages done on the region's first `n` elements `s`. -/
def NetAt (net : List (List MM)) (n j : Nat) (s : List Nat) (g : Nat → BitVec 64) : Prop :=
  n ≤ s.length ∧ gv g n = run (net.take (j + 1)) (s.take n)

/-- Insertion step `i` of the region's elements `s` (`len` of them, from ghost 24), `M[i]` a word: its end (ghost 43),
`&s[i]` (44), `8 i` (45). -/
def Step (len : Nat) (s M : List Nat) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  Ins id s M i ∧ 1 ≤ i ∧ i < len ∧ M.getD i 0 < 2 ^ 64 ∧ g 43 = g 24 + BitVec.ofNat 64 (8 *
      len) ∧ g 44 = g 24 + BitVec.ofNat 64 (8 * i) ∧
    g 45 = BitVec.ofNat 64 (8 * i)

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData)

/-- A region's elements in place, its length ghost 25, `Q` of them: its presort's start and its networks. -/
def PRg (w : Bool) (Q : List Nat → (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pre cur A, Rg rt S σ xs m0 g d w pre cur A (src cur w) ∧ g 25 = BitVec.ofNat 64 (rln cur.length w) ∧
    Q (src cur w) g

/-- After the presort: the region's first `c` sorted (ghost 39). -/
def PN9 (w : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pre cur A M c, Rg rt S σ xs m0 g d w pre cur A M ∧ g 25 = BitVec.ofNat 64 (rln cur.length w) ∧
    g 39 = BitVec.ofNat 64 c ∧ 1 ≤ c ∧ c ≤ rln cur.length w ∧ Ins id (src cur w) M c

/-- Step `i`'s head: `&s[i - 1]` (ghost 46). -/
def PIa (w : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pre cur A M i, Rg rt S σ xs m0 g d w pre cur A M ∧ Step (rln cur.length w) (src cur w) M i g ∧
    g 46 = g 24 + BitVec.ofNat 64 (8 * (i - 1))

/-- The hole at `p` (`8 p` ghost 47, `&s[p]` ghost 50), `tmp = M[i]` (48) below `M[p - 1]` (49) and `M[p..i)`. -/
def PIb (w : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pre cur A M i p y, Rg rt S σ xs m0 g d w pre cur A (holeAt M p i y) ∧ Step (rln cur.length w) (src cur w) M i g ∧
    1 ≤ p ∧ p ≤ i ∧ g 47 = BitVec.ofNat 64 (8 * p) ∧ g 48 = BitVec.ofNat 64 (M.getD i 0) ∧
    g 49 = BitVec.ofNat 64 (M.getD (p - 1) 0) ∧ g 50 = g 24 + BitVec.ofNat 64 (8 * p) ∧
    M.getD i 0 < M.getD (p - 1) 0 ∧ ∀ r, p ≤ r → r < i → M.getD i 0 < M.getD r 0

/-- The hole at `p - 1` before `M[p - 2]` (`&s[p - 2]` ghost 51) is read; `tmp` below `M[p - 1..i)`. -/
def PIc (w : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pre cur A M i p y, Rg rt S σ xs m0 g d w pre cur A (holeAt M (p - 1) i y) ∧
    Step (rln cur.length w) (src cur w) M i g ∧ 2 ≤ p ∧ p ≤ i ∧ g 47 = BitVec.ofNat 64 (8 * p) ∧
    g 48 = BitVec.ofNat 64 (M.getD i 0) ∧ g 51 = g 24 + BitVec.ofNat 64 (8 * (p - 2)) ∧
    ∀ r, p - 1 ≤ r → r < i → M.getD i 0 < M.getD r 0

/-- `tmp` into the hole at `h` (`&s[h]` ghost 52): above `M[h - 1]`, below `M[h..i)`. -/
def PIe (w : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pre cur A M i h y, Rg rt S σ xs m0 g d w pre cur A (holeAt M h i y) ∧
    Step (rln cur.length w) (src cur w) M i g ∧ h ≤ i ∧ g 52 = g 24 + BitVec.ofNat 64 (8 * h) ∧
    g 48 = BitVec.ofNat 64 (M.getD i 0) ∧ (0 < h → M.getD (h - 1) 0 ≤ M.getD i 0) ∧
    ∀ r, h ≤ r → r < i → M.getD i 0 < M.getD r 0

/-- After a region's insertion: its elements sorted. -/
def PN20 (w : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ pre cur A M, Rg rt S σ xs m0 g d w pre cur A M ∧ M.Perm (src cur w) ∧ M.Pairwise Le

end

/-! ## The cuts as a table -/

/-- A region's cuts. -/
def kind : Nat → Cut2
  | 0 => n6 | 1 => s13 | 2 => c13 0 | 3 => c13 1 | 4 => c13 2 | 5 => s9 | 6 => c9 0 | 7 => c9 1 | 8 => c9 2
  | 9 => n9 | 10 => ia | 11 => ib | 12 => ic | 13 => ie | _ => n20

/-- Their facts in region `w`. -/
def factK [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData) (w : Bool) :
    Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PRg rt S σ xs m0 w fun _ _ => True
  | 1 => PRg rt S σ xs m0 w fun s _ => 13 ≤ s.length
  | 2 => PRg rt S σ xs m0 w (NetAt net13 13 0)
  | 3 => PRg rt S σ xs m0 w (NetAt net13 13 1)
  | 4 => PRg rt S σ xs m0 w (NetAt net13 13 2)
  | 5 => PRg rt S σ xs m0 w fun s _ => 9 ≤ s.length
  | 6 => PRg rt S σ xs m0 w (NetAt net9 9 0)
  | 7 => PRg rt S σ xs m0 w (NetAt net9 9 1)
  | 8 => PRg rt S σ xs m0 w (NetAt net9 9 2)
  | 9 => PN9 rt S σ xs m0 w
  | 10 => PIa rt S σ xs m0 w
  | 11 => PIb rt S σ xs m0 w
  | 12 => PIc rt S σ xs m0 w
  | 13 => PIe rt S σ xs m0 w
  | _ => PN20 rt S σ xs m0 w

/-- The cuts after the small sort's: `j = 1 + 15 w + c`, kind `c` of region `w`. -/
def node (j : Nat) : Cut2 := if j = 0 then sm else kind ((j - 1) % 15)

/-- `j`'s region. -/
def wOf (j : Nat) : Bool := decide (16 ≤ j)

def fact [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData) (j : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  if j = 0 then PSm rt S σ xs m0 else factK rt S σ xs m0 (wOf j) ((j - 1) % 15)

/-- A kind's stage: the presort's cuts in turn, the insertion's together, its end. -/
def rk : Nat → Nat
  | 0 => 14 | 1 => 13 | 2 => 12 | 3 => 11 | 4 => 10 | 5 => 9 | 6 => 8 | 7 => 7 | 8 => 6 | 9 => 5
  | 10 | 11 | 12 | 13 => 4 | _ => 0

/-- Within the insertion: the step `i` (`8 i` ghost 45), then the head, the hole by its place `p` (`8 p` ghost 47),
`tmp` in the hole. -/
def inner (c : Nat) (g : Nat → BitVec 64) : Nat :=
  let i := min 64 ((g 45).toNat / 8)
  let p := min 40 ((g 47).toNat / 8)
  match c with
  | 10 => (64 - i) * 256 + 200
  | 11 => (64 - i) * 256 + 2 * p + 1
  | 12 => (64 - i) * 256 + 2 * p
  | 13 => (64 - i) * 256
  | _ => 0

/-- The measure: the small sort's cut, then the first region's cuts, then the second's. -/
def μ (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  if j = 0 then 2 ^ 30 else ((if wOf j then 0 else 16) + rk ((j - 1) % 15)) * 2 ^ 20 + inner ((j - 1) % 15) g

theorem inner_lt (c : Nat) (g : Nat → BitVec 64) : inner c g < 2 ^ 20 := by
  unfold inner; dsimp only; split <;> omega

/-- Region `w`'s kind `c`'s index. -/
def jOf (w : Bool) (c : Nat) : Nat := 1 + (if w then 15 else 0) + c

theorem jOf_mod (w : Bool) {c : Nat} (hc : c < 15) : (jOf w c - 1) % 15 = c := by
  unfold jOf; cases w <;> simp <;> omega

theorem jOf_ne (w : Bool) (c : Nat) : jOf w c ≠ 0 := by unfold jOf; omega

theorem node_jOf (w : Bool) {c : Nat} (hc : c < 15) : node (jOf w c) = kind c := by
  unfold node; simp only [jOf_ne, ↓reduceIte, jOf_mod w hc]

theorem wOf_jOf (w : Bool) {c : Nat} (hc : c < 15) : wOf (jOf w c) = w := by
  unfold wOf jOf; cases w <;> simp; omega

theorem fact_jOf [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List Nat) (m0 : MachineData)
    (w : Bool) {c : Nat} (hc : c < 15) : fact rt S σ xs m0 (jOf w c) = factK rt S σ xs m0 w c := by
  unfold fact; simp only [jOf_ne, ↓reduceIte, wOf_jOf w hc, jOf_mod w hc]

theorem μ_jOf (w : Bool) {c : Nat} (hc : c < 15) (g : Nat → BitVec 64) (d : MachineData) :
    μ (jOf w c) g d = ((if w then 0 else 16) + rk c) * 2 ^ 20 + inner c g := by
  unfold μ; simp only [jOf_ne, ↓reduceIte, wOf_jOf w hc, jOf_mod w hc]

/-- A step to a later stage of the same region. -/
theorem μ_rk {w : Bool} {c c' : Nat} (hc : c < 15) (h : rk c' < rk c) (g g' : Nat → BitVec 64) (d : MachineData) :
    ((if w then 0 else 16) + rk c') * 2 ^ 20 + inner c' g' < μ (jOf w c) g d := by
  rw [μ_jOf w hc]
  have := inner_lt c' g'
  have : ((if w then 0 else 16) + rk c') * 2 ^ 20 + 2 ^ 20 ≤ ((if w then 0 else 16) + rk c) * 2 ^ 20 := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- A step within the same stage. -/
theorem μ_in {w : Bool} {c c' : Nat} (hc : c < 15) (h : rk c' = rk c) {g g' : Nat → BitVec 64}
    (hi : inner c' g' < inner c g) (d : MachineData) :
    ((if w then 0 else 16) + rk c') * 2 ^ 20 + inner c' g' < μ (jOf w c) g d := by
  rw [μ_jOf w hc, h]; omega

section
variable [Host]

/-- Where the small sort's presort and insertion end: `memcpy`'s return (below `18` elements, `cr`), or the merge
(`t653`). -/
def Exit (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData) (st : MachineState) : Prop :=
  (∃ g, AtQ 8 F k S σ xs m0 cr (PCr rt S σ xs m0) g st) ∨ ∃ g, AtQ 8 F k S σ xs m0 t653 (PT653 rt S σ xs m0) g st

/-- Where a step ends: an exit, or a cut of measure below `b`, the step's cut's. -/
def Next (k S : Nat) (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData) (b : Nat) :
    MachineState → Prop := fun st' =>
  Exit k S rt σ xs m0 st' ∨
    ∃ j' g', AtQ 8 F k S σ xs m0 (node j') (fact rt S σ xs m0 j') g' st' ∧ μ j' g' st'.data < b

variable {k S : Nat} {rt : Runtime} {σ : RtState} {xs : List Nat} {m0 : MachineData}

/-- At region `w`'s kind `c`, of smaller measure. -/
theorem Next.to {b : Nat} (w : Bool) (c : Nat) (hc : c < 15) {g' : Nat → BitVec 64} {st' : MachineState}
    (h : AtQ 8 F k S σ xs m0 (kind c) (factK rt S σ xs m0 w c) g' st')
    (hμ : ((if w then 0 else 16) + rk c) * 2 ^ 20 + inner c g' < b) : Next k S rt σ xs m0 b st' :=
  .inr ⟨jOf w c, g', by rw [node_jOf w hc, fact_jOf rt S σ xs m0 w hc]; exact h, by rw [μ_jOf w hc]; exact hμ⟩


end

end

end ProverAsm.Bus.X64.Sort.QsU.Small
