module

public import ProverAsm.Commit.X64.RunLayers.Oct.TailCuts
public import ProverAsm.Commit.X64.RunLayers.Oct.LaneKit
public import ProverAsm.Commit.X64.RunLayers.Oct.Group

/-!
# The radix-8 closure: a group's last lanes, their facts

Group `i`, lane `c` next, `r = n - c < 8` lanes left (`TailG`): the loop's facts, the group's rows, and the tail's
ghosts read for `r` (`Reads (tA s r)`). The half-rows the tail loads, as the input's words (`LanesG` from ghost `200`,
lanes below `n`); the frame's buffer at region offset `40` holding half-row `k`'s lanes below `n` after its `memcpy`
(`BufK`).

- `PWh`: `r ≥ 4`, the rows' first halves at lane `c` (`ChunkG`, with a source `SrcG`);
- `PL s k`: after the `memcpy` of half-row `k`: `r < 4` (`k` even) or `r > 4` (`k` odd), half-rows `0 … k - 1` loaded
  (`halfL k`).

A cut's regions: `regs14`, with the rows' first halves at lane `c` `regsX`; those halves as a cut's new regions
`fresh_ld`, their aliases `al_ld`. The measure: the tail's cuts at positions `16n + p` (`μT p`), above the inner loop's.
`tail_287`: a group's last leaf, every lane done, into the group's end `c287`.
-/

namespace ProverAsm.Commit.X64.RunLayers.Oct

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Commit.X64.RunLayers ProverAsm.Model.Ntt ProverAsm.Statement.Commit
open ProverX64V3Clmul.Ntt.RunLayersClosure2 LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-! ## The readings -/

/-- **The tail's head's readings**: `n = c + r`, lane `c`, and without a source its row `0`. -/
theorem reads_tB {s : Bool} {c r : Nat} {g : Nat → BitVec 64} (hr : r < 8)
    (h47 : g 47 = BitVec.ofNat 64 (c + r)) (h76 : g 76 = BitVec.ofNat 64 c)
    (h59 : s = false → g 59 = 0) : Reads (tB s r) c g := by
  intro j x h
  unfold tB at h
  split at h
  · cases h
    exact ⟨by simp only; omega, by simpa [Aff.val] using h47⟩
  · cases h
    exact ⟨by simp only; omega, by simpa [Aff.val] using h76⟩
  · cases s with
    | true => cases h
    | false =>
      cases h
      exact ⟨by simp only; omega, by simpa [Aff.val] using h59 rfl⟩
  · cases h

/-- The ghosts known nonzero are. -/
theorem nzOf_ok [Kraken.Labels] {E : Env} {s : Bool} (hnz : s = true → E.vars 59 ≠ 0) :
    ∀ j ∈ nzOf s, E.vars j ≠ 0 := fun j hj => by
  cases s with
  | false => simp [nzOf] at hj
  | true =>
    simp only [nzOf, ↓reduceIte, List.mem_singleton] at hj
    subst hj
    exact hnz rfl

theorem tB_dom {s : Bool} {r j : Nat} {x : Aff} (h : tB s r j = some x) : j ∈ tD := by
  unfold tB at h
  split at h <;> first | (simp [tD]; done) | cases h

theorem tA_dom {s : Bool} {r j : Nat} {x : Aff} (h : tA s r j = some x) : j ∈ tD := by
  unfold tA at h
  split at h <;> first | (simp [tD]; done) | exact tB_dom h

/-! ## The facts -/

section
variable [Host]

/-- **The tail's facts**: group `i`, lane `c` next with `n - c < 8` lanes left, its ghosts read. -/
def TailG (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) (i c : Nat) : Prop :=
  PS S a m0 g d ∧ i < a.e ∧ c ≤ a.n ∧ a.n < c + 8 ∧ LaneG a g s i c ∧ Reads (tA s (a.n - c)) c g

/-- **Before the first whole load** (`cWh`): `r ≥ 4`, the rows' first halves at lane `c`. -/
def PWh (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ c + 4 ≤ a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c) ∧
    a.shape.Rows m0.dmem d.dmem i c

/-- **The buffer holds half-row `k`**: its lanes below `n`, the input's. -/
def BufK (a : OctArgs) (m0 d : MachineData) (i c k : Nat) : Prop :=
  ∀ t < 4, c + 4 * (k % 2) + t < a.n →
    kAt d.dmem (fBase 1384 m0 + BitVec.ofNat 64 (40 + 8 * t)) =
      a.shape.val m0.dmem i (c + 4 * (k % 2) + t) 0 (k / 2)

/-- **After the `memcpy` of half-row `k`**: `r < 4` (`k` even) or `r > 4` (`k` odd, the rows' first halves at lane
`c`), half-rows `0 … k - 1` loaded, half-row `k` in the buffer. -/
def PL (S : Nat) (a : OctArgs) (m0 : MachineData) (s : Bool) (k : Nat) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ i c, TailG S a m0 s g d i c ∧ (k % 2 = 0 → c < a.n ∧ a.n < c + 4) ∧
    (k % 2 = 1 → c + 4 < a.n ∧ ChunkG a g i c ∧ (s = true → SrcG a g i c)) ∧
    a.shape.Rows m0.dmem d.dmem i c ∧ LanesG a.shape m0.dmem i c a.n 200 g (halfL k) ∧
    BufK a m0 d i c k

end

/-- **The measure at a cut of the tail**, position `16n + p`. -/
def μT (p : Nat) (a : OctArgs) (g : Nat → BitVec 64) : Nat := μ a g (16 * a.n + p)

/-- **From the tail's head** (`μLane 15`) on to a cut of the tail. -/
theorem μT_lt {a : OctArgs} {g g' : Nat → BitVec 64} {c p : Nat} (h57 : g' 57 = g 57)
    (h76 : g 76 = BitVec.ofNat 64 c) (hn : a.n < 2 ^ 64) (hc : c ≤ a.n) (hp : 16 ≤ p) :
    μT p a g' < μLane 15 a g := by
  unfold μT μLane
  rw [h76, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact μ_same h57 (by omega) (by unfold Wo; omega)

/-- **On in the tail.** -/
theorem μT_same {a : OctArgs} {g g' : Nat → BitVec 64} {p p' : Nat} (h57 : g' 57 = g 57)
    (hp : p < p') (hp' : p' < 511) : μT p' a g' < μT p a g := by
  unfold μT
  exact μ_same h57 (by omega) (by unfold Wo; omega)

section
variable [Host] {S : Nat} {a : OctArgs} {m0 : MachineData}

/-- The cuts' base and pointers. -/
theorem TailG.base {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) : OctBase S a m0 d ∧ G11 a m0 g := ht.1.1.1.1.1.1

/-- The tail's ghosts read for its count. -/
theorem TailG.reads {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) : Reads (tA s (a.n - c)) c g := ht.2.2.2.2.2

/-- **A lane's room**: `c + 2 ^ 32` fits, `c` a lane of a row. -/
theorem tail_c32 (h : OctPre S a m0) {i c : Nat} (hi : i < a.e) (hc : c ≤ a.n) :
    c + 2 ^ 32 ≤ 2 ^ 64 := by
  have hnw := blk_nw h
  have hbe := (nums h).1
  have : a.n ≤ a.e * a.n := Nat.le_mul_of_pos_left _ (by omega)
  omega

omit [Host] in
/-- **Row `j`'s ghost is the row the closure reads.** -/
theorem rowV_eq {g : Nat → BitVec 64} {s : Bool} {i c : Nat} (hL : LaneG a g s i c) {j : Nat}
    (hj : j < 8) : g (rowV s j) = inRow a.shape a.src j i := by
  cases s with
  | false =>
    unfold inRow
    rw [hL.src_none]
    exact hL.2.1 j hj
  | true =>
    obtain ⟨-, -, -, hs⟩ := hL
    revert hs
    unfold inRow
    cases a.src with
    | none => exact fun hs => absurd hs.1 (by decide)
    | some q =>
      obtain ⟨p, len⟩ := q
      rintro ⟨-, h59, -, hsr⟩
      rcases j with _ | j
      · exact h59
      · have he : rowV true (j + 1) = 78 + (j + 1) := by
          rw [rowV, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero j)]
        rw [he, show 78 + (j + 1) = 79 + j by omega]
        exact (hsr j (by omega)).1

omit [Host] in
/-- Without a source its row's ghost is zero. -/
theorem LaneG.zero {g : Nat → BitVec 64} {i c : Nat} (hL : LaneG a g false i c) : g 59 = 0 := by
  obtain ⟨-, -, -, hs⟩ := hL
  revert hs
  cases a.src with
  | none => exact fun hs => hs.2.1
  | some q => exact fun hs => absurd hs.1 (by decide)

/-- **The source's row is not null.** -/
theorem LaneG.nz (h : OctPre S a m0) {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (hP : PS S a m0 g d) (hi : i < a.e) (hL : LaneG a g s i c) : s = true → g 59 ≠ 0 := fun hs => by
  subst hs
  obtain ⟨-, -, -, -, -, -, hen⟩ := hP
  have hn0 : 0 < a.n := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hen
  obtain ⟨p, len, hs, h59⟩ := hL.src_some
  rw [h59]
  exact srow_ne h hs (by simpa using hi) (by simp) (by simpa using hn0)

theorem TailG.nz (h : OctPre S a m0) {s : Bool} {g : Nat → BitVec 64} {d : MachineData} {i c : Nat}
    (ht : TailG S a m0 s g d i c) : s = true → g 59 ≠ 0 := ht.2.2.2.2.1.nz h ht.1 ht.2.1

omit [Host] in
theorem a84_eval [Kraken.Labels] {E : Env} {b c : Nat} {x : BitVec 64} (hb : E.vars b = x)
    (h76 : E.vars 76 = BitVec.ofNat 64 c) : (a84 b).eval E = x + BitVec.ofNat 64 (8 * (c + 4)) := by
  show BinOp.apply .add .W64 (E.vars b)
    (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (E.vars 76) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, add64, hb, h76, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- **The tail's facts under an edge** that sets only the chunks' ghosts (`94` to `109`) and the lanes' (from `200`). -/
theorem TailG.keep {s : Bool} {E : Env} {g : Nat → BitVec 64} {d d' : MachineData}
    (hE : E.vars = g) {i c : Nat} (ht : TailG S a m0 s g d i c) {σ : List (Nat × Sym)}
    (hk : ∀ q ∈ σ, (94 ≤ q.1 ∧ q.1 < 110) ∨ 200 ≤ q.1) (hb : OctBase S a m0 d') :
    TailG S a m0 s (gOf σ E) d' i c := by
  have hkeep : ∀ j, j < 94 ∨ (110 ≤ j ∧ j < 200) → gOf σ E j = g j := fun j hj =>
    (gOf_not_mem fun q hq he => by have := hk q hq; omega).trans (congrFun hE j)
  obtain ⟨hq, hi, hc, hnc, hL, hv⟩ := ht
  refine ⟨hq.of_low (fun j hj => hkeep j (by omega)) hb, hi, hc, hnc,
    hL.of_low fun j hj => hkeep j (by omega), fun j x hx => ?_⟩
  have hj := tA_dom hx
  simp only [tD, List.mem_cons, List.not_mem_nil, or_false] at hj
  rw [hkeep j (by omega)]
  exact hv j x hx

omit [Host] in
/-- The chunks' ghosts under an edge that sets only ghosts from `110`. -/
theorem ChunkG.keep [Kraken.Labels] {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {i c : Nat}
    (hch : ChunkG a g i c) {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 110 ≤ q.1) :
    ChunkG a (gOf σ E) i c :=
  hch.of_low fun _ hj => (gOf_below hj hk).trans (congrFun hE _)

omit [Host] in
theorem SrcG.keep [Kraken.Labels] {E : Env} {g : Nat → BitVec 64} (hE : E.vars = g) {i c : Nat}
    (hs : SrcG a g i c) {σ : List (Nat × Sym)} (hk : ∀ q ∈ σ, 110 ≤ q.1) :
    SrcG a (gOf σ E) i c := by
  obtain ⟨p, len, hs, hr⟩ := hs
  exact ⟨p, len, hs, fun r hr' => ((gOf_below (by omega) hk).trans (congrFun hE _)).trans (hr r hr')⟩

/-! ## A cut's regions -/

omit [Host] in
/-- The block's rows' first halves, regions `14` to `21`. -/
theorem ldX_blk (s : Bool) : ∀ j < 8, (ldX s)[j]? = some (94 + j, 32) := by cases s <;> decide +kernel

omit [Host] in
/-- The source's, regions `22` to `29`. -/
theorem ldX_src : ∀ j < 8, (ldX true)[8 + j]? = some (102 + j, 32) := by decide +kernel

omit [Host] in
/-- A region past the first fourteen: a first half of the block's rows or of the source's. -/
theorem ldX_cases {s : Bool} {j x n : Nat} (hx : (ldX s)[j]? = some (x, n)) :
    (j < 8 ∧ x = 94 + j ∧ n = 32) ∨ (s = true ∧ ∃ j' < 8, j = 8 + j' ∧ x = 102 + j' ∧ n = 32) := by
  rcases Nat.lt_or_ge j 8 with h8 | h8
  · rw [ldX_blk s j h8] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
    exact .inl ⟨h8, rfl, rfl⟩
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h8
    cases s with
    | false =>
      rw [List.getElem?_eq_none (by simp [ldX])] at hx
      cases hx
    | true =>
      have hj' : j' < 8 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp [ldX]; omega)] at hx
        cases hx
      rw [ldX_src j' hj'] at hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
      exact .inr ⟨rfl, j', hj', rfl, rfl, rfl⟩

omit [Host] in
theorem ldRo_lo (s : Bool) : ∀ r < 14, r ≠ 0 → r ≠ 4 → r ∈ ldRo s := by cases s <;> decide +kernel

omit [Host] in
theorem ldRo_blk (s : Bool) : ∀ j < 8, 14 + j ∉ ldRo s := by cases s <;> decide +kernel

omit [Host] in
theorem ldRo_src : ∀ j < 8, 22 + j ∈ ldRo true := by decide +kernel

omit [Host] in
theorem roB_lo : ∀ r < 14, r ≠ 0 → r ≠ 4 → r ∈ roB := by decide +kernel

omit [Host] in
theorem bornB_blk : ∀ j < 8, 14 + j ∈ bornB ∧ 22 + j ∉ bornB := by decide +kernel

variable {k : Nat}

/-- **A leaf into a cut with `R14`'s regions**, from any cut with these first. -/
theorem to_rs14 (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2}
    {P Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hb : OctBase S a m0 st.data) (hG : G11 a m0 g)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σ A B 14 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) B.dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hBrs : B.rs = rs14) (hBbd : B.bounds = bnds) (hBal : B.aliases = cellAl)
    (hlow : ∀ j < 30, gOf σ (A.envAt k g st.data) j = g j)
    (hQ : OctBase S a m0 st'.data → Q (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) B Q g' st' :=
  to_lp h hS hA hb hG hm hpc hok hlim hcov (X := []) (Y := []) (by rw [hBrs, List.append_nil]) hBbd
    (by rw [hBal, List.append_nil]) hlow fun hb' _ =>
      ⟨fresh2_none (by rw [hBrs]; decide), (fun _ h => nomatch h), hQ hb'⟩

/-- **A cut with `R14`'s regions after a call**: its new regions, aliases and bounds. -/
theorem b14_facts (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2} {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g2 : Nat → BitVec 64} {st : MachineState} {d2 : MachineData}
    (hA : At2 k m0 48 Out' H' A P g st) (hBrs : B.rs = rs14) (hBal : B.aliases = cellAl)
    (hBbd : B.bounds = bnds) (hlow : ∀ j < 30, g2 j = g j) (hG : G11 a m0 g)
    (hb2 : OctBase S a m0 d2) :
    Fresh2 m0 d2 (OutB S a m0) B g2 14 ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k g2 d2) = (B.envAt k g2 d2).base q.2.1 +
        BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k g2 d2)).toNat < q.2) := by
  have hR2 : B.regions g2 = R14 a m0 := rs14_R (B := B.toCut) hBrs
    ((hlow 17 (by omega)).trans hA.fixed.base_eq)
    ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) (G11_of hG hlow)
  exact ⟨fresh2_none (by rw [hBrs]; decide),
    by rw [hBal]; exact cellAl_ok h (X := []) (by rw [hR2, List.append_nil]) hb2.2,
    by rw [hBbd]; exact bnds_ok h hS (base_of hR2 4) (base_of hR2 3)⟩

/-- **The rows' first halves at lane `c` as a cut's new regions**: the block's born and writable, the source's
read-only. -/
theorem fresh_ld (h : OctPre S a m0) (hS : 1600 ≤ S) {B : Cut2} {s : Bool} {g : Nat → BitVec 64}
    {d : MachineData} (hk : Kept m0.dmem d.dmem) (hBrs : B.rs = rs14 ++ ldX s)
    (hR : B.regions g = R14 a m0 ++ (ldX s).map fun p => (g p.1, p.2)) (hborn : B.born = bornB)
    (hro : B.ro = ldRo s) {i c : Nat} (hi : i < a.e) (hc : c + 4 ≤ a.n) (hch : ChunkG a g i c)
    (hsrc : s = true → SrcG a g i c) : Fresh2 m0 d (OutB S a m0) B g 14 := by
  refine fresh_chunks h hS R14_ok hk hR (nR := 14) rfl (by rw [hro]; exact ldRo_lo s) hi hc (by decide)
    fun r b n hr hb => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [regions_hi (B := B.toCut) hBrs (m := 14) rfl] at hb
  obtain ⟨⟨x, nx⟩, hx, he⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [hborn, hro]
  rcases ldX_cases hx with ⟨hj, rfl, rfl⟩ | ⟨rfl, j', hj', rfl, rfl, rfl⟩
  · exact ⟨rfl, .inl ⟨j, by simpa using hj, rfl, (bornB_blk j hj).1, ldRo_blk s j hj, hch j hj⟩⟩
  · obtain ⟨p, len, hs, hsr⟩ := hsrc rfl
    refine ⟨rfl, .inr ⟨j', by simpa using hj', show 14 + (8 + j') = 14 + 8 + j' by omega, ?_, ?_,
      p, len, hs, hsr j' hj'⟩⟩
    · rw [show 14 + (8 + j') = 22 + j' by omega]
      exact (bornB_blk j' hj').2
    · rw [show 14 + (8 + j') = 22 + j' by omega]
      exact ldRo_src j' hj'

omit [Host] in
/-- A cut's region past the first fourteen. -/
theorem ldX_reg {B : Cut2} {s : Bool} (hBrs : B.rs = rs14 ++ ldX s) (g : Nat → BitVec 64) {j x : Nat}
    (hx : (ldX s)[j]? = some (x, 32)) : (B.regions g)[14 + j]? = some (g x, 32) := by
  rw [regions_hi (B := B.toCut) hBrs (m := 14) rfl, hx]
  rfl

/-- **The rows' first halves' aliases**: each region's base is its row's word at lane `c`. -/
theorem al_ld {B : Cut2} {s s' : Bool} {g : Nat → BitVec 64} {d : MachineData}
    {i c : Nat} (hBrs : B.rs = rs14 ++ ldX s) (hL : LaneG a g s' i c) (hs' : s = true → s' = true)
    (hch : ChunkG a g i c) (hsrc : s = true → SrcG a g i c) :
    ∀ q ∈ ldY s, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have h0 : BitVec.ofInt 64 0 = 0#64 := by decide
  have hbase : ∀ {j x : Nat}, (ldX s)[j]? = some (x, 32) → (B.envAt k g d).base (14 + j) = g x :=
    fun hx => Env.base_eq (n := 32) (ldX_reg hBrs g hx)
  have h76 : (B.envAt k g d).vars 76 = BitVec.ofNat 64 c := hL.2.2.1
  intro q hq
  simp only [ldY, List.mem_append, List.mem_map, List.mem_range] at hq
  rcases hq with ⟨j, hj, rfl⟩ | hq
  · dsimp only
    rw [hbase (ldX_blk s j hj), h0, BitVec.add_zero, hch j hj]
    exact a8_eval (hL.2.1 j hj) h76
  · cases s with
    | false => simp at hq
    | true =>
      obtain rfl := hs' rfl
      obtain ⟨p, len, hs, hsr⟩ := hsrc rfl
      simp only [↓reduceIte, List.mem_map, List.mem_range] at hq
      obtain ⟨j, hj, rfl⟩ := hq
      have hrow : g (rowV true j) = a.shape.srow p j i := by
        rw [rowV_eq hL hj]
        unfold inRow
        rw [hs]
      dsimp only
      rw [show 22 + j = 14 + (8 + j) by omega, hbase (ldX_src j hj), h0, BitVec.add_zero, hsr j hj]
      exact a8_eval hrow h76

/-- **A cut with `R14`'s regions**: none is outer memory. -/
theorem regs14 (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} (hrs : A.rs = rs14)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hG : G11 a m0 g) :
    A.regions g = R14 a m0 ++ ([] : List (Nat × Nat)).map (fun p => (g p.1, p.2)) ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 1384 S m0 (b + BitVec.ofNat 64 u)) ∧
    (A.envAt k g st.data).regions[4]? = some (fBase 1384 m0, 1384) := by
  have hR := rs14_R (B := A.toCut) hrs hA.fixed.base_eq
    ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  refine ⟨by rw [hR]; rfl, fun r b n hr u hu hx => R_outB h hS R14_ok (by rw [← hR]; exact hr) hu (.inl hx),
    by show (A.regions g)[4]? = _; rw [hR]; rfl⟩

/-- **A cut with the rows' first halves at lane `c`**: none of its regions is outer memory, its dirty bytes are the
frames' and the block's; the block's first halves, and those the closure reads (`ldReg`). -/
theorem regsX (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} {s : Bool} (hrs : A.rs = rs14 ++ ldX s)
    (hdir : A.dirty = blkD) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hG : G11 a m0 g)
    {i c : Nat} (hi : i < a.e) (hc : c + 4 ≤ a.n) (hch : ChunkG a g i c)
    (hsrc : s = true → SrcG a g i c) :
    A.regions g = R14 a m0 ++ (ldX s).map (fun p => (g p.1, p.2)) ∧
    (∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) →
      ∀ u < n, ¬Out 1384 S m0 (b + BitVec.ofNat 64 u)) ∧
    (∀ x, InLim (A.envAt k g st.data) A.dirty x →
      InLim (A.envAt k g st.data) frD x ∨ InRange a.blk (8 * a.be) x) ∧
    (A.envAt k g st.data).regions[4]? = some (fBase 1384 m0, 1384) ∧
    (∀ j < 8, (A.envAt k g st.data).regions[14 + j]? =
      some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32)) := by
  have hR := rsX_R (B := A.toCut) hrs hA.fixed.base_eq
    ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1) hG
  have hblk : ∀ j < 8, (A.regions g)[14 + j]? = some (a.shape.row j i + BitVec.ofNat 64 (8 * c), 32) :=
    fun j hj => by rw [ldX_reg hrs g (ldX_blk s j hj), hch j hj]
  refine ⟨hR, fun r b n hr u hu hx => ?_, fun x hx => ?_, by show (A.regions g)[4]? = _; rw [hR]; rfl, hblk⟩
  · by_cases hr14 : r < 14
    · rw [R_get hR (by simp [R14, R10]; omega)] at hr
      exact R_outB h hS R14_ok hr hu (.inl hx)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hr14)
      rw [regions_hi (B := A.toCut) hrs (m := 14) rfl] at hr
      obtain ⟨⟨y, ny⟩, hy, he⟩ := Option.map_eq_some_iff.mp hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rcases ldX_cases hy with ⟨hj, rfl, rfl⟩ | ⟨rfl, j', hj', rfl, rfl, rfl⟩
      · rw [hch j hj] at hx
        exact blk_not_out h hS (chunk_blk h (w := 4) hi (by simpa using hj) hc (by decide) hu) hx
      · obtain ⟨p, len, hs, hsr⟩ := hsrc rfl
        rw [hsr j' hj'] at hx
        exact src_not_out h hS hs (chunk_src h hs (w := 4) hi (by simpa using hj') hc (by decide) hu) hx
  · rw [hdir, blkD, inLim_append] at hx
    refine hx.imp id fun ⟨q, hq, b, n, hb, h1, h2⟩ => ?_
    simp only [List.mem_map, List.mem_range] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    have hb' : (A.regions g)[14 + j]? = some (b, n) := hb
    rw [hblk j hj] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have hnw := blk_nw h
    have hin := a.shape.chunk_in (w := 4) hi (j := j) (by simpa using hj) hc (by decide)
    simp only [OctArgs.shape_q, OctArgs.shape_n, OctArgs.shape_be] at hin
    dsimp only at h1 h2
    rw [Shape.row_chunk, OctArgs.shape_q, OctArgs.shape_n, OctArgs.shape_blk,
      toNat_add_ofNat _ _ (by omega)] at h1 h2
    rw [inRange_iff hnw]
    omega

/-- The first halves the closure reads, regions `ldReg s j`. -/
theorem regsX_ld {A : Cut2} {s : Bool} (hrs : A.rs = rs14 ++ ldX s) {g : Nat → BitVec 64} {d : MachineData}
    {i c : Nat} (hL : LaneG a g s i c) (hch : ChunkG a g i c) (hsrc : s = true → SrcG a g i c) :
    ∀ j < 8, (A.envAt k g d).regions[ldReg s j]? =
      some (inRow a.shape a.src j i + BitVec.ofNat 64 (8 * c), 32) := fun j hj => by
  show (A.regions g)[ldReg s j]? = _
  unfold ldReg inRow
  cases s with
  | false =>
    rw [hL.src_none]
    exact (ldX_reg hrs g (ldX_blk false j hj)).trans (congrArg (fun x => some (x, 32)) (hch j hj))
  | true =>
    obtain ⟨p, len, hs, hsr⟩ := hsrc rfl
    rw [hs, ite_eq_left rfl, show 22 + j = 14 + (8 + j) by omega]
    exact (ldX_reg hrs g (ldX_src j hj)).trans (congrArg (fun x => some (x, 32)) (hsr j hj))

/-- **A cut with the rows' first halves at lane `c`** has regions that are bytes of the closure. -/
theorem in_ld {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (C : OConf tr Rd Wr S a m0) (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2} {s : Bool} {g : Nat → BitVec 64}
    (hR : A.regions g = R14 a m0 ++ (ldX s).map fun p => (g p.1, p.2)) (hro : A.ro = ldRo s) {i c : Nat}
    (hi : i < a.e) (hc : c + 4 ≤ a.n) (hch : ChunkG a g i c) (hsrc : s = true → SrcG a g i c) :
    A.toCut.In Rd Wr g := by
  refine in_regs C h hS R14_ok hR (nr := 14) rfl (by rw [hro]; exact ldRo_lo s) fun j b n hb => ?_
  rw [List.getElem?_map] at hb
  obtain ⟨⟨x, nx⟩, hx, he⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rcases ldX_cases hx with ⟨hj, rfl, rfl⟩ | ⟨rfl, j', hj', rfl, rfl, rfl⟩
  · refine .inr fun u hu => ?_
    rw [hch j hj]
    exact chunk_blk h (w := 4) hi (by simpa using hj) hc (by decide) hu
  · obtain ⟨p, len, hs, hsr⟩ := hsrc rfl
    refine .inl ⟨?_, fun u hu => ⟨(p, len), hs, ?_⟩⟩
    · rw [hro, show 14 + (8 + j') = 22 + j' by omega]
      exact ldRo_src j' hj'
    · rw [hsr j' hj']
      exact chunk_src h hs (w := 4) hi (by simpa using hj') hc (by decide) hu

/-- **A cut with the rows' first halves at lane `c` after a call**: its new regions, aliases and bounds. -/
theorem bld_facts (h : OctPre S a m0) (hS : 1600 ≤ S) {A B : Cut2} {Out' : BitVec 64 → Prop}
    {H' : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g g2 : Nat → BitVec 64} {st : MachineState} {d2 : MachineData}
    (hA : At2 k m0 48 Out' H' A P g st) {s s' : Bool} (hBrs : B.rs = rs14 ++ ldX s)
    (hBal : B.aliases = cellAl ++ ldY s) (hBbd : B.bounds = bnds) (hlow : ∀ j < 30, g2 j = g j)
    (hG : G11 a m0 g) (hb2 : OctBase S a m0 d2) {i c : Nat} (hL : LaneG a g2 s' i c)
    (hs' : s = true → s' = true) (hch : ChunkG a g2 i c) (hsrc : s = true → SrcG a g2 i c) :
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k g2 d2) = (B.envAt k g2 d2).base q.2.1 +
        BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds, (q.1.eval (B.envAt k g2 d2)).toNat < q.2) := by
  have hR2 := rsX_R (B := B.toCut) hBrs ((hlow 17 (by omega)).trans hA.fixed.base_eq)
    ((hlow 5 (by omega)).trans ((hA.fixed.regs .rdi).trans (pre_parts h).2.2.1)) (G11_of hG hlow)
  refine ⟨fun q hq => ?_,
    by rw [hBbd]; exact bnds_ok h hS ((base_of hR2 4).trans rfl) ((base_of hR2 3).trans rfl)⟩
  rw [hBal] at hq
  rcases List.mem_append.mp hq with hq | hq
  · exact cellAl_ok h hR2 hb2.2 q hq
  · exact al_ld hBrs hL hs' hch hsrc q hq

/-! ## A group's end -/

/-- **A group's last leaf into its end** `c287`, every lane done. -/
theorem tail_287 (h : OctPre S a m0) (hS : 1600 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (OutB S a m0) (HB a) A P g st) (hP : PS S a m0 g st.data) {s : Bool}
    {i c : Nat} (hL : LaneG a g s i c) (hi : i < a.e) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + (c287 s).i))
    {lim : List (Nat × Nat × Nat)} (hok : edgeOkF 18 σEnd A (c287 s) 14 Sy lim = true)
    (hlim : ∀ x, InLim (A.envAt k g st.data) lim x → InRange a.blk (8 * a.be) x ∨ scratch m0 S x)
    (hcov : ∀ x, InLim (A.envAt k g st.data) (A.dirty ++ lim) x →
      InLim ((c287 s).envAt k (gOf σEnd (A.envAt k g st.data)) st'.data) (c287 s).dirty x ∨
        InRange a.blk (8 * a.be) x)
    (hrows : a.shape.Rows m0.dmem st'.data.dmem i a.n) :
    ∃ g', At2 k m0 48 (OutB S a m0) (HB a) (c287 s) (P287 S a m0 s) g' st' ∧ g' 57 = g 57 := by
  let E := A.envAt k g st.data
  have hk : ∀ j, j ≠ 76 → gOf σEnd E j = g j := fun j hj => gOf_not_mem fun q hq he => by
    rw [List.mem_singleton.mp hq] at he
    exact hj he.symm
  have h47 : g 47 = BitVec.ofNat 64 a.n := hP.2.2.1
  have hL' : LaneG a (gOf σEnd E) s i a.n := by
    obtain ⟨h57, hrow, -, hs⟩ := hL
    refine ⟨h57.of_eq fun j _ => hk j (by omega), fun j hj => (hk _ (by omega)).trans (hrow j hj), h47, ?_⟩
    revert hs
    cases a.src with
    | none =>
      rintro ⟨h1, h2, h3⟩
      exact ⟨h1, (hk 59 (by omega)).trans h2, (hk 93 (by omega)).trans h3⟩
    | some q =>
      rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, (hk 59 (by omega)).trans h2, (hk 93 (by omega)).trans h3, fun j hj =>
        ⟨(hk _ (by omega)).trans (h4 j hj).1, (hk _ (by omega)).trans (h4 j hj).2⟩⟩
  exact At2.split' (to_rs14 h hS hA hP.1.1.1.1.1.1 hP.1.1.1.1.1.2 hm hpc hok hlim hcov rfl rfl rfl
    (fun j hj => hk j (by omega)) (Q := fun g' d => P287 S a m0 s g' d ∧ g' 57 = g 57)
    fun hb' => ⟨⟨hP.of_low (fun j hj => hk j (by omega)) hb', i, hi, hL', hrows.next⟩, hk 57 (by omega)⟩)

end

end

end ProverAsm.Commit.X64.RunLayers.Oct
