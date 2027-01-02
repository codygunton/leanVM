module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
public import ProverX64V3Clmul.Whir.Open.Positions.Cuts
public import ProverX64V3Clmul.Whir.Open.Contract

/-!
# `CutTree::group_positions`: the facts of the cuts

The groups `gs` are in the block of `gcap` numbers at `gp`. Group `G j` has the leaves from `G j * 2 ^ c` on, `2 ^ c` of them, so leaf `i` of the result is `U i`. The result's list is in the block of
`cap` numbers at `vp`, its first `len` leaves written. Each `F…` is the facts of a cut, and its `good` says that they give the cut's regions.

`U_step`, `U_next`: the leaf after leaf `i - 1`, in the same group or in the next one.
-/

namespace ProverX64V3Clmul.Whir.Open.Positions

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf

@[expose] public section

/-- The call: the cut, the groups and their block, and the result's address. -/
structure Cx where
  c : Nat
  gs : List Nat
  r : BitVec 64
  gp : BitVec 64
  gcap : Nat

def Cx.G (v : Cx) (j : Nat) : Nat := v.gs.getD j 0

/-- Leaf `i` of the result. -/
def Cx.U (v : Cx) (i : Nat) : Nat := v.G (i / 2 ^ v.c) * 2 ^ v.c + i % 2 ^ v.c

/-- The number of leaves. -/
def Cx.N (v : Cx) : Nat := v.gs.length * 2 ^ v.c

/-- The groups' block. -/
def Cx.gb (v : Cx) : BitVec 64 × Nat := (v.gp, 8 * v.gcap)

/-- **What the call is**: the groups are few, and no end of a group wraps. -/
structure Ok' [Kraken.Labels] (x : Fx) (v : Cx) : Prop where
  ok : Ok x
  F : x.F = 128
  c : v.c < 64
  got : In x.Rd (gotAddr "malloc") 8
  got' : In x.Rd (gotAddr "free") 8
  r : In x.Wr v.r 24
  n0 : 0 < v.gs.length
  cap : v.gs.length ≤ v.gcap
  few : v.N < 2 ^ 51
  end_ : ∀ j < v.gs.length, (v.G j + 1) * 2 ^ v.c < 2 ^ 64

/-- What holds at every cut after `groups`. -/
structure Base [Kraken.Labels] (v : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  g5 : g 5 = v.r
  g18 : g 18 = gotAddr "malloc"
  g34 : g 34 = gotAddr "free"
  g20 : g 20 = BitVec.ofNat 64 v.gcap
  g21 : g 21 = v.gp
  hasG : Has v.gs.length v.G v.gp d

section
variable [Kraken.Labels]

structure F12 (v : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g d where
  g4 : g 4 = BitVec.ofNat 64 v.c
  g22 : g 22 = BitVec.ofNat 64 v.gs.length

structure F17 (v : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g d where
  g19 : g 19 = BitVec.ofNat 64 v.c
  g22 : g 22 = BitVec.ofNat 64 v.gs.length

/-- The first group's leaves are known. -/
structure F61 (v : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F17 v g d where
  g26 : g 26 = BitVec.ofNat 64 (v.G 0 * 2 ^ v.c)
  g27 : g 27 = BitVec.ofNat 64 ((v.G 0 + 1) * 2 ^ v.c)
  g28 : g 28 = at8 v.gp 1

/-- The first capacity, less one. -/
def cap0 (v : Cx) : Nat := max (2 ^ v.c - 1) 3

/-- After `malloc`: the block, or none. -/
structure F89 (v : Cx) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F61 v g d where
  g33 : g 33 = BitVec.ofNat 64 (cap0 v)
  got : (g 24 = 0 ∧ new = [v.gb]) ∨ (g 24 ≠ 0 ∧ (g 24).toNat % 8 = 0 ∧ new = [(g 24, 8 * (cap0 v + 1)), v.gb] ∧ v.gb ≠ (g 24, 8 * (cap0 v + 1)))

/-- **The result's list**: `len` leaves in the block of `cap` numbers at `vp`. -/
structure Vc where
  vp : BitVec 64
  cap : Nat
  len : Nat

def Vc.new (v : Cx) (w : Vc) : List (BitVec 64 × Nat) := [(w.vp, 8 * w.cap), v.gb]

structure F93 (v : Cx) (w : Vc) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F61 v g d where
  g33 : g 33 = BitVec.ofNat 64 (cap0 v)
  g24 : g 24 = w.vp
  al8 : w.vp.toNat % 8 = 0
  cap : w.cap = cap0 v + 1
  ne : v.gb ≠ (w.vp, 8 * w.cap)

/-- What holds in the loop. -/
structure LB (v : Cx) (w : Vc) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g d where
  g19 : g 19 = BitVec.ofNat 64 v.c
  g23 : g 23 = BitVec.ofNat 64 w.cap
  g24 : g 24 = w.vp
  g25 : g 25 = BitVec.ofNat 64 w.len
  g29 : g 29 = at8 v.gp v.gs.length
  al8 : w.vp.toNat % 8 = 0
  ne : v.gb ≠ (w.vp, 8 * w.cap)
  le : w.len ≤ w.cap
  hasU : Has w.len v.U w.vp d

/-- Leaf `len - 1` is done. -/
structure F110 (v : Cx) (w : Vc) (g : Nat → BitVec 64) (d : MachineData) : Prop extends LB v w g d where
  l0 : 0 < w.len
  lN : w.len ≤ v.N
  g26 : g 26 = BitVec.ofNat 64 (v.U (w.len - 1) + 1)
  g27 : g 27 = BitVec.ofNat 64 ((v.G ((w.len - 1) / 2 ^ v.c) + 1) * 2 ^ v.c)
  g28 : g 28 = at8 v.gp ((w.len - 1) / 2 ^ v.c + 1)

/-- The next leaf is known. -/
structure F114 (v : Cx) (w : Vc) (g : Nat → BitVec 64) (d : MachineData) : Prop extends LB v w g d where
  lN : w.len < v.N
  g32 : g 32 = BitVec.ofNat 64 (v.U w.len)
  g27 : g 27 = BitVec.ofNat 64 ((v.G (w.len / 2 ^ v.c) + 1) * 2 ^ v.c)
  g28 : g 28 = at8 v.gp (w.len / 2 ^ v.c + 1)

/-- There is room for it. -/
structure F128 (v : Cx) (w : Vc) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F114 v w g d where
  lt : w.len < w.cap

structure F106 (v : Cx) (w : Vc) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F128 v w g d where
  g26 : g 26 = BitVec.ofNat 64 (v.U w.len + 1)
  g31 : g 31 = at8 w.vp w.len

/-- The next group is to be read. -/
structure F133 (v : Cx) (w : Vc) (g : Nat → BitVec 64) (d : MachineData) : Prop extends LB v w g d where
  lN : w.len < v.N
  m0 : w.len % 2 ^ v.c = 0
  g28 : g 28 = at8 v.gp (w.len / 2 ^ v.c)
  g30 : g 30 = at8 v.gp (w.len / 2 ^ v.c)

/-- All leaves are written. -/
structure F152 (v : Cx) (w : Vc) (g : Nat → BitVec 64) (d : MachineData) : Prop extends LB v w g d where
  lN : w.len = v.N

end

end

public section

/-! ## The leaves -/

section
variable {v : Cx} {i : Nat}

theorem div_step {K i : Nat} (hK : 0 < K) (hi : 0 < i) : ((i - 1) % K + 1 < K → i / K = (i - 1) / K ∧ i % K = (i - 1) % K + 1) ∧
    (¬ (i - 1) % K + 1 < K → i / K = (i - 1) / K + 1 ∧ i % K = 0) := by
  have h1 := Nat.div_add_mod (i - 1) K
  have h2 := Nat.mod_lt (i - 1) hK
  refine ⟨fun h ↦ (Nat.div_mod_unique hK).mpr ⟨by omega, h⟩, fun h ↦ (Nat.div_mod_unique hK).mpr ⟨?_, hK⟩⟩
  rw [Nat.mul_add]
  omega

theorem div_lt (h : i < v.N) : i / 2 ^ v.c < v.gs.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

/-- A leaf is before its group's end. -/
theorem U_lt (v : Cx) (i : Nat) : v.U i < (v.G (i / 2 ^ v.c) + 1) * 2 ^ v.c := by
  have := Nat.mod_lt i (Nat.two_pow_pos v.c)
  unfold Cx.U
  rw [Nat.add_mul]
  omega

/-- **The result's list of leaves.** -/
theorem leaves_eq (gs : List Nat) (K : Nat) (hK : 0 < K) :
    (gs.flatMap fun g ↦ List.range' (g * K) K) = (List.range (gs.length * K)).map fun i ↦ gs.getD (i / K) 0 * K + i % K := by
  induction gs with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (l.length * K) K, List.range_add, List.map_append, List.map_map]
    congr 1
    · rw [List.range'_eq_map_range]
      refine List.map_congr_left fun i hi ↦ ?_
      have := List.mem_range.mp hi
      rw [Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this]
      rfl
    · refine List.map_congr_left fun i _ ↦ ?_
      simp only [Function.comp]
      rw [Nat.add_div_left _ hK, Nat.add_mod_left]
      rfl

end

/-! ## The regions -/

theorem F89.mem [Kraken.Labels] {v : Cx} {new : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} (h : F89 v new g d) : v.gb ∈ new := by
  rcases h.got with h | h
  · rw [h.2]; exact List.mem_singleton_self _
  · rw [h.2.2.1]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {w : Vc}

omit [Host] in
theorem gb_mem (v : Cx) (w : Vc) : v.gb ∈ w.new v := List.mem_cons_of_mem _ (List.mem_singleton_self _)

omit [Host] in
theorem vb_mem (v : Cx) (w : Vc) : (w.vp, 8 * w.cap) ∈ w.new v := List.mem_cons_self

theorem Base.gots {g : Nat → BitVec 64} {d : MachineData} (h : Base v g d) (hv : Ok' x v) {l : List (Nat × Nat)} (hl : AllOf (fun p : Nat × Nat ↦ In x.Rd (g p.1) p.2) l) :
    AllOf (fun p : Nat × Nat ↦ In x.Rd (g p.1) p.2) ((18, 8) :: (34, 8) :: l) := ⟨by show In x.Rd (g 18) 8; rw [h.g18]; exact hv.got, by show In x.Rd (g 34) 8; rw [h.g34]; exact hv.got', hl⟩

omit [Host] in
/-- A group in its block. -/
theorem gbl (v : Cx) {new : List (BitVec 64 × Nat)} (hm : v.gb ∈ new) {i : Nat} {b : BitVec 64} (hb : b = at8 v.gp i) (h : i < v.gcap) : Bl new b 8 := by
  rw [hb]
  exact Bl.part (c := v.gb) hm (show 8 * i + 8 ≤ 8 * v.gcap by omega) (by decide)

theorem F12.good (hv : Ok' x v) : Good x k c12 [v.gb] (F12 v) := fun _ _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) trivial trivial .nil trivial, aliasOk trivial⟩

theorem F17.good (hv : Ok' x v) : Good x k c17 [v.gb] (F17 v) := fun g _ h hp ↦ by
  have h0 : g 21 = at8 v.gp 0 := h.g21.trans (at8_zero _)
  have := hv.cap; have := hv.n0
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) ⟨gbl v (List.mem_singleton_self _) h0 (by omega), trivial⟩ trivial .nil trivial,
    aliasOk ⟨al (i := 0) rfl h0 h0 (by simp only; omega), trivial⟩⟩

theorem F61.good (hv : Ok' x v) : Good x k c61 [v.gb] (F61 v) := fun _ _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) trivial trivial .nil trivial, aliasOk trivial⟩

theorem F89.good (hv : Ok' x v) (new : List (BitVec 64 × Nat)) : Good x k c89 new (F89 v new) := fun _ _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) trivial trivial .nil trivial, aliasOk trivial⟩

theorem Base.good79 (hv : Ok' x v) (new : List (BitVec 64 × Nat)) : Good x k c79 new (Base v) := fun _ _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) trivial trivial .nil trivial, aliasOk trivial⟩

omit [Host] in
/-- A leaf's place in the list's block. -/
theorem vbl (v : Cx) (w : Vc) {i : Nat} {b : BitVec 64} (hb : b = at8 w.vp i) (h : i < w.cap) : Bl (w.new v) b 8 := by
  rw [hb]
  exact Bl.part (c := (w.vp, 8 * w.cap)) (vb_mem v w) (show 8 * i + 8 ≤ 8 * w.cap by omega) (by decide)

theorem F93.good (hv : Ok' x v) (w : Vc) : Good x k c93 (w.new v) (F93 v w) := fun g _ h hp ↦ by
  have h0 : g 24 = at8 w.vp 0 := h.g24.trans (at8_zero _)
  have := h.cap
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) trivial ⟨.inr (vbl v w h0 (by omega)), trivial⟩ (List.pairwise_singleton _ _)
    ⟨trivial, trivial⟩, aliasOk ⟨al (i := 0) rfl h0 h0 (by simp only; omega), trivial⟩⟩

theorem F110.good (hv : Ok' x v) (w : Vc) : Good x k c110 (w.new v) (F110 v w) := fun _ _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) trivial trivial .nil trivial, aliasOk trivial⟩

theorem F114.good (hv : Ok' x v) (w : Vc) : Good x k c114 (w.new v) (F114 v w) := fun _ _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) trivial trivial .nil trivial, aliasOk trivial⟩

theorem F128.good (hv : Ok' x v) (w : Vc) : Good x k c128 (w.new v) (F128 v w) := fun _ _ h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) trivial trivial .nil trivial, aliasOk trivial⟩

theorem F106.good (hv : Ok' x v) (w : Vc) : Good x k c106 (w.new v) (F106 v w) := fun _ _ h hp ↦ by
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) trivial ⟨.inr (vbl v w h.g31 h.lt), trivial⟩ (List.pairwise_singleton _ _)
    ⟨trivial, trivial⟩, aliasOk ⟨al (i := w.len) rfl (gp8 h.g24 (gv h.g25)) h.g31 (by simp only; omega), trivial⟩⟩

theorem F133.good (hv : Ok' x v) (w : Vc) : Good x k c133 (w.new v) (F133 v w) := fun _ _ h hp ↦ by
  have := div_lt h.lN; have := hv.cap
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) ⟨gbl v (gb_mem v w) h.g30 (by omega), trivial⟩ trivial .nil trivial,
    aliasOk ⟨al (i := w.len / 2 ^ v.c) rfl h.g28 h.g30 (by simp only; omega), trivial⟩⟩

theorem F152.good (hv : Ok' x v) (w : Vc) : Good x k c152 (w.new v) (F152 v w) := fun g _ h hp ↦ by
  have h0 : g 5 = at8 v.r 0 := h.g5.trans (at8_zero _)
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (h.gots hv trivial) trivial ⟨.inl (by rw [h.g5]; exact hv.r), trivial⟩ (List.pairwise_singleton _ _)
    ⟨trivial, trivial⟩, aliasOk ⟨al (i := 0) rfl h0 h0 (by simp only; omega), trivial⟩⟩

end

end

end ProverX64V3Clmul.Whir.Open.Positions
