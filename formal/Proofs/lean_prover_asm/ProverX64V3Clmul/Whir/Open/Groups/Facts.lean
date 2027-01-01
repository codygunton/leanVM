module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Steps
public import ProverX64V3Clmul.Whir.Open.Groups.Cuts
public import ProverX64V3Clmul.Whir.Open.Contract

/-!
# `CutTree::groups`: the facts of the cuts

`n` positions at `q`, the numbers `T` that the code sorts (each position shifted), the block at `p`. Each `F…` is the facts of a cut, and its `good` says that they give the cut's regions.

- `F43`, `F70`, `F101`: `i` numbers are copied. `F79`: all are, in the order of the positions.
- `F210`: `s` numbers are sorted. `FI`: the number of index `s` is being inserted, its place `h`.
- `F139`, `F158`, `F177`, `F186`: the numbers are sorted, and of the first `a` the code has kept `w`. `F110`: all are done.
-/

namespace ProverX64V3Clmul.Whir.Open.Groups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)

@[expose] public section

/-- The call: its entry, its positions' address, its result, and its block. -/
structure Cx where
  n : Nat
  c : Nat
  Q : Nat → Nat
  q : BitVec 64
  r : BitVec 64
  p : BitVec 64

/-- The numbers that the code sorts. -/
def Cx.T (v : Cx) (i : Nat) : Nat := v.Q i >>> v.c

/-- The block. -/
def Cx.new (v : Cx) : List (BitVec 64 × Nat) := [(v.p, 8 * v.n)]

/-- **What the call is**: the positions are of the bytes that it reads, the result is its own, and the numbers are few. -/
structure Ok' [Kraken.Labels] (x : Fx) (v : Cx) : Prop where
  ok : Ok x
  F : x.F = 64
  n0 : 0 < v.n
  c : v.c < 64
  got : In x.Rd (gotAddr "malloc") 8
  q : In x.Rd v.q (8 * v.n)
  r : In x.Wr v.r 24
  Q : ∀ j < v.n, wordOf x.m0.dmem (v.q + BitVec.ofNat 64 (8 * j)) 8 = v.Q j

/-- What holds at every cut after `malloc`. -/
structure Base [Kraken.Labels] (v : Cx) (g : Nat → BitVec 64) : Prop where
  g2 : g 2 = BitVec.ofNat 64 v.n
  g3 : g 3 = v.q
  g5 : g 5 = v.r
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = v.p

/-- A number of the positions, and of the block, as an address. -/
abbrev at8 (b : BitVec 64) (i : Nat) : BitVec 64 := b + BitVec.ofNat 64 (8 * i)

section
variable [Kraken.Labels]

structure F43 (v : Cx) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g where
  i16 : i % 16 = 0
  lt : i < 16 * (v.n / 16)
  g20 : g 20 = BitVec.ofNat 64 (128 * (v.n / 16))
  g21 : g 21 = BitVec.ofNat 64 (8 * i)
  g22 : g 22 = BitVec.ofNat 64 1152921504606846960
  g23 : g 23 = BitVec.ofNat 64 v.c
  g24 : g 24 = BitVec.ofNat 64 (16 * (v.n / 16))
  g25 : g 25 = at8 v.q i
  g26 : g 26 = at8 v.p i
  has : Has i v.T v.p d

structure F70 (v : Cx) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g where
  i4 : i % 4 = 0
  lt : i < 4 * (v.n / 4)
  g21 : g 21 = BitVec.ofNat 64 i
  g23 : g 23 = BitVec.ofNat 64 v.c
  g24 : g 24 = BitVec.ofNat 64 (4 * (v.n / 4))
  g25 : g 25 = at8 v.q i
  g26 : g 26 = at8 v.p i
  has : Has i v.T v.p d

structure F101 (v : Cx) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g where
  lt : i < v.n
  g21 : g 21 = BitVec.ofNat 64 i
  g23 : g 23 = BitVec.ofNat 64 v.c
  g25 : g 25 = at8 v.q i
  g26 : g 26 = at8 v.p i
  has : Has i v.T v.p d

structure F79 (v : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g where
  n2 : 2 ≤ v.n
  has : Has v.n v.T v.p d

/-- The library has sorted them. -/
structure F261 (v : Cx) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g where
  n2 : 2 ≤ v.n
  srt : Srt v.T v.n F
  has : Has v.n F v.p d

structure F210 (v : Cx) (s : Nat) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g where
  s0 : 0 < s
  lt : s + 2 ≤ v.n
  even : (v.n - s) % 2 = 0
  g21 : g 21 = at8 v.p s
  g22 : g 22 = at8 v.p (s + 1)
  g24 : g 24 = at8 v.p v.n
  g25 : g 25 = at8 v.p (s - 1)
  srt : Srt v.T s F
  has : Has v.n F v.p d

/-- **The number of index `s + b` is being inserted**, its place `h`; RAX and RDX are the addresses of `s` and `s + 1`. -/
structure FI (v : Cx) (b s h u : Nat) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g where
  s0 : 0 < s
  lt : s + 2 ≤ v.n
  even : (v.n - s) % 2 = 0
  g21 : g 21 = at8 v.p s
  g22 : g 22 = at8 v.p (s + 1)
  g24 : g 24 = at8 v.p v.n
  g28 : g 28 = BitVec.ofNat 64 u
  hole : Hole v.T (s + b) h u F
  has : Has v.n F v.p d
  u64 : u < 2 ^ 64

/-- Its place has the number before it, which is larger. -/
structure FIns (v : Cx) (b s h u : Nat) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FI v b s h u F g d where
  h0 : 0 < h
  g25 : g 25 = at8 v.p h
  g26 : g 26 = at8 v.p h
  g27 : g 27 = BitVec.ofNat 64 (F (h - 1))
  gt : u < F (h - 1)

/-- The number before its new place is not read yet. -/
structure FPrev (v : Cx) (b s h u : Nat) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FI v b s h u F g d where
  h0 : 0 < h
  g25 : g 25 = at8 v.p (h - 1)
  g26 : g 26 = at8 v.p (h + 1)
  g29 : g 29 = at8 v.p h

/-- Its place is found. -/
structure FPut (v : Cx) (b s h u : Nat) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FI v b s h u F g d where
  g25 : g 25 = at8 v.p h
  g29 : g 29 = at8 v.p h
  put : 0 < h → F (h - 1) ≤ u

structure F237 (v : Cx) (s h u : Nat) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FPut v 0 s h u F g d where
  hs : h < s
  g30 : g 30 = at8 v.p s

/-- **The numbers are sorted** (`F`), and of the first `a` the code has kept `w`; now they are `G`. -/
structure FD (v : Cx) (w a : Nat) (F G : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base v g where
  srt : Srt v.T v.n F
  kept : Kept F w a v.n G
  has : Has v.n G v.p d

structure F139 (v : Cx) (i : Nat) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FD v i i F F g d where
  lt : i < v.n
  g21 : g 21 = BitVec.ofNat 64 i
  g25 : g 25 = at8 v.p (i - 1)

structure F158 (v : Cx) (i : Nat) (F : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FD v i (i + 1) F F g d where
  lt : i + 1 < v.n
  odd : (v.n - i) % 2 = 0
  g21 : g 21 = BitVec.ofNat 64 i
  g22 : g 22 = BitVec.ofNat 64 (i + 1)
  g25 : g 25 = at8 v.p (i - 1)
  g31 : g 31 = BitVec.ofNat 64 (i - 1)
  g32 : g 32 = BitVec.ofNat 64 (v.n - 3)

structure F177 (v : Cx) (w a : Nat) (F G : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FD v w a F G g d where
  lt : a + 2 ≤ v.n
  even : (v.n - a) % 2 = 0
  g21 : g 21 = BitVec.ofNat 64 w
  g22 : g 22 = BitVec.ofNat 64 a
  g25 : g 25 = at8 v.p (w - 1)
  g26 : g 26 = at8 v.p a

/-- A number that is not the last one kept goes to the place `w`; `b` numbers of the pair are done before it. -/
structure F186 (v : Cx) (b w a : Nat) (F G : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FD v w (a + b) F G g d where
  lt : a + 2 ≤ v.n
  even : (v.n - a) % 2 = 0
  b1 : b ≤ 1
  g21 : g 21 = BitVec.ofNat 64 w
  g22 : g 22 = BitVec.ofNat 64 a
  g25 : g 25 = at8 v.p w
  g28 : g 28 = BitVec.ofNat 64 (F (a + b))
  ne : F (a + b) ≠ G (w - 1)

structure F189 (v : Cx) (w a : Nat) (F G : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FD v w (a + 1) F G g d where
  lt : a + 2 ≤ v.n
  even : (v.n - a) % 2 = 0
  g21 : g 21 = BitVec.ofNat 64 w
  g22 : g 22 = BitVec.ofNat 64 a
  g25 : g 25 = at8 v.p (w - 1)
  g26 : g 26 = at8 v.p (a + 1)

structure F110 (v : Cx) (w : Nat) (F G : Nat → Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FD v w v.n F G g d where
  g21 : g 21 = BitVec.ofNat 64 w

end

end

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat}

theorem pn {d : MachineData} (hp : Hp x v.new d) : NoWrap v.p (8 * v.n) ∧ 8 * v.n < 2 ^ 63 ∧ v.p ≠ 0 := by
  have hm : (v.p, 8 * v.n) ∈ v.new := List.mem_singleton_self _
  exact ⟨hp.noWrap hm, (hp.size hm).2.1, (hp.size hm).2.2.1⟩

omit [Host] in
/-- Numbers of the block are a part of it. -/
theorem bl (v : Cx) {i k : Nat} {b : BitVec 64} (hb : b = at8 v.p i) (h : 8 * i + k ≤ 8 * v.n) (h0 : 0 < k) : Bl v.new b k := by
  rw [hb]
  exact Bl.part (c := (v.p, 8 * v.n)) (List.mem_singleton_self _) h h0

/-- Numbers of the positions are read only. -/
theorem Ok'.src (hv : Ok' x v) {i k : Nat} {b : BitVec 64} (hb : b = at8 v.q i) (h : 8 * i + k ≤ 8 * v.n) (h0 : 0 < k) : In x.Rd b k := by
  rw [hb]; exact hv.q.part h h0

theorem elt_eval {E : Env} {g : Nat → BitVec 64} {a i : Nat} {b : BitVec 64} {m : Nat} (ha : g a = b) (hi : g i = BitVec.ofNat 64 m) (hE : E.vars = g := by rfl) :
    (elt a i).eval E = at8 b m := gp8 ha (gv hi hE) hE

/-- A cut's region, and the alias of an address that is `o` bytes from it. -/
theorem al {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r sz i j : Nat} {b a p : BitVec 64} {o : Int} (hb : (B.regions g)[r]? = some (b, sz)) (ha : a = at8 p j) (hp : b = at8 p i)
    (ho : (8 * i : Nat) + o = (8 * j : Nat)) : a = (B.envAt k g d).base r + BitVec.ofInt 64 o := by
  rw [show (B.envAt k g d).base r = b from Env.base_eq hb]
  exact KeccakGkr.RowsSums.alias_eq ha hp ho

/-- The aliases of a cut, each by its fact. -/
theorem aliasOk {B : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (h : AllOf (fun q : Sym × Nat × Int ↦ q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2) B.aliases) : AliasOk k B g d := allOf_get h

theorem Base.got {g : Nat → BitVec 64} (h : Base v g) (hv : Ok' x v) : In x.Rd (g 18) 8 := by rw [h.g18]; exact hv.got

theorem Base.res {g : Nat → BitVec 64} (h : Base v g) (hv : Ok' x v) : In x.Wr (g 5) 24 := by rw [h.g5]; exact hv.r

theorem F43.good (hv : Ok' x v) (i : Nat) : Good x k c43 v.new (F43 v i) := fun g d h hp ↦ by
  have := h.lt; have := h.i16
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, hv.src h.g25 (by omega) (by decide), trivial⟩ trivial
    ⟨.inr (bl v h.g26 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩,
    aliasOk ⟨al (i := i) rfl (gp h.g3 (gv h.g21)) h.g25 (by simp only; omega), al (i := i) rfl (gp h.g19 (gv h.g21)) h.g26 (by simp only; omega), trivial⟩⟩

theorem F70.good (hv : Ok' x v) (i : Nat) : Good x k c70 v.new (F70 v i) := fun g d h hp ↦ by
  have := h.lt; have := h.i4
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, hv.src h.g25 (by omega) (by decide), trivial⟩ trivial
    ⟨.inr (bl v h.g26 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩,
    aliasOk ⟨al (i := i) rfl (elt_eval h.g3 h.g21) h.g25 (by simp only; omega), al (i := i) rfl (elt_eval h.g19 h.g21) h.g26 (by simp only; omega), trivial⟩⟩

theorem F101.good (hv : Ok' x v) (i : Nat) : Good x k c101 v.new (F101 v i) := fun g d h hp ↦ by
  have := h.lt
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, hv.src h.g25 (by omega) (by decide), trivial⟩ trivial
    ⟨.inr (bl v h.g26 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩,
    aliasOk ⟨al (i := i) rfl (elt_eval h.g3 h.g21) h.g25 (by simp only; omega), al (i := i) rfl (elt_eval h.g19 h.g21) h.g26 (by simp only; omega), trivial⟩⟩

omit [Host] in
theorem at8_zero (b : BitVec 64) : b = at8 b 0 := (BitVec.add_zero _).symm

theorem F79.good (hv : Ok' x v) : Good x k c79 v.new (F79 v) := fun g d h hp ↦ by
  have := h.n2
  have h0 : g 19 = at8 v.p 0 := h.g19.trans (at8_zero _)
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, trivial⟩ trivial
    ⟨.inr (bl v h0 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩,
    aliasOk ⟨al (i := 0) rfl h0 h0 (by simp only; omega), trivial⟩⟩

theorem F261.good (hv : Ok' x v) (F : Nat → Nat) : Good x k c261 v.new (F261 v F) := fun g d h hp ↦
  ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, trivial⟩ trivial trivial .nil trivial, aliasOk trivial⟩

theorem F210.good (hv : Ok' x v) (s : Nat) (F : Nat → Nat) : Good x k c210 v.new (F210 v s F) := fun g d h hp ↦ by
  have := h.lt; have := h.s0
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, trivial⟩ ⟨bl v h.g25 (by omega) (by decide), trivial⟩ trivial .nil trivial,
    aliasOk ⟨al (i := s - 1) rfl h.g21 h.g25 (by simp only; omega), trivial⟩⟩

theorem FIns.good (hv : Ok' x v) (i b s h u : Nat) (F : Nat → Nat) (hb : b ≤ 1) : Good x k (cIns i) v.new (FIns v b s h u F) := fun g d f hp ↦ by
  have := f.lt; have := f.hole.le
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨f.got hv, trivial⟩ trivial ⟨.inr (bl v f.g25 (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := h) rfl f.g26 f.g25 (by simp only; omega), trivial⟩⟩

theorem FPrev.good (hv : Ok' x v) (i b s h u : Nat) (F : Nat → Nat) (hb : b ≤ 1) : Good x k (cPrev i) v.new (FPrev v b s h u F) := fun g d f hp ↦ by
  have := f.lt; have := f.hole.le; have := f.h0
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨f.got hv, trivial⟩ ⟨bl v f.g25 (by omega) (by decide), trivial⟩ trivial .nil trivial,
    aliasOk ⟨al (i := h - 1) rfl f.g26 f.g25 (by simp only; omega), trivial⟩⟩

theorem F203.good (hv : Ok' x v) (s h u : Nat) (F : Nat → Nat) : Good x k c203 v.new (FPut v 1 s h u F) := fun g d f hp ↦ by
  have := f.lt; have := f.hole.le
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨f.got hv, trivial⟩ trivial ⟨.inr (bl v f.g25 (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := h) rfl f.g29 f.g25 (by simp only; omega), trivial⟩⟩

theorem F237.good (hv : Ok' x v) (s h u : Nat) (F : Nat → Nat) : Good x k c237 v.new (F237 v s h u F) := fun g d f hp ↦ by
  have := f.lt; have := f.hs
  refine ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨f.got hv, trivial⟩ ⟨bl v f.g30 (by omega) (by decide), trivial⟩
    ⟨.inr (bl v f.g25 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _) ⟨⟨?_, trivial⟩, trivial⟩,
    aliasOk ⟨al (i := s) rfl f.g21 f.g30 (by simp only; omega), al (i := h) rfl f.g29 f.g25 (by simp only; omega), trivial⟩⟩
  show Apart (g 25) 8 (g 30) 16
  rw [f.g25, f.g30]
  exact Part.apart (c := (v.p, 8 * v.n)) (pn hp).1 (show 8 * h + 8 ≤ 8 * v.n by omega) (show 8 * s + 16 ≤ 8 * v.n by omega) (by omega) (by decide) (by decide)

theorem F139.good (hv : Ok' x v) (i : Nat) (F : Nat → Nat) : Good x k c139 v.new (F139 v i F) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.pos
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, trivial⟩ ⟨bl v h.g25 (by omega) (by decide), trivial⟩ trivial .nil trivial,
    aliasOk ⟨al (i := i - 1) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega), trivial⟩⟩

theorem F158.good (hv : Ok' x v) (i : Nat) (F : Nat → Nat) : Good x k c158 v.new (F158 v i F) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.pos
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, trivial⟩ trivial ⟨.inr (bl v h.g25 (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := i - 1) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega),
      al (i := i - 1) rfl (elt_eval h.g19 h.g22) h.g25 (by simp only; omega), trivial⟩⟩

theorem F177.good (hv : Ok' x v) (w a : Nat) (F G : Nat → Nat) : Good x k c177 v.new (F177 v w a F G) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.pos; have := h.kept.le
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, trivial⟩ ⟨bl v h.g25 (by omega) (by decide), bl v h.g26 (by omega) (by decide), trivial⟩
    trivial .nil trivial, aliasOk ⟨al (i := w - 1) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega), al (i := a) rfl (elt_eval h.g19 h.g22) h.g26 (by simp only; omega), trivial⟩⟩

theorem F186.good (hv : Ok' x v) (b w a : Nat) (F G : Nat → Nat) : Good x k c186 v.new (F186 v b w a F G) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.le; have := h.b1
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, trivial⟩ trivial ⟨.inr (bl v h.g25 (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := w) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega), trivial⟩⟩

theorem F192.good (hv : Ok' x v) (b w a : Nat) (F G : Nat → Nat) : Good x k c192 v.new (F186 v b w a F G) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.le; have := h.b1
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, trivial⟩ trivial ⟨.inr (bl v h.g25 (by omega) (by decide)), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := w) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega), trivial⟩⟩

theorem F189.good (hv : Ok' x v) (w a : Nat) (F G : Nat → Nat) : Good x k c189 v.new (F189 v w a F G) := fun g d h hp ↦ by
  have := h.lt; have := h.kept.pos; have := h.kept.le
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, trivial⟩ ⟨bl v h.g25 (by omega) (by decide), bl v h.g26 (by omega) (by decide), trivial⟩
    trivial .nil trivial, aliasOk ⟨al (i := w - 1) rfl (elt_eval h.g19 h.g21) h.g25 (by simp only; omega), al (i := a + 1) rfl (elt_eval h.g19 h.g22) h.g26 (by simp only; omega), trivial⟩⟩

theorem F110.good (hv : Ok' x v) (w : Nat) (F G : Nat → Nat) : Good x k c110 v.new (F110 v w F G) := fun g d h hp ↦ by
  have h0 : g 5 = at8 v.r 0 := h.g5.trans (at8_zero _)
  exact ⟨(L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨h.got hv, trivial⟩ trivial ⟨.inl (h.res hv), trivial⟩
    (List.pairwise_singleton _ _) ⟨trivial, trivial⟩, aliasOk ⟨al (i := 0) rfl h0 h0 (by simp only; omega), trivial⟩⟩

end

end

end ProverX64V3Clmul.Whir.Open.Groups
