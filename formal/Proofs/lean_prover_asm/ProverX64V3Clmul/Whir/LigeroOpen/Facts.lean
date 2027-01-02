module

public import ProverX64V3Clmul.Whir.LigeroOpen.Cuts
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
public import ProverX64V3Clmul.Whir.Open.Contract
import ProverAsm.Heavy

/-!
# `LigeroWitness::open` after its call of `rows`: what holds at the cuts

- `Obj`: a block and what it holds, which only its bytes decide. `Blk`: the blocks of a state, each with what it holds; `Blk.keep`, `Blk.cons`: after a step.
- `Vw`: the call's arguments, the positions of the opened leaves and the two blocks that the walk is given. `Ok'`: what it finds.
- `Gh`: the ghosts that stay. `FL`: the loop over the rows with `i` scalars written; `F97m` to `F184`: the cuts' facts, and `F97m.good` to `F184.good` their regions.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.Open (Has OpenArgs witnessBytes)
open ProverAsm.Statement.Commit (cutOf)

set_option Elab.async false

@[expose] public section

/-- **A block and what it holds.** -/
structure Obj where
  b : BitVec 64 × Nat
  P : DataMem → Prop
  stay : ∀ d d' : DataMem, (∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q) → P d → P d'

/-- The block of `c` bytes at `p`, `n` numbers `F` in it. -/
def Obj.nums (p : BitVec 64) (c n : Nat) (F : Nat → Nat) : Obj where
  b := (p, c)
  P d := 8 * n ≤ c ∧ ∀ j < n, wordOf d (at8 p j) 8 = F j
  stay d d' h hP := ⟨hP.1, fun j hj ↦ (Open.wordOf_congr fun i hi ↦ h _ (by rw [shift_add]; exact inRange_lt (a := p) (by show 8 * j + i < c; have := hP.1; omega))).trans (hP.2 j hj)⟩

/-- The blocks' places. -/
def blks (os : List Obj) : List (BitVec 64 × Nat) := os.map (·.b)

/-- **The blocks of a state**: they are different ones, and each holds what it should. -/
structure Blk (os : List Obj) (d : DataMem) : Prop where
  nd : (blks os).Nodup
  all : ∀ o ∈ os, o.P d

/-- **The call**: its arguments, the result's address, the two given blocks with their capacities, and the positions `ps` of the opened leaves. -/
structure Vw where
  a : OpenArgs
  r : BitVec 64
  pb : BitVec 64
  pc : Nat
  rb : BitVec 64
  rc : Nat
  ps : List Nat

/-- The count of the queries. -/
abbrev Vw.nq (v : Vw) : Nat := v.a.qs.length
/-- Query `t`, and position `s`. -/
def Vw.q (v : Vw) (t : Nat) : Nat := v.a.qs.getD t 0
def Vw.p (v : Vw) (s : Nat) : Nat := v.ps.getD s 0
/-- Word `k` of the opened leaves' rows, and of the rows of the queries. -/
def Vw.rowW (v : Vw) (k : Nat) : Nat := ((v.a.word (v.p (k / 48))).getD (k % 48) 0).lane.toNat
def Vw.outW (v : Vw) (k : Nat) : Nat := ((v.a.word (v.q (k / 48))).getD (k % 48) 0).lane.toNat

def Vw.pos (v : Vw) : Obj := .nums v.pb (8 * v.pc) v.ps.length v.p
def Vw.rows (v : Vw) : Obj := .nums v.rb (8 * v.rc) (48 * v.ps.length) v.rowW
/-- The result's buffer, with its first `i` scalars. -/
def Vw.out (v : Vw) (ob : BitVec 64) (i : Nat) : Obj := .nums ob (384 * v.nq) (3 * i) v.outW

/-- **What the walk finds.** -/
structure Ok' [Kraken.Labels] (x : Fx) (v : Vw) : Prop where
  ok : Ok x
  F : x.F = 656
  gv : x.gv = blks [v.pos, v.rows]
  gm : In x.Rd (gotAddr "malloc") 8
  gf : In x.Rd (gotAddr "free") 8
  gc : In x.Rd (gotAddr "memcpy") 8
  res : In x.Wr v.r 48
  w : In x.Rd v.a.w witnessBytes
  q : ∀ t < v.nq, In x.Rd (at8 v.a.q t) 8
  qs : ∀ t < v.nq, wordOf x.m0.dmem (at8 v.a.q t) 8 = v.q t
  lanes : WordAt x.m0.dmem (v.a.w + BitVec.ofNat 64 168) 8 16
  qw : v.a.q.toNat + 8 * v.nq < 2 ^ 64
  qgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange v.a.q (8 * v.nq) (gotAddr l + BitVec.ofNat 64 i)
  nq0 : 0 < v.nq
  few : v.nq * 2 ^ cutOf v.a.N < 2 ^ 38
  mono : ∀ i j, i < j → j < v.ps.length → v.p i < v.p j
  find : ∀ t < v.nq, ∃ s < v.ps.length, v.p s = v.q t

/-- **The ghosts that stay** from the start on. -/
structure Gh [Kraken.Labels] (v : Vw) (g : Nat → BitVec 64) : Prop where
  g2 : g 2 = BitVec.ofNat 64 v.nq
  g3 : g 3 = v.a.q
  g4 : g 4 = v.a.w
  g5 : g 5 = v.r
  g18 : g 18 = gotAddr "malloc"
  g19 : g 19 = gotAddr "free"
  g20 : g 20 = gotAddr "memcpy"
  g22 : g 22 = v.pb
  g23 : g 23 = BitVec.ofNat 64 v.pc
  g24 : g 24 = BitVec.ofNat 64 v.ps.length
  g25 : g 25 = v.rb
  g26 : g 26 = BitVec.ofNat 64 v.rc
  g27 : g 27 = BitVec.ofNat 64 (48 * v.ps.length)
  g28 : g 28 = BitVec.ofNat 64 (cutOf v.a.N)

structure F27 [Kraken.Labels] (v : Vw) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Gh v g where
  blk : Blk [v.pos, v.rows] d.dmem

/-- After `malloc`: the answer is in ghost 32. -/
structure F48 [Kraken.Labels] (v : Vw) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F27 v g d where
  g30 : g 30 = BitVec.ofNat 64 (16 * v.nq)
  got : Got (blks [v.pos, v.rows]) new (g 32) (384 * v.nq)

/-- The blocks of the loop. -/
def osL (v : Vw) (ob : BitVec 64) (i : Nat) : List Obj := [v.out ob i, v.pos, v.rows]

/-- **The loop over the rows**: `i` scalars are written. -/
structure FL [Kraken.Labels] (v : Vw) (ob : BitVec 64) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Gh v g where
  blk : Blk (osL v ob i) d.dmem
  g30 : g 30 = BitVec.ofNat 64 (16 * v.nq)
  g32 : g 32 = ob
  g33 : g 33 = BitVec.ofNat 64 384
  g34 : g 34 = at8 v.rb 48
  g35 : g 35 = at8 v.a.q v.nq
  g51 : g 51 = BitVec.ofNat 64 i

/-- In the row of query `t`, which is the leaf at `s`, before scalar `j`. -/
structure F97m [Kraken.Labels] (v : Vw) (ob : BitVec 64) (t j s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FL v ob (16 * t + j) g d where
  ht : t < v.nq
  hs : s < v.ps.length
  hp : v.p s = v.q t
  g52 : g 52 = at8 v.a.q (t + 1)
  g53 : g 53 = at8 v.rb (48 * s + 3 * j)
  g54 : g 54 = at8 v.rb (48 * s + 48)

/-- Before query `t`. -/
structure F97q [Kraken.Labels] (v : Vw) (ob : BitVec 64) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FL v ob (16 * t) g d where
  g52 : g 52 = at8 v.a.q t
  end_ : g 53 = 0 ∨ g 53 = g 54

/-- The search of query `t`: its leaf is among the `z` from `b` on. -/
structure F116 [Kraken.Labels] (v : Vw) (ob : BitVec 64) (t b z : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends FL v ob (16 * t) g d where
  ht : t < v.nq
  g52 : g 52 = at8 v.a.q t
  g56 : g 56 = BitVec.ofNat 64 (v.q t)
  g58 : g 58 = BitVec.ofNat 64 b
  hb : b + z ≤ v.ps.length
  win : ∀ s < v.ps.length, v.p s = v.q t → b ≤ s ∧ s < b + z

structure F116' [Kraken.Labels] (v : Vw) (ob : BitVec 64) (t b z : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F116 v ob t b z g d where
  hz : 2 ≤ z
  g57 : g 57 = BitVec.ofNat 64 z
  g55 : g 55 = at8 v.pb (b + z / 2)

structure F125 [Kraken.Labels] (v : Vw) (ob : BitVec 64) (t b : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F116 v ob t b 1 g d where
  g55 : g 55 = at8 v.pb b

structure F159 [Kraken.Labels] (v : Vw) (ob : BitVec 64) (t j s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends F97m v ob t j s g d where
  hj : j < 16
  g55 : g 55 = at8 ob (3 * (16 * t + j))

/-- **The opened rows are there.** -/
structure F184 [Kraken.Labels] (v : Vw) (ob : BitVec 64) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Gh v g where
  blk : Blk (osL v ob (16 * v.nq)) d.dmem
  g30 : g 30 = BitVec.ofNat 64 (16 * v.nq)
  g32 : g 32 = ob
  g51 : g 51 = BitVec.ofNat 64 (16 * v.nq)

end

public section

/-! ## Blocks -/

theorem mem_blks {os : List Obj} {o : Obj} (h : o ∈ os) : o.b ∈ blks os := List.mem_map_of_mem h

/-- Bytes of the blocks that a step does not write. -/
theorem same_blk {x : Fx} {new : List (BitVec 64 × Nat)} {d d' : DataMem} {W : BitVec 64 → Prop} (hs : Same x new d d' W) {y : BitVec 64 × Nat} (hy : y ∈ new) (hW : ∀ q, InRange y.1 y.2 q → ¬ W q) :
    ∀ q, InRange y.1 y.2 q → d'.get? q = d.get? q := fun q hq ↦ hs q (.inr (.inr ⟨y, hy, hq⟩)) (hW q hq)

/-- **The blocks after a step** that writes none of their bytes. -/
theorem Blk.keep {x : Fx} {new : List (BitVec 64 × Nat)} {os : List Obj} {d d' : DataMem} {W : BitVec 64 → Prop} (h : Blk os d) (hs : Same x new d d' W) (hn : ∀ o ∈ os, o.b ∈ new)
    (hW : ∀ o ∈ os, ∀ q, InRange o.b.1 o.b.2 q → ¬ W q) : Blk os d' :=
  ⟨h.nd, fun o ho ↦ o.stay d d' (same_blk hs (hn o ho) (hW o ho)) (h.all o ho)⟩

/-- **The same where the first block changes.** -/
theorem Blk.head {x : Fx} {o o' : Obj} {os : List Obj} {d d' : DataMem} {W : BitVec 64 → Prop} (h : Blk (o :: os) d) (hs : Same x (blks (o :: os)) d d' W) (hb : o'.b = o.b)
    (hW : ∀ y ∈ os, ∀ q, InRange y.b.1 y.b.2 q → ¬ W q) (ho : o'.P d') : Blk (o' :: os) d' := by
  refine ⟨by have := h.nd; unfold blks at this ⊢; rwa [List.map_cons, hb, ← List.map_cons (f := Obj.b)], fun y hy ↦ ?_⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ho
  · exact y.stay d d' (same_blk hs (mem_blks (List.mem_cons_of_mem _ hy)) (hW y hy)) (h.all y (List.mem_cons_of_mem _ hy))

theorem Blk.ne {o : Obj} {os : List Obj} {d : DataMem} (h : Blk (o :: os) d) {y : Obj} (hy : y ∈ os) : y.b ≠ o.b := fun e ↦ by
  have := h.nd
  unfold blks at this
  rw [List.map_cons] at this
  exact (List.nodup_cons.mp this).1 (e ▸ List.mem_map_of_mem hy)

section
variable [Kraken.Labels] {x : Fx} {v : Vw} {ob : BitVec 64} {i : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- The ghosts after a step that sets only later ones. -/
theorem Gh.keep (h : Gh v g) (hg : ∀ j < 30, g' j = g j) : Gh v g' := by
  obtain ⟨h2, h3, h4, h5, h18, h19, h20, h22, h23, h24, h25, h26, h27, h28⟩ := h
  constructor <;> rw [hg _ (by decide)] <;> assumption

theorem FL.keep (h : FL v ob i g d) (hg : ∀ j < 50, g' j = g j) (h51 : g' 51 = g 51) (hb : Blk (osL v ob i) d'.dmem) : FL v ob i g' d' :=
  ⟨h.toGh.keep fun j hj ↦ hg j (by omega), hb, (hg _ (by decide)).trans h.g30, (hg _ (by decide)).trans h.g32, (hg _ (by decide)).trans h.g33, (hg _ (by decide)).trans h.g34, (hg _ (by decide)).trans h.g35, h51.trans h.g51⟩

/-- The sizes. -/
theorem Ok'.sizes (hv : Ok' x v) : v.nq < 2 ^ 51 := by
  have := hv.few
  have h1 : v.nq * 1 ≤ v.nq * 2 ^ cutOf v.a.N := Nat.mul_le_mul_left _ (Nat.two_pow_pos _)
  omega

/-- The queries are so few that the opening's bytes are fewer than `2 ^ 51`. -/
theorem Ok'.nq38 (hv : Ok' x v) : v.nq < 2 ^ 38 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) hv.few

/-- The regions of a cut. -/
theorem Gh.regs (hv : Ok' x v) (h : Gh v g) {new : List (BitVec 64 × Nat)} (hp : Hp x new d) {i ret : Nat} {rd rb ow : List (Nat × Nat)} {regs : List (Reg64 × Sym)} {words : List Write} {al : List (Sym × Nat × Int)}
    (h1 : AllOf (fun q ↦ In x.Rd (g q.1) q.2) rd) (h2 : AllOf (fun q ↦ Bl new (g q.1) q.2) rb) (h3 : AllOf (fun q ↦ In x.Wr (g q.1) q.2 ∨ Bl new (g q.1) q.2) ow)
    (h4 : ow.Pairwise fun q q' ↦ Apart (g q.1) q.2 (g q'.1) q'.2) (h5 : AllOf (fun q ↦ AllOf (fun q' ↦ Apart (g q.1) q.2 (g q'.1) q'.2) rb) ow) :
    Regs x (L.cut i rd rb ow regs words [] al ret) new g :=
  (L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp ⟨by show In x.Rd (g 18) 8; rw [h.g18]; exact hv.gm, by show In x.Rd (g 19) 8; rw [h.g19]; exact hv.gf,
    by show In x.Rd (g 20) 8; rw [h.g20]; exact hv.gc, h1⟩ h2 h3 h4 h5

theorem alias0 {B : Cut2} {j r n : Nat} (hb : (B.regions g)[r]? = some (g j, n)) {k : Nat} [Host] : (Sym.var j).eval (B.envAt k g d) = (B.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [show (B.envAt k g d).base r = g j from Env.base_eq hb]
  exact (BitVec.add_zero _).symm

/-- An alias from the address's value. -/
theorem aliasE {B : Cut2} {j r n : Nat} {s : Sym} {p : BitVec 64} [Host] {k : Nat} (hb : (B.regions g)[r]? = some (g j, n)) (hj : g j = p) (hs : s.eval (B.envAt k g d) = p) :
    s.eval (B.envAt k g d) = (B.envAt k g d).base r + BitVec.ofInt 64 0 := by
  rw [show (B.envAt k g d).base r = g j from Env.base_eq hb, hs, hj]
  exact (BitVec.add_zero _).symm

omit [Kraken.Labels] in
/-- A part of a block, in words. -/
theorem bl8 {new : List (BitVec 64 × Nat)} {p : BitVec 64} {c : Nat} (hc : (p, c) ∈ new) {o n : Nat} (h : 8 * o + n ≤ c) (h0 : 0 < n) : Bl new (at8 p o) n := Bl.part (c := (p, c)) hc h h0

end

/-! ## The cuts' regions -/

section
variable [Host] {x : Fx} {v : Vw} {ob : BitVec 64} {k : Nat} (hv : Ok' x v)
include hv

theorem F27.good : Good x k c27 (blks [v.pos, v.rows]) (F27 v) := fun g _ h hp ↦
  ⟨h.toGh.regs hv hp ⟨by show In x.Rd (g 4) 176; rw [h.g4]; exact hv.w, trivial⟩ trivial trivial .nil trivial, aliasOk ⟨alias0 rfl, trivial⟩⟩

theorem F48.good {new : List (BitVec 64 × Nat)} : Good x k c48 new (F48 v new) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

theorem F97m.good {t j s i : Nat} : Good x k c97m (blks (osL v ob i)) (F97m v ob t j s) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

theorem F97e.good {t i : Nat} : Good x k c97m (blks (osL v ob i)) (F97q v ob t) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

/-- There is a position. -/
theorem Ok'.n0 : 0 < v.ps.length := by obtain ⟨s, hs, -⟩ := hv.find 0 hv.nq0; omega

omit hv [Host] in
theorem pos_bl {i s : Nat} {d : DataMem} (h : Blk (osL v ob i) d) (hs : s < v.ps.length) : Bl (blks (osL v ob i)) (at8 v.pb s) 8 :=
  bl8 (p := v.pb) (c := 8 * v.pc) (mem_blks (o := v.pos) (by simp [osL])) (by have := (h.all v.pos (by simp [osL])).1; omega) (by decide)

theorem F97q.good {t : Nat} (ht : t < v.nq) : Good x k c97q (blks (osL v ob (16 * t))) (F97q v ob t) := fun g _ h hp ↦
  ⟨h.toGh.regs hv hp ⟨by show In x.Rd (g 52) 8; rw [h.g52]; exact hv.q t ht, trivial⟩ ⟨by show Bl _ (g 22) 8; rw [h.g22, at8_zero v.pb]; exact pos_bl h.blk hv.n0, trivial⟩ trivial .nil trivial,
    aliasOk ⟨alias0 rfl, alias0 rfl, trivial⟩⟩

theorem F116.good {t b z : Nat} : Good x k c116 (blks (osL v ob (16 * t))) (F116' v ob t b z) := fun g d h hp ↦ by
  have hz := h.hz
  have hb := h.hb
  have hn := (h.blk.all v.pos (by simp [osL])).1
  have hsz := (hp.size (mem_blks (o := v.pos) (os := osL v ob (16 * t)) (by simp [osL]))).2.1
  have hsz : 8 * v.pc < 2 ^ 63 := hsz
  refine ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 55) 8; rw [h.g55]; exact pos_bl h.blk (by omega), trivial⟩ trivial .nil trivial, aliasOk ⟨aliasE rfl h.g55 ?_, trivial⟩⟩
  refine (gp8 h.g22 (KeccakGkr.RowsSums.nv_add (nv_shrv (gv h.g57) (KeccakGkr.RowsSums.nv_lit 1) (by omega) (by decide)) (gv h.g58))).trans ?_
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_one, Nat.add_comm]

theorem F125.good {t b : Nat} : Good x k c125 (blks (osL v ob (16 * t))) (F125 v ob t b) := fun g d h hp ↦
  ⟨h.toGh.regs hv hp trivial ⟨by show Bl _ (g 55) 8; rw [h.g55]; exact pos_bl h.blk (by have := h.hb; omega), trivial⟩ trivial .nil trivial, aliasOk ⟨aliasE rfl h.g55 (gp8 h.g22 (gv h.g58)), trivial⟩⟩

theorem F159.good {t j s : Nat} : Good x k c159 (blks (osL v ob (16 * t + j))) (F159 v ob t j s) := fun g d h hp ↦ by
  have ht := h.ht
  have hj := h.hj
  have hs := h.hs
  have h1 : 8 * (48 * v.ps.length) ≤ 8 * v.rc := (h.blk.all v.rows (by simp [osL])).1
  have b1 : Part v.rows.b (g 53) 24 := ⟨8 * (48 * s + 3 * j), h.g53, by show _ ≤ 8 * v.rc; omega, by decide⟩
  have b2 : Part (v.out ob (16 * t + j)).b (g 55) 24 := ⟨8 * (3 * (16 * t + j)), h.g55, by show _ ≤ 384 * v.nq; omega, by decide⟩
  have m1 : v.rows.b ∈ blks (osL v ob (16 * t + j)) := mem_blks (by simp [osL])
  have m2 : (v.out ob (16 * t + j)).b ∈ blks (osL v ob (16 * t + j)) := mem_blks (by simp [osL])
  refine ⟨h.toGh.regs hv hp trivial ⟨⟨_, m1, b1⟩, trivial⟩ ⟨.inr ⟨_, m2, b2⟩, trivial⟩ (List.pairwise_singleton _ _) ⟨⟨hp.apart m2 m1 (h.blk.ne (by simp)).symm b2 b1, trivial⟩, trivial⟩, aliasOk ⟨alias0 rfl, aliasE rfl h.g55 ?_, trivial⟩⟩
  refine (gp8 h.g32 (KeccakGkr.RowsSums.nv_add (gv h.g51) (KeccakGkr.RowsSums.nv_mul (gv h.g51) 2))).trans ?_
  rw [show 16 * t + j + (16 * t + j) * 2 = 3 * (16 * t + j) by omega]

theorem F184.good : Good x k c184 (blks (osL v ob (16 * v.nq))) (F184 v ob) := fun _ _ h hp ↦ ⟨h.toGh.regs hv hp trivial trivial trivial .nil trivial, fun _ h ↦ absurd h List.not_mem_nil⟩

end

end

end ProverX64V3Clmul.Whir.LigeroOpen
