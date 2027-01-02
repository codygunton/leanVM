module

public import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
public import ProverX64V3Clmul.Whir.EvalSk.Edges
public import ProverX64V3Clmul.Whir.EvalSk.Contract
public import ProverAsm.FieldE.Equiv
import ProverAsm.FieldE.F64
import ProverAsm.Heavy

/-!
# `eval_sk_at_vks`: the facts of the cuts

The values' buffer is the block of `n + 1` words at `sp`, the layer's the block of `n` words at `lp`. Word `m` of the values is `sk m`, the number of `s_m(v_m)`; `lay i j m` is word `m` of the layer
in pass `i` after `j` steps of its loop. Each `F…` is the facts of a cut, and its `good` says that they give the cut's regions.
-/

namespace ProverX64V3Clmul.Whir.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.FieldE (kOf mul64)
open ProverAsm.Model.Whir.Induce (vanAt basisK nextS)
open LeanVM.Parameters (K)

@[expose] public section

/-- The number of a field element. -/
def num (a : K) : Nat := a.lane.toNat

/-- `s_m(v_m)`. -/
def sk (m : Nat) : Nat := num (vanAt m (basisK m))

/-- The layer in pass `i`, its first `j` words of the next pass. -/
def lay (i j m : Nat) : Nat := num (if m < j then vanAt (i + 1) (basisK (i + 2 + m)) else vanAt i (basisK (i + 1 + m)))

/-- The call: `n`, the result's address, and the buffers. -/
structure Cx where
  n : Nat
  r : BitVec 64
  sp : BitVec 64
  lp : BitVec 64

/-- The values' block, and the layer's. -/
def Cx.sb (v : Cx) : BitVec 64 × Nat := (v.sp, 8 * (v.n + 1))
def Cx.lb (v : Cx) : BitVec 64 × Nat := (v.lp, 8 * v.n)
def Cx.two (v : Cx) : List (BitVec 64 × Nat) := [v.lb, v.sb]

/-- **What the call is.** -/
structure Ok' [Kraken.Labels] (x : Fx) (v : Cx) : Prop where
  ok : Ok x
  F : x.F = 64
  n : v.n ≤ 62
  r : In x.Wr v.r 24

/-- The read-only regions: the GOT slots and the constants. Two constants are aligned. -/
structure Ros (x : Fx) (a18 a34 a35 a40 a41 a42 a43 a44 a45 a46 a47 a48 : BitVec 64) : Prop where
  h18 : In x.Rd a18 8
  h34 : In x.Rd a34 8
  h35 : In x.Rd a35 8
  h40 : In x.Rd a40 32
  h41 : In x.Rd a41 32
  h42 : In x.Rd a42 8
  h43 : In x.Rd a43 8
  h44 : In x.Rd a44 8
  h45 : In x.Rd a45 8
  h46 : In x.Rd a46 8
  h47 : In x.Rd a47 8
  h48 : In x.Rd a48 16
  al40 : a40.toNat % 2 ^ 5 = 0
  al48 : a48.toNat % 2 ^ 4 = 0

/-- What holds at every cut. -/
structure Base (x : Fx) (v : Cx) (g : Nat → BitVec 64) : Prop where
  ro : Ros x (g 18) (g 34) (g 35) (g 40) (g 41) (g 42) (g 43) (g 44) (g 45) (g 46) (g 47) (g 48)
  g4 : g 4 = BitVec.ofNat 64 v.n
  g5 : g 5 = v.r

/-- After the first `malloc`: the block, or none. -/
structure F13 (x : Fx) (v : Cx) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Base x v g where
  got : (g 19 = 0 ∧ new = []) ∨ (g 19 ≠ 0 ∧ (g 19).toNat % 8 = 0 ∧ new = [(g 19, 8 * (v.n + 1))])

/-- The values' buffer is there. -/
structure B1 (x : Fx) (v : Cx) (g : Nat → BitVec 64) : Prop extends Base x v g where
  g19 : g 19 = v.sp
  al1 : v.sp.toNat % 8 = 0

structure F36 (x : Fx) (v : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop extends B1 x v g where
  n0 : v.n = 0
  g24 : g 24 = BitVec.ofNat 64 1

structure F24 (x : Fx) (v : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop extends B1 x v g where
  n0 : 0 < v.n
  g22 : g 22 = at8 v.sp v.n

/-- After the second `malloc`. -/
structure F29 (x : Fx) (v : Cx) (new : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop extends B1 x v g where
  n0 : 0 < v.n
  got : (g 20 = 0 ∧ new = [v.sb]) ∨ (g 20 ≠ 0 ∧ (g 20).toNat % 8 = 0 ∧ new = [(g 20, 8 * v.n), v.sb] ∧ v.sb ≠ (g 20, 8 * v.n))

/-- **Both buffers are there**, with the first `c` values. -/
structure B2 [Kraken.Labels] (x : Fx) (v : Cx) (c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends B1 x v g where
  n0 : 0 < v.n
  g20 : g 20 = v.lp
  ne : v.sb ≠ v.lb
  hasS : Has c sk v.sp d

section
variable [Kraken.Labels]

/-- The first `a` basis vectors are written. -/
structure Fl (x : Fx) (v : Cx) (a : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends B2 x v 1 g d where
  hasL : Has a (fun m ↦ 2 ^ (m + 1)) v.lp d

/-- A loop by 16 or by 4: `a` are written, `M` will be. -/
structure Fv (x : Fx) (v : Cx) (w a M : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Fl x v a g d where
  le : a + w ≤ M
  top : M = (v.n - 1) / w * w
  md : w ∣ a
  g23 : g 23 = BitVec.ofNat 64 M
  g24 : g 24 = BitVec.ofNat 64 (v.n - 1)
  g25 : g 25 = BitVec.ofNat 64 a
  g26 : g 26 = BitVec.ofNat 64 (a + 1)
  g27 : g 27 = BitVec.ofNat 64 (a + 2)
  g28 : g 28 = BitVec.ofNat 64 (a + 3)
  g29 : g 29 = BitVec.ofNat 64 (a + 4)
  g30 : g 30 = at8 v.lp a

structure F100 (x : Fx) (v : Cx) (a : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Fl x v a g d where
  le : a + 4 ≤ v.n - 1
  md : 4 ∣ a
  g23 : g 23 = BitVec.ofNat 64 a
  g24 : g 24 = BitVec.ofNat 64 (v.n - 1)
  g25 : g 25 = BitVec.ofNat 64 (a + 1)

structure F123 (x : Fx) (v : Cx) (a : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Fl x v a g d where
  lt : a + 1 < v.n
  g23 : g 23 = BitVec.ofNat 64 a
  g24 : g 24 = BitVec.ofNat 64 (a + 1)
  g30 : g 30 = at8 v.lp a

/-- All but the last are written. -/
structure F131 (x : Fx) (v : Cx) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Fl x v (v.n - 1) g d where
  g23 : g 23 = BitVec.ofNat 64 (v.n - 1)
  g30 : g 30 = at8 v.lp (v.n - 1)

/-- In the passes: `c` values are written; the layer is the one of pass `i` after `j` steps. -/
structure Fp (x : Fx) (v : Cx) (i j c : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends B2 x v c g d where
  lt : i < v.n
  g23 : g 23 = BitVec.ofNat 64 (v.n - 1)
  g24 : g 24 = BitVec.ofNat 64 (v.n - i)
  g33 : g 33 = BitVec.ofNat 64 v.n

/-- Before pass `i`. -/
structure F148 (x : Fx) (v : Cx) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Fp x v i 0 (i + 1) g d where
  hasL : Has (v.n - i) (lay i 0) v.lp d
  g25 : g 25 = BitVec.ofNat 64 i
  g30 : g 30 = at8 v.sp i

/-- Step `j` of pass `i`. -/
structure F178 (x : Fx) (v : Cx) (i j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Fp x v i j (i + 2) g d where
  hasL : Has (v.n - i) (lay i j) v.lp d
  jl : j + 1 < v.n - i
  g25 : g 25 = BitVec.ofNat 64 (i + 1)
  g32 : g 32 = BitVec.ofNat 64 (v.n - i - 1)
  g21 : g 21 = BitVec.ofNat 64 j
  g31 : g 31 = BitVec.ofNat 64 (sk i)
  g30 : g 30 = at8 v.lp j

/-- After pass `i`. -/
structure F144 (x : Fx) (v : Cx) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends Fp x v i 0 (i + 2) g d where
  hasL : Has (v.n - (i + 1)) (lay (i + 1) 0) v.lp d
  g25 : g 25 = BitVec.ofNat 64 (i + 1)

end

end

public section

/-! ## The numbers -/

theorem num_lt (a : K) : num a < 2 ^ 64 := a.lane.toNat_lt

theorem kOf_num (a : K) : kOf (BitVec.ofNat 64 (num a)) = a := by
  have : BitVec.ofNat 64 (num a) = a.lane.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (num_lt a)]
    rfl
  rw [this]
  exact ProverAsm.FieldE.kOf_lane a

theorem num_kOf (w : BitVec 64) : BitVec.ofNat 64 (num (kOf w)) = w := by
  rw [show num (kOf w) = w.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem num_basis {m : Nat} (h : m < 64) : num (basisK m) = 2 ^ m := ProverAsm.Model.Whir.Induce.basisK_lane m h

theorem sk_zero : sk 0 = 1 := (num_basis (by decide)).trans rfl

theorem lay_zero {m : Nat} (h : m < 63) : lay 0 0 m = 2 ^ (m + 1) := by
  show num (basisK (0 + 1 + m)) = _
  rw [show 0 + 1 + m = m + 1 by omega]
  exact num_basis (by omega)

/-- After a pass, the layer is the next pass's. -/
theorem lay_next {n i m : Nat} (h : m < n - (i + 1)) : lay (i + 1) 0 m = lay i (n - i - 1) m := by
  unfold lay
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]

/-- **The step**: `s_{i+1}(v) = next_s(s_i(v), s_i(v_i))`. -/
theorem num_step (i m : Nat) : mul64 (BitVec.ofNat 64 (num (vanAt i (basisK m)))) (BitVec.ofNat 64 (num (vanAt i (basisK m)))) ^^^
    mul64 (BitVec.ofNat 64 (sk i)) (BitVec.ofNat 64 (num (vanAt i (basisK m)))) = BitVec.ofNat 64 (num (vanAt (i + 1) (basisK m))) := by
  rw [← num_kOf (_ ^^^ _), ProverAsm.FieldE.kOf_xor, ProverAsm.FieldE.kOf_mul64, ProverAsm.FieldE.kOf_mul64, sk, kOf_num, kOf_num]
  rfl

theorem ev_xor [Kraken.Labels] (env : Env) (a b : Sym) : (Sym.bin .xor .W64 a b).eval env = a.eval env ^^^ b.eval env := by
  show BinOp.apply .xor .W64 (a.eval env) (b.eval env) = _
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **The inlined `next_s`.** -/
theorem eval_nxS [Kraken.Labels] (env : Env) (v s : Sym) : (nxS v s).eval env = mul64 (s.eval env) (s.eval env) ^^^ mul64 (v.eval env) (s.eval env) := by
  have hm : ∀ a b : Sym, mul64 (a.eval env) (b.eval env) = (Sym.bin .clmul .W64 a b).eval env ^^^ (Sym.bin .clmul .W64 (.bin .clmulhi .W64 a b) (.lit 27)).eval env ^^^ (sh a b).eval env :=
    fun a b ↦ (ProverAsm.Commit.X64.Standard.eval_mulT env a b).symm.trans ((ev_xor env _ _).trans (congrArg (· ^^^ (sh a b).eval env) (ev_xor env _ _)))
  have hn : (nxS v s).eval env = ((((Sym.bin .clmul .W64 s s).eval env ^^^ (Sym.bin .clmul .W64 (.bin .clmulhi .W64 s s) (.lit 27)).eval env) ^^^ (Sym.bin .clmul .W64 v s).eval env) ^^^
      (Sym.bin .clmul .W64 (.bin .clmulhi .W64 v s) (.lit 27)).eval env) ^^^ ((sh s s).eval env ^^^ (sh v s).eval env) :=
    (ev_xor env _ _).trans (congrArg₂ (· ^^^ ·) ((ev_xor env _ _).trans (congrArg (· ^^^ _) ((ev_xor env _ _).trans (congrArg (· ^^^ _) (ev_xor env _ _))))) (ev_xor env _ _))
  rw [hn, hm, hm]
  generalize (sh s s).eval env = a
  generalize (sh v s).eval env = b
  ac_rfl

/-! ## The regions -/

section
variable [Host] {x : Fx} {v : Cx} {k : Nat}

omit [Host] in
theorem Base.ros {g : Nat → BitVec 64} (h : Base x v g) {l : List (Nat × Nat)} (hl : AllOf (fun p : Nat × Nat ↦ In x.Rd (g p.1) p.2) l) : AllOf (fun p : Nat × Nat ↦ In x.Rd (g p.1) p.2) (roR ++ l) :=
  let r := h.ro
  ⟨r.h18, r.h34, r.h35, r.h40, r.h41, r.h42, r.h43, r.h44, r.h45, r.h46, r.h47, r.h48, hl⟩

omit [Host] in
/-- A cut's regions, with the two aligned constants. -/
theorem wbR {B : Cut2} {new : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} (h : Regs x B new g) (hb : Base x v g) (h4 : B.rs[4]? = some (40, 32)) (h12 : B.rs[12]? = some (48, 16)) :
    Regs x (wb B) new g :=
  { h with
    bound := fun q hq ↦ .inr (by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨4, 5, g 40, 32, rfl, by decide, by rw [Cut.regions_get]; show B.rs[4]?.map _ = _; rw [h4]; rfl, hb.ro.al40⟩
      · obtain rfl := List.mem_singleton.mp hq
        exact ⟨12, 4, g 48, 16, rfl, by decide, by rw [Cut.regions_get]; show B.rs[12]?.map _ = _; rw [h12]; rfl, hb.ro.al48⟩) }

/-- A cut of the walk, from its written regions. -/
theorem good0 (hv : Ok' x v) {new : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} (hb : Base x v g) (hp : Hp x new d) {i : Nat} {ow : List (Nat × Nat)}
    {regs : List (Reg64 × Sym)} {words : List Write} {vregs : List (RegMm × List Sym)} {al : List (Sym × Nat × Int)} {ret : Nat}
    (h3 : AllOf (fun p ↦ In x.Wr (g p.1) p.2 ∨ Bl new (g p.1) p.2) ow) (h4 : ow.Pairwise fun p p' ↦ Apart (g p.1) p.2 (g p'.1) p'.2) :
    Regs x (wb (L.cut i [] [] ow regs words vregs al ret)) new g :=
  wbR (v := v) ((L.cut_shape _ _ _ _ _ _ _ _ _).good hv.F.symm (by decide) hv.ok hp (hb.ros trivial) trivial h3 h4 (by
    clear h3 h4
    induction ow with
    | nil => trivial
    | cons _ _ ih => exact ⟨trivial, ih⟩)) hb rfl rfl

theorem F13.good (hv : Ok' x v) (new : List (BitVec 64 × Nat)) : Good x k c13 new (F13 x v new) := fun _ _ h hp ↦ ⟨good0 hv h.toBase hp trivial .nil, aliasOk trivial⟩

theorem good232 (hv : Ok' x v) (new : List (BitVec 64 × Nat)) : Good x k c232 new (fun g _ ↦ Base x v g) := fun _ _ h hp ↦ ⟨good0 hv h hp trivial .nil, aliasOk trivial⟩

theorem good236 (hv : Ok' x v) (new : List (BitVec 64 × Nat)) : Good x k c236 new (fun g _ ↦ Base x v g) := fun _ _ h hp ↦ ⟨good0 hv h hp trivial .nil, aliasOk trivial⟩

omit [Host] in
theorem sb_mem (v : Cx) : v.sb ∈ v.two := List.mem_cons_of_mem _ (List.mem_singleton_self _)

omit [Host] in
theorem lb_mem (v : Cx) : v.lb ∈ v.two := List.mem_cons_self

omit [Host] in
/-- Words of the values' block. -/
theorem sbl {new : List (BitVec 64 × Nat)} (hm : v.sb ∈ new) {i c : Nat} {b : BitVec 64} (hb : b = at8 v.sp i) (h : i + c ≤ v.n + 1) (h0 : 0 < c) : Bl new b (8 * c) := by
  rw [hb]
  exact Bl.part (c := v.sb) hm (show 8 * i + 8 * c ≤ 8 * (v.n + 1) by omega) (by omega)

omit [Host] in
/-- Words of the layer's. -/
theorem lbl {i c : Nat} {b : BitVec 64} (hb : b = at8 v.lp i) (h : i + c ≤ v.n) (h0 : 0 < c) : Bl v.two b (8 * c) := by
  rw [hb]
  exact Bl.part (c := v.lb) (lb_mem v) (show 8 * i + 8 * c ≤ 8 * v.n by omega) (by omega)

/-- Parts of the two blocks are apart. -/
theorem two_apart {d : MachineData} (hp : Hp x v.two d) (hne : v.sb ≠ v.lb) {i c i' c' : Nat} {b b' : BitVec 64} (hb : b = at8 v.lp i) (hb' : b' = at8 v.sp i') (h : i + c ≤ v.n)
    (h' : i' + c' ≤ v.n + 1) (h0 : 0 < c) (h0' : 0 < c') : Apart b (8 * c) b' (8 * c') :=
  hp.apart (lb_mem v) (sb_mem v) hne.symm ⟨8 * i, hb, by show 8 * i + 8 * c ≤ 8 * v.n; omega, by omega⟩ ⟨8 * i', hb', by show 8 * i' + 8 * c' ≤ 8 * (v.n + 1); omega, by omega⟩

theorem F36.good (hv : Ok' x v) : Good x k c36 [v.sb] (F36 x v) := fun g _ h hp ↦ by
  have h19 : g 19 = at8 v.sp 0 := h.g19.trans (at8_zero _)
  have h5 : g 5 = at8 v.r 0 := h.g5.trans (at8_zero _)
  refine ⟨good0 hv h.toBase hp ⟨.inr (sbl (c := 1) (List.mem_singleton_self _) h19 (by omega) (by decide)), .inl (by rw [h.g5]; exact hv.r), trivial⟩ (List.pairwise_pair.mpr ?_),
    aliasOk ⟨al (i := 0) rfl h19 h19 (by simp only; omega), al (i := 0) rfl h5 h5 (by simp only; omega), trivial⟩⟩
  refine ChunkWalk.apart_of (by show 0 < 8; decide) (by show 0 < 24; decide) fun i hi j hj e ↦ ?_
  have hb : InRange v.sb.1 v.sb.2 (g 19 + BitVec.ofNat 64 i) := by rw [h.g19]; exact inRange_lt (by show i < 8 * (v.n + 1); have : i < 8 := hi; omega)
  refine (hv.ok.base_off (hp.byte (List.mem_singleton_self _) hb).2).1 (.inr ?_)
  rw [e, h.g5]
  exact hv.r.2.2 j hj

theorem F24.good19 (hv : Ok' x v) : Good x k c19 [v.sb] (F24 x v) := fun g _ h hp ↦ by
  have h19 : g 19 = at8 v.sp 0 := h.g19.trans (at8_zero _)
  have hn := h.n0
  have hw := hp.noWrap (List.mem_singleton_self v.sb)
  refine ⟨good0 hv h.toBase hp ⟨.inr (sbl (c := 1) (List.mem_singleton_self _) h19 (by omega) (by decide)), .inr (sbl (c := 1) (List.mem_singleton_self _) h.g22 (by omega) (by decide)), trivial⟩
    (List.pairwise_pair.mpr ?_), aliasOk ⟨al (i := 0) rfl h19 h19 (by simp only; omega), al (i := v.n) rfl (gp8 h.g19 (gv h.g4)) h.g22 (by simp only; omega), trivial⟩⟩
  show Apart (g 19) 8 (g 22) 8
  rw [h19, h.g22]
  exact Part.apart (c := v.sb) hw (o := 8 * 0) (o' := 8 * v.n) (by show _ ≤ 8 * (v.n + 1); omega) (by show _ ≤ 8 * (v.n + 1); omega) (by omega) (by decide) (by decide)

theorem F24.good (hv : Ok' x v) : Good x k c24 [v.sb] (F24 x v) := fun g d h hp ↦ by
  obtain ⟨h1, h2⟩ := F24.good19 (k := k) hv g d h hp
  exact ⟨good0 hv h.toBase hp (by
    have h19 : g 19 = at8 v.sp 0 := h.g19.trans (at8_zero _)
    have hn := h.n0
    exact ⟨.inr (sbl (c := 1) (List.mem_singleton_self _) h19 (by omega) (by decide)), .inr (sbl (c := 1) (List.mem_singleton_self _) h.g22 (by omega) (by decide)), trivial⟩)
    (List.pairwise_pair.mpr (h1.sep 13 14 (g 19) 8 (g 22) 8 (by decide) (by decide) (by decide) rfl rfl (.inl (by decide)))),
    aliasOk ⟨h2 _ List.mem_cons_self, h2 _ (List.mem_cons_of_mem _ List.mem_cons_self), trivial⟩⟩

omit [Host] in
theorem F29.mem [Kraken.Labels] {new : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} (h : F29 x v new g d) : v.sb ∈ new := by
  rcases h.got with h | h
  · rw [h.2]; exact List.mem_singleton_self _
  · rw [h.2.2.1]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

theorem F29.good (hv : Ok' x v) (new : List (BitVec 64 × Nat)) : Good x k c29 new (F29 x v new) := fun g _ h hp ↦
  have h19 : g 19 = at8 v.sp 0 := h.g19.trans (at8_zero _)
  ⟨good0 hv h.toBase hp ⟨.inr (sbl (c := 1) h.mem h19 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _), aliasOk ⟨al (i := 0) rfl h19 h19 (by simp only; omega), trivial⟩⟩

theorem B2.good49 (hv : Ok' x v) : Good x k c49 v.two (B2 x v 1) := fun _ _ h hp ↦ ⟨good0 hv h.toBase hp trivial .nil, aliasOk trivial⟩

theorem F100.good (hv : Ok' x v) (a : Nat) : Good x k c100 v.two (F100 x v a) := fun _ _ h hp ↦ ⟨good0 hv h.toBase hp trivial .nil, aliasOk trivial⟩

theorem Fv.good76 (hv : Ok' x v) (a M : Nat) : Good x k c76 v.two (Fv x v 16 a M) := fun _ _ h hp ↦ by
  have := h.le; have := h.top; have := h.n0
  exact ⟨good0 hv h.toBase hp ⟨.inr (lbl (c := 16) h.g30 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _),
    aliasOk ⟨al (i := a) rfl (gp8 h.g20 (gv h.g25)) h.g30 (by simp only; omega), trivial⟩⟩

theorem Fv.good112 (hv : Ok' x v) (a M : Nat) : Good x k c112 v.two (Fv x v 4 a M) := fun _ _ h hp ↦ by
  have := h.le; have := h.top; have := h.n0
  exact ⟨good0 hv h.toBase hp ⟨.inr (lbl (c := 4) h.g30 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _),
    aliasOk ⟨al (i := a) rfl (gp8 h.g20 (gv h.g25)) h.g30 (by simp only; omega), trivial⟩⟩

theorem F123.good (hv : Ok' x v) (a : Nat) : Good x k c123 v.two (F123 x v a) := fun _ _ h hp ↦ by
  have := h.lt
  exact ⟨good0 hv h.toBase hp ⟨.inr (lbl (c := 1) h.g30 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _),
    aliasOk ⟨al (i := a) rfl (gp8 h.g20 (gv h.g23)) h.g30 (by simp only; omega), trivial⟩⟩

theorem F131.good (hv : Ok' x v) : Good x k c131 v.two (F131 x v) := fun _ _ h hp ↦ by
  have := h.n0
  exact ⟨good0 hv h.toBase hp ⟨.inr (lbl (c := 1) h.g30 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _),
    aliasOk ⟨al (i := v.n - 1) rfl (gp8 h.g20 (gv h.g23)) h.g30 (by simp only; omega), trivial⟩⟩

theorem F148.good (hv : Ok' x v) (i : Nat) : Good x k c148 v.two (F148 x v i) := fun g _ h hp ↦ by
  have := h.lt
  have h20 : g 20 = at8 v.lp 0 := h.g20.trans (at8_zero _)
  exact ⟨good0 hv h.toBase hp ⟨.inr (lbl (c := 1) h20 (by omega) (by decide)), .inr (sbl (c := 2) (sb_mem v) h.g30 (by omega) (by decide)), trivial⟩
    (List.pairwise_pair.mpr (two_apart hp h.ne (c := 1) (c' := 2) h20 h.g30 (by omega) (by omega) (by decide) (by decide))),
    aliasOk ⟨al (i := 0) rfl h20 h20 (by simp only; omega), al (i := i) rfl (gp8 h.g19 (gv h.g25)) h.g30 (by simp only; omega),
      al (i := i) (j := i + 1) rfl (gp8 h.g19 (KeccakGkr.RowsSums.nv_add (gv h.g25) (KeccakGkr.RowsSums.nv_lit 1))) h.g30 (by simp only; omega), trivial⟩⟩

theorem F178.good (hv : Ok' x v) (i j : Nat) : Good x k c178 v.two (F178 x v i j) := fun _ _ h hp ↦ by
  have := h.jl; have := h.lt
  exact ⟨good0 hv h.toBase hp ⟨.inr (lbl (c := 2) h.g30 (by omega) (by decide)), trivial⟩ (List.pairwise_singleton _ _),
    aliasOk ⟨al (i := j) rfl (gp8 h.g20 (gv h.g21)) h.g30 (by simp only; omega), trivial⟩⟩

theorem F144.good (hv : Ok' x v) (i : Nat) : Good x k c144 v.two (F144 x v i) := fun _ _ h hp ↦ ⟨good0 hv h.toBase hp trivial .nil, aliasOk trivial⟩

theorem B2.good200 (hv : Ok' x v) : Good x k c200 v.two (B2 x v (v.n + 1)) := fun g _ h hp ↦ by
  have h5 : g 5 = at8 v.r 0 := h.g5.trans (at8_zero _)
  exact ⟨good0 hv h.toBase hp ⟨.inl (by rw [h.g5]; exact hv.r), trivial⟩ (List.pairwise_singleton _ _), aliasOk ⟨al (i := 0) rfl h5 h5 (by simp only; omega), trivial⟩⟩

end

end

end ProverX64V3Clmul.Whir.EvalSk
