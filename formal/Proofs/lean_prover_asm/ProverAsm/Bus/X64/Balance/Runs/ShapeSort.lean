module

public import ProverAsm.Bus.X64.Balance.Runs.ScanPairs
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The shapes sorted and deduplicated in `leaf::prove_balance` (directives 1736 to 1654)

- `dedupAdj_snoc`: `dedupAdj` goes from left to right.
- `drop_loop`: the loop that drops the repeated pairs (1736 to 1750), by the pairs left. `shapes_count`: from its end to the shapes (`AtShapes`, 1654).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock dedupAdj)
open ProverAsm.Model.Sort (LexLe)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

public section

/-! ## The model -/

theorem dedupAdj_snoc (y : Nat × Nat) : ∀ (xs : List (Nat × Nat)) (h : xs ≠ []), dedupAdj (xs ++ [y]) = if xs.getLast h = y then dedupAdj xs else dedupAdj xs ++ [y]
  | [], h => absurd rfl h
  | [a], _ => by
    show dedupAdj [a, y] = _
    by_cases e : a = y
    · subst e; simp [dedupAdj]
    · simp [dedupAdj, e]
  | a :: b :: l, _ => by
    have ih := dedupAdj_snoc y (b :: l) (List.cons_ne_nil _ _)
    have e : (a :: b :: l).getLast (List.cons_ne_nil _ _) = (b :: l).getLast (List.cons_ne_nil _ _) := List.getLast_cons (List.cons_ne_nil _ _)
    rw [e]
    show dedupAdj (a :: b :: (l ++ [y])) = _
    rw [dedupAdj, dedupAdj, show b :: (l ++ [y]) = (b :: l) ++ [y] from rfl, ih]
    by_cases h1 : a = b
    · simp only [h1, ite_true]
    · simp only [h1, ite_false]
      split <;> rfl

theorem dedupAdj_last : ∀ xs : List (Nat × Nat), (dedupAdj xs).getLast? = xs.getLast?
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    have ih := dedupAdj_last (b :: l)
    rw [dedupAdj, List.getLast?_cons_cons]
    split
    · exact ih
    · have hn : dedupAdj (b :: l) ≠ [] := fun h ↦ by rw [h, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at ih; cases ih
      obtain ⟨x, t, e⟩ := List.exists_cons_of_ne_nil hn
      rw [← ih, e, List.getLast?_cons_cons]

/-- The pair after the first `r` is the last one kept, or it is kept too. -/
theorem dedupAdj_take {ys zs : List (Nat × Nat)} {r : Nat} (h0 : 0 < r) (hr : r < ys.length) (e : dedupAdj (ys.take r) = zs) : ∃ hz : 0 < zs.length, zs[zs.length - 1]'(by omega) = ys[r - 1]'(by omega) ∧
    dedupAdj (ys.take (r + 1)) = if ys[r - 1]'(by omega) = ys[r] then zs else zs ++ [ys[r]] := by
  have hn : ys.take r ≠ [] := by rw [Ne, ← List.length_eq_zero_iff, List.length_take]; omega
  have hl : (ys.take r).getLast hn = ys[r - 1]'(by omega) := by
    rw [List.getLast_eq_getElem, List.getElem_take]
    congr 1
    rw [List.length_take]
    omega
  have h1 := dedupAdj_last (ys.take r)
  rw [List.getLast?_eq_some_getLast hn, hl, e] at h1
  have hz : zs ≠ [] := fun h ↦ by rw [h] at h1; cases h1
  refine ⟨List.length_pos_iff.mpr hz, ?_, ?_⟩
  · rw [List.getLast?_eq_some_getLast hz, List.getLast_eq_getElem] at h1
    exact Option.some.inj h1
  · rw [List.take_succ_eq_append_getElem hr, dedupAdj_snoc _ _ hn, hl, e]

/-- **Sorted and deduplicated, the pairs are the shapes.** -/
theorem shapes_of_sorted {bs : List LeafBlock} {ys : List (Nat × Nat)} (hp : ys.Perm (pairsOf bs)) (hs : ys.Pairwise LexLe) : dedupAdj ys = ProverAsm.Model.Bus.Leaves.shapes bs := by
  unfold ProverAsm.Model.Bus.Leaves.shapes
  congr 1
  refine List.Perm.eq_of_pairwise (le := fun a b ↦ decide (a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) = true) (fun a b _ _ h1 h2 ↦ ?_) (hs.imp fun h ↦ by simp only [decide_eq_true_eq]; exact h)
    (List.pairwise_mergeSort (fun a b c h1 h2 ↦ ?_) (fun a b ↦ ?_) _) (hp.trans (List.mergeSort_perm _ _).symm)
  · simp only [decide_eq_true_eq] at h1 h2
    exact Prod.ext (by omega) (by omega)
  · simp only [decide_eq_true_eq] at h1 h2 ⊢
    omega
  · simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

/-! ## The states -/

section
variable [Kraken.Labels]

/-- **The pairs `xs`**, their `Vec`'s capacity at `640` and its address at `672` too. -/
structure ShBuf (c : Call) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (xs : List (Nat × Nat)) (ts : BitVec 64 × Nat) (m : MachineData) : Prop where
  at_ : PairBuf c own0 lines d0 xs ts m
  cap : FW c m 640 ts.2
  ptr : FW c m 672 ts.1.toNat

/-- **The shapes are final** (directive 1654): `shs` in the buffer `ts`, their number at `112`, their end at `184`; R15 is 24 for each. -/
structure AtShapes (c : Call) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (shs : List (Nat × Nat)) (ts : BitVec 64 × Nat) (m : MachineData) : Prop where
  buf : ShBuf c own0 lines d0 shs ts m
  count : FW c m 112 shs.length
  stop : FW c m 184 (ts.1.toNat + 16 * shs.length)
  r15 : (reg m .r15).toNat = 24 * shs.length

end

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ts : BitVec 64 × Nat} {own0 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d0 m m' : MachineData} {σ' : RtState} {xs ys zs : List (Nat × Nat)}
  {R : MachineState → Prop}

theorem ShBuf.keep (h : ShBuf c own0 lines d0 xs ts m) {σ'' : RtState} {L : List (Nat × Nat)} (hb : Body c σ'' lines (vb 16 ts ++ own0) 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: (vb 16 ts ++ own0)) m m') (hc : (clear L 272 16 && clear L 640 && clear L 672) = true)
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || scL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : ShBuf c own0 lines d0 xs ts m' := by
  simp only [Bool.and_eq_true] at hc
  exact ⟨h.at_.keep hb hs hc.1.1 hL, hs.fw h.cap hc.1.2 (by decide), hs.fw h.ptr hc.2 (by decide)⟩

/-- A step that leaves the other blocks, and other pairs in the buffer. -/
theorem ShBuf.change (h : ShBuf c own0 lines d0 xs ts m) {σ'' : RtState} {L : List (Nat × Nat)} (hb : Body c σ'' lines (vb 16 ts ++ own0) 0 m') (hs : Stay c L ((balancePs c.m0, 288) :: own0) m m') (hc : (clear L 272 16 && clear L 640 && clear L 672) = true)
    (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || scL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) (hy : 0 < ys.length ∧ ys.length ≤ ts.2) (hp : ElemsAt PairAt 16 m'.dmem ts.1 ys) : ShBuf c own0 lines d0 ys ts m' := by
  simp only [Bool.and_eq_true] at hc
  exact ⟨⟨⟨_, hb⟩, h.at_.stay.more hs (fun _ h ↦ h) hL, hy, h.at_.buf, hp, hs.fw h.at_.cap (clear_sub hc.1.1 (by decide) (by decide)) (by decide), hs.fw h.at_.ptr (clear_sub hc.1.1 (by decide) (by decide)) (by decide)⟩,
    hs.fw h.cap hc.1.2 (by decide), hs.fw h.ptr hc.2 (by decide)⟩

theorem PairBuf.wrap (h : PairBuf c own0 lines d0 xs ts m) : ts.1.toNat + 16 * ts.2 < 2 ^ 64 := by
  obtain ⟨_, hb⟩ := h.body
  exact (ProverAsm.Whir.Open.own_live hb.call h.fits).2.2.2.2.2

/-- The other blocks are not the pairs' buffer. -/
theorem PairBuf.others (h : PairBuf c own0 lines d0 xs ts m) : ∀ b' ∈ own0, b' ∈ vb 16 ts ++ own0 ∧ b' ≠ (ts.1, 16 * ts.2) := fun b hb ↦ ⟨List.mem_append_right _ hb, fun e ↦ by
  obtain ⟨_, h1⟩ := h.body
  have hnd := ProverAsm.Whir.Open.own_nodup h1.call
  have := h.len
  rw [vb, ite_eq_right (by omega)] at hnd
  exact (List.nodup_cons.mp hnd).1 (e ▸ hb)⟩

theorem x24_eval {env : Env} {v : Sym} {n : Nat} (h : (v.eval env).toNat = n) (hn : n ≤ 201) : ((x24 v).eval env).toNat = 24 * n := by
  simp only [x24, Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq, BitVec.toNat_add, BitVec.toNat_mul, h, BitVec.toNat_ofNat]
  omega

/-- **The number and the end of the shapes** (1750 to 1654). -/
theorem shapes_count (C : GrpCtx k Sr c bs buf own0 d0 s0) (h : ShBuf c own0 lines d0 zs ts st.data) (hc : FW c st.data 112 zs.length) (hz : zs.length ≤ 201) (hpc : st.pc = Host.addrOf (k + 1750)) (hs : Reaches s0 st)
    (cont : ∀ st', AtShapes c own0 lines d0 zs ts st'.data → st'.pc = Host.addrOf (k + 1654) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.at_.body
  have hw := h.at_.wrap
  have hl := h.at_.len
  have W := walkL (i := 1750) (ret := 0) (regs := []) (words := [Whir.Rec.Kit.fw 112 (.var 18), Whir.Rec.Kit.fw 672 (.var 19)]) (vs := [BitVec.ofNat 64 zs.length, ts.1]) C.entry C.placed (by omega) hb hpc trivial
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn hc)⟩, ⟨rfl, by decide, Nat.zero_le _, wv h.ptr⟩, trivial⟩
  refine W.go shO_walk hs fun lf st1 hlf hl1 hs1 ↦ ?_
  have e18 : ((Sym.var 18).eval ((levTmpl 1750 [] [Whir.Rec.Kit.fw 112 (.var 18), Whir.Rec.Kit.fw 672 (.var 19)] 0).envAt k (pG c.m0 [BitVec.ofNat 64 zs.length, ts.1]) st.data)).toNat = zs.length := by ev; exact word_nat hc
  simp only [shOLf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with (⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ | ⟨-, l2⟩) | ⟨-, l2⟩
  · obtain ⟨b1, t1, -⟩ := W.still hl1 l2 (by decide)
    refine cont st1 ⟨h.keep b1 t1 (by decide) (by decide), t1.fw hc (by decide) (by decide), ?_, (congrArg BitVec.toNat (regIs_eval hl1 l4)).trans (x24_eval e18 hz)⟩ (at_pc hl1 (beq_iff_eq.mp l1)) hs1
    have := W.word hl1 l3 (by decide) (Nat.zero_le _)
    simp only [endP] at this
    ev at this
    rw [shl4, BitVec.toNat_add, BitVec.toNat_ofNat] at this
    rw [show ts.1.toNat + 16 * zs.length = (ts.1.toNat + 16 * zs.length % 2 ^ 64) % 2 ^ 64 by omega]
    exact this
  · have h0 := of_decide_eq_false (tested_eval l2 hl1.2.1)
    refine absurd (fun e ↦ ?_) h0
    have := x24_eval e18 hz
    rw [show (x24 (.var 18)).eval _ = 0 from e] at this
    have : 0 = 24 * zs.length := this
    omega
  · have h0 := has_eval l2 hl1.2.1
    simp only [capC, SBool.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_ult, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h0
    refine absurd ?_ h0.1
    rw [show ((Sym.var 18).eval _).toNat = zs.length from e18]
    simp only [Sym.eval, BitVec.toNat_ofNat]
    omega

omit [Host] in
theorem parts_apart {p : BitVec 64} {N x n y l : Nat} (hw : NoWrap p N) (h1 : x + n ≤ y) (h2 : y + l ≤ N) (h3 : 0 < n) (h4 : 0 < l) : Apart (off p x) n (off p y) l := by
  unfold NoWrap at hw
  have e1 : (off p x).toNat = p.toNat + x := toNat_add_ofNat _ _ (by omega)
  have e2 : (off p y).toNat = p.toNat + y := toNat_add_ofNat _ _ (by omega)
  have w1 : NoWrap (off p x) n := by unfold NoWrap; omega
  have w2 : NoWrap (off p y) l := by unfold NoWrap; omega
  refine Fragment.apart_of_disjoint h3 h4 w1 w2 fun q hq hq' ↦ ?_
  have := (NativeRustcX64.Sym.inRange_iff w1).mp hq
  have := (NativeRustcX64.Sym.inRange_iff w2).mp hq'
  omega

theorem xorC_eval {env : Env} {a b : Sym} : (xorC a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [xorC, SBool.eval, Sym.eval, ProverAsm.Bus.X64.LayoutOf.DyingNext.cmp_eq]
  generalize a.eval env = x
  generalize b.eval env = y
  rw [Bool.eq_iff_iff]
  simp [BinOp.apply, low, ext, Width.bits, BitVec.xor_eq_zero_iff]

omit [Host] in
theorem pair_ext {x y : Nat × Nat} (hx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64) (hy : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64) (h1 : BitVec.ofNat 64 x.1 = BitVec.ofNat 64 y.1) (h2 : BitVec.ofNat 64 x.2 = BitVec.ofNat 64 y.2) : x = y := by
  have h1 := congrArg BitVec.toNat h1
  have h2 := congrArg BitVec.toNat h2
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hy.1, Nat.mod_eq_of_lt hy.2] at h1 h2
  exact Prod.ext h1 h2

/-- **The first `r` pairs are deduplicated** (1736), one or more dropped; those from `r` on are in their places. -/
structure Drop (c : Call) (own0 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d0 : MachineData) (ys : List (Nat × Nat)) (ts : BitVec 64 × Nat) (r : Nat) (m : MachineData) : Prop where
  buf : ShBuf c own0 lines d0 (dedupAdj (ys.take r)) ts m
  range : 0 < r ∧ r < ys.length ∧ (dedupAdj (ys.take r)).length < r ∧ ys.length ≤ ts.2
  rest : ∀ i (h : i < ys.length), r ≤ i → PairAt m.dmem (off ts.1 (16 * i)) ys[i]
  count : FW c m 112 (dedupAdj (ys.take r)).length
  rax : reg m .rax = off ts.1 (16 * r)
  rdx : reg m .rdx = ts.1
  r14 : reg m .r14 = BitVec.ofNat 64 (ys.length - r)

omit [Host] in
/-- The pairs kept after one more is written at their end. -/
theorem elems_keep {d d' : DataMem} {p : BitVec 64} {x y : Nat × Nat} {w N : Nat} (h : ElemsAt PairAt 16 d p zs) (hw : zs.length = w + 1) (hN : w < N) (hx : ∃ _ : 0 < zs.length, zs[zs.length - 1]'(by omega) = x) (n1 : PairAt d' (off p (16 * w)) x) (n2 : PairAt d' (off p (16 * (w + 1))) y)
    (same : ∀ i, i < N → (i < w ∨ w + 2 ≤ i) → Eqs d d' (off p (16 * i)) 16) : ElemsAt PairAt 16 d' p (zs ++ [y]) := fun i hi ↦ by
  rw [List.length_append, List.length_singleton] at hi
  obtain ⟨_, e1⟩ := hx
  rcases Nat.lt_trichotomy i w with hi' | rfl | hi'
  · rw [List.getElem_append_left (by omega)]
    exact pair_same (h i (by omega)) (same i (by omega) (.inl hi'))
  · rw [List.getElem_append_left (by omega)]
    have : zs[i]'(by omega) = x := by rw [← e1]; congr 1; omega
    rw [this]
    exact n1
  · obtain rfl : i = w + 1 := by omega
    rw [List.getElem_append_right (by omega)]
    simp only [hw, Nat.sub_self, List.getElem_singleton]
    exact n2

theorem Drop.keep {r : Nat} (h : Drop c own0 lines d0 ys ts r m) {σ'' : RtState} (hb : Body c σ'' lines (vb 16 ts ++ own0) 0 m') (hs : Stay c [] ((balancePs c.m0, 288) :: (vb 16 ts ++ own0)) m m') (hr : ∀ x ∈ [Reg64.rax, .rdx, .r14], reg m' x = reg m x) :
    Drop c own0 lines d0 ys ts r m' where
  buf := h.buf.keep hb hs (by decide) (by decide)
  range := h.range
  rest i hi hr := by
    have he : Eqs m.dmem m'.dmem ts.1 (16 * ts.2) := hs.held (.inr ⟨_, List.mem_cons_of_mem _ h.buf.at_.fits, rfl, Nat.le_refl _⟩)
    have := h.range
    exact pair_same (h.rest i hi hr) (he.sub (by omega))
  count := hs.fw h.count (by decide) (by decide)
  rax := (hr _ (by simp)).trans h.rax
  rdx := (hr _ (by simp)).trans h.rdx
  r14 := (hr _ (by simp)).trans h.r14

/-- The head of the loop that drops the repeated pairs (1736 to 1739). -/
theorem drop_head (C : GrpCtx k Sr c bs buf own0 d0 s0) {r : Nat} (h : Drop c own0 lines d0 ys ts r st.data) (hpc : st.pc = Host.addrOf (k + 1736)) (hs : Reaches s0 st)
    (cont : ∀ st1, Drop c own0 lines d0 ys ts r st1.data → reg st1.data .rcx = BitVec.ofNat 64 (16 * (dedupAdj (ys.take r)).length) → st1.pc = Host.addrOf (k + 1739) → Reaches s0 st1 → Eventually (step1 Host.exe) R st1) : Eventually (step1 Host.exe) R st := by
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.buf.at_.body
  have W := walkL (i := 1736) (ret := 0) (regs := []) (words := [Whir.Rec.Kit.fw 112 (.var 18)]) (vs := [BitVec.ofNat 64 (dedupAdj (ys.take r)).length]) C.entry C.placed (by omega) hb hpc trivial ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn h.count)⟩, trivial⟩
  refine W.go shN0_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [shN0Lf, atStill, Bool.and_eq_true] at hlf
  obtain ⟨⟨l1, l2⟩, l3⟩ := hlf
  obtain ⟨b1, t1, r1⟩ := W.still hl l2 (by decide)
  refine cont st1 (h.keep b1 t1 r1) ?_ (at_pc hl (beq_iff_eq.mp l1)) hs1
  rw [regIs_eval hl l3]
  ev
  rw [shl4]

/-- **The walk over one pair** `y` (1739), `x` the last one kept, `cnt` the number of those kept, `left` of those to come. -/
theorem drop_walk (C : GrpCtx k Sr c bs buf own0 d0 s0) {p : BitVec 64} {N w r cnt left : Nat} {x y : Nat × Nat} {own : List (BitVec 64 × Nat)} (hb : Body c σ' lines own 0 st.data) (hfit : (p, 16 * N) ∈ own) (hwr : 16 * w + 32 ≤ 16 * r) (hr : 16 * r + 16 ≤ 16 * N)
    (h1 : FW c st.data 112 cnt) (h2 : FW c st.data 672 p.toNat) (hx : PairAt st.data.dmem (off p (16 * w)) x) (hy : PairAt st.data.dmem (off p (16 * r)) y) (ecx : reg st.data .rcx = BitVec.ofNat 64 (16 * (w + 1))) (edx : reg st.data .rdx = p)
    (eax : reg st.data .rax = off p (16 * r)) (e14 : reg st.data .r14 = BitVec.ofNat 64 (left + 1)) (hcnt : cnt + 1 < 2 ^ 64) (hpc : st.pc = Host.addrOf (k + 1739)) (hs : Reaches s0 st)
    (cont : ∀ st2, Body c σ' lines own 0 st2.data → Reaches s0 st2 →
      ((st2.pc = Host.addrOf (k + 1750) ∧ BitVec.ofNat 64 left = 0#64) ∨ (st2.pc = Host.addrOf (k + 1736) ∧ BitVec.ofNat 64 left ≠ 0#64 ∧ reg st2.data .rax = off p (16 * (r + 1)) ∧ reg st2.data .rdx = p ∧ reg st2.data .r14 = BitVec.ofNat 64 left)) →
      ((x = y ∧ Stay c [] ((balancePs c.m0, 288) :: own) st.data st2.data) ∨
        (x ≠ y ∧ (∀ keep : List (BitVec 64 × Nat), (∀ b' ∈ keep, b' ∈ own ∧ b' ≠ (p, 16 * N)) → Stay c [(112, 120)] ((balancePs c.m0, 288) :: keep) st.data st2.data) ∧ FW c st2.data 112 (cnt + 1) ∧
          PairAt st2.data.dmem (off p (16 * w)) x ∧ PairAt st2.data.dmem (off p (16 * (w + 1))) y ∧ ∀ i, i < N → (i < w ∨ w + 2 ≤ i) → Eqs st.data.dmem st2.data.dmem (off p (16 * i)) 16)) →
      Eventually (step1 Host.exe) R st2) : Eventually (step1 Host.exe) R st := by
  have hS := C.stack
  have hnw := (ProverAsm.Whir.Open.own_live hb.call hfit).2.1
  have al : p + BitVec.ofNat 64 (16 * (w + 1)) = off (off p (16 * w)) 16 := by rw [off_add]; rfl
  obtain ⟨x1, x2⟩ := hx
  obtain ⟨y1, y2⟩ := hy
  have bx : x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64 := ⟨x1.1, x2.1⟩
  have by' : y.1 < 2 ^ 64 ∧ y.2 < 2 ^ 64 := ⟨y1.1, y2.1⟩
  have W1 := walkR (i := 1739) (ret := 0) (rsN := [(18, 32), (19, 16)]) (regs := [(.rcx, .var 20), (.rdx, .var 21), (.rax, .ptr 2 0), (.r14, .var 22)])
    (words := [Whir.Rec.Kit.fw 112 (.var 23), Whir.Rec.Kit.fw 672 (.var 21), ⟨1, 0, 8, .var 24⟩, ⟨1, 8, 8, .var 25⟩, ⟨2, 0, 8, .var 26⟩, ⟨2, 8, 8, .var 27⟩]) (al := [(.bin .add .W64 (.var 21) (.var 20), 1, 16), (.bin .add .W64 (.var 20) (.var 21), 1, 16)]) (os := [])
    (vs := [off p (16 * w), off p (16 * r), BitVec.ofNat 64 (16 * (w + 1)), p, BitVec.ofNat 64 (left + 1), BitVec.ofNat 64 cnt, BitVec.ofNat 64 x.1, BitVec.ofNat 64 x.2, BitVec.ofNat 64 y.1, BitVec.ofNat 64 y.2])
    C.entry C.placed (by omega) hb hpc
    (fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨Nat.zero_lt_succ 31, _, hfit, 16 * w, rfl, show 16 * w + 32 ≤ 16 * N by omega⟩
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨Nat.zero_lt_succ 15, _, hfit, 16 * r, rfl, hr⟩)
    (List.pairwise_cons.mpr ⟨fun x hx ↦ by
      obtain rfl := List.mem_singleton.mp hx
      exact parts_apart (N := 16 * N) (n := 32) (l := 16) hnw hwr hr (by decide) (by decide), List.pairwise_singleton _ _⟩)
    ⟨rv ecx, rv edx, eax.trans (BitVec.add_zero _).symm, rv e14, trivial⟩
    ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn h1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv h2⟩, ⟨rfl, by decide, by show 1 ≤ 2; decide, wv (un (by rw [show adr c _ 1 0 = off p (16 * w) from off_zero _]; exact x1))⟩,
      ⟨rfl, by decide, by show 1 ≤ 2; decide, wv (un x2)⟩, ⟨rfl, by decide, by show 2 ≤ 2; decide, wv (un (by rw [show adr c _ 2 0 = off p (16 * r) from off_zero _]; exact y1))⟩, ⟨rfl, by decide, by show 2 ≤ 2; decide, wv (un y2)⟩, trivial⟩
    (fun q hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · ev
        exact al
      · obtain rfl := List.mem_singleton.mp hp
        ev
        exact (BitVec.add_comm _ _).trans al) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W1.go shN_walk hs fun lf2 st2 hlf2 hl2 hs2 ↦ ?_
  simp only [shNLf, Bool.and_eq_true, Bool.or_eq_true] at hlf2
  obtain ⟨hstop, hkind⟩ := hlf2
  have esub : BinOp.apply .sub .W64 (BitVec.ofNat 64 (left + 1)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 left := by
    rw [BitVec.ofNat_add]
    simp [BinOp.apply, low, ext, Width.bits]
  have H : (st2.pc = Host.addrOf (k + 1750) ∧ BitVec.ofNat 64 left = 0#64) ∨ (st2.pc = Host.addrOf (k + 1736) ∧ BitVec.ofNat 64 left ≠ 0#64 ∧ reg st2.data .rax = off p (16 * (r + 1)) ∧ reg st2.data .rdx = p ∧ reg st2.data .r14 = BitVec.ofNat 64 left) := by
    rcases hstop with ⟨p1, p2⟩ | ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩
    · have h0 := eq_true (has_eval p2 hl2.2.1)
      ev at h0
      rw [esub] at h0
      exact .inl ⟨at_pc hl2 (beq_iff_eq.mp p1), h0⟩
    · have h0 := eq_false (has_eval p2 hl2.2.1)
      ev at h0
      rw [esub] at h0
      refine .inr ⟨at_pc hl2 (beq_iff_eq.mp p1), h0, (regIs_eval hl2 p3).trans ((W1.ptr (i := 1) (o := 16)).trans (off_add _ _ _)), ?_, ?_⟩
      · rw [regIs_eval hl2 p4]
        ev
      · rw [regIs_eval hl2 p5]
        ev
        exact esub
  rcases hkind with ⟨q1, q2⟩ | ⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩
  · have hq := has_eval q1 hl2.2.1
    simp only [shNEq, SBool.eval, Bool.and_true, Bool.and_eq_true, xorC_eval, decide_eq_true_eq] at hq
    ev at hq
    obtain ⟨b2, t2, -⟩ := W1.still hl2 q2 (by decide)
    exact cont st2 b2 hs2 H (.inl ⟨pair_ext bx by' hq.1 hq.2, t2⟩)
  · have hq := has_eval q1 hl2.2.1
    have hne : x ≠ y := fun e ↦ by
      simp only [shNEq, SBool.eval, Bool.and_true, xorC_eval] at hq
      ev at hq
      simp [e] at hq
    obtain ⟨b2, t2, o2, -⟩ := W1.wrote (p := p) (N := 16 * N) (x := off p (16 * w)) (n := 32) (j := 0) hl2 q2 (by decide) rfl hfit (by decide) rfl (by omega)
    have z1 := W1.word hl2 q4 (by decide) (Nat.le_succ 1)
    have z2 := W1.word hl2 q5 (by decide) (Nat.le_succ 1)
    have z3 := W1.word hl2 q6 (by decide) (Nat.le_succ 1)
    have z4 := W1.word hl2 q7 (by decide) (Nat.le_succ 1)
    have z5 := W1.word hl2 q3 (by decide) (Nat.zero_le _)
    rw [add1_eval] at z5
    ev at z1 z2 z3 z4 z5
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bx.1] at z1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bx.2] at z2
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt by'.1] at z3
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt by'.2] at z4
    rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt] at z5
    have e8 : off (off p (16 * (w + 1))) 8 = off (off p (16 * w)) 24 := by rw [off_add, off_add]; rfl
    refine cont st2 b2 hs2 H (.inr ⟨hne, t2, z5, ⟨?_, wordU z2⟩, ⟨?_, ?_⟩, fun i hi hor x hx ↦ ?_⟩)
    · rw [← off_zero (off p (16 * w))]
      exact wordU z1
    · rw [show off p (16 * (w + 1)) = off (off p (16 * w)) 16 from al]
      exact wordU z3
    · rw [e8]
      exact wordU z4
    · rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact o2 _ (by omega) (by omega)

/-- **One pair of the loop** (1739): the state for `r + 1`, or the end of the loop. -/
theorem drop_step (C : GrpCtx k Sr c bs buf own0 d0 s0) {r : Nat} (h : Drop c own0 lines d0 ys ts r st.data) (ecx : reg st.data .rcx = BitVec.ofNat 64 (16 * (dedupAdj (ys.take r)).length)) (hpc : st.pc = Host.addrOf (k + 1739)) (hs : Reaches s0 st)
    (done : ∀ st', ShBuf c own0 lines d0 (dedupAdj ys) ts st'.data → FW c st'.data 112 (dedupAdj ys).length → st'.pc = Host.addrOf (k + 1750) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (next : ∀ st', Drop c own0 lines d0 ys ts (r + 1) st'.data → st'.pc = Host.addrOf (k + 1736) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨g1, g2, g3, g4⟩ := h.range
  obtain ⟨zs, hzs⟩ : ∃ zs, dedupAdj (ys.take r) = zs := ⟨_, rfl⟩
  obtain ⟨hz, e1, e2⟩ := dedupAdj_take g1 g2 hzs
  have hb0 := h.buf
  have hc := h.count
  rw [hzs] at hb0 hc g3 ecx
  have hlast := hb0.at_.pairs _ (show zs.length - 1 < _ by omega)
  rw [e1] at hlast
  obtain ⟨w, hw⟩ : ∃ w, zs.length = w + 1 := ⟨zs.length - 1, by omega⟩
  rw [show zs.length - 1 = w by omega] at hlast
  have hsz := hb0.at_.buf.2.2
  have hfit := hb0.at_.fits
  obtain ⟨left, hleft⟩ : ∃ left, ys.length - r = left + 1 := ⟨ys.length - r - 1, by omega⟩
  obtain ⟨σ1, hb⟩ := hb0.at_.body
  refine drop_walk C hb hfit (by omega) (by omega) hc hb0.ptr hlast (h.rest r g2 (Nat.le_refl _)) (by rw [ecx, hw]) h.rdx h.rax (by rw [h.r14, hleft]) (by omega) hpc hs fun st2 b2 s2 hstop hkind ↦ ?_
  have key : ShBuf c own0 lines d0 (dedupAdj (ys.take (r + 1))) ts st2.data ∧ FW c st2.data 112 (dedupAdj (ys.take (r + 1))).length ∧ (∀ i (h : i < ys.length), r + 1 ≤ i → PairAt st2.data.dmem (off ts.1 (16 * i)) ys[i]) ∧
      (dedupAdj (ys.take (r + 1))).length < r + 1 := by
    rw [e2]
    rcases hkind with ⟨q, t2⟩ | ⟨q, t2, n0, n1, n2, same⟩
    · rw [ite_eq_left q]
      have he : Eqs st.data.dmem st2.data.dmem ts.1 (16 * ts.2) := t2.held (.inr ⟨_, List.mem_cons_of_mem _ hfit, rfl, Nat.le_refl _⟩)
      exact ⟨hb0.keep b2 t2 (by decide) (by decide), t2.fw hc (by decide) (by decide), fun i hi hr ↦ pair_same (h.rest i hi (by omega)) (he.sub (by omega)), by omega⟩
    · rw [ite_eq_right q]
      have el : (zs ++ [ys[r]]).length = zs.length + 1 := by simp
      exact ⟨hb0.change b2 (t2 own0 hb0.at_.others) (by decide) (by decide) (by omega) (elems_keep hb0.at_.pairs hw (by omega) ⟨hz, e1⟩ n1 n2 same), by rw [el]; exact n0, fun i hi hr ↦ pair_same (h.rest i hi (by omega)) (same i (by omega) (by omega)), by omega⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  rcases hstop with ⟨p1, p2⟩ | ⟨p1, p2, p3, p4, p5⟩
  · have h0 := congrArg BitVec.toNat p2
    simp only [BitVec.toNat_ofNat] at h0
    have : r + 1 = ys.length := by omega
    rw [this, List.take_length] at k1 k2
    exact done st2 k1 k2 p1 s2
  · have h0 : left ≠ 0 := fun e ↦ p2 (by rw [e])
    exact next st2 ⟨k1, ⟨by omega, by omega, k4, g4⟩, k3, k2, p3, p4, by rw [p5]; congr 1; omega⟩ p1 s2

/-- **The loop that drops the repeated pairs** (1736 to 1750), by the pairs left. -/
theorem drop_loop (C : GrpCtx k Sr c bs buf own0 d0 s0) (cont : ∀ st', ShBuf c own0 lines d0 (dedupAdj ys) ts st'.data → FW c st'.data 112 (dedupAdj ys).length → st'.pc = Host.addrOf (k + 1750) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ n r st, n = ys.length - r → Drop c own0 lines d0 ys ts r st.data → st.pc = Host.addrOf (k + 1736) → Reaches s0 st → Eventually (step1 Host.exe) R st
  | _, r, _, _, h, hpc, hs => drop_head C h hpc hs fun _ h1 x1 p1 s1 ↦ drop_step C h1 x1 p1 s1 cont fun st2 h2 p2 s2 ↦ drop_loop C cont (ys.length - (r + 1)) (r + 1) st2 rfl h2 p2 s2
termination_by n => n
decreasing_by have := h1.range; omega

end

#guard_axioms shapes_of_sorted
#guard_axioms drop_loop
#guard_axioms shapes_count

end

end ProverAsm.Bus.X64.Balance.CutState
