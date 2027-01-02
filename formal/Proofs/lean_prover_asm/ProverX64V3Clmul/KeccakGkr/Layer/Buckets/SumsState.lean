module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.SumWalks
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowStageState
public import ProverX64V3Clmul.KeccakGkr.Value.Body

/-!
# The transposes' loop on the machine (x86-64): what its walks start from

The definitions and facts of `Sums` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverX64V3Clmul.KeccakGkr.Prove (qOf uxor qOf_uxor)
open ProverX64V3Clmul.KeccakGkr.Value (qOf_mul lo hi)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Witness (transpose64 bit_transpose64)
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)
open LeanVM.Parameters (E)
open ProverAsm.Witness.X64 (bitIs getLsbD_of_bitIs)
open ProverAsm.Witness.X64.Transpose (permW permW_lt)

@[expose] public section

/-- **The sums in memory**, six words each. -/
def SumsAt (L : Lay) (s : ℕ → F192Unreduced) (d : DataMem) : Prop := ∀ n < 1536, ∀ j < 6, L.w d 3 (48 * n + 8 * j) = qOf (s n) j

/-- Column `k` of payload word `m`. -/
def colW (R : ℕ → Part) (m k t : ℕ) : BitVec 64 := (transpose64 (fun b ↦ UInt64.ofNat (R (64 * k + b) m)) t).toBitVec

/-- **The first `n` columns** of payload word `m`, from `RSP + 7648`. -/
def ColAt (L : Lay) (R : ℕ → Part) (m n : Nat) (d : DataMem) : Prop := ∀ k < n, ∀ t < 64, L.w d 0 (7648 + 512 * k + 8 * t) = colW R m k t

/-- Bit `c` of word `z` from `RSP + 1280` is the bit of `W` that the maps `l` say. -/
def Src (L : Lay) (l : List (List Nat)) (W : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ z < 64, ∀ c < 64, (L.w d 0 (1280 + 8 * z)).getLsbD c = (W (thru l z c).1).getLsbD (thru l z c).2

/-- **The weights that the code follows**: the closure's words, the weights' vector, the task's weight `w`. -/
structure Ptr2 [Host] (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (fo wv wts : BitVec 64) (nW task : Nat) (w : F192) : Prop where
  rFo : Rg L S' C d0 fo 24
  rWv : Rg L S' C d0 wv 24
  rWt : Rg L S' C d0 (wts + BitVec.ofNat 64 (24 * task)) 24
  wvP : wordAt d0 (fo + BitVec.ofNat 64 16) = wv
  wtP : wordAt d0 (wv + BitVec.ofNat 64 8) = wts
  wtL : wordAt d0 (wv + BitVec.ofNat 64 16) = BitVec.ofNat 64 nW
  lt : task < nW
  nW64 : nW < 2 ^ 64
  wt : ∀ i < 3, wordAt d0 (wts + BitVec.ofNat 64 (24 * task) + BitVec.ofNat 64 (8 * i)) = [w.c0, w.c1, w.c2].getD i 0

/-- The registers of the payload words' loop. -/
structure WrdR (L : Lay) (rb wv stp fo : BitVec 64) (task : Nat) (m : MachineData) : Prop where
  rbp : reg m .rbp = rb
  rbx : reg m .rbx = BitVec.ofNat 64 task
  rcx : reg m .rcx = wv
  r13 : reg m .r13 = fo
  r12 : reg m .r12 = stp
  r14 : reg m .r14 = L.F + BitVec.ofNat 64 8672
  r15 : reg m .r15 = L.F + BitVec.ofNat 64 1536

/-- The frame's words of the loop, at payload word `m`. -/
def sumW (L : Lay) (m : Nat) : List (Nat × BitVec 64) := [(0, L.sums + BitVec.ofNat 64 (3072 * m + 32)), (24, 1536#64), (672, L.rows)]

/-- What a column writes, and the columns. -/
def flCol : List (Nat × Nat) := [(32, 64), (448, 512), (1280, 1792), (7648, 9184)]

/-- What the loop writes. -/
def limSums : List (Nat × Nat × Nat) := frl ((0, 8) :: flCol) ++ [(3, 0, sumsBytes)]

end

public section

theorem limSums_ok : LimOk limSums := by
  intro p hp
  simp only [limSums, flCol, frl, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by decide, by decide⟩

theorem flCol_ok : LimOk (frl flCol) := by
  intro p hp
  simp only [flCol, frl, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem WrdR.keep {L : Lay} {rb wv stp fo : BitVec 64} {task : Nat} {m m' : MachineData} (h : WrdR L rb wv stp fo task m) {l : List Reg64} (hk : Kr l m m')
    (hl : ([Reg64.rbp, .rbx, .rcx, .r13, .r12, .r14, .r15].all fun g ↦ !l.contains g) = true) : WrdR L rb wv stp fo task m' := by
  have e : ∀ g ∈ [Reg64.rbp, .rbx, .rcx, .r13, .r12, .r14, .r15], reg m' g = reg m g := fun g hg ↦ hk g (by rintro rfl; simp at hg) (by
    have := List.all_eq_true.1 hl g hg
    simpa using this)
  exact ⟨(e _ (by simp)).trans h.rbp, (e _ (by simp)).trans h.rbx, (e _ (by simp)).trans h.rcx, (e _ (by simp)).trans h.r13, (e _ (by simp)).trans h.r12, (e _ (by simp)).trans h.r14,
    (e _ (by simp)).trans h.r15⟩

/-- **A bit with a source** has its value. -/
theorem bit_of_srcR [Host] {env : Env} {S : SState} {r o c r' o' c' : Nat} (hc : c < 64) (h : srcR S r o c = some (r', o', c')) :
    ((loadSym S.mem r o 8).eval env).getLsbD c = ((Sym.load r' o' 8).eval env).getLsbD c' := by
  unfold srcR srcT at h
  split at h
  · rename_i r1 o1 n1 c1 he
    split at h
    · rename_i hn
      subst hn
      cases h
      exact getLsbD_of_bitIs env hc (by unfold bitIs; rw [he]; exact beq_self_eq_true _)
    · cases h
  · cases h

theorem rowOk_get {bs : List Nat} {z : Nat} : ∀ {n c : Nat} {B : ProverAsm.Witness.X64.Bits}, rowOk bs z n c B = true → ∀ i < n, srcT (B.at i) = some (0, 1280 + 8 * (permW bs z (c + i)).1, (permW bs z (c + i)).2)
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ + 1, _, [], h, _, _ => nomatch h
  | n + 1, c, b :: B, h, i, hi => by
    simp only [rowOk, Bool.and_eq_true, ProverAsm.Witness.X64.Transpose.atLit_eq] at h
    cases i with
    | zero => exact eq_of_beq h.1
    | succ i =>
      have := rowOk_get h.2 i (Nat.lt_of_succ_lt_succ hi)
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

theorem permOk_get {S : SState} {r base : Nat} {bs : List Nat} (h : PermOk S r base bs = true) {z c : Nat} (hz : z < 64) (hc : c < 64) :
    srcR S r (base + 8 * z) c = some (0, 1280 + 8 * (permW bs z c).1, (permW bs z c).2) := by
  have := rowOk_get (List.all_eq_true.1 h z (List.mem_range.2 hz)) c hc
  rwa [Nat.zero_add] at this

/-- **The stages give the columns.** -/
theorem col_of_src {R : ℕ → Part} {m k t : Nat} (ht : t < 64) {v : BitVec 64}
    (h : ∀ c < 64, v.getLsbD c = (BitVec.ofNat 64 (R (64 * k + gRow (thru bsL t c).1) m)).getLsbD (thru bsL t c).2) : v = colW R m k t := by
  refine BitVec.eq_of_getLsbD_eq fun c hc ↦ ?_
  obtain ⟨h1, h2, -⟩ := thru_ok t ht c hc
  rw [h c hc, h1, h2, colW, bit_transpose64 _ _ hc, UInt64.toBitVec_ofNat']

section
variable [Host] {L : Lay} {S' k : Nat} {C : Conf} {d0 : DataMem} {rb wv stp fo wts : BitVec 64} {nW task : Nat} {wt : F192}

theorem RowsAt.keep {R : ℕ → Part} {n : Nat} {d d' : DataMem} (h : RowsAt L R n d) (hn : n ≤ 192) {lim : List (Nat × Nat × Nat)} (hg : Geo L S' C) (hc : Chg L S' lim d d')
    (hl : ∀ p ∈ lim, p.1 < 4 ∧ p.2.2 ≤ sz p.1 ∧ p.1 ≠ 2) : RowsAt L R n d' := fun r hr i hi ↦
  (hg.w hc (by decide) (show 192 * r + 8 * i + 8 ≤ 36864 by omega) fun q hq ↦ ⟨(hl q hq).1, (hl q hq).2.1, fun e ↦ absurd e (hl q hq).2.2⟩).trans (h r hr i hi)

/-- A frame's word, in a walk whose frame region starts at RSP. -/
theorem env_fr {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} (u : Nat) : (Sym.load 0 u 8).eval (T.env L rs m ret) = L.w m.dmem 0 u := by
  have := env_w (T := T) (L := L) (rs := rs) (ret := ret) (m := m) (r := 0) (i := 0) (o := 0) (u := u) (n := T.f0) rfl
  rwa [Nat.zero_add] at this

theorem env_rsp {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} : (T.env L rs m ret).base 0 = L.F := by rw [env_base (x := .pl 0 0 T.f0) rfl]; exact BitVec.add_zero _

/-- A word of the frame that a walk leaves. -/
theorem Lf.fr {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} {lf : Leaf} {sx : MachineState} (h : Lf k T L rs ret m lf sx) {u : Nat} (hu : u + 8 ≤ T.f0) :
    L.w sx.data.dmem 0 u = (loadSym lf.S.mem 0 u 8).eval (T.env L rs m ret) := by
  have := h.w (r := 0) (i := 0) (o := 0) (n := T.f0) (u := u) rfl hu
  rwa [Nat.zero_add] at this

/-- **A stage of swaps**. -/
theorem sw_step (B : Body L S' C k d0) {n i j : Nat} {regs : List (Reg64 × Sym)} {S : SState} (hn : n ∈ lcpiNs)
    (hw : runZ code jumps [j] 0 i (swT n regs).tpl.S = some [⟨[], S, .at j⟩]) (hk : keepBut S [.rax, .r11, .r15] = true)
    (h15 : S.reg .r15 = some (.reg .r15) ∨ S.reg .r15 = some (.ptr 0 1536)) (hreg : ∀ p ∈ regs, p = (.r15, .ptr 0 1536)) (hwr : writesWithin S [(0, 1280, 1792)] = true) {bs : List Nat}
    (hp : PermOk S 0 1280 bs = true) {s0 : MachineState} (h0 : At L S' k d0 i s0) (r15 : reg s0.data .r15 = L.F + BitVec.ofNat 64 1536) {l : List (List Nat)} {W : Nat → BitVec 64}
    (hS : Src L l W s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 j s1 → Kr [.rax, .r11] s0.data s1.data → Chg L S' [(0, 1280, 1792)] s0.data.dmem s1.data.dmem → Src L (bs :: l) W s1.data.dmem → Eventually C.tr P s1) :
    Eventually C.tr P s0 := by
  have hT : (swT n regs).Ok L S' C d0 [] := ⟨fun _ h ↦ (nomatch h), rfl, List.pairwise_singleton _ _, fun _ _ _ h ↦ (nomatch h), ⟨(by decide : 0 < 1792), (by decide : 1792 ≤ 10752)⟩⟩
  have v15 : (Sym.ptr 0 1536).eval ((swT n regs).env L [] s0.data 0) = L.F + BitVec.ofNat 64 1536 := by
    show ((swT n regs).env L [] s0.data 0).base 0 + _ = _
    rw [env_rsp]
    rfl
  refine (swT n regs).go B.geo B.cs B.code h0.live hT (fun q hq ↦ by rw [List.mem_singleton.1 hq]; exact hn) h0.rsp (fun q hq ↦ by rw [hreg q hq]; exact r15.trans v15.symm)
    (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) hw (fun lf hlf ↦ by rw [List.mem_singleton.1 hlf]; trivial) h0.pc fun lf hlf s1 hL ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  have hc : Chg L S' [(0, 1280, 1792)] s0.data.dmem s1.data.dmem := hL.chg hwr fun p hp ↦ by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨0, 0, 1792, rfl, _, List.mem_singleton_self _, rfl, by decide, by decide⟩
  have kr := hL.kr hk
  refine cont s1 (hL.at' rfl hk h0.df h0.live hc fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide⟩) (fun g x y ↦ ?_) hc fun z hz b hb ↦ ?_
  · by_cases hg : g = .r15
    · subst hg
      rcases h15 with h15 | h15
      · exact hL.reg h15
      · exact (hL.reg h15).trans (v15.trans r15.symm)
    · refine kr g x ?_
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at y ⊢
      exact ⟨y.1, y.2, by cases e : g == Reg64.r15 with | false => rfl | true => exact absurd (Reg64.eq_of_beq e) hg⟩
  · rw [hL.fr (show 1280 + 8 * z + 8 ≤ 1792 by omega), bit_of_srcR hb (permOk_get hp hz hb), env_fr]
    exact hS _ (permW_lt bs z b).1 _ (permW_lt bs z b).2

/-! ## The products -/

section
variable {env : Env}

theorem ev_xS (a b : Sym) : (xS a b).eval env = a.eval env ^^^ b.eval env := by simp [xS, Sym.eval, BinOp.apply]
theorem ev_clmul (a b : Sym) : (Sym.bin .clmul .W64 a b).eval env = lo (a.eval env) (b.eval env) := Value.ev_cl a b
theorem ev_clmulhi (a b : Sym) : (Sym.bin .clmulhi .W64 a b).eval env = hi (a.eval env) (b.eval env) := Value.ev_ch a b

/-- **The product on symbols is `mulUnreduced`'s.** -/
theorem prd_eval {a b : F192} (ha : ∀ i < 3, (Sym.load 2 (8 * i) 8).eval env = [a.c0, a.c1, a.c2].getD i 0)
    (hb : ∀ i < 3, (Sym.load 3 (512 * i) 8).eval env = [b.c0, b.c1, b.c2].getD i 0) : ∀ j < 6, (prdS j).eval env = qOf (mulUnreduced a b) j := by
  have a0 := ha 0 (by decide); have a1 := ha 1 (by decide); have a2 := ha 2 (by decide)
  have b0 := hb 0 (by decide); have b1 := hb 1 (by decide); have b2 := hb 2 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at a0 a1 a2 b0 b1 b2
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := qOf_mul a b
  intro j hj
  interval_cases j
  · rw [q0]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, ite_true, ev_clmul]
  · rw [q1]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, show ∀ x y, (if 1 % 2 = 0 then Sym.bin .clmul .W64 x y else .bin .clmulhi .W64 x y) = .bin .clmulhi .W64 x y from fun _ _ ↦ rfl, ev_clmulhi]
  · rw [q2]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, ite_true, ev_clmul]
  · rw [q3]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, show ∀ x y, (if 3 % 2 = 0 then Sym.bin .clmul .W64 x y else .bin .clmulhi .W64 x y) = .bin .clmulhi .W64 x y from fun _ _ ↦ rfl, ev_clmulhi]
  · rw [q4]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, ite_true, ev_clmul]
  · rw [q5]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, show ∀ x y, (if 5 % 2 = 0 then Sym.bin .clmul .W64 x y else .bin .clmulhi .W64 x y) = .bin .clmulhi .W64 x y from fun _ _ ↦ rfl, ev_clmulhi]

end

/-- What the products write. -/
abbrev limPrd : List (Nat × Nat × Nat) := [(0, 0, 8), (3, 0, sumsBytes)]

omit [Host] in
theorem limPrd_ok : LimOk limPrd := fun p hp ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-! ## The payload words -/

theorem sumW_keep (B : Body L S' C k d0) {m : Nat} {d d' : DataMem} (h : Fw L (sumW L m) d) (hc : Chg L S' (frl flCol) d d') : Fw L (sumW L m) d' :=
  B.geo.fw (fl := flCol) (ol := []) h (by rw [List.append_nil]; exact hc) (by show avoids flCol [0, 24, 672] = true; decide) (by decide) fun _ h ↦ (nomatch h)

omit [Host] in
/-- The words' loop's change, of its parts. -/
theorem limSums_of1 {d d' : DataMem} (h : Chg L S' (frl flCol) d d') : Chg L S' limSums d d' :=
  h.mono fun p hp ↦ ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ hp), rfl, Nat.le_refl _, Nat.le_refl _⟩

omit [Host] in
theorem limSums_of2 {d d' : DataMem} (h : Chg L S' limPrd d d') : Chg L S' limSums d d' :=
  h.mono fun p hp ↦ ⟨p, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- The frame's words at the rows' end. -/
@[expose] def sumW0 (L : Lay) (stp : BitVec 64) (task : Nat) : List (Nat × BitVec 64) :=
  [(0, L.sums), (24, 1536#64), (296, stp), (312, BitVec.ofNat 64 task), (672, L.rows)]

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
