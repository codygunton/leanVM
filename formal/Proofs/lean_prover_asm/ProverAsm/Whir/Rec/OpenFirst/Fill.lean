module

public import ProverAsm.Whir.Rec.OpenFirst.Mid
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Steps
import all ProverAsm.Whir.Rec.OpenFirst.FillWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: one query's row is written (x86-64)

The loop of block `_519` (3370). For query `t` the code finds the query's leaf in the ascending leaves by a binary search, which always succeeds, then writes 64 scalars: the row's lanes from the last one on,
a single lane until their number is a multiple of four, then four at a time; then zeros, one if their number is odd, then two at a time.

- `FillCx`: what the loop reads, said of the state `mA` at its start. `FillAt`: the registers and the scalars so far at a cut.
- `fillVal`: the words that the scalars have.
- `query_step`: one turn.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

@[expose] public section

/-- The word of scalar `p`: of query `p / 64` the lanes of its row, which is row `idx` of the rows of `w` words, the last lane first, then zeros. -/
def laneVal (n w : Nat) (G idx : Nat → Nat) (p : Nat) : Nat := if p % 64 < n then G (w * idx (p / 64) + (w - 1 - p % 64)) else 0

/-- Word `j` of the scalars. -/
def fillVal (n w : Nat) (G idx : Nat → Nat) (j : Nat) : Nat := if j % 3 = 0 then laneVal n w G idx (j / 3) else 0

/-- The ranges of the frame that the loop writes. -/
def loopL : List (Nat × Nat) := [(152, 160), (3136, 3160)]

/-- **What the loop reads**, at its start: the queries `Q`, the leaves `X`, the rows `G`; the sizes; the words of the frame. -/
structure FillCx (ps : BitVec 64) (m0 mA : MachineData) (own R : List (BitVec 64 × Nat)) (qp gp rp vp : BitVec 64) (qc gc rc : Nat) (Q X G idx : Nat → Nat) (l n w N : Nat) : Prop where
  hQ : Has N Q qp mA
  hX : Has l X gp mA
  hG : Has (w * l) G rp mA
  bQ : (qp, qc) ∈ R ∧ 8 * N ≤ qc
  bX : (gp, gc) ∈ R ∧ 8 * l ≤ gc
  bG : (rp, rc) ∈ R ∧ 8 * (w * l) ≤ rc
  bV : (vp, 24 * (64 * N)) ∈ own ∧ (vp, 24 * (64 * N)) ∉ (ps, proverStateBytes) :: R
  hR : ∀ b ∈ R, b ∈ own
  sizes : 1 ≤ n ∧ n ≤ w ∧ w ≤ 64 ∧ 1 ≤ N ∧ N ≤ 1000 ∧ 1 ≤ l ∧ l ≤ 2 ^ 28
  mono : ∀ i j, i < j → j < l → X i < X j
  mem : ∀ t < N, idx t < l ∧ X (idx t) = Q t
  f16 : fv m0 mA 16 = w
  f48 : BitVec.ofNat 64 (fv m0 mA 48) = qp + BitVec.ofNat 64 (8 * N)
  f96 : fv m0 mA 96 = 8 * w
  f136 : fv m0 mA 136 = 64 * N
  f224 : BitVec.ofNat 64 (fv m0 mA 224) = rp
  f560 : fv m0 mA 560 = w * l
  f672 : fv m0 mA 672 = n % 4
  f736 : fv m0 mA 736 = 64
  f832 : fv m0 mA 832 = 64 - n
  f920 : fv m0 mA 920 = n + 1
  f2624 : n < 64 → fv m0 mA 2624 = 64 - n - 1
  f2632 : BitVec.ofNat 64 (fv m0 mA 2632) = 0 - BitVec.ofNat 64 (n % 4)
  f2640 : fv m0 mA 2640 = n - 1

/-- **A cut of the loop**: `p` scalars are written, R14 is `r`. -/
structure FillAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own R : List (BitVec 64 × Nat)) (mA : MachineData) (qp gp vp : BitVec 64) (O : Nat → Nat) (l n w N t p r : Nat) (m : MachineData) : Prop where
  mid : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA loopL ((ps, proverStateBytes) :: R) recFrame m
  r12 : reg m .r12 = BitVec.ofNat 64 l
  r15 : reg m .r15 = gp
  rax : reg m .rax = vp
  rbp : reg m .rbp = BitVec.ofNat 64 (8 * (w - n))
  r13 : reg m .r13 = qp + BitVec.ofNat 64 (8 * t)
  r14 : reg m .r14 = BitVec.ofNat 64 r
  out : Has (3 * p) O vp m
  le : p ≤ 64 * N

/-- The zero scalar of the frame. -/
def ZeroE (m0 m : MachineData) : Prop := FrWord m0 3136 0 m ∧ FrWord m0 3144 0 m ∧ FrWord m0 3152 0 m

end

public section

/-! ## Addresses -/

theorem toNat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

section
variable [Kraken.Labels] {E : Env} {a b : NativeRustcX64.Sym} {p : BitVec 64} {i j : Nat}

theorem pv_add (ha : a.eval E = p + BitVec.ofNat 64 i) (hb : b.eval E = BitVec.ofNat 64 j) {n : Nat} (hn : n = i + j) : (NativeRustcX64.Sym.bin .add .W64 a b).eval E = p + BitVec.ofNat 64 n := by
  show BinOp.apply .add .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, hb, hn, BitVec.ofNat_add, BitVec.add_assoc]

theorem pv_add' (ha : a.eval E = BitVec.ofNat 64 i) (hb : b.eval E = p + BitVec.ofNat 64 j) {n : Nat} (hn : n = i + j) : (NativeRustcX64.Sym.bin .add .W64 a b).eval E = p + BitVec.ofNat 64 n := by
  show BinOp.apply .add .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [ha, hb, hn, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i) p, BitVec.add_assoc]

theorem p0 (p : BitVec 64) : p = p + BitVec.ofNat 64 0 := (BitVec.add_zero p).symm

/-- A pointer one step down. -/
theorem p_down {x : BitVec 64} (h : x = p + BitVec.ofNat 64 i) (hij : i = j + 8) {q : BitVec 64} (hq : q = p + BitVec.ofNat 64 j) : x = q + BitVec.ofInt 64 ((8 : Nat) : Int) := by
  rw [h, hq, hij, BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add]

end

/-! ## The binary search -/

/-- **A step of the search**: the number wanted is at index `k` of the ascending numbers, in the `s` from `b`. -/
theorem search_step {X : Nat → Nat} {l k b s : Nat} (hm : ∀ i j, i < j → j < l → X i < X j) (hk : k < l) (h1 : b ≤ k) (h2 : k < b + s) (h3 : b + s ≤ l) (hs : 2 ≤ s) :
    let c := b + s / 2
    c < l ∧ (X k < X c → b ≤ k ∧ k < b + (s - s / 2)) ∧ (¬ X k < X c → c ≤ k ∧ k < c + (s - s / 2)) := by
  refine ⟨by omega, fun h ↦ ⟨h1, ?_⟩, fun h ↦ ⟨?_, by omega⟩⟩
  · by_contra hx
    rcases Nat.lt_or_ge (b + s / 2) k with h4 | h4
    · have := hm _ _ h4 hk; omega
    · obtain rfl : k = b + s / 2 := by omega
      omega
  · by_contra hx
    exact h (hm _ _ (by omega) (by omega))

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {qp gp rp vp : BitVec 64} {qc gc rc : Nat} {Q X G idx : Nat → Nat}
  {l n w N t p r : Nat} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
  (C : FillCx ps m0 mA own R qp gp rp vp qc gc rc Q X G idx l n w N)
include H hAr hS hp C

local notation "At'" => FillAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mA qp gp vp (fillVal n w G idx) l n w N

omit H hAr hS hp in
/-- What the loop does not write: the `ProverState` and the held blocks that it reads. -/
theorem FillCx.held : ∀ b ∈ (ps, proverStateBytes) :: R, b = (ps, proverStateBytes) ∨ b ∈ own := fun b hb ↦ (List.mem_cons.mp hb).imp_right (C.hR b)

theorem FillCx.few : w * l ≤ 64 * l := Nat.mul_le_mul_right _ C.sizes.2.2.1

/-- The number `i` of a block that the loop reads, as a region. -/
theorem FillCx.num {b : BitVec 64} {c i j : Nat} {F : Nat → Nat} {m : MachineData} (h : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA loopL ((ps, proverStateBytes) :: R) recFrame m) (hb : (b, c) ∈ R ∧ 8 * j ≤ c)
    (hh : Has j F b mA) (hi : i < j) : Extra S m0 m [(b + BitVec.ofNat 64 (8 * i), 8)] ∧ WordAt m.dmem (b + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 0) 8 (F i) ∧ F i < 2 ^ 64 := by
  have hE := extra_of H h.kept (es := [(b + BitVec.ofNat 64 (8 * i), 8)]) (fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Nat.succ_pos 7, _, C.hR _ hb.1, 8 * i, rfl, by show 8 * i + 8 ≤ c; omega⟩) (List.pairwise_singleton _ _)
  have hw := h.has (List.mem_cons_of_mem _ hb.1) hb.2 hh i hi
  refine ⟨hE, ?_, hw ▸ word_lt _ _⟩
  rw [BitVec.add_zero]
  exact ⟨(hE.map _ List.mem_cons_self).1, hw⟩

omit hAr hS hp in
/-- The scalars' buffer is off the stack. -/
theorem FillCx.off {m : MachineData} (h : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA loopL ((ps, proverStateBytes) :: R) recFrame m) {i : Nat} (hi : i < 24 * (64 * N)) :
    ¬ scratchRet m0 S (vp + BitVec.ofNat 64 i) ∧ (vp + BitVec.ofNat 64 i).toNat = vp.toNat + i ∧ vp.toNat + 24 * (64 * N) ≤ 2 ^ 64 := by
  have hq := part_ok h.kept C.bV.1 (o := i) (n := 1) (by show i + 1 ≤ 24 * (64 * N); omega) (by decide)
  exact ⟨h.kept.own_stk H C.bV.1 (hq.2.2.2.2 _ (inRange_self (by decide))), hq.2.2.1, hq.2.2.2.1⟩

/-- A region where the scalars from `p` on go. -/
theorem FillCx.place {m : MachineData} (h : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA loopL ((ps, proverStateBytes) :: R) recFrame m) {c : Nat} (hc : p + c ≤ 64 * N) (h0 : 0 < c) :
    Extra S m0 m [(vp + BitVec.ofNat 64 (24 * p), 24 * c)] := extra_of H h.kept (fun r hr ↦ by
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨by show 0 < 24 * c; omega, _, C.bV.1, 24 * p, rfl, by show 24 * p + 24 * c ≤ 24 * (64 * N); omega⟩) (List.pairwise_singleton _ _)

/-- Numbers of the rows, and a region where scalars go. -/
theorem FillCx.pair {m : MachineData} (h : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA loopL ((ps, proverStateBytes) :: R) recFrame m) {c i c' : Nat} (hc : p + c ≤ 64 * N) (h0 : 0 < c) (hi : i + c' ≤ w * l) (h0' : 0 < c') :
    Extra S m0 m [(rp + BitVec.ofNat 64 (8 * i), 8 * c'), (vp + BitVec.ofNat 64 (24 * p), 24 * c)] ∧
      ∀ j < c', WordAt m.dmem (rp + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 (8 * j)) 8 (G (i + j)) ∧ G (i + j) < 2 ^ 64 := by
  have hb := C.bG
  have hne : (rp, rc) ≠ (vp, 24 * (64 * N)) := fun e ↦ C.bV.2 (List.mem_cons_of_mem _ (e ▸ hb.1))
  have hE : Extra S m0 m [(rp + BitVec.ofNat 64 (8 * i), 8 * c'), (vp + BitVec.ofNat 64 (24 * p), 24 * c)] := extra_of H h.kept (fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by show 0 < 8 * c'; omega, _, C.hR _ hb.1, 8 * i, rfl, by show 8 * i + 8 * c' ≤ rc; omega⟩
    · exact ⟨by show 0 < 24 * c; omega, _, C.bV.1, 24 * p, rfl, by show 24 * p + 24 * c ≤ 24 * (64 * N); omega⟩)
    (List.pairwise_cons.mpr ⟨fun r hr ↦ by
      obtain rfl := List.mem_singleton.mp hr
      exact parts_apart h.kept (C.hR _ hb.1) C.bV.1 hne (by show 8 * i + 8 * c' ≤ rc; omega) (by show 24 * p + 24 * c ≤ 24 * (64 * N); omega) (by omega) (by omega), List.pairwise_singleton _ _⟩)
  refine ⟨hE, fun j hj ↦ ?_⟩
  have hw := h.has (List.mem_cons_of_mem _ hb.1) hb.2 C.hG (i + j) (by omega)
  refine ⟨⟨fun x hx ↦ ?_, ?_⟩, hw ▸ word_lt _ _⟩
  · rw [HeapWalk.shift_add]
    exact (hE.map _ List.mem_cons_self).1 _ (by show _ < 8 * c'; omega)
  · rw [HeapWalk.shift_add, show 8 * i + 8 * j = 8 * (i + j) by omega]
    exact hw

/-- **The scalars after a step** that writes none of them. -/
theorem FillAt.stay {m m' : MachineData} (h : At' t p r m) (hs : ∀ q, ¬ scratchRet m0 S q → m'.dmem.get? q = m.dmem.get? q) : Has (3 * p) (fillVal n w G idx) vp m' :=
  h.out.same fun i hi ↦ hs _ (C.off H h.mid (by have := h.le; omega)).1

/-- **The scalars after a step** that appends `c` of them, which are its region `i`. -/
theorem FillAt.grow {m m' : MachineData} (h : At' t p r m) {c i : Nat} {es : List (BitVec 64 × Nat)} (hc : p + c ≤ 64 * N) (h0 : 0 < c) (hi : es[i]? = some (vp + BitVec.ofNat 64 (24 * p), 24 * c))
    (hs : ∀ q, ¬ scratchRet m0 S q → (∀ x ∈ [(i + 1, 0, 24 * c)], ∀ j r', x.1 = j + 1 → es[j]? = some r' → ¬ (r'.1.toNat + x.2.1 ≤ q.toNat ∧ q.toNat < r'.1.toNat + x.2.2)) → m'.dmem.get? q = m.dmem.get? q)
    (hv : ∀ j < 3 * c, WordAt m'.dmem (vp + BitVec.ofNat 64 (24 * p) + BitVec.ofNat 64 (8 * j)) 8 (fillVal n w G idx (3 * p + j))) : Has (3 * (p + c)) (fillVal n w G idx) vp m' := by
  rw [Nat.mul_add]
  refine has_grow h.out (fun x hx ↦ ?_) fun j hj ↦ ?_
  · obtain ⟨o1, o2, o3⟩ := C.off H h.mid (i := x) (by omega)
    refine hs _ o1 fun y hy j r' e1 e2 ↦ ?_
    obtain rfl := List.mem_singleton.mp hy
    obtain rfl : i = j := by simpa using e1
    rw [hi] at e2
    cases e2
    have e : (vp + BitVec.ofNat 64 (24 * p)).toNat = vp.toNat + 24 * p := (C.off H h.mid (i := 24 * p) (by omega)).2.1
    rw [o2]
    show ¬ ((vp + BitVec.ofNat 64 (24 * p)).toNat + 0 ≤ _ ∧ _)
    rw [e]
    omega
  · have := (hv j hj).2
    rwa [HeapWalk.shift_add, show 24 * p + 8 * j = 8 * (3 * p + j) by omega] at this

omit H hAr hS hp C in
/-- A cut of the loop from the registers of a leaf: four of them stay. -/
theorem at_mk {A : Cut2} {es : List (BitVec 64 × Nat)} {x : BitVec 64} {rest ws : List (BitVec 64)} {lf : Leaf} {st' : MachineState} {t' p' r' : Nat}
    (hm : MidF rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA loopL ((ps, proverStateBytes) :: R) recFrame st'.data)
    (hl : lf.Holds (A.envAt k (mg m0 mA es (BitVec.ofNat 64 l :: gp :: x :: vp :: BitVec.ofNat 64 (8 * (w - n)) :: rest) ws) st.data) k st')
    (h4 : lf.S.reg .r12 = some (.var 18) ∧ lf.S.reg .r15 = some (.var 19) ∧ lf.S.reg .rax = some (.var 21) ∧ lf.S.reg .rbp = some (.var 22)) (h13 : reg st'.data .r13 = qp + BitVec.ofNat 64 (8 * t'))
    (h14 : reg st'.data .r14 = BitVec.ofNat 64 r') (ho : Has (3 * p') (fillVal n w G idx) vp st'.data) (hle : p' ≤ 64 * N) : At' t' p' r' st'.data :=
  ⟨hm, leaf_reg hl h4.1, leaf_reg hl h4.2.1, leaf_reg hl h4.2.2.1, leaf_reg hl h4.2.2.2, h13, h14, ho, hle⟩

/-- **The binary search** ends at the query's leaf. -/
theorem search (hN : t < N) : ∀ (s b : Nat), 2 ≤ s → b ≤ idx t → idx t < b + s → b + s ≤ l → ∀ st, st.pc = Host.addrOf (k + 3379) → At' t p r st.data → reg st.data .rcx = BitVec.ofNat 64 (Q t) →
    reg st.data .rbx = BitVec.ofNat 64 b → reg st.data .rdx = BitVec.ofNat 64 s → Reaches s0 st →
    (∀ st', st'.pc = Host.addrOf (k + 3392) → At' t p r st'.data → reg st'.data .rcx = BitVec.ofNat 64 (Q t) → reg st'.data .rbx = BitVec.ofNat 64 (idx t) → Reaches s0 st' → Eventually (step1 Host.exe) Z st') →
    Eventually (step1 Host.exe) Z st := by
  have hfr : recFrame = 7816 := rfl
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  obtain ⟨i1, i2⟩ := C.mem t hN
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro b hs h1 h2 h3 st hpc h hcx hbx hdx hr cont
  obtain ⟨c1, c2, c3⟩ := search_step C.mono i1 h1 h2 h3 hs
  obtain ⟨hE, hw, hlt⟩ := C.num H hAr hS hp h.mid C.bX C.hX c1
  have hQl : Q t < 2 ^ 64 := by rw [← C.hQ t hN]; exact word_lt _ _
  set es : List (BitVec 64 × Nat) := [(gp + BitVec.ofNat 64 (8 * (b + s / 2)), 8)] with hes
  set rs : List (BitVec 64) := [BitVec.ofNat 64 l, gp, BitVec.ofNat 64 r, vp, BitVec.ofNat 64 (8 * (w - n)), qp + BitVec.ofNat 64 (8 * t), BitVec.ofNat 64 (Q t), BitVec.ofNat 64 b, BitVec.ofNat 64 s] with hrs
  set ws : List (BitVec 64) := [BitVec.ofNat 64 (X (b + s / 2))] with hws
  have hA : WideAt m0 recFrame es t79 (mg m0 mA es rs ws) := rfl
  let E := t79.envAt k (mg m0 mA es rs ws) st.data
  have v25 : (NativeRustcX64.Sym.var 25).eval E = BitVec.ofNat 64 b := rfl
  have v26 : (NativeRustcX64.Sym.var 26).eval E = BitVec.ofNat 64 s := rfl
  have vh : (NativeRustcX64.Sym.bin .shr .W64 (.var 26) (.lit 1)).eval E = BitVec.ofNat 64 (s / 2) := nv_shr (n := 1) v26 (by omega) (by decide)
  have vc := nv_add vh v25
  have vs := nv_sub v26 vh (by omega)
  have hc1 := nv_lt (a := .var 40) (b := .var 24) (E := E) (x := X (b + s / 2)) (y := Q t) rfl rfl hlt hQl
  have hc2 := nv_eq (a := .var 40) (b := .var 24) (E := E) (x := X (b + s / 2)) (y := Q t) rfl rfl hlt hQl
  have hd1 := nv_lt vs (b := .lit 1) (y := 1) rfl (by omega) (by decide)
  have hd2 := nv_eq vs (b := .lit 1) (y := 1) rfl (by omega) (by decide)
  have next : ∀ {cs : List (SBool × Bool)} {i : Nat} {st' : MachineState}, (⟨cs, w79.S0, .at i⟩ : Leaf).Holds E k st' → At' t p r st'.data ∧ reg st'.data .rcx = BitVec.ofNat 64 (Q t) ∧
      reg st'.data .rdx = BitVec.ofNat 64 (s - s / 2) ∧ ∃ b', reg st'.data .rbx = BitVec.ofNat 64 b' ∧ b' ≤ idx t ∧ idx t < b' + (s - s / 2) ∧ b' + (s - s / 2) ≤ l := fun {cs i st'} hl ↦ by
    obtain ⟨hm, hsame⟩ := mid_leaf (f' := recFrame) (o := 8) (lim := []) H hAr h.mid hS hA hE C.held hl rfl (by omega) rfl rfl trivial
    have hx : reg st'.data .rbx = BitVec.ofNat 64 (if Q t < X (b + s / 2) then b else s / 2 + b) := by
      refine (leaf_reg hl rfl).trans ?_
      show (if (SBool.eval E _ && SBool.eval E _) = true then _ else _) = _
      have e1 := nv_not hc1
      have e2 := nv_not hc2
      rw [show (SBool.cmp .ult .W64 (.var 40) (.var 24)).not.eval E = _ from e1, show (SBool.cmp .eq .W64 (.var 40) (.var 24)).not.eval E = _ from e2]
      by_cases hq : Q t < X (b + s / 2)
      · rw [ite_eq_left hq, ite_eq_left (by simp; omega)]
        exact v25
      · rw [ite_eq_right hq, ite_eq_right (by simp; omega)]
        exact vc
    refine ⟨at_mk hm hl ⟨rfl, rfl, rfl, rfl⟩ (leaf_reg hl (v := .var 23) rfl) (leaf_reg hl (v := .var 20) rfl) (h.stay H hAr hS hp C fun q hq ↦ hsame q hq fun x hx ↦ absurd hx List.not_mem_nil) h.le,
      leaf_reg hl (v := .var 24) rfl, (leaf_reg hl rfl).trans vs, _, hx, ?_⟩
    rw [i2] at c2 c3
    split
    · rename_i hq; have := c2 hq; omega
    · rename_i hq; have := c3 hq; omega
  refine mid_walk H h.mid hS hp w79 hA hE hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.r12, h.r15, h.rax, h.rbp, h.r13, h.r14, hcx, hbx, hdx, trivial⟩
    ⟨⟨rfl, ?_⟩, trivial⟩ ⟨?_, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · rw [show E.base 1 = gp + BitVec.ofNat 64 (8 * (b + s / 2)) from wide_base' (i := 0) hA rfl, show (NativeRustcX64.Sym.eval E (.var 40)).toNat = X (b + s / 2) from toNat64 hlt]
    exact hw
  · refine (pv_add (i := 0) (a := .var 19) (E := E) (p0 gp) (nv_mul vc 8) rfl).trans ?_
    rw [show E.base 1 = gp + BitVec.ofNat 64 (8 * (b + s / 2)) from wide_base' (i := 0) hA rfl]
    show _ = _ + 0#64
    rw [BitVec.add_zero]
    congr 2
    omega
  · obtain ⟨a1, a2, a3, b', a4, a5, a6, a7⟩ := next hl
    have hc := hl.2.1.1
    have hc := (congrArg₂ and (nv_not hd1) (nv_not hd2)).symm.trans hc
    have hs2 : 2 ≤ s - s / 2 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    exact ih _ (by omega) b' hs2 a5 a6 a7 st' hl.2.2 a1 a2 a4 a3 hr' cont
  · obtain ⟨a1, a2, a3, b', a4, a5, a6, a7⟩ := next hl
    have hc := hl.2.1.1
    have hc := (congrArg₂ and (nv_not hd1) (nv_not hd2)).symm.trans hc
    have hs2 : s - s / 2 = 1 := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hc
      omega
    exact cont st' hl.2.2 a1 a2 (by rw [a4]; congr 1; omega) hr'

end

end

end ProverAsm.Whir.Rec.OpenFirst
