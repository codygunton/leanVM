module

public import ProverX64V3Clmul.Whir.Open.Groups.Facts
public import ProverX64V3Clmul.Whir.Open.Groups.Edges
import all ProverX64V3Clmul.Whir.Open.Groups.Checks
import ProverAsm.Commit.X64.RebuildNext.Alloc
import ProverAsm.Heavy

/-!
# `CutTree::groups`: the copy's loops

- `after`, `wrote1`, `read1`: the block after a step that writes numbers of one region, a number that it wrote, and a number that it read.
- `s43`, `s70`, `s101`: one turn of each loop, to the same loop or to the next cut.
-/

namespace ProverX64V3Clmul.Whir.Open.Groups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverAsm.Commit.X64.Rows (setAt Kept)
open ProverX64V3Clmul.Commit.CutTreeGroups (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

public section

section
variable [Host] {x : Fx} {v : Cx} {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState} {S : SState}

omit [Host] in
theorem blk_live {d : DataMem} {d' : DataMem} {W : BitVec 64 → Prop} (hs : Same x v.new d d' W) {i : Nat} (hi : i < 8 * v.n) (hn : ¬ W (v.p + BitVec.ofNat 64 i)) :
    d'.get? (v.p + BitVec.ofNat 64 i) = d.get? (v.p + BitVec.ofNat 64 i) := hs _ (.inr (.inr ⟨_, List.mem_singleton_self _, inRange_lt (a := v.p) hi⟩)) hn

/-- **The block after a step that writes `m` numbers from number `w` on**: `lo` bytes into a region at number `j`. -/
theorem after {env : Env} (hp : Hp x v.new st.data) {d' : MachineData} {m w j r lo hi sz n : Nat} {b : BitVec 64} {F' : Nat → Nat} (hr : env.regions[r]? = some (b, sz)) (hb : b = at8 v.p j)
    (hs : Same x v.new st.data.dmem d'.dmem (InLim env [(r, lo, hi)])) (hlo : 8 * j + lo = 8 * w) (hhi : hi = lo + 8 * m) (hsz : hi ≤ sz) (hjs : 8 * j + sz ≤ 8 * v.n) (hn : n ≤ v.n) (hm0 : 0 < m)
    (hwm : w + m ≤ n) (h : ∀ i < n, ¬(w ≤ i ∧ i < w + m) → wordOf st.data.dmem (at8 v.p i) 8 = F' i) (hv : ∀ i < m, wordOf d'.dmem (at8 v.p (w + i)) 8 = F' (w + i)) : Has n F' v.p d' := by
  have hw := (pn hp).1
  have hwn : NoWrap v.p (8 * n) := by unfold NoWrap at hw ⊢; omega
  refine Has.upd hwn hwm (W := InLim env [(r, lo, hi)]) (fun i hi hn ↦ blk_live hs (by omega) hn) (fun q hq ↦ ?_) h hv
  have hwb : NoWrap b sz := by
    unfold NoWrap at hw ⊢
    rw [hb, toNat_add_ofNat _ _ (by omega)]
    omega
  obtain ⟨i, h1, h2, rfl⟩ := inLim_win hq hr hwb hsz
  exact ⟨i - lo, by omega, by rw [hb, shift_add]; exact congrArg (fun z ↦ v.p + BitVec.ofNat 64 z) (by omega)⟩

omit [Host] in
/-- A step that writes none of the block. -/
theorem after0 {env : Env} {d' : MachineData} {n : Nat} {F : Nat → Nat} (hs : Same x v.new st.data.dmem d'.dmem (InLim env [])) (hn : n ≤ v.n) (h : Has n F v.p st.data) : Has n F v.p d' :=
  h.same fun i hi ↦ blk_live hs (by omega) fun ⟨_, hq, _⟩ ↦ by cases hq

/-- **A number that a leaf wrote.** -/
theorem wrote1 (hm : Match (A.envAt k g st.data) S st'.data) {r o sz j i : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (hj : b = at8 v.p j) (hi : 8 * j + o = 8 * i)
    (ho : o + 8 ≤ sz) {u : Sym} (hf : ∀ i < 8, findWrite r (o + i) S.mem = some (u, i)) {y : Nat} (hu : u.eval (A.envAt k g st.data) = BitVec.ofNat 64 y) (hy : y < 2 ^ 64) :
    wordOf st'.data.dmem (at8 v.p i) 8 = y := by
  have := (HAt.wroteW hm hb ho hf).2
  rw [hu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, hj, shift_add, hi] at this
  exact this

/-- **A number that a leaf read.** -/
theorem read1 {r o sz j i n : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (hj : b = at8 v.p j) (hi : 8 * j + o = 8 * i) {F : Nat → Nat} (h : Has n F v.p st.data) (hin : i < n) :
    (Sym.load r o 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (F i) := by
  rw [← h i hin]
  refine (load_reg hb).trans ?_
  rw [hj, shift_add, hi]

omit [Host] in
theorem has_lt {F : Nat → Nat} {n i : Nat} {d : MachineData} (h : Has n F v.p d) (hin : i < n) : F i < 2 ^ 64 := by rw [← h i hin]; exact word_lt _ _

/-- A position. -/
theorem readQ (hv : Ok' x v) (hp : Hp x v.new st.data) {r o sz j i : Nat} {b : BitVec 64} (hb : (A.regions g)[r]? = some (b, sz)) (hj : b = at8 v.q j) (hi : 8 * j + o = 8 * i)
    (hin : i < v.n) : (Sym.load r o 8).eval (A.envAt k g st.data) = BitVec.ofNat 64 (v.Q i) := by
  rw [← hv.Q i hin]
  refine (load_reg hb).trans ?_
  rw [hj, shift_add, hi]
  refine congrArg _ (wordOf_congr fun t ht ↦ ?_)
  rw [shift_add]
  exact hp.read hv.ok (hv.q.2.2 _ (by omega))

theorem Q_lt (hv : Ok' x v) {i : Nat} (hi : i < v.n) : v.Q i < 2 ^ 64 := by rw [← hv.Q i hi]; exact word_lt _ _

theorem T_lt (hv : Ok' x v) {i : Nat} (hi : i < v.n) : v.T i < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Q_lt hv hi)

/-- **The block after a turn of a vector loop**, `m` numbers more. -/
theorem copied (hv : Ok' x v) (hp : Hp x v.new st.data) (hm : Match (A.envAt k g st.data) S st'.data) {i m : Nat} {F : Nat → Nat} (him : i + m ≤ v.n) (hm0 : 0 < m)
    (h2 : (A.regions g)[2]? = some (g 25, 8 * m)) (h3 : (A.regions g)[3]? = some (g 26, 8 * m)) (g23 : g 23 = BitVec.ofNat 64 v.c) (g25 : g 25 = at8 v.q i) (g26 : g 26 = at8 v.p i)
    (hs : Same x v.new st.data.dmem st'.data.dmem (InLim (A.envAt k g st.data) [(3, 0, 8 * m)])) (hf : ∀ j < m, ∀ t < 8, findWrite 3 (8 * j + t) S.mem = some (shS (8 * j), t))
    (hF : Has i F v.p st.data) (hT : ∀ j < v.n, F j = v.T j) : Has (i + m) v.T v.p st'.data := by
  refine after (env := A.envAt k g st.data) hp (r := 3) (lo := 0) (hi := 8 * m) (sz := 8 * m) (j := i) (w := i) (m := m) h3 g26 hs (by omega) (by omega) (Nat.le_refl _) (by omega) him hm0
    (Nat.le_refl _) (fun j hj hn ↦ (hF j (by omega)).trans (hT j (by omega))) fun j hj ↦ ?_
  refine wrote1 (v := v) (o := 8 * j) hm h3 g26 (by omega) (by omega) (hf j hj) ?_ (T_lt hv (by omega))
  exact nv_lane (readQ hv hp h2 g25 (show 8 * i + 8 * j = 8 * (i + j) by omega) (by omega)) g23 (Q_lt hv (by omega)) hv.c

/-! ## The loop of sixteen numbers -/

/-- **A turn of the loop of sixteen.** -/
theorem s43 (hp : Placed code k) (hv : Ok' x v) (hn : v.n < 2 ^ 60) {i : Nat} (h : HAt x k c43 v.new (F43 v i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', HAt x k c43 v.new (F43 v (i + 16)) g' st') ∨ (∃ g', HAt x k c70 v.new (F70 v (16 * (v.n / 16))) g' st') ∨
      (∃ g', HAt x k c101 v.new (F101 v (16 * (v.n / 16))) g' st') ∨ ∃ g', HAt x k c79 v.new (F79 v) g' st') st := by
  have f := h.p
  have h1 := f.lt; have h2 := f.i16
  have hi : (i43).eval (c43.envAt k g st.data) = BitVec.ofNat 64 (8 * (i + 16)) := by
    rw [show 8 * (i + 16) = 8 * i + 128 by omega]
    exact nv_subneg (E := c43.envAt k g st.data) (c := 128) (a := .var 21) f.g21 (by decide) (by decide)
  have hmt := ProverAsm.Commit.X64.RebuildNext.test12 v.n
  have g2 : (Sym.var 2).eval (c43.envAt k g st.data) = BitVec.ofNat 64 v.n := f.g2
  have g24 : (Sym.var 24).eval (c43.envAt k g st.data) = BitVec.ofNat 64 (16 * (v.n / 16)) := f.g24
  have hcp : ∀ {S : SState} {st' : MachineState}, Match (c43.envAt k g st.data) S st'.data → (∀ j < 16, ∀ t < 8, findWrite 3 (8 * j + t) S.mem = some (shS (8 * j), t)) →
      Same x v.new st.data.dmem st'.data.dmem (InLim (c43.envAt k g st.data) [(3, 0, 128)]) → Has (i + 16) v.T v.p st'.data := fun hm hf hs ↦
    copied (m := 16) hv h.hp hm (by omega) (by decide) rfl rfl f.g23 f.g25 f.g26 hs hf f.has fun _ _ ↦ rfl
  have q20 := nv_not (nv_eq (E := c43.envAt k g st.data) (a := .var 20) f.g20 hi (by omega) (by omega))
  have q2 := nv_eq g2 g24 (by omega) (by omega)
  have q12 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 2) (.lit 12)) (.lit 0)).eval (c43.envAt k g st.data) = decide (v.n % 16 < 4) := by
    rw [← hmt]
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 2) (BitVec.ofNat 64 12)) (BitVec.ofNat 64 0) = _
    rw [f.g2]
  refine h.at2.walk hp w43 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q20 hl.2.1.1
    exact .inl ⟨_, h.to hv.ok (F43.good hv _) hv.F hl c43a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, i16 := by omega, lt := by omega, g20 := f.g20, g21 := hi, g22 := f.g22, g23 := f.g23, g24 := f.g24,
        g25 := gp f.g3 hi, g26 := gp f.g19 hi, has := hcp hl.1 f43a hs }⟩
  · have e := not_not.mp (isF q20 hl.2.1.2.1)
    have e' := isT q2 hl.2.1.1
    exact .inr (.inr (.inr ⟨_, h.to hv.ok (F79.good hv) hv.F hl c43b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, n2 := by omega, has := by have := hcp hl.1 f43b hs; rwa [show i + 16 = v.n by omega] at this }⟩))
  · have e := not_not.mp (isF q20 hl.2.1.2.2.1)
    have e' := isF q2 hl.2.1.2.1
    exact .inr (.inr (.inl ⟨_, h.to hv.ok (F101.good hv _) hv.F hl c43c fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, lt := by omega, g21 := g24, g23 := f.g23, g25 := elt_eval f.g3 f.g24, g26 := elt_eval f.g19 f.g24,
        has := by have := hcp hl.1 f43c hs; rwa [show i + 16 = 16 * (v.n / 16) by omega] at this }⟩))
  · have e := not_not.mp (isF q20 hl.2.1.2.2.1)
    have e' := isF q12 hl.2.1.1
    exact .inr (.inl ⟨_, h.to hv.ok (F70.good hv _) hv.F hl c43d fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, i4 := by omega, lt := by omega, g21 := g24, g23 := f.g23, g25 := elt_eval f.g3 f.g24, g26 := elt_eval f.g19 f.g24,
        g24 := (nv_and2 (nv_add (nv_lit 12) (gv f.g22)) g2).trans (num_eq (by rw [Nat.and_comm]; exact mask_eq (k := 2) (j := 58) hn))
        has := by have := hcp hl.1 f43d hs; rwa [show i + 16 = 16 * (v.n / 16) by omega] at this }⟩)

/-! ## The loop of four numbers -/

/-- **A turn of the loop of four.** -/
theorem s70 (hp : Placed code k) (hv : Ok' x v) (hn : v.n < 2 ^ 60) {i : Nat} (h : HAt x k c70 v.new (F70 v i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', HAt x k c70 v.new (F70 v (i + 4)) g' st') ∨ (∃ g', HAt x k c101 v.new (F101 v (4 * (v.n / 4))) g' st') ∨
      ∃ g', HAt x k c79 v.new (F79 v) g' st') st := by
  have f := h.p
  have h1 := f.lt; have h2 := f.i4
  have hi : (i70).eval (c70.envAt k g st.data) = BitVec.ofNat 64 (i + 4) := by
    rw [Nat.add_comm]
    exact nv_add (E := c70.envAt k g st.data) (nv_lit 4) (b := .var 21) f.g21
  have g2 : (Sym.var 2).eval (c70.envAt k g st.data) = BitVec.ofNat 64 v.n := f.g2
  have g24 : (Sym.var 24).eval (c70.envAt k g st.data) = BitVec.ofNat 64 (4 * (v.n / 4)) := f.g24
  have q24 := nv_not (nv_eq g24 hi (by omega) (by omega))
  have q2 := nv_not (nv_eq g2 g24 (by omega) (by omega))
  have hcp : ∀ {S : SState} {st' : MachineState}, Match (c70.envAt k g st.data) S st'.data → (∀ j < 4, ∀ t < 8, findWrite 3 (8 * j + t) S.mem = some (shS (8 * j), t)) →
      Same x v.new st.data.dmem st'.data.dmem (InLim (c70.envAt k g st.data) [(3, 0, 32)]) → Has (i + 4) v.T v.p st'.data := fun hm hf hs ↦
    copied (m := 4) hv h.hp hm (by omega) (by decide) rfl rfl f.g23 f.g25 f.g26 hs hf f.has fun _ _ ↦ rfl
  refine h.at2.walk hp w70 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q24 hl.2.1.1
    exact .inl ⟨_, h.to hv.ok (F70.good hv _) hv.F hl c70a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, i4 := by omega, lt := by omega, g21 := hi, g23 := f.g23, g24 := f.g24, g25 := gp8 f.g3 hi, g26 := gp8 f.g19 hi,
        has := hcp hl.1 f70a hs }⟩
  · have e := not_not.mp (isF q24 hl.2.1.2.1)
    have e' := isT q2 hl.2.1.1
    exact .inr (.inl ⟨_, h.to hv.ok (F101.good hv _) hv.F hl c70b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, lt := by omega, g21 := g24, g23 := f.g23, g25 := elt_eval f.g3 f.g24, g26 := elt_eval f.g19 f.g24,
        has := by have := hcp hl.1 f70b hs; rwa [show i + 4 = 4 * (v.n / 4) by omega] at this }⟩)
  · have e := not_not.mp (isF q24 hl.2.1.2.1)
    have e' := not_not.mp (isF q2 hl.2.1.1)
    exact .inr (.inr ⟨_, h.to hv.ok (F79.good hv) hv.F hl c70c fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, n2 := by omega, has := by have := hcp hl.1 f70b hs; rwa [show i + 4 = v.n by omega] at this }⟩)

/-! ## The loop of one number -/

/-- **A turn of the loop of one.** -/
theorem s101 (hp : Placed code k) (hv : Ok' x v) (hn : v.n < 2 ^ 60) {i : Nat} (h : HAt x k c101 v.new (F101 v i) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', HAt x k c101 v.new (F101 v (i + 1)) g' st') ∨ (∃ g', HAt x k c79 v.new (F79 v) g' st') ∨
      ∃ g', HAt x k c110 v.new (F110 v 1 v.T v.T) g' st') st := by
  have f := h.p
  have h1 := f.lt
  have hi : (i101).eval (c101.envAt k g st.data) = BitVec.ofNat 64 (i + 1) := nv_add (E := c101.envAt k g st.data) (a := .var 21) f.g21 (nv_lit 1)
  have g2 : (Sym.var 2).eval (c101.envAt k g st.data) = BitVec.ofNat 64 v.n := f.g2
  have q2 := nv_not (nv_eq g2 hi (by omega) (by omega))
  have q1 := nv_not (nv_eq g2 (nv_lit 1) (by omega) (by decide))
  have hcp : ∀ {S : SState} {st' : MachineState}, Match (c101.envAt k g st.data) S st'.data → (∀ t < 8, findWrite 3 (0 + t) S.mem = some (.bin .shr .W64 (.load 2 0 8) (.var 23), t)) →
      Same x v.new st.data.dmem st'.data.dmem (InLim (c101.envAt k g st.data) [(3, 0, 8)]) → Has (i + 1) v.T v.p st'.data := fun hm hf hs ↦ by
    refine after (env := c101.envAt k g st.data) h.hp (r := 3) (lo := 0) (hi := 8) (sz := 8) (j := i) (w := i) (m := 1) rfl f.g26 hs (by omega) (by omega) (Nat.le_refl _) (by omega)
      (by omega) (by decide) (Nat.le_refl _) (fun j hj hn ↦ f.has j (by omega)) fun j hj ↦ ?_
    obtain rfl : j = 0 := by omega
    exact wrote1 (v := v) (j := i) hm rfl f.g26 (by omega) (by decide) hf (nv_shrv (readQ hv h.hp rfl f.g25 (by omega) f.lt) f.g23 (Q_lt hv f.lt) hv.c) (T_lt hv f.lt)
  refine h.at2.walk hp w101 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, fun st' hl ↦ .done _ ?_, trivial⟩
  · have e := isT q2 hl.2.1.1
    exact .inl ⟨_, h.to hv.ok (F101.good hv _) hv.F hl c101a fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, lt := by omega, g21 := hi, g23 := f.g23, g25 := gp8 f.g3 hi, g26 := gp8 f.g19 hi, has := hcp hl.1 f101a hs }⟩
  · have e := not_not.mp (isF q2 hl.2.1.2.1)
    have e' := isT q1 hl.2.1.1
    exact .inr (.inl ⟨_, h.to hv.ok (F79.good hv) hv.F hl c101b fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, n2 := by omega, has := by have := hcp hl.1 f101b hs; rwa [show i + 1 = v.n by omega] at this }⟩)
  · have e := not_not.mp (isF q2 hl.2.1.2.1)
    have e' := not_not.mp (isF q1 hl.2.1.1)
    exact .inr (.inr ⟨_, h.to hv.ok (F110.good hv _ _ _) hv.F hl c101c fun hp hs ↦
      { g2 := f.g2, g3 := f.g3, g5 := f.g5, g18 := f.g18, g19 := f.g19, srt := by rw [e']; exact .one _, kept := by rw [e']; exact .one (by decide), g21 := rfl,
        has := by have := hcp hl.1 f101b hs; rwa [show i + 1 = v.n by omega] at this }⟩)

end

end

end ProverX64V3Clmul.Whir.Open.Groups
