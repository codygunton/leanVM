module

public import ProverX64V3Clmul.Whir.Project.Body.FinModel
public import ProverX64V3Clmul.Whir.Project.Body.FinCuts
public import ProverX64V3Clmul.Whir.Project.Body.Row
public import ProverX64V3Clmul.Whir.Project.Body.PatAt
public import ProverX64V3Clmul.Whir.Project.Body.FoldKit

/-!
# The closure of `Terms::project`: the steps of its finish

- `HAt.opens`: at the same place, a cut with more regions, whose bases are new ghosts, and with the words in them.
- `HAt.aligned`: the alignment of a slot of the frame.
- `AtF`: the facts of every cut of the finish: the flushed projection `Q` in its blocks, and the row `R`.
- `Tk.gamW`, `Tk.rngW`, `Tk.clmW`: the entries of `gamma`, the claims' ranges and a pattern's claims in memory.
-/

namespace ProverX64V3Clmul.Whir.Project.Walk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable [Host] {x : Fx} {k : Nat} {A B : Cut2} {new : List (BitVec 64 × Nat)} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

/-- The frame's alignment, at an offset. -/
theorem HAt.aligned (h : HAt x k A new P g st) (hx : Ok x) {o : Nat} (ho : (o + 8) % 16 = 0) : ((alignFactAt 0 o 16).1.eval (A.envAt k g st.data)).toNat < (alignFactAt 0 o 16).2 := by
  have h1 := hx.fb h.at2.fixed
  have h2 := hx.al
  have h3 := hx.fal
  have h4 := hx.rsp
  have h5 : ((g (17, x.F + 8).1) : BitVec 64) = g 17 := rfl
  show (((A.envAt k g st.data).base 0 + BitVec.ofInt 64 ((o : Nat) : Int)) &&& BitVec.ofNat 64 15).toNat < 1
  rw [rs_base h.regs.fr, h5, BitVec.ofInt_natCast, BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- The check of `HAt.opens`. -/
@[expose] def openOk (A B : Cut2) (l : List Nat) (xw : List (Nat × Nat)) : Bool :=
  recutOk A B [] xw && l.all fun j ↦ Nat.ble 18 j && stFree (some j) A.S && A.rs.all fun p ↦ p.1 != j

/-- **More regions at the same place**: the ghosts `l` get the values `v`; `xw` are the words in the new regions. -/
theorem HAt.opens (h : HAt x k A new P g st) (hx : Ok x) (l : List Nat) (xw : List (Nat × Nat)) (v : Nat → BitVec 64) (hok : openOk A B l xw = true) (hG : Good x k B new P')
    (hP : ∀ g', (∀ j, g' j = if j ∈ l then v j else g j) → P' g' st.data)
    (hw : ∀ g', (∀ j, g' j = if j ∈ l then v j else g j) → ∀ w ∈ B.words, (w.r, w.off) ∈ xw → ∀ i < w.n, st.data.dmem.get? ((B.envAt k g' st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (NativeRustcX64.Sym.byteOf (w.v.eval (B.envAt k g' st.data)) i)) : ∃ g', HAt x k B new P' g' st := by
  simp only [openOk, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at hok
  obtain ⟨hok, hl⟩ := hok
  obtain ⟨g', h1, h2⟩ := HAt.setL v (h.imp (P' := fun _ _ ↦ True) fun _ ↦ trivial) (l := l) fun j hj ↦ ⟨(hl j hj).1.1, (hl j hj).1.2, by simpa only [List.all_eq_true] using (hl j hj).2⟩
  have hP' := hP g' h2
  obtain ⟨hR, ha⟩ := hG g' st.data hP' h.hp
  exact ⟨g', h1.recut hx [] xw hok hR ha (fun p _ h ↦ absurd h List.not_mem_nil) (hw g' h2) hP'⟩

end

end ProverX64V3Clmul.Whir.Project.Walk

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection)

@[expose] public section

/-- The blocks of the finish. -/
def six (y : Project.Lay) (t : Nat) (b : Pt) : List (BitVec 64 × Nat) := (b.r, 24 * y.nT) :: five y t b

/-- **The facts of every cut of the finish**: the flushed projection `Q` in its blocks, and the row `R`. -/
structure AtF [Kraken.Labels] (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (Q : Projection) (R : Array E) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  gh : Gh y t o b g
  pj : Pj y t b Q d.dmem
  sz : R.size = y.nT
  row : Els d.dmem b.r y.nT fun i ↦ R.getD i 0

end

public section

section
variable {y : Project.Lay} {t : Nat} {b : Pt}

theorem five_six : ∀ c ∈ five y t b, c ∈ six y t b := fun _ h ↦ List.mem_cons_of_mem _ h
theorem mem_r : (b.r, 24 * y.nT) ∈ six y t b := List.mem_cons_self ..

variable [Host] {x : Fx} {k kf ka kd : Nat} {o : BitVec 64} {Q : Projection} {R : Array E} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- **A step that writes no byte of the blocks.** -/
theorem AtF.to (H : AtF y t o b Q R g d) (hg : ∀ j, 18 ≤ j → j < 93 → g' j = g j) {W : BitVec 64 → Prop} (hs : Same x (six y t b) d.dmem d'.dmem W) (hW : ∀ q, W q → ¬ ∃ c ∈ six y t b, InRange c.1 c.2 q) :
    AtF y t o b Q R g' d' where
  gh j h1 h2 := (hg j h1 h2).trans (H.gh j h1 h2)
  pj := H.pj.same (x := x) (W := W) (fun q hq hn ↦ hs q (hq.imp_right (Or.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, five_six c hc, h⟩)) hn) fun q hq ⟨c, hc, h⟩ ↦ hW q hq ⟨c, five_six c hc, h⟩
  sz := H.sz
  row := H.row.same fun _ hi ↦ hs _ (.inr (.inr ⟨_, mem_r, inRange_lt hi⟩)) fun hw ↦ hW _ hw ⟨_, mem_r, inRange_lt hi⟩

/-- **A step that writes `c` entries of the row** from entry `s` on. -/
theorem AtF.wr (H : AtF y t o b Q R g d) (hp : Hp x (six y t b) d) (hg : ∀ j, 18 ≤ j → j < 93 → g' j = g j) {W : BitVec 64 → Prop} (hs : Same x (six y t b) d.dmem d'.dmem W) {s c : Nat} (hc : s + c ≤ y.nT)
    (hc0 : 0 < c) (hW : ∀ q, W q → InRange (b.r + BitVec.ofNat 64 (24 * s)) (24 * c) q) {R' : Array E} (hz : R'.size = R.size) (ho : ∀ i, ¬ (s ≤ i ∧ i < s + c) → R'.getD i 0 = R.getD i 0)
    (hn : Els d'.dmem (b.r + BitVec.ofNat 64 (24 * s)) c fun i ↦ R'.getD (s + i) 0) : AtF y t o b Q R' g' d' := by
  have nw : NoWrap b.r (24 * y.nT) := hp.noWrap mem_r
  have hpart : Bl (six y t b) (b.r + BitVec.ofNat 64 (24 * s)) (24 * c) := Bl.part mem_r (by show _ ≤ 24 * y.nT; omega) (by omega)
  have nw' := (Bl.byte hp hpart).1
  have hWr : ∀ q, W q → InRange b.r (24 * y.nT) q := fun q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff nw').1 (hW q hq)).1 ((inRange_iff nw').1 (hW q hq)).2
    rw [shift_add]; exact sub_range nw (by omega)
  have hsep := List.pairwise_cons.mp hp.sep
  refine ⟨fun j h1 h2 ↦ (hg j h1 h2).trans (H.gh j h1 h2), ?_, hz.trans H.sz, fun i hi l hl ↦ ?_⟩
  · exact H.pj.same (x := x) (W := W) (fun q hq hn ↦ hs q (hq.imp_right (Or.imp_right fun ⟨c, hc, h⟩ ↦ ⟨c, five_six c hc, h⟩)) hn) fun q hq ⟨c, hc, h⟩ ↦ hsep.1 c hc q (hWr q hq) h
  · by_cases h : s ≤ i ∧ i < s + c
    · have := hn (i - s) (by omega) l hl
      rw [shift_add, show 24 * s + (24 * (i - s) + 8 * l) = 24 * i + 8 * l by omega] at this
      simpa only [show s + (i - s) = i by omega] using this
    · show W8 _ _ (limb (R'.getD i 0) l)
      rw [ho i h]
      refine (H.row i hi l hl).same fun u hu ↦ ?_
      rw [shift_add]
      refine hs _ (.inr (.inr ⟨_, mem_r, inRange_lt (by show _ < 24 * y.nT; omega)⟩)) fun hw ↦ ?_
      have h1 := (inRange_iff nw').1 (hW _ hw)
      rw [ChunkWalk.toNat_off nw (by omega), ChunkWalk.toNat_off nw (by omega)] at h1
      omega

/-! ## The data that the claim only reads -/

/-- **An entry of `gamma`** in memory. -/
theorem Tk.gamW (T : Tk x k kf ka kd y t o) {i n : Nat} (hi : i + n ≤ y.T.gamma.size) (hn : 0 < n) : In x.Rd (y.gp + BitVec.ofNat 64 (24 * i)) (24 * n) ∧
    ∀ j < n, ∀ l < 3, W8 x.m0.dmem (y.gp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 (24 * j + 8 * l)) (limb (y.T.gamma.getD (i + j) 0) l) := by
  have hm : (y.gp, y.T.gamma.toList.flatMap E.toBytes) ∈ y.regs := List.mem_append_left _ (List.mem_append_left _ (by simp))
  have hl : (y.T.gamma.toList.flatMap E.toBytes).length = 24 * y.T.gamma.size := by rw [flat_length _ 24 E24, Array.length_toList]
  have hr := regIn T.inm T.rd hm (by rw [hl]; omega)
  rw [hl] at hr
  refine ⟨hr.part (by omega) (by omega), fun j hj l hl' ↦ ?_⟩
  obtain ⟨h1, h2⟩ := T.inm.regs _ hm
  have h := es_word (d := x.m0.dmem) (a := y.gp) (xs := y.T.gamma.toList) ⟨by have h1 : NoWrap _ (List.length _) := h1; rwa [hl, ← Array.length_toList] at h1, h2⟩ (i := i + j) (l := l)
    (by rw [Array.length_toList]; omega) hl'
  have := W8.of_wordAt h
  rw [ofNat_toNat, ProverAsm.Model.Whir.Induce.array_getD_toList _ _ 0] at this
  rwa [shift_add, show 24 * i + (24 * j + 8 * l) = 24 * (i + j) + 8 * l by omega]

/-- **A claim's range** in memory. -/
theorem Tk.rngW (T : Tk x k kf ka kd y t o) {c : Nat} (hc : c < y.T.ranges.length) : In x.Rd (y.rgp + BitVec.ofNat 64 (16 * c)) 16 ∧
    W8 x.m0.dmem (y.rgp + BitVec.ofNat 64 (16 * c)) (BitVec.ofNat 64 (y.T.ranges.getD c (0, 0)).1) ∧ W8 x.m0.dmem (y.rgp + BitVec.ofNat 64 (16 * c) + BitVec.ofNat 64 8) (BitVec.ofNat 64 (y.T.ranges.getD c (0, 0)).2) := by
  have hm : (y.rgp, y.T.ranges.flatMap fun r ↦ [r.1, r.2]) ∈ y.objs := List.mem_append_left _ (by simp)
  have hl : ∀ L : List (Nat × Nat), (L.flatMap fun r ↦ [r.1, r.2]).length = 2 * L.length := fun L ↦ by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, List.length_cons, List.length_cons]; simp; omega
  have hg : ∀ (L : List (Nat × Nat)) c, c < L.length → (L.flatMap fun r ↦ [r.1, r.2])[2 * c]? = some (L.getD c (0, 0)).1 ∧ (L.flatMap fun r ↦ [r.1, r.2])[2 * c + 1]? = some (L.getD c (0, 0)).2 := fun L ↦ by
    induction L with
    | nil => intro _ hc; cases hc
    | cons a L ih =>
      intro c hc
      rcases c with _ | c
      · exact ⟨rfl, rfl⟩
      · rw [List.flatMap_cons, show 2 * (c + 1) = 2 * c + 1 + 1 by omega]
        exact ih c (by simpa using hc)
  have hr := objIn T.inm T.rd hm (by show 0 < List.length _; rw [hl]; omega)
  simp only [hl] at hr
  have h1 := objW T.inm hm (hg _ c hc).1
  have h2 := objW T.inm hm (hg _ c hc).2
  rw [show 8 * (2 * c) = 16 * c by omega] at h1
  rw [show 8 * (2 * c + 1) = 16 * c + 8 by omega, ← shift_add] at h2
  exact ⟨hr.part (by omega) (by decide), h1, h2⟩

/-- **A pattern's vector of claims, and a claim of it.** -/
theorem Tk.clmW (T : Tk x k kf ka kd y t o) {p : Nat} (hp : p < y.P) : In x.Rd (y.pp + BitVec.ofNat 64 (120 * p + 32)) 16 ∧
    W8 x.m0.dmem (y.pp + BitVec.ofNat 64 (120 * p + 32)) (y.cps p) ∧ W8 x.m0.dmem (y.pp + BitVec.ofNat 64 (120 * p + 32) + BitVec.ofNat 64 8) (BitVec.ofNat 64 (y.pat p).claims.length) ∧
    ∀ i < (y.pat p).claims.length, In x.Rd (y.cps p + BitVec.ofNat 64 (8 * i)) 8 ∧ W8 x.m0.dmem (y.cps p + BitVec.ofNat 64 (8 * i)) (BitVec.ofNat 64 ((y.pat p).claims.getD i 0)) := by
  have hm := objs_pat hp (q := (y.pp + BitVec.ofNat 64 (120 * p + 32), [(y.cps p).toNat, (y.pat p).claims.length])) (by simp)
  have hm2 := objs_pat hp (q := (y.cps p, (y.pat p).claims)) (by simp)
  have h0 := objW T.inm hm (i := 0) rfl
  have h1 := objW T.inm hm (i := 1) rfl
  rw [ofNat_toNat] at h0
  refine ⟨objIn T.inm T.rd hm (by simp), h0.zero, h1, fun i hi ↦ ?_⟩
  have h2 := objW T.inm hm2 (i := i) (List.getElem?_eq_getElem hi)
  rw [← List.getD_eq_getElem (d := 0)] at h2
  exact ⟨(objIn T.inm T.rd hm2 (by show 0 < (y.pat p).claims.length; omega)).part (by show _ ≤ 8 * (y.pat p).claims.length; omega) (by decide), h2⟩

end

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
