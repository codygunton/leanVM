module

public import ProverAsm.Bus.X64.Sort.QsU.Small.Region
public import ProverAsm.Bus.X64.Sort.SmallP.Mem

/-!
# `small_sort_network`'s presort

`sm_step`: below `2` elements to the return, else the first region's start. `n6_step`: from `13` elements the
region's first `13` into `sort13_optimal`, from `9` its first `9` into `sort9_optimal`, else its first element alone
presorted. A network's cuts (`s13_step`, `c13_step`, `s9_step`, `c9_step`): each stage's values are its min/max terms
over the stage before's (`netOk`, `NetSym.isMM_eval`); the last stage's stored over the region's first elements
(`outOk`) are a sorted permutation of them by the 0-1 principle (`run_sorted_perm`, `net13_ok`, `net9_ok`).
`n9_step`: the insertion's first step, or none.
-/

namespace ProverAsm.Bus.X64.Sort.QsU.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.Sort.QsU (F Le jt labels0 len_bound cut_rs0 cut_dirty')
open ProverAsm.Bus.X64.Sort.QsL (σOf limOf)
open ProverAsm.Bus.X64.Sort.SmallP (Ins ins_one ins_done ev_shr1 ev_mul ev_sub ev_ultN pairwise_short)
open ProverAsm.Model.Sort.Net (MM run run_sorted_perm)
open ProverAsm.Bus.X64.Sort.NetSym (isMM isMM_eval)
open ProverX64V3Clmul.Std.UsizeLt4

set_option Elab.async false

@[expose] public section

/-! ## Ghosts and values -/

theorem gEq_ev [Kraken.Labels] {σ' js : List (Nat × Sym)} (h : gEq σ' js = true) (E : Env) (j : Nat) (s : Sym)
    (hj : (j, s) ∈ js := by decide) : gOf σ' E j = s.eval E := by
  have := List.all_eq_true.mp h _ hj
  simp only [beq_iff_eq] at this
  show (sv σ' j).eval E = _
  rw [this]

theorem run_append : ∀ (a b : List (List MM)) (v : List Nat), run (a ++ b) v = run b (run a v)
  | [], _, _ => rfl
  | _ :: a, b, _ => run_append a b _

theorem run_take_succ {net : List (List MM)} {j : Nat} (hj : j < net.length) (v : List Nat) :
    run (net.take (j + 1)) v = net[j].map (·.eval (run (net.take j) v)) := by
  rw [List.take_succ_eq_append_getElem hj, run_append]; rfl

/-- **A stage's values** checked by `netOk`: its terms over the atoms' values. -/
theorem netOk_gv [Kraken.Labels] {σ' : List (Nat × Sym)} {atoms : List Sym} {st : List MM}
    (h : netOk σ' atoms st = true) (E : Env) :
    gv (gOf σ' E) st.length = st.map (·.eval (atoms.map fun a => (a.eval E).toNat)) := by
  refine List.ext_getElem (by simp [gv]) fun i h1 h2 => ?_
  simp only [gv, List.getElem_map, List.getElem_range]
  have hm : (st[i]'(by simpa [gv] using h1), i) ∈ st.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp)
  exact isMM_eval atoms _ _ (List.all_eq_true.mp h _ hm)

theorem vals_map [Kraken.Labels] (E : Env) (n : Nat) :
    (vals n).map (fun a => (a.eval E).toNat) = gv E.vars n := by
  simp [vals, gv]

/-- **A store `outOk` checks**: word `i` of region 2 the term of stage `st`'s slot `i`. -/
theorem outOk_get {S : SState} {st : List MM} (h : outOk S st = true) {i : Nat} (hi : i < st.length) :
    ∃ v, isMM (vals st.length) st[i] v = true ∧ ∀ t < 8, findWrite 2 (8 * i + t) S.mem = some (v, t) := by
  have hm : (st[i], i) ∈ st.zipIdx := List.mem_zipIdx_iff_getElem?.mpr (by simp)
  have := List.all_eq_true.mp h _ hm
  dsimp only at this
  split at this
  · rename_i v hv
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at this
    refine ⟨v, this.1, fun t ht => ?_⟩
    have := this.2 t ht
    exact this
  · cases this

/-- `x ≤ c` as the code tests it. -/
theorem ev_le [Kraken.Labels] {E : Env} {a : Sym} {x c : Nat} (ha : a.eval E = BitVec.ofNat 64 x) (hx : x < 2 ^ 64)
    (hc : c < 2 ^ 64) :
    (SBool.or (.cmp .ult .W64 a (.lit c)) (.cmp .eq .W64 a (.lit c))).eval E = decide (x ≤ c) := by
  show ((SBool.cmp .ult .W64 a (.lit c)).eval E || (SBool.cmp .eq .W64 a (.lit c)).eval E) = _
  rw [ev_ultN ha rfl hx hc, ev_eq, ha, show (Sym.lit c).eval E = BitVec.ofNat 64 c from rfl]
  by_cases h : x < c
  · simp [h]; omega
  · by_cases h' : x = c
    · subst h'; simp
    · have : BitVec.ofNat 64 x ≠ BitVec.ofNat 64 c := fun e => h' ((ofNat_inj hx hc).mp e)
      simp [h, this]; omega

theorem ev_eqN [Kraken.Labels] {E : Env} {a b : Sym} {x y : Nat} (ha : a.eval E = BitVec.ofNat 64 x)
    (hb : b.eval E = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  rw [ev_eq, ha, hb]; exact decide_eq_decide.mpr (ofNat_inj hx hy)

theorem off_add (v : BitVec 64) (a b : Nat) : off v a + BitVec.ofNat 64 b = off v (a + b) := by
  rw [off, off, addr_add]

/-! ## A region's facts after a leaf -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g g' : Nat → BitVec 64} {d d' : MachineData} {w : Bool} {pre cur A R : List Nat}

theorem Rg.next (h : Rg rt S σ xs m0 g d w pre cur A R) (hg : ∀ j ∈ [20, 21, 40, 41, 42, 24], g' j = g j)
    (hnow : ∀ σc, RtNow 8 rt S σ xs m0 σc d → RtNow 8 rt S σ xs m0 σc d') (hdf : d'.df = false) {R' : List Nat}
    (hR : R'.length = R.length)
    (hmem : ElemsAt UsizeAt 8 d'.dmem (reg m0 .rdi)
      (pre ++ A ++ R' ++ cur.drop (rlo cur.length w + rln cur.length w))) :
    Rg rt S σ xs m0 g' d' w pre cur A R' where
  now := h.now.imp hnow
  df := hdf
  perm := h.perm
  done := h.done
  n2 := h.n2
  n32 := h.n32
  w18 := h.w18
  left := h.left
  leftN := h.leftN
  rlen := hR.trans h.rlen
  mem := hmem
  v := (hg 20 (by simp)).trans h.v
  n := (hg 21 (by simp)).trans h.n
  h40 := (hg 40 (by simp)).trans h.h40
  h41 := (hg 41 (by simp)).trans h.h41
  h42 := (hg 42 (by simp)).trans h.h42
  base := (hg 24 (by simp)).trans h.base

/-- The slice's elements, the region's among them. -/
theorem Rg.mlen (h : Rg rt S σ xs m0 g d w pre cur A R) :
    (pre ++ A ++ R ++ cur.drop (rlo cur.length w + rln cur.length w)).length = xs.length := by
  have := rlo_rln (n := cur.length) h.w18
  simp only [List.length_append, List.length_drop, h.alen, h.rlen]
  have := h.len; omega

/-- Element `i` of the region's address. -/
theorem Rg.addr (h : Rg rt S σ xs m0 g d w pre cur A R) (i : Nat) :
    g 24 + BitVec.ofNat 64 (8 * i) = off (reg m0 .rdi) (8 * (pre ++ A).length + 8 * i) := by
  rw [h.base, off_add, List.length_append, h.alen, Nat.mul_add]

/-- Element `i` of the region. -/
theorem Rg.elem (h : Rg rt S σ xs m0 g d w pre cur A R) {i : Nat} (hi : i < R.length) :
    UsizeAt d.dmem (g 24 + BitVec.ofNat 64 (8 * i)) (R.getD i 0) := by
  have h1 := (ElemsAt.append.mp (ElemsAt.append.mp h.mem).1).2 i hi
  rw [off, addr_add] at h1
  rw [h.addr, off, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact h1

/-- `m` of the region's elements from `o`, inside the slice. -/
theorem Rg.inSl (h : Rg rt S σ xs m0 g d w pre cur A R) {o m : Nat} (hom : o + m ≤ R.length) :
    InSl 8 xs m0 (g 24 + BitVec.ofNat 64 (8 * o)) (8 * m) := by
  refine ⟨8 * (pre ++ A).length + 8 * o, ?_, by rw [h.addr]⟩
  have := h.mlen
  simp only [List.length_append, List.length_drop] at this ⊢
  omega

end

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st st' : MachineState} {w : Bool} {pre cur A' R : List Nat}

/-- **A leaf writing the frame alone** keeps the region's facts. -/
theorem Rg.leaf0 (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy [(0, 0, F)] = true)
    (h : Rg rt S σ xs m0 g st.data w pre cur A' R) {g' : Nat → BitVec 64}
    (hg : ∀ j ∈ [20, 21, 40, 41, 42, 24], g' j = g j) : Rg rt S σ xs m0 g' st'.data w pre cur A' R := by
  have hl0 : ∀ q ∈ [((0 : Nat), (0 : Nat), F)], q.1 = 0 ∧ q.2.2 ≤ F := fun q hq => by
    rw [List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw fun q hq => .inl (hl0 q hq)
  exact h.next hg (fun _ => hrtf) ((Coarsen.df_leaf hm).trans h.df) rfl
    (leaf_keep usizeAt_local hpre hS hA hA0 hm hw hl0 h.mlen h.mem)

/-- **A leaf writing the frame and `m` of the region's elements from `o`** (region 2): the region's new elements
`Y` there. -/
theorem Rg.leafW (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {o m : Nat} (hw : writesWithin Sy [(0, 0, F), (2, 0, 8 * m)] = true)
    (h : Rg rt S σ xs m0 g st.data w pre cur A' R) (hom : o + m ≤ R.length)
    (hr2 : (A.envAt k g st.data).regions[2]? = some (g 24 + BitVec.ofNat 64 (8 * o), 8 * m))
    (hl : LimOk 8 F xs m0 A g [(0, 0, F), (2, 0, 8 * m)]) {Y : List Nat} (hY : Y.length = m)
    (hy : ElemsAt UsizeAt 8 st'.data.dmem (g 24 + BitVec.ofNat 64 (8 * o)) Y) {g' : Nat → BitVec 64}
    (hg : ∀ j ∈ [20, 21, 40, 41, 42, 24], g' j = g j) :
    Rg rt S σ xs m0 g' st'.data w pre cur A' (R.take o ++ Y ++ R.drop (o + m)) := by
  obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA hA0 hAd hm hw hl
  set rest := cur.drop (rlo cur.length w + rln cur.length w)
  have hto : (R.take o).length = o := by simp; omega
  have e0 : g 24 + BitVec.ofNat 64 (8 * o) = off (reg m0 .rdi) (8 * (pre ++ A' ++ R.take o).length) := by
    rw [h.addr]; simp only [List.length_append, hto]; congr 1; ring
  have hsplit : pre ++ A' ++ R ++ rest = (pre ++ A' ++ R.take o) ++ (R.drop o).take m ++ (R.drop (o + m) ++ rest) := by
    conv_lhs => rw [← List.take_append_drop o R, ← List.take_append_drop m (R.drop o)]
    simp only [List.drop_drop, List.append_assoc]
  have hmem := region_put hpre hS hA hA0 hm hw (Pl := pre ++ A' ++ R.take o) (X := (R.drop o).take m)
    (Q := R.drop (o + m) ++ rest) (by rw [hr2, e0]) (by simp; omega) (by rw [← hsplit]; exact h.mlen)
    (by rw [← hsplit]; exact h.mem) (by rw [← e0]; exact hy) hY
  refine h.next hg (fun _ => hrtf) ((Coarsen.df_leaf hm).trans h.df) (by simp [hY]; omega) ?_
  simpa only [List.append_assoc] using hmem

end


/-! ## Cuts' shapes -/

theorem reg2 {A : Cut2} {g : Nat → BitVec 64} {j m : Nat} (h : A.rs[2]? = some (j, m)) :
    (A.regions g)[2]? = some (g j, m) := by
  rw [Cut.regions_get, h]; rfl

theorem dS {A : Cut2} (h : A.dirty = [(0, 0, F)]) : ∀ q ∈ A.dirty, q = (0, 0, F) := fun q hq => by
  rw [h, List.mem_singleton] at hq; exact hq

section
variable [Kraken.Labels] {xs : List Nat} {m0 : MachineData}

theorem lim0 {A : Cut2} {g : Nat → BitVec 64} (h : limOf A = [(0, 0, F)]) : LimOk 8 F xs m0 A g (limOf A) :=
  fun q hq => by rw [h, List.mem_singleton] at hq; subst hq; exact .inl ⟨rfl, le_rfl⟩

theorem lim2 {A : Cut2} {g : Nat → BitVec 64} {m : Nat} {b : BitVec 64} (h : limOf A = [(0, 0, F), (2, 0, m)])
    (hb : (A.regions g)[2]? = some (b, m)) (hin : InSl 8 xs m0 b m) : LimOk 8 F xs m0 A g (limOf A) :=
  fun q hq => by
    rw [h] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact .inl ⟨rfl, le_rfl⟩
    · exact .inr ⟨b, m, hb, le_rfl, hin⟩


omit [Kraken.Labels] in
/-- A cut with no region beyond the GOT slot. -/
theorem h2_nil {B : Cut2} {g' : Nat → BitVec 64} (hB : B.rs.length = 2) :
    ∀ r b n, 2 ≤ r → (B.regions g')[r]? = some (b, n) → r = 2 ∧ 2 ∈ B.born ∧ 0 < n ∧ InSl 8 xs m0 b n :=
  fun r b n hr hb => by rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb; cases hb

omit [Kraken.Labels] in
/-- A cut with region 2 inside the slice. -/
theorem h2_one {B : Cut2} {g' : Nat → BitVec 64} {j m : Nat} (hr : B.rs[2]? = some (j, m)) (hl : B.rs.length = 3)
    (hb : 2 ∈ B.born) (hm : 0 < m) (hin : InSl 8 xs m0 (g' j) m) :
    ∀ r b n, 2 ≤ r → (B.regions g')[r]? = some (b, n) → r = 2 ∧ 2 ∈ B.born ∧ 0 < n ∧ InSl 8 xs m0 b n :=
  fun r b n hr2 hb' => by
    rcases (by omega : r = 2 ∨ 3 ≤ r) with rfl | h3
    · rw [reg2 hr] at hb'; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb'); exact ⟨rfl, hb, hm, hin⟩
    · rw [Cut.regions_get, List.getElem?_eq_none (by omega)] at hb'; cases hb'

end

section
variable [Host] {B : Cut2} {k : Nat} {g' : Nat → BitVec 64} {d : MachineData}

theorem al_nil (hB : B.aliases = []) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 :=
  fun q hq => by rw [hB] at hq; cases hq

theorem al_one {s : Sym} {o : Int} {j m : Nat} (hB : B.aliases = [(s, 2, o)]) (hr : B.rs[2]? = some (j, m))
    (he : s.eval (B.envAt k g' d) = g' j + BitVec.ofInt 64 o) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g' d) = (B.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hB, List.mem_singleton] at hq
  subst hq
  rw [Env.base_eq (show (B.envAt k g' d).regions[2]? = some (g' j, m) from reg2 hr)]
  exact he

end

/-! ## Values -/

theorem half_eq {n : Nat} (hn : n < 2 ^ 64) : BitVec.ofNat 64 n >>> 1 = BitVec.ofNat 64 (n / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [Coarsen.floor_half, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

theorem sub_eq {a b : Nat} (hab : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv_lhs => rw [← Nat.sub_add_cancel hab, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem mul8 (x : Nat) : BitVec.ofNat 64 x * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * x) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

section
variable [Kraken.Labels] {E : Env}

/-- `8 c`, as the code computes it from a count's low 32 bits. -/
theorem ev_shl3W32 {a : Sym} {c : Nat} (ha : a.eval E = BitVec.ofNat 64 c) (hc : 8 * c < 2 ^ 32) :
    (Sym.bin .shl .W32 a (.lit 3)).eval E = BitVec.ofNat 64 (8 * c) := by
  show BinOp.apply .shl .W32 (a.eval E) (BitVec.ofNat 64 3) = _
  rw [ha]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low, ext, shiftCount, shiftMask, Width.bits, BitVec.toNat_ofNat]
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

end

/-! ## Into a small sort's cut -/

theorem keepS [Kraken.Labels] {σ' js : List (Nat × Sym)} (h : gEq σ' js = true)
    (hs : ∀ j ∈ [20, 21, 40, 41, 42, 24], (j, Sym.var j) ∈ js := by decide) {A : Cut2} {k : Nat} {g : Nat → BitVec 64}
    {d : MachineData} [Host] : ∀ j ∈ [20, 21, 40, 41, 42, 24], gOf σ' (A.envAt k g d) j = g j :=
  fun j hj => gEq_ev h _ j (.var j) (hs j hj)

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- **Into a cut with one region beyond the GOT slot**, `m` bytes at ghost `j` inside the slice, named by `s`. -/
theorem to_s1 (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 8 F k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8))
    (hAl : A.labels = labels0) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i))
    {lim : List (Nat × Nat × Nat)} {p : Nat} (hok : edgeOk2 (σOf B Sy) A B p Sy lim = true)
    (hl : LimOk 8 F xs m0 A g lim) {j m : Nat} {sa : Sym} {o : Int} (hB : B.rs = QsU.rs0 ++ [(j, m)])
    (hBb : B.born = [2]) (hBa : B.aliases = [(sa, 2, o)]) (hBl : B.labels = labels0) (hBd : B.dirty = [(0, 0, F)])
    (hBbd : B.bounds = []) (hm0 : 0 < m) (hin : InSl 8 xs m0 (gOf (σOf B Sy) (A.envAt k g st.data) j) m)
    (he : sa.eval (B.envAt k (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data) =
      gOf (σOf B Sy) (A.envAt k g st.data) j + BitVec.ofInt 64 o)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data)
    (hp : 1 ≤ p := by decide) : AtQ 8 F k S σ xs m0 B P' (gOf (σOf B Sy) (A.envAt k g st.data)) st' := by
  have r2 : B.rs[2]? = some (j, m) := by rw [hB]; rfl
  exact to_c hpre hS hA hA0 hA1 hAl hAd hm hpc hok hl (by rw [hB]; rfl) (by rw [hB]; rfl) hBl hBd
    (by rw [hBb]; decide) hBbd (h2_one r2 (by rw [hB]; rfl) (by rw [hBb]; simp) hm0 hin) (al_one hBa r2 he) hP hp

/-- **Into a cut with region 2 the region's first `m` bytes** (`scut i m` with `m > 0`). -/
theorem to_sc (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 8 F k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8))
    (hAl : A.labels = labels0) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i))
    {lim : List (Nat × Nat × Nat)} {p : Nat} (hok : edgeOk2 (σOf B Sy) A B p Sy lim = true)
    (hl : LimOk 8 F xs m0 A g lim) {m : Nat} (hB : B.rs = QsU.rs0 ++ [(24, m)]) (hBb : B.born = [2])
    (hBa : B.aliases = [(.var 24, 2, 0)]) (hBl : B.labels = labels0) (hBd : B.dirty = [(0, 0, F)])
    (hBbd : B.bounds = []) (hm0 : 0 < m) (hin : InSl 8 xs m0 (gOf (σOf B Sy) (A.envAt k g st.data) 24) m)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data)
    (hp : 1 ≤ p := by decide) : AtQ 8 F k S σ xs m0 B P' (gOf (σOf B Sy) (A.envAt k g st.data)) st' :=
  to_s1 hpre hS hA hA0 hA1 hAl hAd hm hpc hok hl hB hBb hBa hBl hBd hBbd hm0 hin
    (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl) hP hp

/-- **Into a cut with no region beyond the GOT slot** (`scut i 0`). -/
theorem to_sn (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 8 F k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8))
    (hAl : A.labels = labels0) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i))
    {lim : List (Nat × Nat × Nat)} {p : Nat} (hok : edgeOk2 (σOf B Sy) A B p Sy lim = true)
    (hl : LimOk 8 F xs m0 A g lim) (hB : B.rs = QsU.rs0) (hBa : B.aliases = []) (hBl : B.labels = labels0)
    (hBd : B.dirty = [(0, 0, F)]) (hBb : B.born = []) (hBbd : B.bounds = [])
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data)
    (hp : 1 ≤ p := by decide) : AtQ 8 F k S σ xs m0 B P' (gOf (σOf B Sy) (A.envAt k g st.data)) st' :=
  to_c hpre hS hA hA0 hA1 hAl hAd hm hpc hok hl (by rw [hB]; rfl) (by rw [hB]; rfl) hBl hBd
    (by rw [hBb]; decide) hBbd (h2_nil (by rw [hB]; rfl)) (al_nil hBa) hP hp

end

/-! ## The networks' values -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {d : MachineData} {w : Bool} {pre cur A R : List Nat}

/-- The region's first `n` words, as a network's inputs. -/
theorem inW_vals (h : Rg rt S σ xs m0 g d w pre cur A R) {E : Env} {m n : Nat}
    (hr2 : E.regions[2]? = some (g 24, m)) (hmem : E.mem0 = d.dmem) (hn : n ≤ R.length) :
    (inW n).map (fun a => (a.eval E).toNat) = R.take n := by
  refine List.ext_getElem (by simp [inW]; omega) fun i h1 h2 => ?_
  simp only [inW, List.getElem_map, List.getElem_range, List.getElem_take]
  have hi : i < R.length := by simp [inW] at h1; omega
  have hu := h.elem hi
  rw [← hmem] at hu
  rw [show (Sym.load 2 (8 * i) 8).eval E = E.load 2 (8 * i) 8 from rfl, Coarsen.load_usize hr2 hu,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

omit [Kraken.Labels] in
theorem run_one (net : List (List MM)) (h : 0 < net.length) (v : List Nat) :
    run (net.take 1) v = net[0].map (·.eval v) := run_take_succ h v

/-- **A stage's values** at the next cut, the stage after the stages `j + 1` done. -/
theorem net_next {σ' : List (Nat × Sym)} {net : List (List MM)} {n j : Nat} {s : List Nat} {E : Env}
    (hj : j + 1 < net.length) (hlen : net[j + 1].length = n) (hok : netOk σ' (vals n) net[j + 1] = true)
    (hQ : NetAt net n j s E.vars) : NetAt net n (j + 1) s (gOf σ' E) := by
  refine ⟨hQ.1, ?_⟩
  have := netOk_gv hok E
  rw [hlen, vals_map, hQ.2] at this
  rw [this, run_take_succ hj]

/-- **The first stage's values**, over the region's first `n` words. -/
theorem net_first (hR : Rg rt S σ xs m0 g d w pre cur A R) {σ' : List (Nat × Sym)} {net : List (List MM)} {n m : Nat}
    {E : Env} (hr2 : E.regions[2]? = some (g 24, m)) (hmem : E.mem0 = d.dmem) (hn : n ≤ R.length)
    (h0 : 0 < net.length) (hlen : net[0].length = n) (hok : netOk σ' (inW n) net[0] = true) :
    NetAt net n 0 R (gOf σ' E) := by
  refine ⟨hn, ?_⟩
  have := netOk_gv hok E
  rw [hlen, inW_vals hR hr2 hmem hn] at this
  rw [this, run_one net h0]

end

/-! ## The presort's steps -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st st' : MachineState} {w : Bool}

/-- **A network's leaf into its next cut**, the frame alone written: the region as it was, `Q'` its values. -/
theorem stage_leaf (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2} {Q Q' : List Nat → (Nat → BitVec 64) → Prop}
    (hA : AtQ 8 F k S σ xs m0 A (PRg rt S σ xs m0 w Q) g st) (hA0 : A.rs[0]? = some (17, F + 8))
    (hA1 : A.rs[1]? = some (18, 8)) (hAl : A.labels = labels0) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {n : Nat}
    (hn0 : 0 < n) (hrA : A.rs[2]? = some (24, 8 * n)) (hlA : limOf A = [(0, 0, F), (2, 0, 8 * n)]) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) {B : Cut2} (hpc : st'.pc = Host.addrOf (k + B.i))
    (hok : edgeOk2 (σOf B Sy) A B 3 Sy (limOf A) = true) (hww : writesWithin Sy [(0, 0, F)] = true)
    (hk : gEq (σOf B Sy) kR = true) (hB : B.rs = QsU.rs0 ++ [(24, 8 * n)]) (hBb : B.born = [2])
    (hBa : B.aliases = [(.var 24, 2, 0)]) (hBl : B.labels = labels0) (hBd : B.dirty = [(0, 0, F)])
    (hBbd : B.bounds = []) (hn : ∀ s g, Q s g → n ≤ s.length)
    (hQ : ∀ pre cur A', Rg rt S σ xs m0 g st.data w pre cur A' (src cur w) → Q (src cur w) g →
      Q' (src cur w) (gOf (σOf B Sy) (A.envAt k g st.data))) :
    AtQ 8 F k S σ xs m0 B (PRg rt S σ xs m0 w Q') (gOf (σOf B Sy) (A.envAt k g st.data)) st' := by
  obtain ⟨pre, cur, A', hR, g25, hq⟩ := hA.p
  have hn' := hn _ _ hq
  have hin : InSl 8 xs m0 (g 24) (8 * n) := by
    have := hR.inSl (o := 0) (m := n) (by rw [hR.rlen, ← src_length hR.w18]; omega)
    rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
  have hl : LimOk 8 F xs m0 A g (limOf A) := lim2 hlA (reg2 hrA) hin
  have keep := keepS hk (by decide) (A := A) (k := k) (g := g) (d := st.data)
  have hR' := hR.leaf0 hpre hS hA hA0 hAd hm hww keep
  refine to_sc hpre hS hA hA0 hA1 hAl hAd hm hpc hok hl hB hBb hBa hBl hBd hBbd (by omega) ?_
    ⟨pre, cur, A', hR', ?_, hQ _ _ _ hR hq⟩
  · rw [keep 24 (by simp)]; exact hin
  · rw [gEq_ev hk _ 25 (.var 25) (by decide)]; exact g25

/-- **A network's last leaf**: its stores the network's output over the region's first `n`, a sorted permutation of
them: the presorted count `n`. -/
theorem store_leaf (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {A : Cut2} {net : List (List MM)} {n j : Nat}
    (hA : AtQ 8 F k S σ xs m0 A (PRg rt S σ xs m0 w (NetAt net n j)) g st) (hA0 : A.rs[0]? = some (17, F + 8))
    (hA1 : A.rs[1]? = some (18, 8)) (hAl : A.labels = labels0) (hAd : ∀ q ∈ A.dirty, q = (0, 0, F))
    (hn0 : 0 < n) (hrA : A.rs[2]? = some (24, 8 * n)) (hlA : limOf A = [(0, 0, F), (2, 0, 8 * n)])
    (hnet : net.length = j + 2) (hlen : net[j + 1].length = n) (h01 : Net.ok01 net n = true) {Sy : SState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + n9.i))
    (hok : edgeOk2 (σOf n9 Sy) A n9 2 Sy (limOf A) = true) (hout : outOk Sy net[j + 1] = true)
    (hk : gEq (σOf n9 Sy) (kR ++ [(39, .lit n)]) = true) (hn64 : n < 2 ^ 64) :
    AtQ 8 F k S σ xs m0 n9 (PN9 rt S σ xs m0 w) (gOf (σOf n9 Sy) (A.envAt k g st.data)) st' := by
  obtain ⟨pre, cur, A', hR, g25, hq⟩ := hA.p
  set E := A.envAt k g st.data with hE
  have hsl : (src cur w).length = rln cur.length w := src_length hR.w18
  have hn' := hq.1
  have hin : InSl 8 xs m0 (g 24) (8 * n) := by
    have := hR.inSl (o := 0) (m := n) (by rw [hR.rlen, ← hsl]; omega)
    rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
  have r2 : E.regions[2]? = some (g 24, 8 * n) := reg2 hrA
  have hl : LimOk 8 F xs m0 A g (limOf A) := lim2 hlA (reg2 hrA) hin
  have hj : j + 1 < net.length := by omega
  -- the output
  set Y := net[j + 1].map (·.eval (gv g n)) with hY
  have hYl : Y.length = n := by rw [hY, List.length_map, hlen]
  have hrun : Y = run net ((src cur w).take n) := by
    conv_rhs => rw [← List.take_of_length_le (show net.length ≤ j + 1 + 1 by omega)]
    rw [run_take_succ hj, ← hq.2]
  have hy : ElemsAt UsizeAt 8 st'.data.dmem (g 24 + BitVec.ofNat 64 (8 * 0)) Y := by
    intro i hi
    rw [hYl] at hi
    obtain ⟨v, hv, hf⟩ := outOk_get hout (i := i) (by omega)
    have hu := usize_write hm.mem r2 (o := 8 * i) (by omega) hf
    rw [isMM_eval _ _ _ hv, vals_map, show E.vars = g from rfl] at hu
    rw [off, addr_add, Nat.mul_zero, Nat.zero_add]
    simpa [hY, hlen] using hu
  have keep := keepS hk (by simp [kR, kS]) (A := A) (k := k) (g := g) (d := st.data)
  have hw : writesWithin Sy [(0, 0, F), (2, 0, 8 * n)] = true := by rw [← hlA]; exact ww_of_edgeOk2 hok
  have hR' := hR.leafW hpre hS hA hA0 hAd hm (o := 0) (m := n) hw (by rw [hR.rlen, ← hsl]; omega)
    (by rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; exact r2)
    (by rw [hlA] at hl; exact hl) hYl hy keep
  simp only [List.take_zero, List.nil_append, Nat.zero_add] at hR'
  obtain ⟨hsort, hperm⟩ := run_sorted_perm h01 (v := (src cur w).take n) (by simp; omega)
  rw [← hrun] at hsort hperm
  refine to_sn hpre hS hA hA0 hA1 hAl hAd hm hpc hok hl rfl rfl rfl rfl rfl rfl
    ⟨pre, cur, A', Y ++ (src cur w).drop n, n, hR', ?_, ?_, by omega, by omega, ?_⟩
  · rw [gEq_ev hk _ 25 (.var 25) (by simp [kR, kS])]; exact g25
  · exact gEq_ev hk _ 39 (.lit n) (by simp)
  · refine ⟨by simp [hYl]; omega, List.drop_left' hYl, ?_, ?_⟩
    · rw [List.take_left' hYl]; exact hperm
    · rw [List.take_left' hYl]; exact hsort

end

/-! ## The small sort's start -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}

/-- **The small sort's start**: below `2` elements to the return, else the first region's start. -/
theorem sm_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtQ 8 F k S σ xs m0 sm (PSm rt S σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ 0 g st.data)) st := by
  obtain ⟨hdf, h33, σc, pre, cur, hrt, hv, hperm, hdone, e20, e21⟩ := hA.p
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hlb := len_bound hpre
  have hn : cur.length < 33 := by
    rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h33; exact h33
  have r21 : (sm.envAt k g st.data).vars 21 = BitVec.ofNat 64 cur.length := e21
  have hl0 : ∀ q ∈ limOf sm, q.1 = 0 ∧ q.2.2 ≤ F := fun q hq => by
    rw [show limOf sm = [(0, 0, F)] by decide, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩
  have hl := lim0 (A := sm) (g := g) (xs := xs) (m0 := m0) (by decide)
  have hlen' : (pre ++ cur).length = xs.length := by simpa using hlen
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wSm ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below `2`: the return
    have c1 := hc.1
    dsimp only at c1
    rw [ev_ultN (by rw [ev_var]; exact r21) rfl (by omega) (by decide), decide_eq_true_eq] at c1
    have hw := ww_of_edgeOk2 okSmCr
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA cut_rs0 cut_dirty' hm hw hl
    have hv' := leaf_keep usizeAt_local hpre hS hA cut_rs0 hm hw hl0 hlen' hv
    exact .done _ (.inl (.inl ⟨_, to_c (B := cr) hpre hS hA cut_rs0 rfl rfl cut_dirty' hm hpc okSmCr hl rfl rfl rfl rfl
      (by decide) rfl (h2_nil rfl) (al_nil rfl)
      ⟨(Coarsen.df_leaf hm).trans hdf, σc, pre, cur, cur, hrtf hrt, hv', hperm, hdone, .refl _,
        pairwise_short (by omega)⟩⟩))
  · -- the first region's start
    have c1 := hc.1
    dsimp only at c1
    rw [ev_ultN (by rw [ev_var]; exact r21) rfl (by omega) (by decide), decide_eq_false_iff_not] at c1
    have hw := ww_of_edgeOk2 okSmN6
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA cut_rs0 cut_dirty' hm hw hl
    have hv' := leaf_keep usizeAt_local hpre hS hA cut_rs0 hm hw hl0 hlen' hv
    set E := sm.envAt k g st.data with hE
    set g' := gOf (σOf n6 wSm.S1) E with hg'
    have v21 : (Sym.var 21).eval E = BitVec.ofNat 64 cur.length := r21
    have vh : (Sym.bin .shr .W64 (.var 21) (.lit 1)).eval E = BitVec.ofNat 64 (cur.length / 2) := by
      rw [ev_shr1, v21, half_eq (by omega)]
    have g20 : g' 20 = off (reg m0 .rdi) (8 * pre.length) := (gEq_ev gSmN6 E 20 (.var 20)).trans e20
    have g21 : g' 21 = BitVec.ofNat 64 cur.length := (gEq_ev gSmN6 E 21 (.var 21)).trans e21
    have g40 : g' 40 = BitVec.ofNat 64 (cur.length / 2) := (gEq_ev gSmN6 E 40 _).trans vh
    have g41 : g' 41 = off (reg m0 .rdi) (8 * (pre.length + cur.length / 2)) := by
      rw [hg', gEq_ev gSmN6 E 41 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.bin .shr .W64 (.var 21) (.lit 1)) (.lit
          8))),
        ev_add, ev_mul, vh, show (Sym.var 20).eval E = g 20 from rfl, e20,
        show (Sym.lit 8).eval E = BitVec.ofNat 64 8 from rfl, mul8, off_add, Nat.mul_add]
    have g24 : g' 24 = off (reg m0 .rdi) (8 * pre.length) := (gEq_ev gSmN6 E 24 (.var 20)).trans e20
    have g25 : g' 25 = BitVec.ofNat 64 (rln cur.length false) := by
      rw [hg', gEq_ev gSmN6 E 25 (.ite (.cmp .ult .W64 (.var 21) (.lit 18)) (.var 21) (.bin .shr .W64 (.var 21) (.lit
          1)))]
      show (if (SBool.cmp .ult .W64 (.var 21) (.lit 18)).eval E then _ else _) = _
      rw [ev_ultN v21 rfl (by omega) (by decide), vh, v21]
      unfold rln
      by_cases h18 : cur.length < 18 <;> simp [h18]
    have g42 : g' 42 = BitVec.ofNat 64 (cur.length - cur.length / 2) := by
      rw [hg', gEq_ev gSmN6 E 42 (.bin .sub .W64 (.var 21) (.bin .shr .W64 (.var 21) (.lit 1))), ev_sub, v21, vh,
          sub_eq (by omega)]
    have hrln : rln cur.length false ≤ cur.length := by simp only [rln, Bool.false_eq_true, ↓reduceIte]; split <;> omega
    have hsrc : src cur false = cur.take (rln cur.length false) := by simp [src, rlo]
    have hmem : ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi)
        (pre ++ [] ++ src cur false ++ cur.drop (rlo cur.length false + rln cur.length false)) := by
      rw [hsrc, show rlo cur.length false = 0 from rfl, Nat.zero_add, List.append_nil, List.append_assoc,
        List.take_append_drop]
      exact hv'
    have hR : Rg rt S σ xs m0 g' st'.data false pre cur [] (src cur false) :=
      { now := ⟨σc, hrtf hrt⟩, df := (Coarsen.df_leaf hm).trans hdf, perm := hperm, done := hdone, n2 := by omega,
        n32 := by omega, w18 := fun h => (by cases h), left := fun h => (by cases h), leftN := fun _ => rfl,
        rlen := src_length (fun h => (by cases h)), mem := hmem, v := g20, n := g21, h40 := g40, h41 := g41, h42 := g42,
        base := by rw [g24, show rlo cur.length false = 0 from rfl, Nat.add_zero] }
    refine .done _ (Next.to false 0 (by decide) (to_c (B := n6) hpre hS hA cut_rs0 rfl rfl cut_dirty' hm hpc okSmN6 hl
        rfl rfl
      rfl rfl (by decide) rfl (h2_nil rfl) (al_nil rfl) ⟨pre, cur, [], hR, g25, trivial⟩) ?_)
    unfold μ; simp [rk, inner]

end


/-! ## The presort's cuts -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState} {w : Bool}

/-- **A region's presort**: from `13` elements `sort13_optimal`, from `9` `sort9_optimal`, else its first element. -/
theorem n6_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 n6 (factK rt S σ xs m0 w 0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 0) g st.data)) st := by
  obtain ⟨pre, cur, A', hR, g25, -⟩ := hA.p
  have hsl : (src cur w).length = rln cur.length w := src_length hR.w18
  have h2 : 2 ≤ rln cur.length w := by
    have := hR.n2; have := hR.w18; unfold rln; split
    · omega
    · cases w <;> simp_all <;> omega
  have hlb := len_bound hpre
  have hlen := hR.len
  have r25 : (n6.envAt k g st.data).vars 25 = BitVec.ofNat 64 (rln cur.length w) := g25
  have hl := lim0 (A := n6) (g := g) (xs := xs) (m0 := m0) rfl
  have hw : ∀ {Sy : SState} {B : Cut2}, edgeOk2 (σOf B Sy) n6 B 2 Sy (limOf n6) = true →
      writesWithin Sy [(0, 0, F)] = true := fun h => ww_of_edgeOk2 h
  have hrl : rln cur.length w ≤ 32 := by have := rlo_rln (n := cur.length) hR.w18; have := hR.n32; omega
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wN6 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- to the presorted count `1`
    have keep := keepS gN6N9 (A := n6) (k := k) (g := g) (d := st.data)
    have hR' := hR.leaf0 hpre hS hA rfl (dS rfl) hm (hw okN6N9) keep
    refine .done _ (Next.to w 9 (by decide) (to_sn (B := n9) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okN6N9 hl rfl rfl
      rfl rfl rfl rfl ⟨pre, cur, A', src cur w, 1, hR', ?_, gEq_ev gN6N9 _ 39 (.lit 1), le_rfl, by omega, ins_one⟩)
      (μ_rk (by decide) (by decide) _ _ _))
    rw [gEq_ev gN6N9 _ 25 (.var 25)]; exact g25
  · -- `sort9_optimal`
    have c1 := hc.1
    dsimp only at c1
    rw [ev_le (by rw [ev_var]; exact r25) (by omega) (by decide), decide_eq_false_iff_not] at c1
    have keep := keepS gN6S9 (A := n6) (k := k) (g := g) (d := st.data)
    have hR' := hR.leaf0 hpre hS hA rfl (dS rfl) hm (hw okN6S9) keep
    have hin := hR'.inSl (o := 0) (m := 9) (by rw [hR'.rlen]; omega)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at hin
    refine .done _ (Next.to w 5 (by decide) (to_sc (B := s9) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okN6S9 hl rfl rfl
        rfl
      rfl rfl rfl (by decide) hin ⟨pre, cur, A', hR', ?_, by omega⟩) (μ_rk (by decide) (by decide) _ _ _))
    rw [gEq_ev gN6S9 _ 25 (.var 25)]; exact g25
  · -- `sort13_optimal`
    have c1 := hc.1
    dsimp only at c1
    rw [ev_le (by rw [ev_var]; exact r25) (by omega) (by decide), decide_eq_false_iff_not] at c1
    have keep := keepS gN6S13 (A := n6) (k := k) (g := g) (d := st.data)
    have hR' := hR.leaf0 hpre hS hA rfl (dS rfl) hm (hw okN6S13) keep
    have hin := hR'.inSl (o := 0) (m := 13) (by rw [hR'.rlen]; omega)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at hin
    refine .done _ (Next.to w 1 (by decide) (to_sc (B := s13) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okN6S13 hl rfl rfl
      rfl rfl rfl rfl (by decide) hin ⟨pre, cur, A', hR', ?_, by omega⟩) (μ_rk (by decide) (by decide) _ _ _))
    rw [gEq_ev gN6S13 _ 25 (.var 25)]; exact g25

/-- **`sort13_optimal`'s start**: its first stage. -/
theorem s13_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 s13 (factK rt S σ xs m0 w 1) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 1) g st.data)) st :=
  At2.walk hp hA (cuts := cutsN) (jt := jt) wS13 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ =>
    .done _ (Next.to w 2 (by decide) (stage_leaf (B := c13 0) (n := 13) hpre hS hA rfl rfl rfl (dS rfl) (by decide)
      rfl rfl hm hpc okS13C wwS13 gS13C rfl rfl rfl rfl rfl rfl (fun _ _ h => h)
      fun _ _ _ hR hq => net_first hR (reg2 rfl) rfl hq (by decide) rfl netS13) (μ_rk (by decide) (by decide) _ _ _)),
    trivial⟩

/-- **`sort13_optimal`'s second stage.** -/
theorem c13a_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 (c13 0) (factK rt S σ xs m0 w 2) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 2) g st.data)) st :=
  At2.walk hp hA (cuts := cutsN) (jt := jt) wC13a ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ =>
    .done _ (Next.to w 3 (by decide) (stage_leaf (B := c13 1) (n := 13) hpre hS hA rfl rfl rfl (dS rfl) (by decide)
      rfl rfl hm hpc okC13ab wwC13a gC13ab rfl rfl rfl rfl rfl rfl (fun _ _ h => h.1)
      fun _ _ _ _ hq => net_next (j := 0) (by decide) rfl netC13a hq) (μ_rk (by decide) (by decide) _ _ _)),
    trivial⟩

/-- **`sort13_optimal`'s third stage.** -/
theorem c13b_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 (c13 1) (factK rt S σ xs m0 w 3) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 3) g st.data)) st :=
  At2.walk hp hA (cuts := cutsN) (jt := jt) wC13b ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ =>
    .done _ (Next.to w 4 (by decide) (stage_leaf (B := c13 2) (n := 13) hpre hS hA rfl rfl rfl (dS rfl) (by decide)
      rfl rfl hm hpc okC13bc wwC13b gC13bc rfl rfl rfl rfl rfl rfl (fun _ _ h => h.1)
      fun _ _ _ _ hq => net_next (j := 1) (by decide) rfl netC13b hq) (μ_rk (by decide) (by decide) _ _ _)),
    trivial⟩

/-- **`sort13_optimal`'s stores**: the region's first `13` sorted. -/
theorem c13c_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 (c13 2) (factK rt S σ xs m0 w 4) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 4) g st.data)) st :=
  At2.walk hp hA (cuts := cutsN) (jt := jt) wC13c ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ =>
    .done _ (Next.to w 9 (by decide) (store_leaf (j := 2) hpre hS hA rfl rfl rfl (dS rfl) (by decide) rfl rfl rfl rfl
      net13_ok hm hpc okC13N9 outC13c gC13N9 (by decide)) (μ_rk (by decide) (by decide) _ _ _)),
    trivial⟩

/-- **`sort9_optimal`'s start.** -/
theorem s9_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 s9 (factK rt S σ xs m0 w 5) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 5) g st.data)) st :=
  At2.walk hp hA (cuts := cutsN) (jt := jt) wS9 ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ =>
    .done _ (Next.to w 6 (by decide) (stage_leaf (B := c9 0) (n := 9) hpre hS hA rfl rfl rfl (dS rfl) (by decide)
      rfl rfl hm hpc okS9C wwS9 gS9C rfl rfl rfl rfl rfl rfl (fun _ _ h => h)
      fun _ _ _ hR hq => net_first hR (reg2 rfl) rfl hq (by decide) rfl netS9) (μ_rk (by decide) (by decide) _ _ _)),
    trivial⟩

/-- **`sort9_optimal`'s second stage.** -/
theorem c9a_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 (c9 0) (factK rt S σ xs m0 w 6) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 6) g st.data)) st :=
  At2.walk hp hA (cuts := cutsN) (jt := jt) wC9a ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ =>
    .done _ (Next.to w 7 (by decide) (stage_leaf (B := c9 1) (n := 9) hpre hS hA rfl rfl rfl (dS rfl) (by decide)
      rfl rfl hm hpc okC9ab wwC9a gC9ab rfl rfl rfl rfl rfl rfl (fun _ _ h => h.1)
      fun _ _ _ _ hq => net_next (j := 0) (by decide) rfl netC9a hq) (μ_rk (by decide) (by decide) _ _ _)),
    trivial⟩

/-- **`sort9_optimal`'s third stage.** -/
theorem c9b_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 (c9 1) (factK rt S σ xs m0 w 7) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 7) g st.data)) st :=
  At2.walk hp hA (cuts := cutsN) (jt := jt) wC9b ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ =>
    .done _ (Next.to w 8 (by decide) (stage_leaf (B := c9 2) (n := 9) hpre hS hA rfl rfl rfl (dS rfl) (by decide)
      rfl rfl hm hpc okC9bc wwC9b gC9bc rfl rfl rfl rfl rfl rfl (fun _ _ h => h.1)
      fun _ _ _ _ hq => net_next (j := 1) (by decide) rfl netC9b hq) (μ_rk (by decide) (by decide) _ _ _)),
    trivial⟩

/-- **`sort9_optimal`'s stores**: the region's first `9` sorted. -/
theorem c9c_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 (c9 2) (factK rt S σ xs m0 w 8) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 8) g st.data)) st :=
  At2.walk hp hA (cuts := cutsN) (jt := jt) wC9c ⟨trivial, trivial⟩ ⟨fun _ ⟨hm, _, hpc⟩ =>
    .done _ (Next.to w 9 (by decide) (store_leaf (j := 2) hpre hS hA rfl rfl rfl (dS rfl) (by decide) rfl rfl rfl rfl
      net9_ok hm hpc okC9N9 outC9c gC9N9 (by decide)) (μ_rk (by decide) (by decide) _ _ _)),
    trivial⟩

end

end

end ProverAsm.Bus.X64.Sort.QsU.Small
