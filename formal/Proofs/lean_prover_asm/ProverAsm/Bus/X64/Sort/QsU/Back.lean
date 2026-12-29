module

public import ProverAsm.Bus.X64.Sort.QsU.Start
public import ProverAsm.Bus.X64.Sort.Qs.Rec
public import ProverAsm.Bus.X64.Sort.Qs.Tails

/-!
# `quicksort<usize>`: the pivot's swap back, the call on the left part, the entry

`bk_after`: the pivot swapped to the count, the slice `pre ++ L ++ p :: R` (`pivot_split`). `into_sm`, `into_lp`: a
leaf into the small sort or the loop's head. `bkE_step`: after the equal partition, its left part and the pivot done,
the small sort or the loop on the right part. `bkL_step`: after the other, the call of `quicksort` on the left part
(`rec_pre`, `rec_mem`), back at `rc`; `rc_step`: the small sort or the loop on the right part, the pivot the ancestor.
`entry_step`: the small sort below `33` elements, else the loop's head.
-/

namespace ProverAsm.Bus.X64.Sort.QsU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverX64V3Clmul.Std.UsizeLt4
open QsL (σOf limOf keeps)

set_option Elab.async false

@[expose] public section

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

omit [Kraken.Labels] in
theorem ofNat_sub {a b : Nat} (h : b ≤ a) : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  rw [show a = (a - b) + b by omega, BitVec.ofNat_add, BitVec.add_sub_cancel, Nat.add_sub_cancel]

/-- The right part's length, `n - (k + 1)`. -/
theorem ev_restU {kk n : Nat} (h30 : E.vars 30 = BitVec.ofNat 64 kk) (h21 : E.vars 21 = BitVec.ofNat 64 n)
    (hk : kk < n) : restU.eval E = BitVec.ofNat 64 (n - (kk + 1)) := by
  rw [restU, QsL.ev_sub, ev_add, ev_var, ev_var, ev_lit, h21, h30, ← BitVec.ofNat_add, ofNat_sub (by omega)]

/-- The right part's start, after the pivot. -/
theorem ev_nextU {kk pl : Nat} {v : BitVec 64} (h30 : E.vars 30 = BitVec.ofNat 64 kk)
    (h20 : E.vars 20 = off v (8 * pl)) : nextU.eval E = off v (8 * (pl + kk + 1)) := by
  rw [nextU, ev_add, ev_lit, cntA, add64, ev_add, ev_idx8 (E := E) (a := .var 30) h30, ev_var, h20, off, addr_add,
    off8, off]
  congr 2
  ring

end

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
theorem limOf_bkc (eq z : Bool) :
    limOf (bkc eq z) = [(0, 0, F), (2, 0, 8)] ++ (if z then [] else [(3, 0, 8)]) := by
  cases eq <;> cases z <;> decide

/-- **After the pivot's swap back**: the slice `pre ++ Lp ++ p :: R`, `Lp` the left part (at most the pivot, of the
count's length), `R` the right part (at least it), a permutation of the partitioned `p :: ys`. -/
theorem bk_after (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) {eq z : Bool}
    (hA : AtQ 8 F k S σ xs m0 (bkc eq z) (PBk rt S L σ xs m0 eq z) g st) {Sy : SState}
    (hm : Match ((bkc eq z).envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (limOf (bkc eq z)) = true)
    (hW : swW 2 (rz z) Sy.mem = true) :
    ∃ σc pre p ys Lp R, RtNow 8 rt S σ xs m0 σc st'.data ∧
      ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (pre ++ Lp ++ p :: R) ∧ (pre ++ p :: ys).Perm xs ∧
      Model.Sort.Done Le pre (p :: ys) ∧ AncOk UsizeAt 8 Le m0 (g 23) pre (p :: ys) ∧
      (p :: ys).Perm (Lp ++ p :: R) ∧ (∀ x ∈ Lp, x ≤ p) ∧ (∀ y ∈ R, p ≤ y) ∧
      (eq = true → ∀ y ∈ ys, p ≤ y) ∧ g 20 = off (reg m0 .rdi) (8 * pre.length) ∧
      g 21 = BitVec.ofNat 64 (ys.length + 1) ∧ g 30 = BitVec.ofNat 64 Lp.length ∧ Lim1 L g ∧
      st'.data.df = false ∧ Lp.length + R.length = ys.length ∧
      LimOk 8 F xs m0 (bkc eq z) g (limOf (bkc eq z)) ∧ Kept st.data.dmem st'.data.dmem ∧
      (z = false → g 40 = off (reg m0 .rdi) (8 * (pre.length + Lp.length))) ∧ (z = true ↔ Lp = []) ∧
      RtNow 8 rt S σ xs m0 σc st.data := by
  obtain ⟨σc, pre, p, ys, M, kk, hP, hMp, hsp, hkM, hz, h30, h40⟩ := hA.p
  have hlen := part_len hP
  have hML : M.length = ys.length := hMp.length_eq
  have hlb := len_bound hpre
  have hend := slice_end hpre.1.1
  have e20 := hP.v
  have e40 : z = false → g 40 = off (reg m0 .rdi) (8 * (pre.length + kk)) := fun hzz => by
    rw [h40 hzz, e20, off, off, addr_add, Nat.mul_add]
  have rA : ((bkc eq z).envAt k g st.data).regions[2]? = some (off (reg m0 .rdi) (8 * pre.length), 8) := by
    show ((bkc eq z).regions g)[2]? = _
    rw [bkc_regions, e20]; cases z <;> rfl
  have rB : ((bkc eq z).envAt k g st.data).regions[rz z]? =
      some (off (reg m0 .rdi) (8 * (pre.length + kk)), 8) := by
    show ((bkc eq z).regions g)[rz z]? = _
    rw [bkc_regions]
    cases hzz : z
    · show some (g 40, 8) = _
      rw [e40 hzz]
    · have : kk = 0 := hz.mp hzz
      subst this
      show some (g 20, 8) = _
      rw [e20, Nat.add_zero]
  have hl : LimOk 8 F xs m0 (bkc eq z) g (limOf (bkc eq z)) := fun q hq => by
    rw [limOf_bkc] at hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · exact .inl ⟨rfl, le_rfl⟩
    · exact .inr ⟨_, 8, rA, le_rfl, 8 * pre.length, by omega, rfl⟩
    · cases hzz : z
      · rw [hzz] at hq
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        rw [hzz] at rB
        exact .inr ⟨_, 8, rB, le_rfl, 8 * (pre.length + kk), by omega, rfl⟩
      · rw [hzz] at hq; simp at hq
  have hli : ∀ q ∈ limOf (bkc eq z), (q.1 = 0 ∧ q.2.2 ≤ F) ∨ ((q.1 = 2 ∨ q.1 = rz z) ∧ q.2.2 ≤ 8) := by
    cases eq <;> cases z <;> decide
  obtain ⟨-, hk, hrtf⟩ := leaf_so hpre hS hA (bkc_rs0 eq z) (bkc_dirty' eq z) hm hw hl
  have hmem := swap_mem hpre hS hA (bkc_rs0 eq z) hP.mem (cur := p :: M) (by simp; omega) (i := kk)
    (by simp; omega) rA rB hm hw hli hW
  obtain ⟨hV, he, hq, hnq⟩ := pivot_split (p := p) hkM hsp
  have hVl : (swapL (p :: M) 0 kk).length = M.length + 1 := by rw [swapL_length]; rfl
  have hLl : ((swapL (p :: M) 0 kk).take kk).length = kk := by rw [List.length_take]; omega
  refine ⟨σc, pre, p, ys, _, (swapL (p :: M) 0 kk).drop (kk + 1), hrtf hP.now, ?_, hP.perm, hP.done, hP.anc, ?_,
    fun x hx => ?_, fun y hy => ?_,
    hP.low, e20, hP.n, by rw [hLl]; exact h30, hP.lim, (Coarsen.df_leaf hm).trans hP.df, ?_, hl, hk,
    by rw [hLl]; exact e40, ?_, hP.now⟩
  · rw [List.append_assoc, ← he]; exact hmem
  · rw [← he]; exact (hV.trans (hMp.cons p)).symm
  · have := hq x hx; unfold qOf at this; split at this <;> omega
  · have := hnq y hy; unfold qOf at this; split at this <;> omega
  · rw [hLl, List.length_drop, hVl]; omega
  · rw [hz, ← List.length_eq_zero_iff, hLl]

omit [Host] in
/-- The equal partition's left part, sorted: all at most the pivot, the pivot at most each. -/
theorem eq_sorted {p : Nat} {ys Lp R : List Nat} (hc : (p :: ys).Perm (Lp ++ p :: R)) (hL : ∀ x ∈ Lp, x ≤ p)
    (hlow : ∀ y ∈ ys, p ≤ y) : Lp.Pairwise Le := by
  refine List.pairwise_iff_forall_sublist.2 fun {x y} h => Nat.le_trans (hL x (h.subset (by simp))) ?_
  have hy : y ∈ p :: ys := hc.symm.subset (by simp [h.subset (by simp : y ∈ [x, y])])
  rcases List.mem_cons.1 hy with rfl | hy
  · exact Nat.le_refl _
  · exact hlow y hy

/-! ## Into the small sort and the loop's head -/

/-- **A leaf into the small sort** on `cur`, fewer than `33` elements, after the done `pre`. -/
theorem into_sm (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8)) (hAl : A.labels = labels0)
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + sm.i)) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 (σOf sm Sy) A sm 2 Sy lim = true) (hl : LimOk 8 F xs m0 A g lim) (hdf : st'.data.df = false)
    {σc : RtState} {pre cur : List Nat} (hrt : RtNow 8 rt S σ xs m0 σc st'.data)
    (hv : ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (pre ++ cur)) (hperm : (pre ++ cur).Perm xs)
    (hdone : Model.Sort.Done Le pre cur)
    (e20 : gOf (σOf sm Sy) (A.envAt k g st.data) 20 = off (reg m0 .rdi) (8 * pre.length))
    (e21 : gOf (σOf sm Sy) (A.envAt k g st.data) 21 = BitVec.ofNat 64 cur.length) (h33 : cur.length < 33) :
    AtQ 8 F k S σ xs m0 sm (PSm rt S σ xs m0) (gOf (σOf sm Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf sm Sy) (A.envAt k g st.data)
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval _ = _; rw [QsL.sv_low2 hok (by decide)]; rfl
  have h18 : g' 18 = gotAddr "memcpy" := got_keep hA hA1 hAl hok rfl rfl
  obtain ⟨hreg, hap⟩ := regs_ok (B := sm) (g' := g') (ks := [RK.got]) hpre
    (by show [(g' 17, F + 8), (g' 18, 8)] = _; rw [h18]; rfl) (fun κ hκ => by
      rw [List.mem_singleton] at hκ; subst hκ; trivial)
    (fun r κ h => by rcases r with _ | r <;> simp at h; subst h; simp [sm, cut, RK.born]) (by simp)
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl cut_rs0 rfl h17 hreg hap (fun q hq => nomatch hq)
    (fun q hq => nomatch hq) ⟨hdf, ?_, σc, pre, cur, hrt, hv, hperm, hdone, e20, e21⟩
  show (g' 21).toNat < 33
  rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact h33

/-- **A leaf into the loop's head** by an edge giving `v`, `n`, the limit `l`, the ancestor pivot `a`, the
candidates: `cur` of at least `33` elements after the done `pre`. -/
theorem into_lp (hpre : Pre rt S L σ xs m0) (hS : F ≤ S) (hA : AtQ 8 F k S σ xs m0 A P g st)
    (hA0 : A.rs[0]? = some (17, F + 8)) (hA1 : A.rs[1]? = some (18, 8)) (hAl : A.labels = labels0)
    (hAd : ∀ q ∈ A.dirty, q = (0, 0, F)) {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + lp.i)) {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 (σOf lp Sy) A lp 2 Sy lim = true) (hl : LimOk 8 F xs m0 A g lim) {v n l a : Sym}
    (hσ : σLpU (σOf lp Sy) v n l a = true) (hdf : st'.data.df = false) {σc : RtState} {pre cur : List Nat}
    (hrt : RtNow 8 rt S σ xs m0 σc st'.data) (hv : ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (pre ++ cur))
    (hperm : (pre ++ cur).Perm xs) (hdone : Model.Sort.Done Le pre cur)
    (ev : v.eval (A.envAt k g st.data) = off (reg m0 .rdi) (8 * pre.length))
    (en : n.eval (A.envAt k g st.data) = BitVec.ofNat 64 cur.length)
    (el : ((l.eval (A.envAt k g st.data)).toNat < 2 ^ 32 ∧ (l.eval (A.envAt k g st.data)).toNat ≤ L))
    (ea : AncOk UsizeAt 8 Le m0 (a.eval (A.envAt k g st.data)) pre cur) (h33 : 33 ≤ cur.length) :
    AtQ 8 F k S σ xs m0 lp (PLp UsizeAt 8 Le rt S L σ xs m0) (gOf (σOf lp Sy) (A.envAt k g st.data)) st' := by
  set E0 := A.envAt k g st.data
  set g' := gOf (σOf lp Sy) E0
  simp only [σLpU, Bool.and_eq_true, beq_iff_eq] at hσ
  obtain ⟨⟨⟨⟨⟨t20, t21⟩, t22⟩, t23⟩, t25⟩, t26⟩ := hσ
  have ev' : ∀ {j} {y : Sym}, sv (σOf lp Sy) j = y → g' j = y.eval E0 := fun h => by
    show (sv _ _).eval E0 = _; rw [h]
  have hlb := len_bound hpre
  have hlen : pre.length + cur.length = xs.length := by simpa using hperm.length_eq
  have hN : cur.length < 2 ^ 60 := by omega
  have e20 : g' 20 = off (reg m0 .rdi) (8 * pre.length) := (ev' t20).trans ev
  have e21 : g' 21 = BitVec.ofNat 64 cur.length := (ev' t21).trans en
  have e25 : g' 25 = off (reg m0 .rdi) (8 * (pre.length + 4 * (cur.length / 8))) := by
    rw [ev' t25, ev_vB ev en hN, off, off, addr_add, Nat.mul_add]
  have e26 : g' 26 = off (reg m0 .rdi) (8 * (pre.length + 7 * (cur.length / 8))) := by
    rw [ev' t26, ev_vC ev en hN, off, off, addr_add, Nat.mul_add]
  have h17 : g' 17 = g 17 := by show (sv _ 17).eval _ = _; rw [QsL.sv_low2 hok (by decide)]; rfl
  have h18 : g' 18 = gotAddr "memcpy" := got_keep hA hA1 hAl hok rfl rfl
  obtain ⟨hreg, hap⟩ := lp_regOk (S := S) (σ := σ) hpre hlen h33 h18 e20 e25 e26
  refine to_cut hpre hS hA hA0 hAd hm hpc hok hl cut_rs0 rfl h17 hreg hap (fun q hq => ?_) (fun q hq => nomatch hq)
    ⟨hdf, by show 33 ≤ (g' 21).toNat; rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact h33,
      by show (g' 22).toNat < 2 ^ 32 ∧ (g' 22).toNat ≤ L; rw [ev' t22]; exact el,
      σc, pre, cur, hrt, hv, hperm, hdone, e20, e21, by show AncOk UsizeAt 8 Le m0 (g' 23)
        pre cur; rw [ev' t23]; exact ea⟩
  have v21 : (Sym.var 21).eval (lp.envAt k g' st'.data) = BitVec.ofNat 64 cur.length := e21
  have z0 : BitVec.ofInt 64 0 = 0#64 := rfl
  simp only [lp, cut, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show g' 20 = g' 20 + _; rw [z0, BitVec.add_zero]
  · show vB.eval _ = g' 25 + _
    rw [z0, BitVec.add_zero, vB, ev_vB rfl v21 hN, e25, show (Sym.var 20).eval (lp.envAt k g' st'.data) =
      g' 20 from rfl,
      e20, off, off, addr_add, Nat.mul_add]
  · show vC.eval _ = g' 26 + _
    rw [z0, BitVec.add_zero, vC, ev_vC rfl v21 hN, e26, show (Sym.var 20).eval (lp.envAt k g' st'.data) =
      g' 20 from rfl,
      e20, off, off, addr_add, Nat.mul_add]

/-- Where the loop's next turn goes: the function's end, or the loop's head over fewer than `n` elements. -/
def RNext (k S L : Nat) (rt : Runtime) (σ : RtState) (xs : List Nat) (m0 : MachineData) (n : Nat)
    (st : MachineState) : Prop :=
  DoneP UsizeAt 8 Le rt S σ xs m0 st ∨
    ∃ g', AtQ 8 F k S σ xs m0 lp (PLp UsizeAt 8 Le rt S L σ xs m0) g' st ∧ (g' 21).toNat < n

/-! ## After the equal partition -/

/-- **After the equal partition**: its left part and the pivot done, the small sort or the loop on the right part,
no ancestor pivot. -/
theorem bkE_step (hp : Placed code k) (hpre : Pre rt S L σ xs m0) (hS : F ≤ S)
    (hsm : ∀ g st, AtQ 8 F k S σ xs m0 sm (PSm rt S σ xs m0) g st →
      Eventually (step1 Host.exe) (DoneP UsizeAt 8 Le rt S σ xs m0) st) {z : Bool}
    (hA : AtQ 8 F k S σ xs m0 (bkE z) (PBk rt S L σ xs m0 true z) g st) :
    Eventually (step1 Host.exe) (RNext k S L rt σ xs m0 (g 21).toNat) st := by
  have hA' : AtQ 8 F k S σ xs m0 (bkc true z) (PBk rt S L σ xs m0 true z) g st := hA
  obtain ⟨_σc0, pre0, p0, ys0, M0, kk0, hP0, hMp0, -, hkM0, -, h300, -⟩ := hA.p
  obtain ⟨lv, hw, hall⟩ := wBkE z
  have hlb := len_bound hpre
  have hlen0 := part_len hP0
  set E0 := (bkE z).envAt k g st.data with hE0
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold bkEOk at h
    cases hst : lf.stop with
    | «at» _ => trivial
    | stuck _ => trivial
    | _ => rw [hst] at h; exact absurd h (by simp)
  intro st' ⟨hm, hc, hpc⟩
  have h := List.all_eq_true.mp hall lf hlf
  unfold bkEOk at h
  cases hst : lf.stop with
  | stuck _ =>
    rw [hst] at h
    have := QsL.condB_eval hc h
    rw [cntOut, ev_not, ev_ult, ev_var, ev_var, show E0.vars 30 = g 30 from rfl, show E0.vars 21 = g 21 from rfl, h300,
      hP0.n, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := hMp0.length_eq; omega), Nat.mod_eq_of_lt (by omega)] at this
    have hl0 := hMp0.length_eq
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    omega
  | «at» i =>
    rw [hst] at h hpc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hW, hbr⟩ := h
    have post : writesWithin lf.S (limOf (bkc true z)) = true →
        ∃ σc pre' R, RtNow 8 rt S σ xs m0 σc st'.data ∧
          ElemsAt UsizeAt 8 st'.data.dmem (reg m0 .rdi) (pre' ++ R) ∧ (pre' ++ R).Perm xs ∧
          Model.Sort.Done Le pre' R ∧ nextU.eval E0 = off (reg m0 .rdi) (8 * pre'.length) ∧
          restU.eval E0 = BitVec.ofNat 64 R.length ∧ R.length < (g 21).toNat ∧ Lim L g ∧
          st'.data.df = false ∧ LimOk 8 F xs m0 (bkE z) g (limOf (bkE z)) := by
      intro hw
      obtain ⟨σc, pre, p, ys, Lp, R, hrt, hv, hperm, hdone, -, hcp, hL, hR, hlow, e20, e21, e30, hlim, hdf, hLR,
        hl, -, -, -, -⟩ := bk_after hpre hS hA' hm hw hW
      have hlen : pre.length + (ys.length + 1) = xs.length := by simpa using hperm.length_eq
      obtain hd' := done_join (le := Le) (fun _ _ _ => Nat.le_trans) hdone hcp hL hR (List.Perm.refl Lp)
        (eq_sorted hcp hL (hlow rfl))
      have hp' : (pre ++ Lp ++ [p] ++ R).Perm xs := by
        refine List.Perm.trans ?_ hperm
        rw [List.append_assoc, List.append_assoc, List.singleton_append]
        exact List.Perm.append_left pre hcp.symm
      refine ⟨σc, pre ++ Lp ++ [p], R, hrt, by simpa using hv, hp', hd', ?_, ?_, ?_,
        ⟨hlim.2.1, by have := hlim.2.2; omega⟩, hdf, hl⟩
      · rw [ev_nextU e30 e20]; simp only [List.length_append, List.length_singleton]
      · rw [ev_restU e30 e21 (by omega)]; congr 1; omega
      · rw [e21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    rcases hbr with ⟨⟨⟨hi, h33⟩, hok⟩, hσ⟩ | ⟨⟨⟨hi, h33⟩, hok⟩, hσ⟩
    · obtain ⟨σc, pre', R, hrt, hv, hperm, hdone, enx, ern, hlt, -, hdf, hl⟩ := post (ww_of_edgeOk2 hok)
      have hR : R.length < 33 := by
        have := QsL.condB_eval hc h33
        rw [QsL.ult_lit ern (by omega) (by decide)] at this
        exact of_decide_eq_true this
      simp only [σSm, Bool.and_eq_true, beq_iff_eq] at hσ
      refine hsm _ _ (into_sm hpre hS hA cut_rs0 cut_rs1 (by cases z <;> rfl) (bkc_dirty' true z) hm
        (by rw [hpc, hi]) hok hl hdf hrt hv hperm hdone ?_ ?_ hR) |>.mono fun _ h => .inl h
      · show (sv _ 20).eval E0 = _; rw [hσ.1]; exact enx
      · show (sv _ 21).eval E0 = _; rw [hσ.2]; exact ern
    · obtain ⟨σc, pre', R, hrt, hv, hperm, hdone, enx, ern, hlt, hlim, hdf, hl⟩ := post (ww_of_edgeOk2 hok)
      have hR : 33 ≤ R.length := by
        have := QsL.condB_eval hc h33
        rw [QsL.ult_lit ern (by omega) (by decide)] at this
        have := of_decide_eq_false this
        omega
      refine .done _ (.inr ⟨_, into_lp hpre hS hA cut_rs0 cut_rs1 (by cases z <;> rfl) (bkc_dirty' true z) hm
        (by rw [hpc, hi]) hok hl hσ hdf hrt hv hperm hdone enx ern hlim (.inl rfl) hR, ?_⟩)
      simp only [σLpU, Bool.and_eq_true, beq_iff_eq] at hσ
      show ((sv _ 21).eval E0).toNat < _
      rw [hσ.1.1.1.1.2, ern, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hlt
  | _ => rw [hst] at h; exact absurd h (by simp)

end

end

end ProverAsm.Bus.X64.Sort.QsU
