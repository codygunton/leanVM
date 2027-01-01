module

public import ProverX64V3Clmul.Whir.FoldMsg.Stage.State
public import ProverX64V3Clmul.Whir.AdjacentDots.Run
public import ProverX64V3Clmul.Whir.RoundMsg.Contract
import all ProverX64V3Clmul.Whir.FoldMsg.Stage.State
import all ProverX64V3Clmul.Whir.FoldMsg.Stage.Checks
import all ProverX64V3Clmul.Whir.FoldMsg.Stage.Walks

/-!
# `fold_and_msg_lsb`'s inner closure meets its contract (x86-64)

`sV`, `sP`, `sO`, `blocks`: eight pairs at a time; `sT`, `sS`, `sM`, `pairs`: the last pairs; `half`: one table's fold; `sE`, `sN`, `sX`: the entry, the second table's start, and the
jump to `adjacent_dots`. `stageRun`: **`StageRun`**.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Stage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots (dotsOne DotsAt DotsPre DotsPost dotsRun dotsStack dotsRd dotsWr)
open ProverX64V3Clmul.Whir.Kernels ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums (F192sAt f192Byte limb f192Byte_limb in_of noWrap_sub noH edgeC num_eq nv_lit nv_add nv_mul nv_shl nv_shr nv_ite nv_lt nv_eq nv_not nv_sub nv_and nv_trunc
  pv_add pv_add' pv_zero pv_neg alias_eq)
open ProverAsm.Field.Lanes (red spill tab0 tab1)
open ProverX64V3Clmul.Whir.ChunkWalk (sh2 shN sh2_eval shN_eval)

set_option Elab.async false

variable [Host] {A : StageAt} {F G : ℕ → F192} {r : F192} {m : MachineData} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {h : Bool}

/-- **An edge**: a leaf of the walk from `A'` is at `C`. -/
theorem next (hp : StagePre A F G r m) {A' C : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 824 (cx A m).Out noH A' P g st) (hR : Regs (cx A m) A' g) (hlow : ∀ j < 55, g j = gA A r m j) (hK : Keep (cx A m) st.data) {T : SState}
    (hm : Match (A'.envAt k g st.data) T st1.data) (hpc : st1.pc = Host.addrOf (k + C.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)} {new : List (Sym × Nat × Int)}
    (hok : edgeC σ A' C p T lim dirtyF new = true) (hl : limC 824 A' lim dirtyF = true) (hσ : σ.all (fun p ↦ decide (55 ≤ p.1)) = true)
    (hR' : (∀ j < 55, gOf σ (A'.envAt k g st.data) j = gA A r m j) → Regs (cx A m) C (gOf σ (A'.envAt k g st.data)))
    (hal : ∀ q ∈ new, q.1.eval (C.envAt k (gOf σ (A'.envAt k g st.data)) st1.data) =
      (C.envAt k (gOf σ (A'.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP' : Keep (cx A m) st1.data → (∀ j < 55, gOf σ (A'.envAt k g st.data) j = gA A r m j) →
      SameOutside st.data.dmem st1.data.dmem (fun a ↦ scratch m 920 a ∨ ∃ q ∈ lim, 0 < q.1 ∧ ∃ v n, A'.rs[q.1]? = some (v, n) ∧ InRange (g v) n a) →
        P' (gOf σ (A'.envAt k g st.data)) st1.data) : Eventually tr (AtS k (cx A m) C P') st1 := by
  have hlow' : ∀ j < 55, gOf σ (A'.envAt k g st.data) j = gA A r m j := fun j hj ↦ (gOf_low hσ hj).trans (hlow j hj)
  obtain ⟨h1, h2⟩ := leafX (good hp) hA hR hm (edgeC_low hok).1 hl
  exact .done _ ⟨_, edgeX (good hp) hA hR hm hpc hok hl (hR' hlow') hal (hP' (h1 hK) hlow' h2)⟩

omit [Host] in
/-- No region is written. -/
theorem onlyF {A' : Cut2} {g : Nat → BitVec 64} {d d' : DataMem}
    (hs : SameOutside d d' (fun a ↦ scratch m 920 a ∨ ∃ q ∈ dirtyF, 0 < q.1 ∧ ∃ v n, A'.rs[q.1]? = some (v, n) ∧ InRange (g v) n a)) : SameOutside d d' (scratch m 920) :=
  hs.mono fun a ha ↦ ha.elim id fun ⟨q, hq, h0, _⟩ ↦ by
    rw [show dirtyF = [(0, 0, 824)] from rfl, List.mem_singleton] at hq
    subst hq
    exact absurd h0 (by decide)

omit [Host] in
/-- The outputs' region is. -/
theorem onlyO {A' : Cut2} {n n' : Nat} (h7 : A'.rs[7]? = some (57, n)) {g : Nat → BitVec 64} {d d' : DataMem}
    (hs : SameOutside d d' (fun a ↦ scratch m 920 a ∨ ∃ q ∈ dirtyO n', 0 < q.1 ∧ ∃ v n, A'.rs[q.1]? = some (v, n) ∧ InRange (g v) n a)) :
    SameOutside d d' fun q ↦ scratch m 920 q ∨ InRange (g 57) n q :=
  hs.mono fun a ha ↦ ha.imp_right fun ⟨q, hq, h0, v, n1, hv, ha⟩ ↦ by
    simp only [dirtyO, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact absurd h0 (by decide)
    · rw [h7] at hv; cases hv; exact ha

omit [Host] in
/-- Ghosts from `100` or `200` on are from `55` on. -/
theorem lowall {σ : List (Nat × Sym)} {n : Nat} (h : σ.all (fun p ↦ decide (n ≤ p.1)) = true) (hn : 55 ≤ n := by decide) : σ.all (fun p ↦ decide (55 ≤ p.1)) = true :=
  List.all_eq_true.mpr fun p hp ↦ decide_eq_true (Nat.le_trans hn (of_decide_eq_true (List.all_eq_true.mp h p hp)))

omit [Host] in
/-- A number below `2 ^ 59` is its low 59 bits. -/
theorem bzhi59 {a : Nat} (ha : a < 2 ^ 59) : BinOp.apply .bzhi .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 59) = BitVec.ofNat 64 a := by
  have h2 : a < 2 ^ 64 := Nat.lt_trans ha (by decide)
  have hm : (low .W8 (BitVec.ofNat 64 59)).toNat = 59 := by decide
  simp only [BinOp.apply, low_W64, ext_W64] at hm ⊢
  rw [hm]
  apply BitVec.eq_of_toNat_eq
  simp only [Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt ha]

/-! ## The counts -/

section counts
variable {env : Env}

/-- What the code computes from the lengths. -/
theorem lens (hp : StagePre A F G r m) (hl : ∀ j < 55, env.vars j = gA A r m j) : lenS.eval env = BitVec.ofNat 64 (2 * A.k) ∧ halfS.eval env = BitVec.ofNat 64 (A.k / 8) ∧
    (∀ h, (blocksS h).eval env = BitVec.ofNat 64 (A.k / 8)) ∧ (∀ h, (low7 h).eval env = BitVec.ofNat 64 (A.k % 8)) ∧ (Sym.var 2).eval env = BitVec.ofNat 64 A.k ∧
      (Sym.var 9).eval env = BitVec.ofNat 64 A.k ∧ (Sym.var 33).eval env = BitVec.ofNat 64 A.s ∧ (Sym.var 34).eval env = BitVec.ofNat 64 (A.s + 2 * A.k) ∧
        (Sym.var 32).eval env = BitVec.ofNat 64 A.N := by
  have hn := nums hp
  have hle := hp.le
  have v2 : (Sym.var 2).eval env = BitVec.ofNat 64 A.k := (hl 2 (by decide)).trans ((gA_fixed.regs .rcx).trans hp.rcx)
  have v9 : (Sym.var 9).eval env = BitVec.ofNat 64 A.k := (hl 9 (by decide)).trans ((gA_fixed.regs .r9).trans hp.r9)
  have v33 : (Sym.var 33).eval env = BitVec.ofNat 64 A.s := hl 33 (by decide)
  have v34 : (Sym.var 34).eval env = BitVec.ofNat 64 (A.s + 2 * A.k) := hl 34 (by decide)
  have l : lenS.eval env = BitVec.ofNat 64 (2 * A.k) := (nv_sub v34 v33 (Nat.le_add_right _ _)).trans (num_eq (Nat.add_sub_cancel_left _ _))
  have v : ∀ h : Bool, (Sym.var (if h then 9 else 2)).eval env = BitVec.ofNat 64 A.k := fun h ↦ by cases h <;> [exact v2; exact v9]
  refine ⟨l, (nv_shr l (by omega) (n := 4) (by decide)).trans (num_eq (by omega)), fun h ↦ nv_shr (v h) (by omega) (n := 3) (by decide), fun h ↦ ?_, v2, v9, v33, v34, hl 32 (by decide)⟩
  have e : (Sym.un .trunc .W32 (if h then .var 9 else .var 2)).eval env = BitVec.ofNat 64 (A.k % 2 ^ 32) := nv_trunc (by cases h <;> [exact v2; exact v9])
  refine (nv_and (w := .W32) (m := 7) e (by decide) (by decide)).trans (num_eq ?_)
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem min_ev (hp : StagePre A F G r m) (hl : ∀ j < 55, env.vars j = gA A r m j) (h : Bool) : (minS h).eval env = BitVec.ofNat 64 (A.k / 8) ∧
    (endS h).eval env = BitVec.ofNat 64 (192 * (A.k / 8)) ∧ (minT h).eval env = BitVec.ofNat 64 (A.k % 8) := by
  have hn := nums hp
  obtain ⟨l, hh, hb, h7, -⟩ := lens hp hl
  have e1 : (minS h).eval env = BitVec.ofNat 64 (A.k / 8) := by
    cases h
    · exact mns_ev hh (hb false) (by omega)
    · exact (nv_ite (nv_not (nv_lt hh (hb true) (by omega) (by omega))) (hb true) hh).trans (num_eq (ite_self _))
  refine ⟨e1, (x3_eval (shl_eval (k := 6) (by decide) e1)).trans (num_eq (by omega)), mns_ev ?_ (h7 h) (by omega)⟩
  have e2 := nv_shr32 (nv_trunc l) (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide))
  refine (nv_and (w := .W32) (m := 7) e2 (by decide) (by decide)).trans (num_eq ?_)
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem bases (hp : StagePre A F G r m) (hl : ∀ j < 55, env.vars j = gA A r m j) (h : Bool) : (xA h).eval env = xB A h ∧ (oA h).eval env = oB A h ∧
    (inA h).eval env = xB A h + BitVec.ofNat 64 (24 * A.s) := by
  have v33 := (lens hp hl).2.2.2.2.2.2.1
  have e1 : (xA h).eval env = xB A h := by cases h <;> [exact hl 30 (by decide); exact hl 31 (by decide)]
  refine ⟨e1, ?_, ((pv_add (pv_zero e1) (shl_eval (k := 3) (by decide) (x3_eval v33)))).trans ?_⟩
  · cases h
    · exact (hl 3 (by decide)).trans ((gA_fixed.regs .rdx).trans hp.rdx)
    · exact (hl 8 (by decide)).trans ((gA_fixed.regs .r8).trans hp.r8)
  · rw [Nat.zero_add, show 3 * A.s * 2 ^ 3 = 24 * A.s by omega]

end counts

/-- The code's ways to a block's places. -/
theorem alV (hp : StagePre A F G r m) {C : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hl : ∀ j < 55, g j = gA A r m j) {b : Nat} (h8 : At8 A h b g)
    (b6 : (C.envAt k g d).base 6 = g 56) (b7 : (C.envAt k g d).base 7 = g 57) : ∀ q ∈ blockA h, q.1.eval (C.envAt k g d) = (C.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  obtain ⟨e1, e2, -⟩ := bases (env := C.envAt k g d) hp hl h
  have v33 := (lens (env := C.envAt k g d) hp hl).2.2.2.2.2.2.1
  have v55 : (Sym.var 55).eval (C.envAt k g d) = BitVec.ofNat 64 (192 * b) := h8.g55
  simp only [blockA, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · refine alias_eq (pv_add (pv_add' (nv_lit 376) (pv_add (pv_zero e1) (mul_eval (k := 8) (x3_eval v33)))) (mul_eval (k := 2) v55)) (b6.trans h8.g56) ?_
    push_cast; omega
  · refine alias_eq (pv_add (pv_zero e2) v55) (b7.trans h8.g57) ?_
    push_cast; omega

theorem al1 {C : Cut2} {g : Nat → BitVec 64} {d : MachineData} {j : Nat} (h1 : At1 A h j g)
    (b6 : (C.envAt k g d).base 6 = g 56) (b7 : (C.envAt k g d).base 7 = g 57) : ∀ q ∈ (cS h).aliases, q.1.eval (C.envAt k g d) = (C.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  have v62 : (Sym.var 62).eval (C.envAt k g d) = _ := h1.g62
  have v64 : (Sym.var 64).eval (C.envAt k g d) = _ := h1.g64
  have v58 : (Sym.var 58).eval (C.envAt k g d) = BitVec.ofNat 64 (24 * j) := h1.g58
  have hq' : q ∈ [(add (.var 62) (mul (.var 58) 2), 6, (40 : Int)), (add (.var 64) (.var 58), 7, 16)] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl
  · refine alias_eq (pv_add v62 (mul_eval (k := 2) v58)) (b6.trans h1.g56) ?_
    push_cast; omega
  · refine alias_eq (pv_add v64 v58) (b7.trans h1.g57) ?_
    push_cast; omega

/-- A block's regions. -/
theorem reg8 (hp : StagePre A F G r m) {g : Nat → BitVec 64} (hl : ∀ j < 55, g j = gA A r m j) {b : Nat} (h8 : At8 A h b g) {C : Cut2}
    (hC : Slots.regsC 824 C (rosB ++ [(56, 384)]) [(57, 192)] = true) : Regs (cx A m) C g := by
  have := hp.le
  have := h8.hb
  exact regs2 hp hl (b := h) (i := A.s + 16 * b) (c := 16) (o := 8 * b) (c' := 8) (by omega) (by decide) (by omega) (by decide) h8.g56 h8.g57 hC

/-- A pair's. -/
theorem reg2 (hp : StagePre A F G r m) {g : Nat → BitVec 64} (hl : ∀ j < 55, g j = gA A r m j) {j : Nat} (h1 : At1 A h j g) {C : Cut2}
    (hC : Slots.regsC 824 C (rosB ++ [(56, 48)]) [(57, 24)] = true) : Regs (cx A m) C g := by
  have := hp.le
  have := h1.hj
  exact regs2 hp hl (b := h) (i := A.s + 2 * (8 * (A.k / 8) + j)) (c := 2) (o := 8 * (A.k / 8) + j) (c' := 1) (by omega) (by decide) (by omega) (by decide) h1.g56 h1.g57 hC

/-! ## Eight pairs at a time -/

/-- **A block's products.** -/
theorem sV (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {b : Nat} {st : MachineState}
    (hA : AtS k (cx A m) (cV h) (Pv A F G r m h b) st) : Eventually tr (AtS k (cx A m) (cP h) (Pp A F G r m h b)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hle := hp.le
  have hb := hP.at8.hb
  have hR := reg8 hp hP.low hP.at8 (C := cV h) (by cases h <;> decide +kernel)
  refine At2.walkR hl hc hA (hR.cutIn (good hp) hA.fixed) (rV h) ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have h8 : At8 A h b (gOf (gV h) ((cV h).envAt k g st.data)) := by
    have e : ∀ j < 100, gOf (gV h) ((cV h).envAt k g st.data) j = g j := fun j hj ↦ gOf_low (lowG.1 h) hj
    exact ⟨hb, (e _ (by decide)).trans hP.at8.g55, (e _ (by decide)).trans hP.at8.g56, (e _ (by decide)).trans hP.at8.g57, (e _ (by decide)).trans hP.at8.g59⟩
  refine next hp hA hR hP.low hP.keep hm hpc (kV h) (by cases h <;> decide +kernel) (lowall (lowG.1 h)) (fun hl ↦ reg8 hp hl h8 (by cases h <;> decide +kernel)) (fun q hq ↦ by cases hq)
    fun hK hl hs ↦ ⟨⟨⟨hK, hl, hP.made.keep hp (by omega) (onlyF hs)⟩, h8⟩, ?_⟩
  exact prods_of (scalar_low hP.low) (fun j hj l hl' ↦ by
    rw [show A.s + 2 * (8 * b) + j = A.s + 16 * b + j by omega]
    exact loads_of hp (env := (cV h).envAt k g st.data) (d := st.data) rfl hP.keep (b := h) (i := A.s + 16 * b) (by cases h <;> exact hP.at8.g56) (c := 16) (by omega) j hj l hl') (loadV h) (netV h)

/-- **A block's folds.** -/
theorem sP (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {b : Nat} {st : MachineState}
    (hA : AtS k (cx A m) (cP h) (Pp A F G r m h b) st) : Eventually tr (AtS k (cx A m) (cO h) (Po A F G r m h b)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hb := hP.at8.hb
  have hR := reg8 hp hP.low hP.at8 (C := cP h) (by cases h <;> decide +kernel)
  refine At2.walkR hl hc hA (hR.cutIn (good hp) hA.fixed) (rP h) ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have h8 : At8 A h b (gOf (gP h) ((cP h).envAt k g st.data)) := by
    have e : ∀ j < 200, gOf (gP h) ((cP h).envAt k g st.data) j = g j := fun j hj ↦ gOf_low (lowG.2.1 h) hj
    exact ⟨hb, (e _ (by decide)).trans hP.at8.g55, (e _ (by decide)).trans hP.at8.g56, (e _ (by decide)).trans hP.at8.g57, (e _ (by decide)).trans hP.at8.g59⟩
  refine next hp hA hR hP.low hP.keep hm hpc (kP h) (by cases h <;> decide +kernel) (lowall (lowG.2.1 h)) (fun hl ↦ reg8 hp hl h8 (by cases h <;> decide +kernel)) (fun q hq ↦ by cases hq)
    fun hK hl hs ↦ ⟨⟨⟨hK, hl, hP.made.keep hp (by omega) (onlyF hs)⟩, h8⟩, fun e he l hl' ↦ ?_⟩
  show (sv (gP h) _).eval _ = _
  rw [acEq_eval _ _ _ (outP h e he l hl'), outV_eval]
  · show g (100 + 3 * (2 * e) + l) ^^^ red (g (150 + 6 * e + 2 * l + 0)) (g (150 + 6 * e + 2 * l + 1)) = _
    rw [hP.vals.first e he l hl', Nat.add_zero, hP.vals.prod e he l hl', fold_limb]
  · rw [sh4_eval (Nat.mod_lt _ (by decide))]
    congr 2
    have h4 := Nat.div_add_mod e 4
    rcases (by omega : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h <;> rw [h] at h4 ⊢ <;>
      simp only [List.getD_cons_zero, List.getD_cons_succ] <;> congr 1 <;> simp only [pS, Nat.add_zero] at h4 ⊢ <;> rw [h4]

/-- **A block's store**: the next block, or the last pairs. -/
theorem sO (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {b : Nat} {st : MachineState}
    (hA : AtS k (cx A m) (cO h) (Po A F G r m h b) st) : Eventually tr (fun st' ↦ AtS k (cx A m) (cV h) (Pv A F G r m h (b + 1)) st' ∨
      AtS k (cx A m) (cT h) (Pc A F G r m h (8 * (A.k / 8))) st') st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hn := nums hp
  have hb := hP.at8.hb
  have hR := reg8 hp hP.low hP.at8 (C := cO h) (by cases h <;> decide +kernel)
  have v55 : (Sym.var 55).eval ((cO h).envAt k g st.data) = BitVec.ofNat 64 (192 * b) := hP.at8.g55
  have v59 : (Sym.var 59).eval ((cO h).envAt k g st.data) = BitVec.ofNat 64 (192 * (A.k / 8)) := hP.at8.g59
  have hz := nv_not (nv_eq v59 (nv_add (nv_lit 192) v55) (by omega) (by omega))
  have lim : limC 824 (cO h) (dirtyO 192) dirtyF = true := by cases h <;> decide +kernel
  have r7 : (cO h).rs[7]? = some (57, 192) := by cases h <;> rfl
  have low := low55 h
  simp only [Bool.and_eq_true] at low
  have hM : ∀ {st1 : MachineState}, Match ((cO h).envAt k g st.data) (SO h) st1.data → (SameOutside st.data.dmem st1.data.dmem fun q ↦ scratch m 920 q ∨ InRange (g 57) 192 q) →
      Made A F G r h (8 * (b + 1)) st1.data.dmem := fun hm hs ↦ by
    rw [hP.at8.g57] at hs
    show Made A F G r h (8 * b + 8) _
    refine Made.ext hp (n := 8 * b) (c := 8) (by omega) hP.made hs fun i hi ↦ ?_
    have := stored_get hm (storeO h) (b := g 57) (N := 192) (by rw [show ((cO h).envAt k g st.data).regions = (cO h).toCut.regions g from rfl, Cut.regions_get, r7]; rfl) (Nat.le_refl _) hi
    rw [hP.at8.g57] at this
    rw [this]
    show some (Sym.byteOf (g (200 + 3 * (i / 8 / 3) + i / 8 % 3)) (i % 8)) = _
    rw [hP.outs _ (by omega) _ (by omega), show i % 24 = 8 * (i / 8 % 3) + i % 8 by omega, f192Byte_limb _ (by omega) (by omega), show i / 8 / 3 = i / 24 by omega]
  have v56 : (Sym.var 56).eval ((cO h).envAt k g st.data) = _ := hP.at8.g56
  have v57 : (Sym.var 57).eval ((cO h).envAt k g st.data) = _ := hP.at8.g57
  refine At2.walkR hl hc hA (hR.cutIn (good hp) hA.fixed) (rO h) ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hcd, hpc⟩
    have hz' : ¬ 192 * (A.k / 8) = 192 + 192 * b := of_decide_eq_true (hz.symm.trans hcd.1)
    have h8 : At8 A h (b + 1) (gOf gO ((cO h).envAt k g st.data)) :=
      ⟨by omega, (nv_add (nv_lit 192) v55).trans (num_eq (by omega)), (pv_add v56 (nv_lit 384)).trans (by congr 2), (pv_add v57 (nv_lit 192)).trans (by congr 2), v59⟩
    exact (next (P' := Pv A F G r m h (b + 1)) hp hA hR hP.low hP.keep hm hpc (kOV h) lim low.1.1.2 (fun hl ↦ reg8 hp hl h8 (by cases h <;> decide +kernel))
      (fun q hq ↦ alV hp (fun j hj ↦ (gOf_low low.1.1.2 hj).trans (hP.low j hj)) h8 (by cases h <;> rfl) (by cases h <;> rfl) q hq)
      fun hK hl hs ↦ ⟨⟨hK, hl, hM hm (onlyO r7 hs)⟩, h8⟩).monoR fun _ h ↦ .inl h
  · rintro st1 ⟨hm, hcd, hpc⟩
    have hz' : 192 * (A.k / 8) = 192 + 192 * b := Decidable.not_not.mp (of_decide_eq_false (hz.symm.trans hcd.1))
    exact (next (P' := Pc A F G r m h (8 * (A.k / 8))) hp hA hR hP.low hP.keep hm hpc (kOT h) lim low.1.1.2 (fun hl ↦ regs1 hp hl (by cases h <;> decide +kernel))
      (fun q hq ↦ by cases hq) fun hK hl hs ↦ ⟨hK, hl, by rw [show A.k / 8 = b + 1 by omega]; exact hM hm (onlyO r7 hs)⟩).monoR fun _ h ↦ .inr h

/-- **The blocks from block `b` on.** -/
theorem blocks (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) : ∀ (f b : Nat), b + f = A.k / 8 → ∀ {st : MachineState},
    AtS k (cx A m) (cV h) (Pv A F G r m h b) st → Eventually tr (AtS k (cx A m) (cT h) (Pc A F G r m h (8 * (A.k / 8)))) st
  | 0, b, hf, _, ⟨_, hA⟩ => by have := hA.p.at8.hb; omega
  | f + 1, b, hf, _, hA => (sV hc hp hl hA).bindR fun _ h1 ↦ (sP hc hp hl h1).bindR fun _ h2 ↦ (sO hc hp hl h2).bindR fun _ h3 ↦ h3.elim
      (fun h3 ↦ blocks hc hp hl f (b + 1) (by omega) h3) (.done _)

/-! ## The last pairs -/

/-- A half is done. -/
abbrev Dn (A : StageAt) (F G : ℕ → F192) (r : F192) (m : MachineData) (h : Bool) : (Nat → BitVec 64) → MachineData → Prop := Pc A F G r m h A.k

/-- **Past the blocks**: done, or the first of the last pairs. -/
theorem sT (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {st : MachineState}
    (hA : AtS k (cx A m) (cT h) (Pc A F G r m h (8 * (A.k / 8))) st) : Eventually tr (fun st' ↦ AtS k (cx A m) (cNX h) (Dn A F G r m h) st' ∨
      AtS k (cx A m) (cS h) (Ps A F G r m h 0) st') st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hn := nums hp
  have hR := regs1 hp hP.low (C := cT h) (by cases h <;> decide +kernel)
  obtain ⟨-, -, e7⟩ := min_ev (env := (cT h).envAt k g st.data) hp hP.low h
  obtain ⟨l1, l2, l3, -, -, -, v33, -⟩ := lens (env := (cT h).envAt k g st.data) hp hP.low
  obtain ⟨x1, o1, -⟩ := bases (env := (cT h).envAt k g st.data) hp hP.low h
  have hz := isZero_ev e7 (by omega)
  obtain ⟨g1, g2⟩ := big hp
  have low := low55 h
  simp only [Bool.and_eq_true] at low
  refine At2.walkR hl hc hA (hR.cutIn (good hp) hA.fixed) (rT h) ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hcd, hpc⟩
    have hz' : A.k % 8 = 0 := of_decide_eq_true (hz.symm.trans hcd.1)
    exact (next (P' := Dn A F G r m h) hp hA hR hP.low hP.keep hm hpc (kTX h) (by cases h <;> decide +kernel) rfl (fun hl ↦ regs1 hp hl (by cases h <;> decide +kernel))
      (fun q hq ↦ by cases hq) fun hK hl hs ↦ ⟨hK, hl, by
        have := hP.made.keep hp (by omega) (onlyF hs)
        rwa [show 8 * (A.k / 8) = A.k by omega] at this⟩).monoR fun _ h ↦ .inl h
  · rintro st1 ⟨hm, hcd, hpc⟩
    have hz' : ¬ A.k % 8 = 0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have hh : (half' h).eval ((cT h).envAt k g st.data) = BitVec.ofNat 64 (A.k / 8) := by
      cases h
      · show BinOp.apply .bzhi .W64 (halfS.eval _) (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 55)) = _
        rw [l2]
        exact nbzhi _ g1 (by decide)
      · refine (nv_shr (a := .bin .bzhi .W64 lenS (.lit 59)) (x := 2 * A.k) ?_ (by omega) (n := 4) (by decide)).trans (num_eq (by omega))
        show BinOp.apply .bzhi .W64 (lenS.eval _) (BitVec.ofNat 64 59) = _
        rw [l1]
        exact bzhi59 g2
    have tx : (tailX h).eval ((cT h).envAt k g st.data) = xB A h + BitVec.ofNat 64 (24 * (A.s + 16 * (A.k / 8)) + 40) :=
      (pv_add' (nv_lit 40) (pv_add (pv_zero x1) (nv_add (shl_eval (k := 7) (by decide) (x3_eval hh)) (mul_eval (k := 8) (x3_eval v33))))).trans (by congr 2; omega)
    have tO : (tailO h).eval ((cT h).envAt k g st.data) = oB A h + BitVec.ofNat 64 (192 * (A.k / 8) + 16) :=
      (pv_add' (nv_lit 16) (pv_add (pv_zero o1) (shl_eval (k := 6) (by decide) (x3_eval (l3 h))))).trans (by congr 2; omega)
    obtain ⟨t1, t2, t3⟩ := tailR h
    have v62 : gOf (gT h) ((cT h).envAt k g st.data) 62 = _ := (congrArg (Sym.eval _) t1).trans tx
    have v64 : gOf (gT h) ((cT h).envAt k g st.data) 64 = _ := (congrArg (Sym.eval _) t2).trans tO
    have h1 : At1 A h 0 (gOf (gT h) ((cT h).envAt k g st.data)) :=
      { hj := by omega, g58 := rfl, g62 := v62, g64 := v64
        g56 := (pv_neg (a := regS (ST1 h) .rax) v62 (c := 40) (by omega) (by decide)).trans (by congr 2; omega)
        g57 := (pv_neg (a := regS (ST1 h) .rcx) v64 (c := 16) (by omega) (by decide)).trans (by congr 2; omega)
        g65 := ((congrArg (Sym.eval _) t3).trans (x3_eval (nv_shl32 (n := 3) e7 (Nat.mod_lt _ (by decide)) (by decide)))).trans (num_eq (by omega)) }
    exact (next (P' := Ps A F G r m h 0) hp hA hR hP.low hP.keep hm hpc (kTS h) (by cases h <;> decide +kernel) low.1.2 (fun hl ↦ reg2 hp hl h1 (by cases h <;> decide +kernel))
      (fun q hq ↦ al1 h1 (by cases h <;> rfl) (by cases h <;> rfl) q hq) fun hK hl hs ↦ ⟨⟨hK, hl, hP.made.keep hp (by omega) (onlyF hs)⟩, h1⟩).monoR fun _ h ↦ .inr h

/-- **A pair's product.** -/
theorem sS (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {j : Nat} {st : MachineState}
    (hA : AtS k (cx A m) (cS h) (Ps A F G r m h j) st) : Eventually tr (AtS k (cx A m) (cM h) (Pm A F G r m h j)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hle := hp.le
  have hj := hP.at1.hj
  have hR := reg2 hp hP.low hP.at1 (C := cS h) (by cases h <;> decide +kernel)
  refine At2.walkR hl hc hA (hR.cutIn (good hp) hA.fixed) (rS h) ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have h1 : At1 A h j (gOf (gS h) ((cS h).envAt k g st.data)) := by
    have e : ∀ j < 100, gOf (gS h) ((cS h).envAt k g st.data) j = g j := fun j hj ↦ gOf_low (lowG.2.2 h) hj
    have h1 := hP.at1
    exact ⟨hj, (e _ (by decide)).trans h1.g56, (e _ (by decide)).trans h1.g57, (e _ (by decide)).trans h1.g58, (e _ (by decide)).trans h1.g62, (e _ (by decide)).trans h1.g64,
      (e _ (by decide)).trans h1.g65⟩
  refine next hp hA hR hP.low hP.keep hm hpc (kS h) (by cases h <;> decide +kernel) (lowall (lowG.2.2 h)) (fun hl ↦ reg2 hp hl h1 (by cases h <;> decide +kernel)) (fun q hq ↦ by cases hq)
    fun hK hl hs ↦ ⟨⟨⟨hK, hl, hP.made.keep hp (by omega) (onlyF hs)⟩, h1⟩, ?_⟩
  exact prods_of (c := 1) (scalar_low hP.low) (loads_of hp (env := (cS h).envAt k g st.data) (d := st.data) rfl hP.keep (b := h) (by cases h <;> exact hP.at1.g56) (c := 2) (by omega))
    (fun e he l hl' ↦ by obtain rfl := Nat.lt_one_iff.mp he; exact (congrArg (sv (gS h)) (by omega)).trans ((loadS h l hl').trans (by rw [Nat.mul_zero, Nat.zero_add])))
    fun e he l hl' ↦ by
      obtain rfl := Nat.lt_one_iff.mp he
      obtain ⟨n1, n2⟩ := netS h l hl'
      refine ⟨?_, ?_⟩
      · rw [turn_id h (150 + 6 * 0 + 2 * l) (by omega) (by omega)]; exact n1
      · rw [turn_id h (150 + 6 * 0 + 2 * l + 1) (by omega) (by omega)]; exact n2

/-- **A pair's store**: the next pair, or done. -/
theorem sM (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {j : Nat} {st : MachineState}
    (hA : AtS k (cx A m) (cM h) (Pm A F G r m h j) st) : Eventually tr (fun st' ↦ AtS k (cx A m) (cS h) (Ps A F G r m h (j + 1)) st' ∨
      AtS k (cx A m) (cNX h) (Dn A F G r m h) st') st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hn := nums hp
  have h1 := hP.at1
  have hj := h1.hj
  have hR := reg2 hp hP.low h1 (C := cM h) (by cases h <;> decide +kernel)
  have v58 : (Sym.var 58).eval ((cM h).envAt k g st.data) = BitVec.ofNat 64 (24 * j) := h1.g58
  have v65 : (Sym.var 65).eval ((cM h).envAt k g st.data) = BitVec.ofNat 64 (24 * (A.k % 8)) := h1.g65
  have hz := nv_not (nv_eq v65 (nv_add (nv_lit 24) v58) (by omega) (by omega))
  have lim : limC 824 (cM h) (dirtyO 24) dirtyF = true := by cases h <;> decide +kernel
  have r7 : (cM h).rs[7]? = some (57, 24) := by cases h <;> rfl
  have low := low55 h
  simp only [Bool.and_eq_true] at low
  have hv : ∀ l < 3, (outM h l).eval ((cM h).envAt k g st.data) = limb (foldF (XF F G h) r A.s (8 * (A.k / 8) + j)) l := fun l hl' ↦ by
    have f := hP.vals.first 0 (by decide) l hl'
    have p := hP.vals.prod 0 (by decide) l hl'
    simp only [Nat.add_zero] at f p
    rw [fold_limb, ← f, ← p]
    interval_cases l
    · exact outV_eval (sh2_eval (j := 0) (by decide))
    · exact outV_eval (sh2_eval (j := 1) (by decide))
    · cases h
      · exact outG_eval (shN_eval _)
      · exact outA_eval (shN_eval _)
  have hM : ∀ {st1 : MachineState}, Match ((cM h).envAt k g st.data) (SM h) st1.data → (SameOutside st.data.dmem st1.data.dmem fun q ↦ scratch m 920 q ∨ InRange (g 57) 24 q) →
      Made A F G r h (8 * (A.k / 8) + j + 1) st1.data.dmem := fun hm hs ↦ by
    rw [h1.g57] at hs
    refine Made.ext hp (c := 1) (by omega) hP.made hs fun i hi ↦ ?_
    have h3 := storeM h i hi
    have h2 := hm.mem 7 (g 57) 24 (by rw [show ((cM h).envAt k g st.data).regions = (cM h).toCut.regions g from rfl, Cut.regions_get, r7]; rfl) i hi
    rw [← h1.g57, h2]
    unfold memByte
    revert h3
    cases findWrite 7 i (SM h).mem with
    | none => intro h; cases h
    | some q =>
      intro h3
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      simp only
      rw [acEq_eval _ _ _ h3.1, h3.2, hv _ (by omega), show i % 24 = 8 * (i / 8) + i % 8 by omega, f192Byte_limb _ (by omega) (by omega), show i / 24 = 0 by omega, Nat.add_zero]
  have v56 : (Sym.var 56).eval ((cM h).envAt k g st.data) = _ := h1.g56
  have v57 : (Sym.var 57).eval ((cM h).envAt k g st.data) = _ := h1.g57
  refine At2.walkR hl hc hA (hR.cutIn (good hp) hA.fixed) (rM h) ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hcd, hpc⟩
    have hz' : ¬ 24 * (A.k % 8) = 24 + 24 * j := of_decide_eq_true (hz.symm.trans hcd.1)
    have h1' : At1 A h (j + 1) (gOf gM ((cM h).envAt k g st.data)) :=
      ⟨by omega, (pv_add v56 (nv_lit 48)).trans (by congr 2), (pv_add v57 (nv_lit 24)).trans (by congr 2), (nv_add (nv_lit 24) v58).trans (num_eq (by omega)), h1.g62, h1.g64, h1.g65⟩
    exact (next (P' := Ps A F G r m h (j + 1)) hp hA hR hP.low hP.keep hm hpc (kMS h) lim low.2 (fun hl ↦ reg2 hp hl h1' (by cases h <;> decide +kernel))
      (fun q hq ↦ al1 h1' (by cases h <;> rfl) (by cases h <;> rfl) q hq) fun hK hl hs ↦ ⟨⟨hK, hl, hM hm (onlyO r7 hs)⟩, h1'⟩).monoR fun _ h ↦ .inl h
  · rintro st1 ⟨hm, hcd, hpc⟩
    have hz' : 24 * (A.k % 8) = 24 + 24 * j := Decidable.not_not.mp (of_decide_eq_false (hz.symm.trans hcd.1))
    exact (next (P' := Dn A F G r m h) hp hA hR hP.low hP.keep hm hpc (kMX h) lim low.2 (fun hl ↦ regs1 hp hl (by cases h <;> decide +kernel))
      (fun q hq ↦ by cases hq) fun hK hl hs ↦ ⟨hK, hl, by
        have := hM hm (onlyO r7 hs)
        rwa [show 8 * (A.k / 8) + j + 1 = A.k by omega] at this⟩).monoR fun _ h ↦ .inr h

/-- **The last pairs from pair `j` on.** -/
theorem pairs (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) : ∀ (f j : Nat), j + f = A.k % 8 → ∀ {st : MachineState},
    AtS k (cx A m) (cS h) (Ps A F G r m h j) st → Eventually tr (AtS k (cx A m) (cNX h) (Dn A F G r m h)) st
  | 0, j, hf, _, ⟨_, hA⟩ => by have := hA.p.at1.hj; omega
  | f + 1, j, hf, _, hA => (sS hc hp hl hA).bindR fun _ h1 ↦ (sM hc hp hl h1).bindR fun _ h2 ↦ h2.elim (fun h2 ↦ pairs hc hp hl f (j + 1) (by omega) h2) (.done _)

/-- At a half's start: a block, or none. -/
def Start (k : Nat) (A : StageAt) (F G : ℕ → F192) (r : F192) (m : MachineData) (h : Bool) (st : MachineState) : Prop :=
  AtS k (cx A m) (cV h) (Pv A F G r m h 0) st ∨ AtS k (cx A m) (cT h) (Pc A F G r m h (8 * (A.k / 8))) st

/-- **One table's fold.** -/
theorem half (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {st : MachineState} (hA : Start k A F G r m h st) :
    Eventually tr (AtS k (cx A m) (cNX h) (Dn A F G r m h)) st := by
  have t : ∀ {st : MachineState}, AtS k (cx A m) (cT h) (Pc A F G r m h (8 * (A.k / 8))) st → Eventually tr (AtS k (cx A m) (cNX h) (Dn A F G r m h)) st := fun hA ↦
    (sT hc hp hl hA).bindR fun _ h1 ↦ h1.elim (.done _) (pairs hc hp hl _ 0 (Nat.zero_add _))
  exact hA.elim (fun hA ↦ (blocks hc hp hl _ 0 (Nat.zero_add _) hA).bindR fun _ ↦ t) t

/-- A half's start, from a cut before it whose walk has the conditions of the lengths. -/
theorem start1 (hp : StagePre A F G r m) {A' : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 824 (cx A m).Out noH A' P g st) (hR : Regs (cx A m) A' g) (hlow : ∀ j < 55, g j = gA A r m j) (hK : Keep (cx A m) st.data) (hM : Made A F G r h 0 st.data.dmem) {T : SState}
    (hm : Match (A'.envAt k g st.data) T st1.data) (hpc : st1.pc = Host.addrOf (k + (cV h).i)) (hok : edgeC (first h) A' (cV h) 6 T dirtyF dirtyF (cV h).aliases = true)
    (hl : limC 824 A' dirtyF dirtyF = true) (hz : ¬ A.k / 8 = 0) : Eventually tr (Start k A F G r m h) st1 := by
  obtain ⟨x1, o1, i1⟩ := bases (env := A'.envAt k g st.data) hp hlow h
  have low := low55 h
  simp only [Bool.and_eq_true] at low
  have h8 : At8 A h 0 (gOf (first h) (A'.envAt k g st.data)) :=
    ⟨by omega, rfl, i1.trans (by rw [Nat.mul_zero, Nat.add_zero]), o1.trans (BitVec.add_zero _).symm, (min_ev hp hlow h).2.1⟩
  exact (next (P' := Pv A F G r m h 0) hp hA hR hlow hK hm hpc hok hl low.1.1.1 (fun hl ↦ reg8 hp hl h8 (by cases h <;> decide +kernel))
    (fun q hq ↦ alV hp (fun j hj ↦ (gOf_low low.1.1.1 hj).trans (hlow j hj)) h8 (by cases h <;> rfl) (by cases h <;> rfl) q hq)
    fun hK hl hs ↦ ⟨⟨hK, hl, hM.keep hp (Nat.zero_le _) (onlyF hs)⟩, h8⟩).monoR fun _ h ↦ .inl h

theorem start0 (hp : StagePre A F G r m) {A' : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 824 (cx A m).Out noH A' P g st) (hR : Regs (cx A m) A' g) (hlow : ∀ j < 55, g j = gA A r m j) (hK : Keep (cx A m) st.data) (hM : Made A F G r h 0 st.data.dmem) {T : SState}
    (hm : Match (A'.envAt k g st.data) T st1.data) (hpc : st1.pc = Host.addrOf (k + (cT h).i)) (hok : edgeC [] A' (cT h) 6 T dirtyF dirtyF [] = true)
    (hl : limC 824 A' dirtyF dirtyF = true) (hz : A.k / 8 = 0) : Eventually tr (Start k A F G r m h) st1 :=
  (next (P' := Pc A F G r m h (8 * (A.k / 8))) hp hA hR hlow hK hm hpc hok hl rfl (fun hl ↦ regs1 hp hl (by cases h <;> decide +kernel))
    (fun q hq ↦ by cases hq) fun hK hl hs ↦ ⟨hK, hl, by rw [hz]; exact hM.keep hp (Nat.zero_le _) (onlyF hs)⟩).monoR fun _ h ↦ .inr h

/-! ## The entry -/

/-- **The words that the function finds.** -/
theorem in_words (hp : StagePre A F G r m) {env : Env} (hv : ∀ j, 18 ≤ j → env.vars j = gA A r m j)
    (hb : ∀ q, 1 ≤ q → q < 6 → env.base q = [0, A.env, rspOf m + 8#64, A.rp, addrOf tab4L, addrOf tab2L].getD q 0) :
    ∀ w ∈ inW, ∀ i < w.n, m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i) := by
  have hn := nums hp
  have hle := hp.le
  have nn : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun hx ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx
  have ws : ∀ {q n j : Nat} {a : BitVec 64} {f : Nat → Nat} {s : Sym}, (∀ j < n, WordAt m.dmem (a + BitVec.ofNat 64 (8 * j)) 8 (f j)) → env.base q = a → j < n → (s.eval env).toNat = f j →
      ∀ i < 8, m.dmem.get? (env.base q + BitVec.ofNat 64 (8 * j + i)) = some (Sym.byteOf (s.eval env) i) := fun hw hb hj hv ↦
    KeccakGkr.StepSums.word_bytes (hw _ hj) (by rw [hb]) hv
  have b1 := hb 1 (by decide) (by decide); have b2 := hb 2 (by decide) (by decide); have b3 := hb 3 (by decide) (by decide); have b4 := hb 4 (by decide) (by decide)
  have b5 := hb 5 (by decide) (by decide)
  have v32 : ((Sym.var 32).eval env).toNat = A.N := (congrArg _ (hv 32 (by decide))).trans (nn (by omega))
  have t4 := hp.consts.tab4
  have t2 := hp.consts.tab2
  intro w hw
  simp only [inW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ws (j := 0) (envW hp) b1 (by decide) (congrArg _ (hv 30 (by decide)))
  · exact ws (j := 1) (envW hp) b1 (by decide) v32
  · refine ws (j := 2) (envW hp) b1 (by decide) (congrArg _ ?_)
    show env.base 3 + 0#64 = _
    rw [b3]; exact BitVec.add_zero _
  · exact ws (j := 3) (envW hp) b1 (by decide) (congrArg _ (hv 31 (by decide)))
  · exact ws (j := 4) (envW hp) b1 (by decide) v32
  · exact ws (j := 0) (argW hp) b2 (by decide) ((congrArg _ (hv 33 (by decide))).trans (nn (by omega)))
  · exact ws (j := 1) (argW hp) b2 (by decide) ((congrArg _ (hv 34 (by decide))).trans (nn (by omega)))
  · exact ws (j := 0) hp.scalar b3 (by decide) (congrArg _ (hv 35 (by decide)))
  · exact ws (j := 1) hp.scalar b3 (by decide) (congrArg _ (hv 36 (by decide)))
  · exact ws (j := 2) hp.scalar b3 (by decide) (congrArg _ (hv 37 (by decide)))
  · exact ws (j := 0) t4 b4 (by decide) (nn (x := tab0) (by decide))
  · exact ws (j := 1) t4 b4 (by decide) (nn (x := tab1) (by decide))
  · exact ws (j := 2) t4 b4 (by decide) (nn (x := tab0) (by decide))
  · exact ws (j := 3) t4 b4 (by decide) (nn (x := tab1) (by decide))
  · exact ws (j := 0) t2 b5 (by decide) (nn (x := tab0) (by decide))
  · exact ws (j := 1) t2 b5 (by decide) (nn (x := tab1) (by decide))

omit [Host] in
/-- The code's test of an address that is a multiple. -/
theorem and_zero {a : BitVec 64} {n : Nat} (hn : n < 64) (h : a.toNat % 2 ^ n = 0) : (a &&& BitVec.ofNat 64 (2 ^ n - 1)).toNat < 1 := by
  have h2 : 2 ^ n < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hn
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem atEntry (hp : StagePre A F G r m) : At2 k m 824 (cx A m).Out noH cE (fun _ _ ↦ True) (gA A r m) ⟨m, Host.addrOf k⟩ := by
  have hf : Fixed m 824 (gA A r m) := gA_fixed
  have hfb : (gA A r m 17).toNat + 824 = (rspOf m).toNat := (good hp).fb hf
  have b : ∀ q, 1 ≤ q → q < 6 → (cE.envAt k (gA A r m) m).base q = [0, A.env, rspOf m + 8#64, A.rp, addrOf tab4L, addrOf tab2L].getD q 0 := fun q h1 h6 ↦ by
    have g4 : gA A r m 4 = A.env := (hf.regs .rsi).trans hp.rsi
    interval_cases q <;> first | rfl | exact g4
  have arg : ∀ o : Nat, gA A r m 17 + BitVec.ofNat 64 (832 + o) = rspOf m + 8#64 + BitVec.ofNat 64 o := fun o ↦ by
    rw [← hf.base, show 832 + o = 824 + (8 + o) by omega, BitVec.ofNat_add, BitVec.ofNat_add 8 o]
    simp only [BitVec.add_assoc]
  refine atCut (x := cx A m) (good hp) hf (regs1 hp (fun _ _ ↦ rfl) (by decide +kernel)) rfl rfl (Cut2.match_of (fun p hq ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hq ↦ ?_)
    (fun p hq ↦ ?_) (fun p hq ↦ by cases hq) (fun p hq ↦ ?_)) trivial
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp hq
    have hr := (hf.regs q).symm
    cases q
    case rsp =>
      show rspOf m = gA A r m 17 + BitVec.ofInt 64 ((824 : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      exact hf.base.symm
    case rsi => exact hr.trans (BitVec.add_zero _).symm
    all_goals exact hr
  · rcases List.mem_cons.mp hw with rfl | hw
    · show m.dmem.get? (gA A r m 17 + BitVec.ofNat 64 (824 + i)) = some (Sym.byteOf (gA A r m 16) i)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
      refine get?_of_word (fun j hj ↦ ?_) hi
      have := hp.stack.2.2 (stageStack + j) (by omega)
      rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
    · exact in_words hp (env := cE.envAt k (gA A r m) m) (fun _ _ ↦ rfl) b w hw i hi
  · have hq' : p ∈ [(tab4L, 4), (tab2L, 5)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl <;> rfl
  · have hq' : p ∈ [((.ptr 0 832 : Sym), 2, (0 : Int)), (.ptr 0 840, 2, 8)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact arg 0
    · exact arg 8
  · have hq' : p ∈ [alignFact 0 16, alignFact 4 32, alignFact 5 16] := hq
    have ev : ∀ (q n : Nat), (Sym.bin .and .W64 (.ptr q 0) (.lit n)).eval (cE.envAt k (gA A r m) m) = (cE.envAt k (gA A r m) m).base q &&& BitVec.ofNat 64 n := fun q n ↦ by
      show BinOp.apply .and .W64 _ _ = _
      simp only [BinOp.apply, low_W64, ext_W64]
      show ((cE.envAt k (gA A r m) m).base q + 0#64) &&& _ = _
      rw [BitVec.add_zero]; rfl
    have hal : (rspOf m).toNat % 16 = 8 := hp.rule.align
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl | rfl
    · exact (congrArg (fun v : BitVec 64 ↦ v.toNat < 1) (ev 0 15)).mpr (and_zero (n := 4) (by decide) (show (gA A r m 17).toNat % 2 ^ 4 = 0 by omega))
    · exact (congrArg (fun v : BitVec 64 ↦ v.toNat < 1) (ev 4 31)).mpr (and_zero (n := 5) (by decide) hp.consts.align.1)
    · exact (congrArg (fun v : BitVec 64 ↦ v.toNat < 1) (ev 5 15)).mpr (and_zero (n := 4) (by decide) hp.consts.align.2)

/-- The code's tests of the range. -/
theorem range_ok (hp : StagePre A F G r m) {env : Env} (hl : ∀ j < 55, env.vars j = gA A r m j) : (SBool.cmp .ult .W64 (.var 34) (.var 33)).eval env = false ∧
    (over (.var 34) (.var 32)).eval env = false ∧ ∀ j, j = 2 ∨ j = 9 → (SBool.not (.cmp .eq .W64 lenS (.bin .add .W64 (.var j) (.var j)))).eval env = false := by
  have hn := nums hp
  have hle := hp.le
  obtain ⟨l1, -, -, -, v2, v9, v33, v34, v32⟩ := lens hp hl
  refine ⟨(nv_lt v34 v33 (by omega) (by omega)).trans (decide_eq_false (by omega)), over_ev v34 v32 (by omega) (by omega) hle, fun j hj ↦ ?_⟩
  have v : (Sym.var j).eval env = BitVec.ofNat 64 A.k := by rcases hj with rfl | rfl <;> [exact v2; exact v9]
  exact (nv_not (nv_eq l1 (nv_add v v) (by omega) (by omega))).trans (decide_eq_false (by omega))

/-- **From the entry** to the first half. -/
theorem sE (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) : Eventually tr (Start k A F G r m false) ⟨m, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) hp
  have hn := nums hp
  have hlow : ∀ j < 55, gA A r m j = gA A r m j := fun _ _ ↦ rfl
  have hR := regs1 hp hlow (C := cE) (by decide +kernel)
  have hK : Keep (cx A m) m := ⟨hp.rule.df, .refl _ _⟩
  have hM : Made A F G r false 0 m.dmem := ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero _), fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨c1, c2, c3⟩ := range_ok hp (env := cE.envAt k (gA A r m) m) hlow
  have hz := isZero_ev (min_ev (env := cE.envAt k (gA A r m) m) hp hlow false).1 (by omega)
  refine At2.walkR hl hc hA (hR.cutIn (good hp) hA.fixed) wE ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨-, hcd, -⟩; exact absurd (c1.symm.trans hcd.1) (by decide)
  · rintro st1 ⟨-, hcd, -⟩; exact absurd (c2.symm.trans hcd.1) (by decide)
  · rintro st1 ⟨-, hcd, -⟩; exact absurd ((c3 2 (.inl rfl)).symm.trans hcd.1) (by decide)
  · rintro st1 ⟨hm, hcd, hpc⟩
    exact start0 hp hA hR hlow hK hM hm hpc kET (by decide +kernel) (of_decide_eq_true (hz.symm.trans hcd.1))
  · rintro st1 ⟨hm, hcd, hpc⟩
    exact start1 hp hA hR hlow hK hM hm hpc kE (by decide +kernel) (of_decide_eq_false (hz.symm.trans hcd.1))

/-- **From the first table's fold to the second's start.** -/
theorem sN (hc : Placed Closure0Closure02.code k) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {st : MachineState} (hA : AtS k (cx A m) cN (Dn A F G r m false) st) :
    Eventually tr (Start k A F G r m true) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hn := nums hp
  have hR := regs1 hp hP.low (C := cN) (by decide +kernel)
  obtain ⟨c1, c2, c3⟩ := range_ok hp (env := cN.envAt k g st.data) hP.low
  have hz := isZero_ev (min_ev (env := cN.envAt k g st.data) hp hP.low true).1 (by omega)
  refine At2.walkR hl hc hA (hR.cutIn (good hp) hA.fixed) wN ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨-, hcd, -⟩; exact absurd (c2.symm.trans hcd.1) (by decide)
  · rintro st1 ⟨-, hcd, -⟩; exact absurd ((c3 9 (.inr rfl)).symm.trans hcd.1) (by decide)
  · rintro st1 ⟨hm, hcd, hpc⟩
    exact start0 hp hA hR hP.low hP.keep hP.made.next hm hpc kNT (by decide +kernel) (of_decide_eq_true (hz.symm.trans hcd.1))
  · rintro st1 ⟨hm, hcd, hpc⟩
    exact start1 hp hA hR hP.low hP.keep hP.made.next hm hpc kN (by decide +kernel) (of_decide_eq_false (hz.symm.trans hcd.1))

/-! ## The sums -/

/-- **The jump to `adjacent_dots`**, whose return is the closure's. -/
theorem sX (hc : Placed Closure0Closure02.code k) {ka : Nat} (hka : Placed WhirAdjacentDots.code ka) (hp : StagePre A F G r m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {st : MachineState}
    (hA : AtS k (cx A m) cX (Dn A F G r m true) st) : Eventually tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ StagePost A F G r m st.data) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hn := nums hp
  have hg := good hp
  have hR := regs1 hp hP.low (C := cX) (by decide +kernel)
  refine At2.walkR hl hc hA (hR.cutIn hg hA.fixed) wX ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, hw⟩ := endR
  obtain ⟨hK, hs⟩ := leafX (lf := dirtyF) hg hA hR hm hw (show limC 824 cX dirtyF dirtyF = true by decide +kernel)
  have hK := hK hP.keep
  have hM := hP.made.keep hp (Nat.le_refl _) (onlyF hs)
  have hk1 : Kept m.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have rg : ∀ {q : Reg64} {j : Nat}, j < 55 → wX.S0.reg q = some (.var j) → st1.data.regs.get64 q = gA A r m j := fun hj hr ↦ (hm.regs _ _ hr).trans (hP.low _ hj)
  have hrsp : rspOf st1.data = rspOf m := by
    refine (hm.regs _ _ r1).trans ?_
    show g 17 + BitVec.ofNat 64 824 = _
    exact hA.fixed.base
  have e5 : gA A r m 5 = A.out := (gA_fixed.regs .rdi).trans hp.rdi
  have e3 : gA A r m 3 = A.fo := (gA_fixed.regs .rdx).trans hp.rdx
  have e2 : gA A r m 2 = BitVec.ofNat 64 A.k := (gA_fixed.regs .rcx).trans hp.rcx
  have e8 : gA A r m 8 = A.bo := (gA_fixed.regs .r8).trans hp.r8
  have e9 : gA A r m 9 = BitVec.ofNat 64 A.k := (gA_fixed.regs .r9).trans hp.r9
  have hsc : ∀ q, scratch st1.data 920 q ↔ scratch m 920 q := fun q ↦ by unfold scratch; rw [hrsp]
  have hsr : ∀ q, scratchRet st1.data 920 q ↔ scratchRet m 920 q := fun q ↦ by unfold scratchRet; rw [hrsp]
  let D : DotsAt := ⟨A.fo, A.bo, A.k, A.out⟩
  have hDR : ∀ q, D.R q → (A.O q ∧ ¬ InRange A.out 96 q) ∨ A.R m q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact .inl ⟨.inl hq, ((hp.apart q).1 hq).2⟩
    · exact .inl ⟨.inr (.inl hq), (hp.apart q).2 hq⟩
    · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr (.inr hq)))))))
  have pre : DotsPre D (foldF F r A.s) (foldF G r A.s) st1.data :=
    { rdi := (rg (by decide) r2).trans e5, rsi := (rg (by decide) r3).trans e3, rdx := (rg (by decide) r4).trans e2, rcx := (rg (by decide) r5).trans e8, r8 := (rg (by decide) r6).trans e9
      stack := ⟨by rw [hrsp]; exact hp.stack.1, by rw [hrsp]; exact hp.stack.2.1, fun i hi ↦ by rw [hrsp]; exact hk1 _ (hp.stack.2.2 i hi)⟩
      rule := .of (by rw [hrsp]; exact hp.rule.align) hK.1
      f := hM.1, b := hM.2, fEnd := hp.noWrapO.1, bEnd := hp.noWrapO.2.1
      one := ⟨hp.consts.one.of_agree fun i hi ↦ hK.read hg (.inr (.inr (.inr (.inr (.inl (.inr (.inr (in_of hp.consts.noWrap.2.2 hi)))))))), hp.consts.noWrap.2.2⟩
      out := ⟨fun i hi ↦ hk1 _ (hp.mapped _ (.inr (.inr (in_of hp.noWrapO.2.2 hi)))), hp.noWrapO.2.2⟩
      outApart := fun q hq ↦ ⟨fun h ↦ (hDR q h).elim (fun h ↦ h.2 hq) fun h ↦ (hp.offR q (.inr (.inr hq))).1 h, fun h ↦ (hp.offR q (.inr (.inr hq))).2 ((hsr q).1 h)⟩
      readApart := fun q hq h ↦ (hDR q hq).elim (fun h' ↦ (hp.offR q h'.1).2 ((hsr q).1 h)) fun h' ↦ hp.readOff q h' ((hsr q).1 h) }
  have hl' : Lift tr (dotsRd D st1.data) (dotsWr D st1.data) := fun s P hs ↦ hl s P (hs.mono
    (fun q hq ↦ hq.elim (fun hq ↦ (hDR q hq).elim (fun h ↦ .inr (.inl h.1)) .inl) fun hq ↦ hq.elim (fun hq ↦ .inr (.inl (.inr (.inr hq)))) fun hq ↦ .inr (.inr ((hsr q).1 hq)))
    fun q hq ↦ hq.elim (fun hq ↦ .inl (.inr (.inr hq))) fun hq ↦ .inr ((hsr q).1 hq))
  have hlab : Kraken.label! RoundMsg.dotsSym = Host.addrOf ka := hka.label (show WhirAdjacentDots.code[0]? = some (.label RoundMsg.dotsSym) by decide +kernel)
  obtain ⟨d1, pc1⟩ := st1
  have hpc : pc1 = Host.addrOf ka := Eq.trans (show pc1 = Kraken.label! RoundMsg.dotsSym from hpc) hlab
  subst hpc
  have hret : retOf d1 = retOf m := ProverX64V3Clmul.Runtime.retOf_congr hrsp fun i hi ↦ hK.2 _ fun hn ↦ by
    have hr : scratchRet m 920 (rspOf m + BitVec.ofNat 64 i) := (hg.scrR _).2 (by
      have := hg.rsp
      have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := KeccakGkr.toNat_add_of_lt (by have := this.2; show (rspOf m).toNat + i < _; have : (rspOf m).toNat + 8 ≤ 2 ^ 64 := this; omega)
      rw [e]
      show (rspOf m).toNat - 920 ≤ _ ∧ _ < (rspOf m).toNat + 8
      omega)
    refine hn.elim (fun hs ↦ ?_) fun ho ↦ (hp.offR _ ho).2 hr
    have hs := (hg.scr _).1 hs
    have e : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := KeccakGkr.toNat_add_of_lt (by have : (rspOf m).toNat + 8 ≤ 2 ^ 64 := hg.rsp.2; omega)
    rw [e] at hs
    have : (rspOf m).toNat + i < (rspOf m).toNat := hs.2
    omega
  refine (dotsRun ka hka tr D _ _ d1 pre hl').monoR fun st2 ⟨q1, q2, q3⟩ ↦ ⟨q1.trans hret, by rw [q2, hrsp], ?_⟩
  have keep2 : ∀ q, A.O q → ¬ InRange A.out 96 q → st2.data.dmem.get? q = d1.dmem.get? q := fun q ho hn ↦ q3.same q fun h ↦ h.elim hn fun h ↦
    (hp.offR q ho).2 (LibcWitness.scratch_scratchRet ((hsc q).1 h))
  refine { fo := fun j hj i hi ↦ ?_, bo := fun j hj i hi ↦ ?_, sums := q3.sums, df := q3.df
           same := fun q hn ↦ (q3.same q fun h ↦ hn (h.elim (fun h ↦ .inl (.inr (.inr h))) fun h ↦ .inr ((hsc q).1 h))).trans (hK.2 q fun h ↦ hn (h.elim .inr .inl))
           saved := ⟨fun q hq ↦ (q3.saved.1 q hq).trans ?_, hk1.trans q3.saved.2⟩ }
  · have hq := in_of hp.noWrapO.1 (show 24 * j + i < 24 * A.k by omega)
    exact (keep2 _ (.inl hq) ((hp.apart _).1 hq).2).trans (hM.1 j hj i hi)
  · have hq := in_of hp.noWrapO.2.1 (show 24 * j + i < 24 * A.k by omega)
    exact (keep2 _ (.inr (.inl hq)) ((hp.apart _).2 hq)).trans (hM.2 j hj i hi)
  · have h6 : ∀ q : Reg64, calleeSaved q = true → q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by intro q; cases q <;> simp [calleeSaved]
    have := beq_iff_eq.mp (List.all_eq_true.mp r0 q (h6 q hq))
    exact (rg (by cases q <;> decide) this).trans (gA_fixed.regs q)

public section

omit [Host] in
/-- **The closure meets its contract.** -/
theorem stageRun [Host] {ka : Nat} (hka : Placed WhirAdjacentDots.code ka) : StageRun := by
  intro k hc tr A F G r m hp hl
  have hl : Lift tr (cx A m).Rd (cx A m).Wr := hl
  exact (sE hc hp hl).bindR fun _ h1 ↦ (half hc hp hl h1).bindR fun _ h2 ↦ (sN hc hp hl h2).bindR fun _ h3 ↦ (half hc hp hl h3).bindR fun _ h4 ↦ sX hc hka hp hl h4

#guard_axioms stageRun

end

end ProverX64V3Clmul.Whir.FoldMsg.Stage
