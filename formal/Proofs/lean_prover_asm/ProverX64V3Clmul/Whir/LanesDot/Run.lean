module

public import ProverX64V3Clmul.Whir.LanesDot.State
import all ProverX64V3Clmul.Whir.LanesDot.State
import all ProverX64V3Clmul.Whir.LanesDot.Edges
import all ProverX64V3Clmul.Whir.LanesDot.Walks

/-!
# `whir_lanes::dot` meets its contract (x86-64)

`sE` the entry; `block`, `s151` a block's code and its end; `s167`, `elemT`, `elem6` the elements past the blocks; `s404` the return. `dotRun`: **`DotRun`**.
-/

namespace ProverX64V3Clmul.Whir.LanesDot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.RowsSums
  (F192sAt limb limbN inG Tab in_of noH Term den num_eq nv_lit nv_add nv_mul nv_shl nv_shr nv_ite nv_lt nv_eq nv_not pv_add pv_add' pv_zero alias_eq edgeC mkσG unredZero unredByte unredByte_eq half coef)
open ProverX64V3Clmul.Whir.Slots (Cx Good Regs Keep lookN lookN_named tabOf tabN tabOf_sound tabsC_end limC regsC leafX edgeX edgeC_low atCut valsC same isZero valsC_get valsC_same gOf_low isZero_ev)
open ProverX64V3Clmul.Whir.AdjacentDots (limbN_g den1)

set_option Elab.async false

variable [Host] {A : DotAt} {F G : ℕ → F192} {m : MachineData} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- A given entry of a list. -/
local macro "inL" : tactic => `(tactic| repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)

/-- **An edge**: a leaf of the walk from `A'` is at `B`. -/
theorem next (h : DotPre A F G m) {A' B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 104 (cx A m).Out noH A' P g st) (hR : Regs (cx A m) A' g) {S : SState} (hm : Match (A'.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {new : List (Sym × Nat × Int)} (hok : edgeC σ A' B p S dirtyF dirtyF new = true)
    (hl : limC 104 A' dirtyF dirtyF = true) (hK : Keep (cx A m) st.data) (hR' : Fixed m 104 (gOf σ (A'.envAt k g st.data)) → Regs (cx A m) B (gOf σ (A'.envAt k g st.data)))
    (hal : ∀ q ∈ new, q.1.eval (B.envAt k (gOf σ (A'.envAt k g st.data)) st1.data) =
      (B.envAt k (gOf σ (A'.envAt k g st.data)) st1.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hP : Keep (cx A m) st1.data → P' (gOf σ (A'.envAt k g st.data)) st1.data) : Eventually tr (AtD k (cx A m) B P') st1 :=
  .done _ ⟨_, edgeX (good h) hA hR hm hpc hok hl (hR' (hA.fixed.of_low fun j hj ↦ by simp only [gOf, fixed_sv (by simpa using (edgeC_low hok).2) hj]; rfl)) hal
    (hP ((leafX (good h) hA hR hm (edgeC_low hok).1 hl).1 hK))⟩

/-- A ghost below `18` across an edge. -/
theorem low18 {A' B : Cut2} {σ : List (Nat × Sym)} {p : Nat} {S : SState} {new : List (Sym × Nat × Int)} (hok : edgeC σ A' B p S dirtyF dirtyF new = true) {env : Env}
    {i : Nat} (hi : i < 18) : gOf σ env i = env.vars i := by
  simp only [gOf, fixed_sv (by simpa using (edgeC_low hok).2) hi]; rfl

/-! ## The entry -/

theorem atEntry (h : DotPre A F G m) : At2 k m 104 (cx A m).Out noH entry (fun _ _ ↦ True) (fixedG m 104) ⟨m, Host.addrOf k⟩ := by
  have hf : Fixed m 104 (fixedG m 104) := ⟨fixedG_reg _ _, rfl, BitVec.sub_add_cancel _ _⟩
  have hg := good h
  refine atCut (x := cx A m) hg hf (regs1 h hf (by decide +kernel)) rfl rfl (Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)) trivial
  · obtain ⟨r, -, rfl⟩ := List.mem_map.mp hp
    have hr := (hf.regs r).symm
    cases r
    case rsp =>
      show rspOf m = fixedG m 104 17 + BitVec.ofInt 64 ((104 : Nat) : Int)
      rw [BitVec.ofInt_natCast]
      exact hf.base.symm
    case rdi => exact hr.trans (BitVec.add_zero _).symm
    all_goals exact hr
  · obtain rfl : w = (⟨0, 104, 8, .var 16⟩ : Write) := List.mem_singleton.mp hw
    show m.dmem.get? (fixedG m 104 17 + BitVec.ofNat 64 (104 + i)) = some (Sym.byteOf (fixedG m 104 16) i)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, hf.base, hf.ret]
    refine get?_of_word (fun j hj ↦ ?_) hi
    have := h.stack.2.2 (dotStack + j) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel] at this
  · have hp' : p ∈ [alignFactAt 0 0 16] := hp
    rw [List.mem_singleton.mp hp']
    show (BinOp.apply .and .W64 (fixedG m 104 17 + BitVec.ofInt 64 (0 : Int)) (BitVec.ofNat 64 15)).toNat < 1
    simp only [BinOp.apply, low_W64, ext_W64]
    have h1 : (fixedG m 104 17).toNat + 104 = (rspOf m).toNat := hg.fb hf
    have h2 : (rspOf m).toNat % 16 = 8 := hg.al
    rw [show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and, show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

theorem blks_ev {env : Env} {n : Nat} (h3 : env.vars 3 = BitVec.ofNat 64 n) (h8 : env.vars 8 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : blks.eval env = BitVec.ofNat 64 (n / 8) := by
  have e3 := nv_shr (a := .var 3) h3 hn (n := 3) (by decide)
  have e8 := nv_shr (a := .var 8) h8 hn (n := 3) (by decide)
  exact (nv_ite (nv_not (nv_lt e8 e3 (by omega) (by omega))) e3 e8).trans (num_eq (ite_self _))

/-- **From the entry**: to the first block, past the blocks, or done. -/
theorem sE (hp : Placed WhirLanesDot.code k) (h : DotPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) :
    Eventually tr (fun st ↦ AtD k (cx A m) c404 (P404 A F G m) st ∨ AtD k (cx A m) c167 (P167 A F G m) st ∨ AtD k (cx A m) c23' (P23 A F G m 0) st) ⟨m, Host.addrOf k⟩ := by
  have hA := atEntry (k := k) h
  have hf := hA.fixed
  have hn := h.size
  have hR := regs1 h hf (B := entry) (by decide +kernel)
  have hK : Keep (cx A m) m := ⟨h.rule.2, .refl _ _⟩
  have r3 : (entry.envAt k (fixedG m 104) m).vars 3 = BitVec.ofNat 64 A.n := (hf.regs .rdx).trans h.rdx
  have r8 : (entry.envAt k (fixedG m 104) m).vars 8 = BitVec.ofNat 64 A.n := (hf.regs .r8).trans h.r8
  have v4 : (Sym.var 4).eval (entry.envAt k (fixedG m 104) m) = A.ap := (hf.regs .rsi).trans h.rsi
  have v2 : (Sym.var 2).eval (entry.envAt k (fixedG m 104) m) = A.pp := (hf.regs .rcx).trans h.rcx
  have c3 := cnt_ev r3
  have c8 := cnt_ev r8
  have cm := mn_ev c8 c3 (by omega)
  have cz := isZero_ev cm (by omega)
  have bb := blks_ev r3 r8 (by omega)
  have bz := isZero_ev bb (by omega)
  refine At2.walkR hl hp hA (hR.cutIn (good h) hf) wE ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : A.n / 8 = 0 := of_decide_eq_true (bz.symm.trans hc.2.1)
    have hy : A.n % 8 = 0 := of_decide_eq_true (cz.symm.trans hc.1)
    refine (next (B := c404) (P' := P404 A F G m) h hA hR hm hpc kE_404 (by decide +kernel) hK (fun hf' ↦ regs1 h hf' (by decide +kernel)) (fun q hq ↦ by cases hq)
      fun hK' ↦ ⟨hK', fun i hi ↦ ?_⟩).monoR fun _ h ↦ .inl h
    rw [accC6_get vE_404 hi, show A.n = 0 by omega]
    exact (uW_zero hi).symm
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : A.n / 8 = 0 := of_decide_eq_true (bz.symm.trans hc.2.1)
    have hy : ¬ A.n % 8 = 0 := of_decide_eq_false (cz.symm.trans hc.1)
    have hv := vE_167
    simp only [Bool.and_eq_true] at hv
    refine (next (B := c167) (P' := P167 A F G m) h hA hR hm hpc kE_167 (by decide +kernel) hK (fun hf' ↦ regs1 h hf' (by decide +kernel)) (fun q hq ↦ by cases hq)
      fun hK' ↦ ⟨hK', by omega, (valsC_get hv.1 (by inL)).trans cm, fun i hi ↦ ?_⟩).monoR fun _ h ↦ .inr (.inl h)
    rw [accC6_get hv.2 hi, hz]
    exact (uW_zero hi).symm
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : ¬ A.n / 8 = 0 := of_decide_eq_false (bz.symm.trans hc.1)
    have hv := vE_23
    simp only [Bool.and_eq_true] at hv
    have v : ∀ {j : Nat} {s : Sym}, (j, s) ∈ _ → gOf gE_23 (entry.envAt k (fixedG m 104) m) j = s.eval _ := fun hj ↦ valsC_get (env := entry.envAt k (fixedG m 104) m) hv.1 hj
    have g1 : gOf gE_23 (entry.envAt k (fixedG m 104) m) 61 = A.ap + BitVec.ofNat 64 (192 * 0) := (v (by inL)).trans ((pv_add (pv_zero v4) (nv_lit 0)).trans rfl)
    have g2 : gOf gE_23 (entry.envAt k (fixedG m 104) m) 62 = A.pp + BitVec.ofNat 64 (192 * 0) := (v (by inL)).trans ((pv_add (pv_zero v2) (nv_lit 0)).trans rfl)
    have g7 : gOf gE_23 (entry.envAt k (fixedG m 104) m) 47 = A.pp + BitVec.ofNat 64 160 := (v (by inL)).trans ((pv_add (pv_zero v2) (nv_lit 160)).trans (by rw [Nat.zero_add]))
    have g8 : gOf gE_23 (entry.envAt k (fixedG m 104) m) 48 = A.ap + BitVec.ofNat 64 160 := (v (by inL)).trans ((pv_add (pv_zero v4) (nv_lit 160)).trans (by rw [Nat.zero_add]))
    have g0 : gOf gE_23 (entry.envAt k (fixedG m 104) m) 60 = BitVec.ofNat 64 (192 * 0) := (v (by inL)).trans (nv_lit 0)
    have bs := nv_shl bb (n := 6) (by decide)
    refine (next (B := c23') (P' := P23 A F G m 0) h hA hR hm hpc kE_23 (by decide +kernel) hK (fun hf' ↦ regs2 h hf' (o := 192 * 0) (sz := 192) (by omega) (by decide) g1 g2 (by decide +kernel))
      (fun q hq ↦ ?_) fun hK' ↦
      { keep := hK', hj := by omega, g47 := g7, g48 := g8, g60 := g0, g61 := g1, g62 := g2,
        g44 := (v (by inL)).trans c3, g45 := (v (by inL)).trans c8,
        g46 := (v (by inL)).trans ((nv_add bs (nv_mul bs 2)).trans (num_eq (by omega))), acc := fun i hi ↦ (accC6_get hv.2 hi).trans (uW_zero hi).symm }).monoR fun _ h ↦ .inr (.inr h)
    have hq' : q ∈ [(ad (.var 48) (.var 60), 2, (160 : Int)), (ad (.var 47) (.var 60), 3, 160)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact alias_eq (pv_add g8 g0) g1 (by decide)
    · exact alias_eq (pv_add g7 g0) g2 (by decide)

/-! ## A block -/

/-- **From one cut of a block's code to the next.** -/
theorem stage (hp : Placed WhirLanesDot.code k) (h : DotPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {j : Nat} {g0 : Nat → BitVec 64} {d0 : MachineData}
    (h0 : P23 A F G m j g0 d0) {A' B : Cut2} {S : SState} {σ : List (Nat × Sym)} {e : Tab} (gs : List Nat)
    (hw : run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts A'.i A'.S = some [⟨[], S, .at B.i⟩]) (hok : edgeC σ A' B 4 S dirtyF dirtyF [] = true)
    (hσ : σ.all (fun p ↦ decide (160 ≤ p.1)) = true) (hli : limC 104 A' dirtyF dirtyF = true)
    (hRA : regsC 104 A' [(61, 192), (62, 192)] [(5, 48)] = true) (hRB : regsC 104 B [(61, 192), (62, 192)] [(5, 48)] = true)
    {st : MachineState} (hA : AtD k (cx A m) A' (PB A m g0 e) st) : Eventually tr (AtD k (cx A m) B (PB A m g0 (tabOf 54 σ gs e))) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hj := h0.hj
  have rg : ∀ {g : Nat → BitVec 64} {C : Cut2}, (∀ i < 154, g i = g0 i) → regsC 104 C [(61, 192), (62, 192)] [(5, 48)] = true → Fixed m 104 g → Regs (cx A m) C g :=
    fun e hC hf ↦ regs2 h hf (o := 192 * j) (sz := 192) (by omega) (by decide) ((e _ (by decide)).trans h0.g61) ((e _ (by decide)).trans h0.g62) hC
  have hR := rg hP.low hRA hA.fixed
  have hlow : ∀ i < 154, gOf σ (A'.envAt k g st.data) i = g i := fun i hi ↦ gOf_low hσ (by omega)
  have hlow' : ∀ i < 154, gOf σ (A'.envAt k g st.data) i = g0 i := fun i hi ↦ (hlow i hi).trans (hP.low i hi)
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) hw ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  refine next h hA hR hm hpc hok hli hP.keep (rg hlow' hRB) (fun q hq ↦ by cases hq) fun hK ↦ ⟨hK, hlow', fun i l hi ↦ ?_⟩
  by_cases hc : 100 ≤ i ∧ i < 100 + 54
  · refine (hlow i (by omega)).trans (hP.tab i l ?_)
    rw [lookN_named hc] at hi ⊢
    exact hi
  · unfold lookN at hi
    rw [ite_eq_right hc] at hi
    exact tabOf_sound (env := A'.envAt k g st.data) hP.tab hi

omit [Host] in
theorem look_nil {g : Nat → BitVec 64} : ∀ j l, lookN 54 [] j = some l → g j = den (limbN (inG g)) l := fun j l hj ↦ by
  unfold lookN at hj
  split at hj
  · cases hj
    rw [den1, limbN_g]
    exact congrArg g (by omega)
  · cases hj

/-- **A block's code.** -/
theorem block (hp : Placed WhirLanesDot.code k) (h : DotPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m 104 (cx A m).Out noH c23 (P23 A F G m j) g st) : Eventually tr (AtD k (cx A m) c151 (PB A m g (tabN 54 blockSteps [] 5))) st := by
  have h0 := hA.p
  have hA0 : AtD k (cx A m) c23 (PB A m g []) st := ⟨g, hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, h0.keep, fun _ _ ↦ rfl, look_nil⟩
  refine Eventually.bindR (stage hp h hl h0 (List.range' 160 12) w23 k50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA0) fun _ hA ↦ ?_
  refine Eventually.bindR (stage hp h hl h0 (List.range' 160 24) w50 k74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun _ hA ↦ ?_
  refine Eventually.bindR (stage hp h hl h0 (List.range' 160 36) w74 k98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun _ hA ↦ ?_
  refine Eventually.bindR (stage hp h hl h0 (List.range' 160 48) w98 k122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun _ hA ↦ ?_
  exact stage hp h hl h0 (List.range' 212 6) w122 k151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

omit [Host] in
/-- **The sum with a block's products.** -/
theorem block_acc {j : Nat} {g0 g : Nat → BitVec 64} {d d0 : MachineData} (h0 : P23 A F G m j g0 d0) (hF : ∀ q < 8, inG g0 q = F (8 * j + q))
    (hG : ∀ q < 8, inG g0 (8 + q) = G (8 * j + q)) (hB : PB A m g0 (tabN 54 blockSteps [] 5) g d) {i : Nat} (hi : i < 6) :
    g (212 + i) = uW (dotU F G (8 * (j + 1))) i := by
  obtain ⟨l, hl, he⟩ := endC6_sound (tabsC_end blockTabs 5 rfl) hi
  rw [hB.tab (212 + i) l (by unfold lookN; rw [ite_eq_right (by omega)]; exact hl), he,
    den_dotT (u := dotU F G (8 * j)) ((limbN_g g0 _).trans ((congrArg g0 (by omega)).trans (h0.acc i hi))) hi 8, dotU_congr (fun q hq ↦ hF q hq) fun q hq ↦ hG q hq, dotU_add]
  rfl

/-- **After a block**: the next one, the elements past the blocks, or done. -/
theorem s151 (hp : Placed WhirLanesDot.code k) (h : DotPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {j : Nat} {g0 : Nat → BitVec 64} {d0 : MachineData}
    (h0 : P23 A F G m j g0 d0) (hF : ∀ q < 8, inG g0 q = F (8 * j + q)) (hG : ∀ q < 8, inG g0 (8 + q) = G (8 * j + q)) {st : MachineState}
    (hA : AtD k (cx A m) c151 (PB A m g0 (tabN 54 blockSteps [] 5)) st) :
    Eventually tr (fun st ↦ AtD k (cx A m) c404 (P404 A F G m) st ∨ AtD k (cx A m) c167 (P167 A F G m) st ∨ AtD k (cx A m) c23' (P23 A F G m (j + 1)) st) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hj := h0.hj
  have hn := h.size
  have lo := hP.low
  have hR := regs2 h hA.fixed (B := c151) (o := 192 * j) (sz := 192) (by omega) (by decide) ((lo _ (by decide)).trans h0.g61) ((lo _ (by decide)).trans h0.g62) (by decide +kernel)
  have e60 : (Sym.var 60).eval (c151.envAt k g st.data) = BitVec.ofNat 64 (192 * j) := (lo _ (by decide)).trans h0.g60
  have e46 : (Sym.var 46).eval (c151.envAt k g st.data) = BitVec.ofNat 64 (192 * (A.n / 8)) := (lo _ (by decide)).trans h0.g46
  have e44 : (Sym.var 44).eval (c151.envAt k g st.data) = BitVec.ofNat 64 (A.n % 8) := (lo _ (by decide)).trans h0.g44
  have e45 : (Sym.var 45).eval (c151.envAt k g st.data) = BitVec.ofNat 64 (A.n % 8) := (lo _ (by decide)).trans h0.g45
  have o1 := nv_add (nv_lit 192) e60
  have vz := nv_not (nv_eq e46 o1 (by omega) (by omega))
  have cm := mn_ev e45 e44 (by omega)
  have cz := nv_not (isZero_ev cm (by omega))
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) w151 ⟨trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have hz : ¬ 192 * (A.n / 8) = 192 + 192 * j := of_decide_eq_true (vz.symm.trans hc.1)
    have hv := v151_23
    simp only [Bool.and_eq_true] at hv
    have v : ∀ {j : Nat} {s : Sym}, (j, s) ∈ _ → gOf g151_23 (c151.envAt k g st.data) j = s.eval _ := fun hj ↦ valsC_get (env := c151.envAt k g st.data) hv.1 hj
    have v4 : (Sym.var 4).eval (c151.envAt k g st.data) = A.ap := (hA.fixed.regs .rsi).trans h.rsi
    have v2 : (Sym.var 2).eval (c151.envAt k g st.data) = A.pp := (hA.fixed.regs .rcx).trans h.rcx
    have o2 : (ad (.lit 192) (.var 60)).eval (c151.envAt k g st.data) = BitVec.ofNat 64 (192 * (j + 1)) := o1.trans (num_eq (by omega))
    have g1 : gOf g151_23 (c151.envAt k g st.data) 61 = A.ap + BitVec.ofNat 64 (192 * (j + 1)) := (v (by inL)).trans ((pv_add (pv_zero v4) o2).trans (by rw [Nat.zero_add]))
    have g2 : gOf g151_23 (c151.envAt k g st.data) 62 = A.pp + BitVec.ofNat 64 (192 * (j + 1)) := (v (by inL)).trans ((pv_add (pv_zero v2) o2).trans (by rw [Nat.zero_add]))
    have g7 : gOf g151_23 (c151.envAt k g st.data) 47 = A.pp + BitVec.ofNat 64 160 := (v (s := .var 47) (by inL)).trans ((lo _ (by decide)).trans h0.g47)
    have g8 : gOf g151_23 (c151.envAt k g st.data) 48 = A.ap + BitVec.ofNat 64 160 := (v (s := .var 48) (by inL)).trans ((lo _ (by decide)).trans h0.g48)
    have gO : gOf g151_23 (c151.envAt k g st.data) 60 = BitVec.ofNat 64 (192 * (j + 1)) := (v (by inL)).trans o2
    refine (next (B := c23') (P' := P23 A F G m (j + 1)) h hA hR hm hpc k151_23 (by decide +kernel) hP.keep
      (fun hf' ↦ regs2 h hf' (o := 192 * (j + 1)) (sz := 192) (by omega) (by decide) g1 g2 (by decide +kernel)) (fun q hq ↦ ?_) fun hK' ↦
      { keep := hK', hj := by omega, g47 := g7, g48 := g8, g60 := gO, g61 := g1, g62 := g2, g44 := (v (by inL)).trans e44, g45 := (v (by inL)).trans e45,
        g46 := (v (by inL)).trans e46, acc := fun i hi ↦ (accC6_get hv.2 hi).trans (block_acc h0 hF hG hP hi) }).monoR fun _ h ↦ .inr (.inr h)
    have hq' : q ∈ [(ad (.var 48) (.var 60), 2, (160 : Int)), (ad (.var 47) (.var 60), 3, 160)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl
    · exact alias_eq (pv_add g8 gO) g1 (by push_cast; omega)
    · exact alias_eq (pv_add g7 gO) g2 (by push_cast; omega)
  all_goals
    rintro st1 ⟨hm, hc, hpc⟩
    have hz : 192 * (A.n / 8) = 192 + 192 * j := Decidable.not_not.mp (of_decide_eq_false (vz.symm.trans hc.2.1))
    have hb : j + 1 = A.n / 8 := by omega
  · have hy : ¬ A.n % 8 = 0 := of_decide_eq_true (cz.symm.trans hc.1)
    have hv := v151_167
    simp only [Bool.and_eq_true] at hv
    exact (next (B := c167) (P' := P167 A F G m) h hA hR hm hpc k151_167 (by decide +kernel) hP.keep (fun hf' ↦ regs1 h hf' (by decide +kernel)) (fun q hq ↦ by cases hq)
      fun hK' ↦ ⟨hK', by omega, (valsC_get hv.1 (by inL)).trans cm, fun i hi ↦ (accC6_get hv.2 hi).trans ((block_acc h0 hF hG hP hi).trans (by rw [hb]))⟩).monoR fun _ h ↦ .inr (.inl h)
  · have hy : A.n % 8 = 0 := Decidable.not_not.mp (of_decide_eq_false (cz.symm.trans hc.1))
    exact (next (B := c404) (P' := P404 A F G m) h hA hR hm hpc k151_404 (by decide +kernel) hP.keep (fun hf' ↦ regs1 h hf' (by decide +kernel)) (fun q hq ↦ by cases hq)
      fun hK' ↦ ⟨hK', fun i hi ↦ (accC6_get v151_404 hi).trans ((block_acc h0 hF hG hP hi).trans (by rw [show 8 * (j + 1) = A.n by omega]))⟩).monoR fun _ h ↦ .inl h

/-- **The blocks from block `j` on.** -/
theorem allBlocks (hp : Placed WhirLanesDot.code k) (h : DotPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) : ∀ (r j : Nat), j + r = A.n / 8 → ∀ {st : MachineState},
    AtD k (cx A m) c23' (P23 A F G m j) st → Eventually tr (fun st ↦ AtD k (cx A m) c404 (P404 A F G m) st ∨ AtD k (cx A m) c167 (P167 A F G m) st) st
  | 0, j, hr, st, ⟨g, hA⟩ => by have := hA.p.hj; omega
  | r + 1, j, hr, st, hA => by
    have hj : j < A.n / 8 := by obtain ⟨g, hA⟩ := hA; exact hA.p.hj
    obtain ⟨g, hA, hF, hG⟩ := named h (c := 8) (s := 8 * j) elt23 hA (by omega)
      (fun hP ↦ ⟨hP.keep, hP.g61.trans (by rw [← Nat.mul_assoc]), hP.g62.trans (by rw [← Nat.mul_assoc])⟩)
      fun {g g' d} hP e ↦
      { keep := hP.keep, hj := hP.hj, g44 := (e _ (by decide)).trans hP.g44, g45 := (e _ (by decide)).trans hP.g45, g46 := (e _ (by decide)).trans hP.g46,
        g47 := (e _ (by decide)).trans hP.g47, g48 := (e _ (by decide)).trans hP.g48, g60 := (e _ (by decide)).trans hP.g60, g61 := (e _ (by decide)).trans hP.g61,
        g62 := (e _ (by decide)).trans hP.g62, acc := fun i hi ↦ (e _ (by omega)).trans (hP.acc i hi) }
    have h0 := hA.p
    exact Eventually.bindR (block hp h hl hA) fun st2 hA ↦ Eventually.bindR (s151 hp h hl h0 hF hG hA) fun st3 hA ↦ hA.elim (fun hA ↦ .done _ (.inl hA)) fun hA ↦
      hA.elim (fun hA ↦ .done _ (.inr hA)) fun hA ↦ allBlocks hp h hl r (j + 1) (by omega) hA

/-! ## The elements past the blocks -/

/-- **Their place.** -/
theorem s167 (hp : Placed WhirLanesDot.code k) (h : DotPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {st : MachineState} (hA : AtD k (cx A m) c167 (P167 A F G m) st) :
    Eventually tr (AtD k (cx A m) (tc' 0) (PT A F G m 0)) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hpos := hP.pos
  have hn := h.size
  have hR := regs1 h hA.fixed (B := c167) (by decide +kernel)
  have v4 : (Sym.var 4).eval (c167.envAt k g st.data) = A.ap := (hA.fixed.regs .rsi).trans h.rsi
  have v2 : (Sym.var 2).eval (c167.envAt k g st.data) = A.pp := (hA.fixed.regs .rcx).trans h.rcx
  have p3 := past_ev (env := c167.envAt k g st.data) (j := 3) ((hA.fixed.regs .rdx).trans h.rdx) hn
  have p8 := past_ev (env := c167.envAt k g st.data) (j := 8) ((hA.fixed.regs .r8).trans h.r8) hn
  have f4 := (pv_add (pv_zero v4) p3).trans (by rw [Nat.zero_add])
  have f2 := (pv_add (pv_zero v2) p8).trans (by rw [Nat.zero_add])
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) w167 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  have hv := v167
  simp only [Bool.and_eq_true] at hv
  have v : ∀ {j : Nat} {s : Sym}, (j, s) ∈ _ → gOf g167 (c167.envAt k g st.data) j = s.eval _ := fun hj ↦ valsC_get (env := c167.envAt k g st.data) hv.1 hj
  have g9 := (v (j := 49) (by inL)).trans f4
  have g0 := (v (j := 50) (by inL)).trans f2
  have g1 := (v (j := 61) (by inL)).trans f4
  have g2 := (v (j := 62) (by inL)).trans f2
  refine next h hA hR hm hpc k167 (by decide +kernel) hP.keep (fun hf' ↦ regs2 h hf' (o := 192 * (A.n / 8)) (sz := 24) (by omega) (by decide) g1 g2 (by decide +kernel)) (fun q hq ↦ ?_) fun hK' ↦
    { keep := hK', hq := hpos, g49 := g9, g50 := g0, g51 := (v (s := .var 51) (by inL)).trans hP.g51, g61 := g1, g62 := g2, acc := fun i hi ↦ (accC6_get hv.2 hi).trans (hP.acc i hi) }
  have hq' : q ∈ [(Sym.var 49, 2, (-(24 * 0 : Nat) : Int)), (.var 50, 3, -(24 * 0 : Nat))] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl
  · exact alias_eq g9 g1 (by push_cast; omega)
  · exact alias_eq g0 g2 (by push_cast; omega)

/-- **Element `q`'s words named.** -/
theorem namesT (h : DotPre A F G m) {q : Nat} (hq : q < 7) {st : MachineState} (hA : AtD k (cx A m) (tc' q) (PT A F G m q) st) :
    ∃ g, At2 k m 104 (cx A m).Out noH (tc q) (PT A F G m q) g st ∧ (∀ j < 1, inG g j = F (8 * (A.n / 8) + q + j)) ∧ ∀ j < 1, inG g (1 + j) = G (8 * (A.n / 8) + q + j) := by
  have hqn : q < A.n % 8 := by obtain ⟨g, hA⟩ := hA; exact hA.p.hq
  exact named h (c := 1) (s := 8 * (A.n / 8) + q) (List.all_eq_true.mp eltT q (List.mem_range.mpr hq)) hA (by omega)
    (fun hP ↦ ⟨hP.keep, hP.g61.trans (by rw [Nat.mul_add, ← Nat.mul_assoc]), hP.g62.trans (by rw [Nat.mul_add, ← Nat.mul_assoc])⟩)
    fun {g g' d} hP e ↦
    { keep := hP.keep, hq := hP.hq, g49 := (e _ (by decide)).trans hP.g49, g50 := (e _ (by decide)).trans hP.g50, g51 := (e _ (by decide)).trans hP.g51,
      g61 := (e _ (by decide)).trans hP.g61, g62 := (e _ (by decide)).trans hP.g62, acc := fun i hi ↦ (e _ (by omega)).trans (hP.acc i hi) }

/-- The sum with one product more, from the table of an edge. -/
theorem elem_acc {q : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : PT A F G m q g d) (hF : ∀ j < 1, inG g j = F (8 * (A.n / 8) + q + j))
    (hG : ∀ j < 1, inG g (1 + j) = G (8 * (A.n / 8) + q + j)) {σ : List (Nat × Sym)} {env : Env} (he : env.vars = g)
    (hT : endC6 148 (fun i ↦ dotT 1 48 i 1) (tabOf 54 σ (List.range' 148 6) []) = true) {i : Nat} (hi : i < 6) :
    gOf σ env (148 + i) = uW (dotU F G (8 * (A.n / 8) + (q + 1))) i := by
  subst he
  obtain ⟨l, hl, hd⟩ := endC6_sound hT hi
  rw [tabOf_sound (env := env) (b := limbN (inG env.vars)) look_nil hl, hd,
    den_dotT (u := dotU F G (8 * (A.n / 8) + q)) ((limbN_g _ _).trans ((congrArg env.vars (by omega)).trans (hP.acc i hi))) hi 1, dotU_congr (fun j hj ↦ hF j hj) fun j hj ↦ hG j hj, dotU_add]
  rfl

/-- **Done after element `q`.** -/
theorem elemD (h : DotPre A F G m) {q : Nat} (hq : q < 7) (hl : A.n % 8 = q + 1) {S : SState} (hck : doneC q S = true) {g : Nat → BitVec 64} {st st1 : MachineState}
    (hA : At2 k m 104 (cx A m).Out noH (tc q) (PT A F G m q) g st) (hF : ∀ j < 1, inG g j = F (8 * (A.n / 8) + q + j)) (hG : ∀ j < 1, inG g (1 + j) = G (8 * (A.n / 8) + q + j))
    (hm : Match ((tc q).envAt k g st.data) S st1.data) (hpc : st1.pc = Host.addrOf (k + 404)) : Eventually tr (AtD k (cx A m) c404 (P404 A F G m)) st1 := by
  simp only [doneC, Bool.and_eq_true] at hck
  have hT := List.all_eq_true.mp eltT q (List.mem_range.mpr hq)
  simp only [eltC, Bool.and_eq_true] at hT
  have hP := hA.p
  have hR := regs2 h hA.fixed (B := tc q) (o := 192 * (A.n / 8) + 24 * q) (sz := 24) (by omega) (by decide) hP.g61 hP.g62 hT.1.2
  exact next (B := c404) (P' := P404 A F G m) h hA hR hm hpc hck.1 hT.1.1.2 hP.keep (fun hf' ↦ regs1 h hf' (by decide +kernel)) (fun q hq ↦ by cases hq)
    fun hK' ↦ ⟨hK', fun i hi ↦ (elem_acc hP hF hG rfl hck.2 hi).trans (by rw [show 8 * (A.n / 8) + (q + 1) = A.n by omega])⟩

/-- **Element `q < 6`**: then done, or the next one. -/
theorem elemT (hp : Placed WhirLanesDot.code k) (h : DotPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {q : Nat} (hq : q < 6) {S0 S1 : SState}
    (hw : run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts (tc q).i (tc q).S =
      some [⟨[(.cmp .eq .W32 (.var 51) (.lit (q + 1)), true)], S0, .at 404⟩, ⟨[(.cmp .eq .W32 (.var 51) (.lit (q + 1)), false)], S1, .at (tc' (q + 1)).i⟩])
    (hck : tailC q S0 S1 = true) {st : MachineState} (hA : AtD k (cx A m) (tc' q) (PT A F G m q) st) :
    Eventually tr (fun st ↦ AtD k (cx A m) c404 (P404 A F G m) st ∨ AtD k (cx A m) (tc' (q + 1)) (PT A F G m (q + 1)) st) st := by
  obtain ⟨g, hA, hF, hG⟩ := namesT h (by omega) hA
  have hP := hA.p
  have hqn := hP.hq
  simp only [tailC, Bool.and_eq_true] at hck
  obtain ⟨hd, ⟨⟨k1, t1⟩, hv⟩, r1⟩ := hck
  have hT := List.all_eq_true.mp eltT q (List.mem_range.mpr (by omega))
  simp only [eltC, Bool.and_eq_true] at hT
  have hR := regs2 h hA.fixed (B := tc q) (o := 192 * (A.n / 8) + 24 * q) (sz := 24) (by omega) (by decide) hP.g61 hP.g62 hT.1.2
  have ec := eq32 (env := (tc q).envAt k g st.data) (j := 51) (c := A.n % 8) (v := q + 1) hP.g51 (by omega) (by omega)
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) hw ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    exact (elemD h (by omega) (of_decide_eq_true (ec.symm.trans hc.1)) hd hA hF hG hm hpc).monoR fun _ h ↦ .inl h
  · rintro st1 ⟨hm, hc, hpc⟩
    have hne : ¬ A.n % 8 = q + 1 := of_decide_eq_false (ec.symm.trans hc.1)
    have v : ∀ {j : Nat} {s : Sym}, (j, s) ∈ _ → gOf (gN q S1) ((tc q).envAt k g st.data) j = s.eval _ := fun hj ↦ valsC_get (env := (tc q).envAt k g st.data) hv hj
    have e1 : (Sym.var 61).eval ((tc q).envAt k g st.data) = _ := hP.g61
    have e2 : (Sym.var 62).eval ((tc q).envAt k g st.data) = _ := hP.g62
    have g1 : gOf (gN q S1) ((tc q).envAt k g st.data) 61 = A.ap + BitVec.ofNat 64 (192 * (A.n / 8) + 24 * (q + 1)) :=
      (v (by inL)).trans ((pv_add e1 (nv_lit 24)).trans (by rw [Nat.add_assoc, Nat.mul_succ]))
    have g2 : gOf (gN q S1) ((tc q).envAt k g st.data) 62 = A.pp + BitVec.ofNat 64 (192 * (A.n / 8) + 24 * (q + 1)) :=
      (v (by inL)).trans ((pv_add e2 (nv_lit 24)).trans (by rw [Nat.add_assoc, Nat.mul_succ]))
    have g9 : gOf (gN q S1) ((tc q).envAt k g st.data) 49 = _ := (v (s := .var 49) (by inL)).trans hP.g49
    have g0 : gOf (gN q S1) ((tc q).envAt k g st.data) 50 = _ := (v (s := .var 50) (by inL)).trans hP.g50
    refine (next (B := tc' (q + 1)) (P' := PT A F G m (q + 1)) h hA hR hm hpc k1 hT.1.1.2 hP.keep
      (fun hf' ↦ regs2 h hf' (o := 192 * (A.n / 8) + 24 * (q + 1)) (sz := 24) (by omega) (by decide) g1 g2 r1) (fun p hp ↦ ?_) fun hK' ↦
      { keep := hK', hq := by omega, g49 := g9, g50 := g0, g51 := (v (s := .var 51) (by inL)).trans hP.g51, g61 := g1, g62 := g2, acc := fun i hi ↦ elem_acc hP hF hG rfl t1 hi }).monoR fun _ h ↦ .inr h
    have hp' : p ∈ [(Sym.var 49, 2, (-(24 * (q + 1) : Nat) : Int)), (.var 50, 3, -(24 * (q + 1) : Nat))] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact alias_eq g9 g1 (by push_cast; omega)
    · exact alias_eq g0 g2 (by push_cast; omega)

/-- **The seventh element**: then done. -/
theorem elem6 (hp : Placed WhirLanesDot.code k) (h : DotPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {st : MachineState} (hA : AtD k (cx A m) (tc' 6) (PT A F G m 6) st) :
    Eventually tr (AtD k (cx A m) c404 (P404 A F G m)) st := by
  obtain ⟨g, hA, hF, hG⟩ := namesT h (by decide) hA
  have hP := hA.p
  have hqn := hP.hq
  have hR := regs2 h hA.fixed (B := tc 6) (o := 192 * (A.n / 8) + 24 * 6) (sz := 24) (by omega) (by decide) hP.g61 hP.g62 (by decide +kernel)
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) t6 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  exact elemD h (by decide) (by omega) ck6 hA hF hG hm hpc

/-- **All elements past the blocks.** -/
theorem allElems (hp : Placed WhirLanesDot.code k) (h : DotPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {st : MachineState} (hA : AtD k (cx A m) (tc' 0) (PT A F G m 0) st) :
    Eventually tr (AtD k (cx A m) c404 (P404 A F G m)) st :=
  (elemT hp h hl (by decide) t0 ck0 hA).bindR fun _ h0 ↦ h0.elim (.done _) fun hA ↦ (elemT hp h hl (by decide) t1 ck1 hA).bindR fun _ h0 ↦ h0.elim (.done _) fun hA ↦
    (elemT hp h hl (by decide) t2 ck2 hA).bindR fun _ h0 ↦ h0.elim (.done _) fun hA ↦ (elemT hp h hl (by decide) t3 ck3 hA).bindR fun _ h0 ↦ h0.elim (.done _) fun hA ↦
      (elemT hp h hl (by decide) t4 ck4 hA).bindR fun _ h0 ↦ h0.elim (.done _) fun hA ↦ (elemT hp h hl (by decide) t5 ck5 hA).bindR fun _ h0 ↦ h0.elim (.done _) fun hA ↦ elem6 hp h hl hA

/-! ## The return -/

omit [Host] in
theorem out_ok : ((List.range 6).all fun i ↦ wordOk [] [] c404.toCut c404.toCut w404.S0 ⟨1, 8 * i, 8, .var (148 + i)⟩) = true := by decide +kernel

/-- **The return**: the sum is written. -/
theorem s404 (hp : Placed WhirLanesDot.code k) (h : DotPre A F G m) (hl : Lift tr (cx A m).Rd (cx A m).Wr) {st : MachineState} (hA : AtD k (cx A m) c404 (P404 A F G m) st) :
    Eventually tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ DotPost A F G m st.data) st := by
  obtain ⟨g, hA⟩ := hA
  have hP := hA.p
  have hR := regs1 h hA.fixed (B := c404) (by decide +kernel)
  refine At2.walkR hl hp hA (hR.cutIn (good h) hA.fixed) w404 ⟨trivial, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  obtain ⟨e1, e2, e3, -⟩ := hA.exit hm hpc kX
  have hw : writesWithin w404.S0 dirtyO = true := by
    have := kX; simp only [exitOk, Bool.and_eq_true] at this; exact this.2
  have hK := (leafX (lf := dirtyO) (good h) hA hR hm hw (show limC 104 c404 dirtyO dirtyO = true by decide +kernel)).1 hP.keep
  refine .done _ ⟨e1, e2, fun i hi ↦ ?_, hK.2.mono fun q hq ↦ hq.symm, e3, hK.1⟩
  have hv : GOk [] [] (c404.envAt k g st.data) g := fun _ _ ↦ rfl
  obtain ⟨r', b, nA, -, -, -, hb, hby⟩ := wordOk_bytes (B := c404.toCut) (d' := st.data) (ret' := (Host.addrOf (k + c404.ret)).toBitVec) hv hm
    (List.all_eq_true.mp out_ok (i / 8) (List.mem_range.mpr (by omega)))
  have hb0 : A.out = b := ((hA.fixed.regs .rdi).trans h.rdi).symm.trans hb
  have := hby (i % 8) (by show i % 8 < 8; omega)
  rw [← hb0] at this
  rw [unredByte_eq _ hi, show half (decide (i / 8 % 2 = 1)) (coef (dotU F G A.n) (i / 16)) = uW (dotU F G A.n) (i / 8) by unfold uW; rw [show i / 8 / 2 = i / 16 by omega],
    ← hP.acc (i / 8) (by omega)]
  rw [show 8 * (i / 8) + i % 8 = i by omega] at this
  exact this

public section

/-- **`dot` meets its contract**, within any step relation that takes its confined steps. -/
theorem dotRun : DotRun := by
  intro k hp tr A F G m h hl
  have hl : Lift tr (cx A m).Rd (cx A m).Wr := hl
  have fin : ∀ {st : MachineState}, AtD k (cx A m) c404 (P404 A F G m) st ∨ AtD k (cx A m) c167 (P167 A F G m) st →
      Eventually tr (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ DotPost A F G m st.data) st :=
    fun hA ↦ hA.elim (s404 hp h hl) fun hA ↦ (s167 hp h hl hA).bindR fun _ hA ↦ (allElems hp h hl hA).bindR fun _ ↦ s404 hp h hl
  exact (sE hp h hl).bindR fun _ hA ↦ hA.elim (fun hA ↦ fin (.inl hA)) fun hA ↦ hA.elim (fun hA ↦ fin (.inr hA)) fun hA ↦
    (allBlocks hp h hl _ 0 (Nat.zero_add _) hA).bindR fun _ ↦ fin

#guard_axioms dotRun

end

end ProverX64V3Clmul.Whir.LanesDot
