module

public import ProverX64V3Clmul.Whir.FillStrips.Search

/-!
# The sparse transform's first pass: the zeros of a window, and its vector `local`

- `DW`: the words of `data`. `zeroF`: **the zeros of `data`**, from the cut `cC` to the cut `cF0`.
- `LAt`: the cut `cAl` after the `malloc` of `local`, where the code goes over the window's nonzeros. `toL`: **the call of `malloc`**, to there, or a refused allocation.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 sub64 mul64 ofNat_inj)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub)

@[expose] public section

/-- **The words of `data`.** -/
abbrev DW (b1 : BitVec 64 × Nat) (f : Nat → BitVec 64) (d : DataMem) : Prop := WA b1.1 f 3072 d

/-- The number of the window's nonzeros. -/
def cnt' (D : FillData) (w : Nat) : Nat := D.first (w + 1) - D.first w

/-- **What the ghosts say of a window with its vector `local`** in the block `b2`: `54` the number of its nonzeros, `56` the first one's place. -/
structure Loc (A : FillAt) (D : FillData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (w : Nat) (g : Nat → BitVec 64) : Prop extends Win c b1 w g where
  g51 : g 51 = b2.1
  g54 : g 54 = BitVec.ofNat 64 (cnt' D w)
  g56 : g 56 = A.nzB + BitVec.ofNat 64 (32 * D.first w)

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {d : DataMem} {b1 : BitVec 64 × Nat} {w : Nat} {g : Nat → BitVec 64}

/-- **An occupied window's nonzeros**: one at least, and all in the list. -/
theorem first_lt (f : D.Fit) (hw : w < D.wins) (ho : D.occ.getD w false = true) : D.first w < D.first (w + 1) ∧ D.first (w + 1) ≤ D.nz.length := by
  obtain ⟨pv, h1, h2⟩ := (f.iff w hw).1 ho
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
  have e : pos D i = D.nz[i].1 := by unfold pos; rw [List.getD_eq_getElem _ _ hi]
  have a1 := lt_cntB f (w <<< 10) i
  have a2 := lt_cntB f ((w + 1) <<< 10) i
  have a3 := lt_cntB f ((w + 1) <<< 10) D.nz.length
  rw [Nat.shiftLeft_eq, e] at a1 a2
  rw [Nat.shiftLeft_eq] at a3
  show cntB D (w <<< 10) < cntB D ((w + 1) <<< 10) ∧ cntB D ((w + 1) <<< 10) ≤ _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have h3 : i < cntB D ((w + 1) * 2 ^ 10) := a2.2 ⟨hi, by omega⟩
  have h4 : ¬ i < cntB D (w * 2 ^ 10) := fun h ↦ by have := (a1.1 h).2; omega
  exact ⟨by omega, Nat.le_of_not_lt fun h ↦ absurd (a3.1 h).1 (Nat.lt_irrefl _)⟩

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k n : Nat} {st : MachineState} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-- **The zeros of `data`.** -/
theorem zeroF (hp : Placed code k) (h : Clm A D c m S) (hs : Sg (Fixs A D) (fillW A D c) m S [b1] d) (h2 : b1.2 = 24576) (hwc : w < c.stop)
    (hA : AT A D c m S k b [b1] d (cC (pd b)) (fun g d ↦ Own D c b1 w g ∧ Kd A D c w d) g st) :
    Eventually (TrS rt (RS A D c ids tb) (fillW A D c) m S [b1]) (fun st ↦ ∃ g, AT A D c m S k b [b1] d (cF0 (pd b))
      (fun g d ↦ (Own D c b1 w g ∧ Kd A D c w d) ∧ DW b1 (fun _ ↦ 0) d) g st) st := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hs hp
  have hN := (hs.blk b1 (by simp)).1
  have own : ∀ {g g' : Nat → BitVec 64}, Own D c b1 w g → (∀ i, i ≠ 57 → g' i = g i) → Own D c b1 w g' := fun q e ↦
    ⟨q.toWin.of fun i hi ↦ e i (by omega), (e 56 (by decide)).trans q.g56, (e 64 (by decide)).trans q.g64, (e 65 (by decide)).trans q.g65⟩
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k b [b1] d (cF (pd b)) (fun g d ↦ ((Own D c b1 w g ∧ Kd A D c w d) ∧ g 57 = b1.1 + BitVec.ofNat 64 (192 * 0)) ∧
    WA b1.1 (fun _ ↦ 0) (24 * 0) d) g st) ?_ fun st1 h1 ↦ ?_
  · obtain ⟨hO, hK⟩ := hA.p.p
    have q57 : g 50 = b1.1 + BitVec.ofNat 64 (192 * 0) := hO.g50.trans (BitVec.add_zero _).symm
    refine C.go sCut hA (by simp) noOwn (kC b) no_dead (fun e he ↦ ?_) fun e he _ SS st1 hm hck hpc ↦ ?_
    · simp only [eC, List.mem_singleton] at he; subst he; trivial
    simp only [eC, List.mem_singleton] at he
    subst he
    refine .done _ (C.to hA sCut noOwn sCut hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (own := [(57, 192)]) (data8 hs (by simp) h2 (u := 0) (by decide) q57)
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun q ↦
      ⟨⟨⟨own hO fun i hi ↦ ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr hi]), hK.of h (by omega) fun q' hq' ↦ hs.keep0 hcl q q' (.inl hq')⟩, q57⟩, fun i hi ↦ absurd hi (by omega)⟩)
  refine loop (n := 128) (I := fun u st ↦ ∃ g, AT A D c m S k b [b1] d (cF (pd b)) (fun g d ↦ ((Own D c b1 w g ∧ Kd A D c w d) ∧ g 57 = b1.1 + BitVec.ofNat 64 (192 * u)) ∧
    WA b1.1 (fun _ ↦ 0) (24 * u) d) g st) ?_ 0 (by decide) st1 h1
  intro u hu st ⟨g, hA⟩
  obtain ⟨⟨⟨hO, hK⟩, q57⟩, hZ⟩ := hA.p.p
  have sF : Shape (L (pd b)) [] [(57, 192)] (cF (pd b)) := sCut
  have hr22 : ((cF (pd b)).envAt k g st.data).regions[22]? = some (g 57, 192) := sF.own_get (i := 0) rfl g
  have b57 : (Sym.ptr 22 192).eval ((cF (pd b)).envAt k g st.data) = b1.1 + BitVec.ofNat 64 (192 * (u + 1)) := by
    refine (ChunkWalk.ev_ptr (o := 192)).trans ?_
    rw [Env.base_eq hr22, q57, add_ofNat_add]; rfl
  have hmF : moreF.eval ((cF (pd b)).envAt k g st.data) = !decide (u + 1 = 128) := by
    show (!(SBool.cmp .eq .W64 (.ptr 22 192) (pl (v 50) 24576)).eval _) = _
    rw [ev_eq, b57]
    congr 1
    refine decide_eq_decide.mpr ?_
    show _ = BinOp.apply .add .W64 (BitVec.ofNat 64 24576) (g 50) ↔ _
    rw [add64, hO.g50, BitVec.add_comm (BitVec.ofNat 64 24576), BitVec.add_right_inj]
    exact ⟨fun e ↦ by have := ofNat_inj (by omega) (by decide) e; omega, fun e ↦ by rw [e]⟩
  have hl := inl1 (b1 := b1) (k := k) (g := g) (m' := st.data) (o := 0) (e := 192) sF q57 hN (by omega) (Nat.le_refl _) (by decide)
  -- the words after the turn
  have zs : ∀ {SS : SState} {st' : MachineState}, Match ((cF (pd b)).envAt k g st.data) SS st'.data → stores 22 0 24 (fun _ ↦ .lit 0) SS = true →
      (∀ q, ¬ scratch m S q → ¬ InLim ((cF (pd b)).envAt k g st.data) [(22, 0, 192)] q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      WA b1.1 (fun _ ↦ 0) (24 * (u + 1)) st'.data.dmem := fun {SS st'} hm hst q i hi ↦ by
    by_cases h1 : i < 24 * u
    · have hb : ∀ j < 8, (b1.1 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat = b1.1.toNat + 8 * i + j := fun j hj ↦ by
        rw [add_ofNat_add, toNat_off hN (by omega)]; omega
      refine word_keep C.ok q (fun j hj ↦ .inr (.inr ⟨b1, by simp, ?_⟩)) (fun j hj hq ↦ ?_) (hZ i h1)
      · rw [inRange_iff hN, hb j hj]; omega
      · have := (hl _ hq).2.1; rw [hb j hj] at this; omega
    · have := word_new hm hr22 (r := 22) (o := 0) hst (by decide) (s := i - 24 * u) (by omega)
      rwa [q57, add_ofNat_add, show 192 * u + 8 * (0 + (i - 24 * u)) = 8 * i by omega] at this
  have kk : ∀ {d' : DataMem}, (∀ q, ¬ scratch m S q → ¬ InLim ((cF (pd b)).envAt k g st.data) [(22, 0, 192)] q → d'.get? q = st.data.dmem.get? q) → Kd A D c w d' := fun q ↦
    hK.of h (by omega) (hs.keep hcl (b := b1) (by simp) (fun q' hq' ↦ (hl q' hq').1) q).1
  refine C.go sCut hA (by simp) (data8 hs (by simp) h2 hu q57) (kF b) no_dead (fun e he ↦ ?_) fun e he hcs SS st' hm hck hpc ↦ ?_
  · simp only [eF, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial
  simp only [eF, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · have hlt : ¬ u + 1 = 128 := by simpa using hmF.symm.trans (hcs (moreF, true) (by simp [Ed.to]))
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
    exact .done _ (.inr ⟨by omega, C.to hA sF (data8 hs (by simp) h2 hu q57) sCut hm hpc h3 (lim1 sF (Nat.le_refl _)) (by simp) (own := [(57, 192)])
      (data8 hs (by simp) h2 (u := u + 1) (by omega) b57) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun q ↦
      ⟨⟨⟨own hO fun i hi ↦ ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr hi]), kk q⟩, b57⟩, zs hm h4 q⟩⟩)
  · have hlt : u + 1 = 128 := by simpa using hmF.symm.trans (hcs (moreF, false) (by simp [Ed.to]))
    obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
    refine .done _ (.inl ⟨hlt, C.to hA sF (data8 hs (by simp) h2 hu q57) (B := cF0 (pd b)) (own := []) ⟨rfl, rfl, rfl, rfl⟩ hm hpc h3 (lim1 sF (Nat.le_refl _)) (by simp) noOwn
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun q ↦ ⟨⟨hO, kk q⟩, ?_⟩⟩)
    have := zs hm h4 q
    rwa [hlt] at this

/-- **The call of `malloc` for `local`**: `cont` is the rest of the claim, from the cut `cAl` on. -/
theorem toL (hp : Placed code k) (h : Clm A D c m S) (hs : Sg (Fixs A D) (fillW A D c) m S [b1] d) (h2 : b1.2 = 24576) (hwc : w < c.stop) (ho : D.occ.getD w false = true)
    (hS : 1136 + rt.budget ≤ S) (hstop : ∀ st, ClaimNull (sites k) st → stop st)
    (hA : AT A D c m S k b [b1] d (cF0 (pd b)) (fun g d ↦ (Own D c b1 w g ∧ Kd A D c w d) ∧ DW b1 (fun _ ↦ 0) d) g st)
    (cont : ∀ st b2 g d, b2.1 ≠ 0 → b2.2 = 8 * cnt' D w → Sg (Fixs A D) (fillW A D c) m S [b2, b1] d →
      AT A D c m S k b [b2, b1] d (cAl (pd b)) (fun g d ↦ (Loc A D c b1 b2 w g ∧ Kd A D c w d) ∧ DW b1 (fun _ ↦ 0) d) g st →
      AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop End n [b2, b1] st) :
    AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop End (n + 1) [b1] st := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hs hp
  have f := h.inv.fit
  have hN := (hs.blk b1 (by simp)).1
  have hF : (L (pd b)).F + rt.budget ≤ S := by
    have e : (L (pd b)).F ≤ 1136 := by cases b <;> decide
    omega
  have hwW : w < D.wins := by have := h.le; omega
  obtain ⟨l1, l2⟩ := first_lt f hwW ho
  have l3 := h.nzlt
  obtain ⟨⟨hO, hK⟩, hZ⟩ := hA.p.p
  have g45 : g 45 = BitVec.ofNat 64 D.nz.length := hA.p.con 45 (by decide) (show 45 < 50 by decide)
  have sF0 : Shape (L (pd b)) [] [] (cF0 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have ecnt : ∀ env : Env, env.vars 65 = g 65 → env.vars 64 = g 64 → cntS.eval env = BitVec.ofNat 64 (cnt' D w) := fun env e1 e2 ↦
    sub_eval (s := v 65) (s' := v 64) (e1.trans hO.g65) (e2.trans hO.g64) (by omega) (by omega)
  have cpos : 0 < cnt' D w ∧ cnt' D w ≤ D.nz.length := by unfold cnt'; omega
  refine Cl.runs (C.go sF0 hA (by simp) noOwn (kF0 b) (fun q hq ↦ ?_) (fun e he ↦ ?_) fun e he _ SS st1 hm hck hpc ↦ ?_)
  · simp only [dF0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · refine (ev_ult _ _).trans (decide_eq_false ?_)
      show ¬ (g 65).toNat < (g 64).toNat
      rw [hO.g65, hO.g64, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]; omega
    · exact (gt_eval (env := (cF0 (pd b)).envAt k g st.data) (x := D.first (w + 1)) (y := D.nz.length) (s := v 65) (s' := v 45) hO.g65 g45 (by omega) (by omega)).trans (decide_eq_false (by omega))
    · show (!(eqS (v 65) (v 64)).eval _) = true
      rw [ev_eq, show decide _ = false from decide_eq_false fun e ↦ ?_]; · rfl
      have e : g 65 = g 64 := e
      rw [hO.g65, hO.g64] at e
      have := ofNat_inj (by omega) (by omega) e; omega
  · simp only [eF0, List.mem_singleton] at he; subst he; rfl
  simp only [eF0, List.mem_singleton] at he
  subst he
  simp only [Bool.and_eq_true, beq_iff_eq] at hck
  obtain ⟨⟨hco, hrsp⟩, hrdi⟩ := hck
  have erdi : (reg st1.data .rdi).toNat = 8 * cnt' D w := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (BinOp.apply .mul .W64 (cntS.eval _) (BitVec.ofNat 64 8)).toNat = _
    rw [mul64, ecnt _ rfl rfl, ← BitVec.ofNat_mul, toNat_ofNat_of (by omega), Nat.mul_comm]
  refine .done _ (.inr (hcl.malloc (B := cAl0 (pd b)) (j := 51) hs hF hA sF0 sCut hm hpc hco hrsp erdi (by omega) (by omega) (by cases b <;> decide +kernel) (by cases b <;> decide) rfl rfl
    fun st3 bs' g3 hs3 h3 hr hnl hg ↦ ?_))
  -- the numbers of the walk over the nonzeros
  have kS : ∀ q, fillW A D c q ∨ InWords [b1] q → st3.data.dmem.get? q = st.data.dmem.get? q := h3.p.p
  have hK3 : Kd A D c w st3.data.dmem := hK.of h (by omega) fun q hq ↦ kS q (.inl hq)
  have hZ3 : DW b1 (fun _ ↦ 0) st3.data.dmem := fun i hi ↦ (hZ i hi).of_agree fun j hj ↦ kS _ (.inr ⟨b1, by simp, by
    rw [add_ofNat_add, inRange_iff hN, toNat_off hN (by omega)]; omega⟩)
  have hw3 : Win c b1 w g3 := ⟨⟨(hg 3 (by decide)).trans hO.g3, (hg 4 (by decide)).trans hO.g4⟩, (hg 50 (by decide)).trans hO.g50, (hg 53 (by decide)).trans hO.g53⟩
  have hrs : ∀ j, 50 ≤ j → ∀ p ∈ (cAl0 (pd b)).rs, p.1 ≠ j := fun j hj p hp ↦ by
    have : ∀ p ∈ (cAl0 (pd b)).rs, p.1 < 50 := by cases b <;> decide
    have := this p hp; omega
  let X : (Nat → BitVec 64) → DataMem → Prop := fun g d ↦ (Win c b1 w g ∧ g 51 = g3 51) ∧ Kd A D c w d ∧ DW b1 (fun _ ↦ 0) d
  have set : ∀ {g : Nat → BitVec 64} {d : MachineData} {j : Nat} {y : BitVec 64}, 54 ≤ j → PB (fxOf (Fixs A D) (fillW A D c) m S bs' st3.data.dmem) (L (pd b)).N (Gj A D) X g d →
      PB (fxOf (Fixs A D) (fillW A D c) m S bs' st3.data.dmem) (L (pd b)).N (Gj A D) X (setG g j y) d := fun {g d j y} hj hP ↦
    { hP with
      con := fun i h1 h2 ↦ (setG_ne (by have : i < 50 := h2; omega)).trans (hP.con i h1 h2)
      p := ⟨⟨hP.p.1.1.of fun i hi ↦ setG_ne (by omega), (setG_ne (by omega)).trans hP.p.1.2⟩, hP.p.2⟩ }
  have h4 : AT A D c m S k b bs' st3.data.dmem (cAl0 (pd b)) X g3 st3 := weaken h3 fun _ ↦ ⟨⟨hw3, rfl⟩, hK3, hZ3⟩
  have h5 := h4.update (P := PB _ (L (pd b)).N (Gj A D) X) (j := 54) (x := BitVec.ofNat 64 (cnt' D w)) (by decide) (hrs 54 (by decide)) (by cases b <;> decide +kernel) (fun _ ↦ Iff.rfl) (set (by decide) h4.p)
  have h6 := h5.update (P := PB _ (L (pd b)).N (Gj A D) X) (j := 56) (x := A.nzB + BitVec.ofNat 64 (32 * D.first w)) (by decide) (hrs 56 (by decide)) (by cases b <;> decide +kernel) (fun _ ↦ Iff.rfl)
    (set (by decide) h5.p)
  generalize hg5 : setG (setG g3 54 (BitVec.ofNat 64 (cnt' D w))) 56 (A.nzB + BitVec.ofNat 64 (32 * D.first w)) = g5 at h6
  have q56 : g5 56 = A.nzB + BitVec.ofNat 64 (32 * D.first w) := by rw [← hg5]; exact setG_eq
  have q54 : g5 54 = BitVec.ofNat 64 (cnt' D w) := by rw [← hg5]; exact (setG_ne (show (54 : Nat) ≠ 56 by decide)).trans setG_eq
  have q64 : g5 64 = g 64 := by rw [← hg5]; exact (setG_ne (show (64 : Nat) ≠ 56 by decide)).trans ((setG_ne (show (64 : Nat) ≠ 54 by decide)).trans (hg 64 (by decide)))
  have q65 : g5 65 = g 65 := by rw [← hg5]; exact (setG_ne (show (65 : Nat) ≠ 56 by decide)).trans ((setG_ne (show (65 : Nat) ≠ 54 by decide)).trans (hg 65 (by decide)))
  have h7 : AT A D c m S k b bs' st3.data.dmem (cAl (pd b)) X g5 st3 := by
    refine reRet (r := 0) (regs := (cAl (pd b)).regs) h6 (by cases b <;> decide +kernel) (by cases b <;> decide) rfl rfl rfl (by cases b <;> decide +kernel) ?_
    have hr := h6.m.regs
    intro q hq
    have hq : q ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rbp, .ptr 0 (1104 + pd b)), (.rax, .var 51), (.r13, .lit 1024), (.r14, .var 56), (.r15, .var 54)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr .rsp _ rfl
    · exact hr .rbp _ rfl
    · exact hr .rax _ rfl
    · exact hr .r13 _ rfl
    · exact ((hr .r14 _ rfl).trans (nz_eval (s := .var 64) (h6.p.con 40 (by decide) (show 40 < 50 by decide)) (q64.trans hO.g64) (by omega))).trans q56.symm
    · exact ((hr .r15 _ rfl).trans (ecnt _ q65 q64)).trans q54.symm
  have q51 : g5 51 = g3 51 := h7.p.p.1.2
  have C3 := hcl.ctx (rt := rt) hs3 hp
  by_cases h0 : g3 51 = 0
  · refine Cl.runs (Eventually.monoR (hcl.null (Cs := sites k) (by simp [cAl, Lay.cut]) h7 (j := 51) (by cases b <;> rfl) (q51.trans h0) (hnl h0) ?_) fun _ h ↦ .inl (hstop _ h))
    have C4 : Ctx (fxOf (Fixs A D) (fillW A D c) m S bs' st3.data.dmem) (L (pd b)) (Gj A D) code k (step1Acc _ _ Host.exe) := ⟨hp, fun _ _ h ↦ h, C3.ok, C3.con⟩
    refine C4.go sCut h7 (by simp) noOwn (kAl b) no_dead (fun e he ↦ ?_) fun e he hcs SS st4 hm hck hpc ↦ ?_
    · simp only [eAl, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial
    simp only [eAl, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · obtain ⟨g6, h8⟩ := edTo (P' := fun _ _ ↦ True) (σ := []) (y := fun _ ↦ true) C4 h7 sCut sNo hm hpc hck rfl rfl fun _ ↦ trivial
      exact errNo C4 (hnl h0) (q := (2185, 2189)) (by simp) h8
    · have := hcs (zeroS (v 51), false) (by simp [Ed.to])
      rw [zero_eval] at this
      exact absurd (q51.trans h0) (of_decide_eq_false this)
  · obtain rfl : bs' = [(g3 51, 8 * cnt' D w), b1] := (hr.resolve_left fun h ↦ h0 h.1).1
    exact cont st3 (g3 51, 8 * cnt' D w) g5 _ h0 rfl hs3 (weaken h7 fun q ↦ ⟨⟨⟨q.1.1, q.1.2, q54, q56⟩, q.2.1⟩, q.2.2⟩)

#guard_axioms zeroF
#guard_axioms toL

end

end

end ProverX64V3Clmul.Whir.FillStrips
