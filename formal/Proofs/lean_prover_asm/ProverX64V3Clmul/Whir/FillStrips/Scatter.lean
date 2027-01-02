module

public import ProverX64V3Clmul.Whir.FillStrips.Held

/-!
# The sparse transform's first pass: a window's nonzeros go to `data`, their positions to `local`

- `scT`: the elements after `i` nonzeros. `scT_next`: one more, in words.
- `scat`: **the loop over the window's nonzeros**, from the cut `cAl` to the call of `malloc` for `blocks` (`cGe`). `toT`: **that call**, to the first sparse step, or a refused allocation.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 sub64 mul64 xor64 shl64 ofNat_inj limb limb_add load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub tw)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- The model's scatter. -/
abbrev scStep (w : Nat) (d : Array E) (pv : Nat × E) : Array E := d.set! (pv.1 - w <<< 10) (d.getD (pv.1 - w <<< 10) 0 + pv.2)
/-- **The elements after the first `i` nonzeros** of window `w`. -/
def scT (D : FillData) (w i : Nat) : Array E := ((D.own w).take i).foldl (scStep w) (Array.replicate 1024 0)

/-- **The ghosts of the loop over the window's nonzeros**, `i` of them done. -/
structure Sc (A : FillAt) (D : FillData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (w i : Nat) (g : Nat → BitVec 64) : Prop extends Win c b1 w g where
  g51 : g 51 = b2.1
  g54 : g 54 = BitVec.ofNat 64 (cnt' D w)
  g56 : g 56 = A.nzB + BitVec.ofNat 64 (32 * D.first (w + 1))
  g57 : g 57 = A.nzB + BitVec.ofNat 64 (32 * (D.first w + i))
  g60 : g 60 = BitVec.ofNat 64 i

/-- The ghosts after the loop. -/
structure Sc' (D : FillData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (w : Nat) (g : Nat → BitVec 64) : Prop extends Win c b1 w g where
  g51 : g 51 = b2.1
  g54 : g 54 = BitVec.ofNat 64 (cnt' D w)
  g60 : g 60 = BitVec.ofNat 64 (cnt' D w)

/-- **What memory holds there.** -/
structure ScM (A : FillAt) (D : FillData) (c : Claim) (b1 b2 : BitVec 64 × Nat) (w i : Nat) (d : DataMem) : Prop extends Mm A D c b1 w (scT D w i) d where
  loc : WA b2.1 (lpW D w) i d

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {d : DataMem} {b1 b2 : BitVec 64 × Nat} {w i : Nat} {g : Nat → BitVec 64}

theorem scT_size (D : FillData) (w i : Nat) : (scT D w i).size = 1024 := by
  unfold scT
  suffices ∀ (l : List (Nat × E)) (T : Array E), (l.foldl (scStep w) T).size = T.size from (this _ _).trans Array.size_replicate
  intro l
  induction l with
  | nil => intro T; rfl
  | cons a l ih => intro T; rw [List.foldl_cons, ih]; simp [scStep]

/-- **A nonzero of the window.** -/
theorem own_at (f : D.Fit) (hi : D.first w + i < D.first (w + 1)) :
    (D.own w)[i]? = some (D.nz.getD (D.first w + i) (0, 0)) ∧ w <<< 10 ≤ pos D (D.first w + i) ∧ lp' D w i < 1024 := by
  have a1 := lt_cntB f (w <<< 10) (D.first w + i)
  have a2 := (lt_cntB f ((w + 1) <<< 10) (D.first w + i)).1 hi
  have a3 : ¬ D.first w + i < cntB D (w <<< 10) := Nat.not_lt.2 (Nat.le_add_right _ _)
  rw [a1] at a3
  have e := a2.2
  rw [Nat.shiftLeft_eq] at e
  refine ⟨?_, by have := a2.1; omega, by unfold lp'; rw [Nat.shiftLeft_eq] at a3 ⊢; have := a2.1; omega⟩
  unfold FillData.own
  rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl

/-- **One more nonzero**, in words. -/
theorem scT_next (f : D.Fit) (hi : D.first w + i < D.first (w + 1)) (j : Nat) :
    tw (scT D w (i + 1)) j = if j / 3 = lp' D w i then tw (scT D w i) j ^^^ limb (D.nz.getD (D.first w + i) (0, 0)).2 (j % 3) else tw (scT D w i) j := by
  obtain ⟨h1, -, h3⟩ := own_at f hi
  have e : scT D w (i + 1) = scStep w (scT D w i) (D.nz.getD (D.first w + i) (0, 0)) := by
    unfold scT; rw [List.take_add_one, h1, List.foldl_append]; rfl
  have hz := scT_size D w i
  have e2 : (D.nz.getD (D.first w + i) (0, 0)).1 - w <<< 10 = lp' D w i := rfl
  unfold tw
  rw [e, scStep, e2, Array.set!_eq_setIfInBounds]
  by_cases h : j / 3 = lp' D w i
  · rw [ite_eq_left h, h, ← limb_add]
    congr 1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt (by omega)]; rfl
  · rw [ite_eq_right h]
    congr 1
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm h), ← Array.getD_eq_getD_getElem?]

/-- **A nonzero's words in memory.** -/
theorem nzAt [Host] (h : Clm A D c m S) {i : Nat} (hi : i < D.nz.length) {d : DataMem} (hd : ∀ q, Fixs A D q → d.get? q = m.dmem.get? q) :
    Reg (Fixs A D) (A.nzB + BitVec.ofNat 64 (32 * i)) 32 ∧
      ∀ j < 3, WordAt d (A.nzB + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 (8 * j + 8)) 8 (limb (D.nz.getD i (0, 0)).2 j).toNat := by
  have hN := h.inv.place.nz
  have hr : Reg (Fixs A D) (A.nzB + BitVec.ofNat 64 (32 * i)) 32 :=
    reg_sub hN (by omega) (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  refine ⟨hr, fun j hj ↦ ChunkWalk.wordAt_of_bytes fun o ho ↦ ?_⟩
  have h1 : (nzBytes D).getD (32 * i + (8 * j + 8 + o)) 0 = byteOf (limb (D.nz.getD i (0, 0)).2 j) o := by
    unfold nzBytes
    rw [ChunkWalk.flatMap_eq_range D.nz (0, 0), ChunkWalk.flat_get (fun i ↦ wordBytes (D.nz.getD i (0, 0)).1.toUInt64 ++ (D.nz.getD i (0, 0)).2.toBytes) 32 (fun i ↦ nz32 _) _ i hi _ (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [ChunkWalk.length_wordBytes]; omega), ChunkWalk.length_wordBytes, ← List.getD_eq_getElem?_getD,
      show 8 * j + 8 + o - 8 = 8 * j + o by omega, ChunkWalk.byte_toBytes _ (by omega), show (8 * j + o) / 8 = j by omega, show (8 * j + o) % 8 = o by omega]
  have hl1 : 32 * i + (8 * j + 8 + o) < (nzBytes D).length := by rw [nzBytes_length]; omega
  rw [add_ofNat_add, hd _ (hr.2.2 _ (by omega)), add_ofNat_add, h.inv.src.nz _ hl1, ← h1, List.getD_eq_getElem _ _ hl1]

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k n : Nat} {st : MachineState} {env : Env} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop}

/-- The place of the element `x` of `data`. -/
theorem data_eval {s : Sym} {x : Nat} (h50 : env.vars 50 = b1.1) (hs : s.eval env = BitVec.ofNat 64 x) : (dataS s).eval env = b1.1 + BitVec.ofNat 64 (24 * x) := by
  show BinOp.apply .add .W64 (env.vars 50) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (s.eval env) (BinOp.apply .mul .W64 (s.eval env) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
  simp only [add64, mul64, h50, hs, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 2; omega

theorem word_eval {s : Sym} {j x : Nat} {b' : BitVec 64} (hj : env.vars j = b') (hs : s.eval env = BitVec.ofNat 64 x) : (addS (v j) (mulS s (.lit 8))).eval env = b' + BitVec.ofNat 64 (8 * x) := by
  show BinOp.apply .add .W64 (env.vars j) (BinOp.apply .mul .W64 (s.eval env) (BitVec.ofNat 64 8)) = _
  rw [add64, mul64, hj, hs, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- **The loop over the window's nonzeros.** -/
theorem scat (hp : Placed code k) (h : Clm A D c m S) (hs : Sg (Fixs A D) (fillW A D c) m S [b2, b1] d) (h1z : b1.2 = 24576) (h2z : b2.2 = 8 * cnt' D w) (hwc : w < c.stop)
    (ho : D.occ.getD w false = true) (h0 : b2.1 ≠ 0)
    (hA : AT A D c m S k b [b2, b1] d (cAl (pd b)) (fun g d ↦ (Loc A D c b1 b2 w g ∧ Kd A D c w d) ∧ DW b1 (fun _ ↦ 0) d) g st) :
    Eventually (TrS rt (RS A D c ids tb) (fillW A D c) m S [b2, b1]) (fun st ↦ ∃ g, AT A D c m S k b [b2, b1] d (cGe 60 (pd b))
      (fun g d ↦ Sc' D c b1 b2 w g ∧ ScM A D c b1 b2 w (cnt' D w) d) g st) st := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hs hp
  have f := h.inv.fit
  have hwW : w < D.wins := by have := h.le; omega
  have hw17 : w < 2 ^ 17 := Nat.lt_of_lt_of_le hwW (sizes f).1
  obtain ⟨l1, l2⟩ := first_lt f hwW ho
  have l3 := nzlt' h hs (b' := b1) (by simp)
  have hn : D.first w + cnt' D w = D.first (w + 1) := by unfold cnt'; omega
  have hc0 : 0 < cnt' D w := by omega
  have N1 := (hs.blk b1 (by simp)).1
  have N2 := (hs.blk b2 (by simp)).1
  have ap : Apart b2.1 b2.2 b1.1 b1.2 := by simpa using hs.apart
  have sG : Shape (L (pd b)) [(57, 32)] [] (cG (pd b)) := sCut
  have sGb : Shape (L (pd b)) [(57, 32)] [(58, 24), (59, 8)] (cGb (pd b)) := sCut
  have sGe : Shape (L (pd b)) [] [] (cGe 60 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have rg : ∀ {g' : Nat → BitVec 64} {i}, D.first w + i < D.nz.length → g' 57 = A.nzB + BitVec.ofNat 64 (32 * (D.first w + i)) → ∀ p ∈ [(57, 32)], Reg (Fixs A D) (g' p.1) p.2 := fun hi e ↦
    rx1 (by rw [e]; exact (nzAt h hi (d := m.dmem) fun _ _ ↦ rfl).1)
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k b [b2, b1] d (cG (pd b)) (fun g d ↦ Sc A D c b1 b2 w 0 g ∧ ScM A D c b1 b2 w 0 d) g st) ?_ fun st1 h1 ↦ ?_
  · obtain ⟨⟨hL, hK⟩, hZ⟩ := hA.p.p
    refine C.run sCut hA (by simp) noOwn (kAl b) trivial ⟨⟨trivial, fun ⟨h1, _⟩ ↦ ?_⟩, ⟨trivial, fun _ SS st1 hm hck hpc ↦ ?_⟩, trivial⟩
    · exact absurd (hL.g51.symm.trans (of_decide_eq_true (zero_eval.symm.trans h1))) h0
    have q56 : (addS (v 56) (shlS (v 54) 5)).eval ((cAl (pd b)).envAt k g st.data) = A.nzB + BitVec.ofNat 64 (32 * D.first (w + 1)) := by
      show BinOp.apply .add .W64 (g 56) (BinOp.apply .shl .W64 (g 54) (BitVec.ofNat 64 5)) = _
      rw [add64, shl64 _ (by decide), hL.g56, hL.g54, BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), Nat.shiftLeft_eq]; omega
    refine .done _ (C.to hA sCut noOwn sG hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (rg (i := 0) (by omega) hL.g56) noOwn (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun q ↦
      ⟨⟨hL.toWin.of fun i hi ↦ ChunkWalk.gOf_low (N := 54) (by rfl) _ hi, hL.g51, hL.g54, q56, hL.g56, rfl⟩, ?_⟩)
    · have hq : q ∈ [(Sym.var 57, 22, (0 : Int))] := hq
      rw [List.mem_singleton] at hq; subst hq
      exact (BitVec.add_zero _).symm
    · have kp := hs.keep0 hcl q
      refine ⟨⟨hK.of h (by omega) fun q' hq' ↦ kp q' (.inl hq'), ?_⟩, fun i hi ↦ absurd hi (by omega)⟩
      have e : tw (scT D w 0) = fun _ ↦ 0 := funext fun i ↦ by
        have : (scT D w 0).getD (i / 3) 0 = 0 := by
          show (Array.replicate 1024 (0 : E)).getD _ 0 = 0
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
        unfold tw; rw [this, ChunkWalk.limb_zero]
      rw [e]
      exact wa_keep hZ N1 (by omega) fun q' hq' ↦ kp q' (.inr ⟨b1, by simp, hq'⟩)
  refine loop (n := cnt' D w) (I := fun i st ↦ ∃ g, AT A D c m S k b [b2, b1] d (cG (pd b)) (fun g d ↦ Sc A D c b1 b2 w i g ∧ ScM A D c b1 b2 w i d) g st) ?_ 0 hc0 st1 h1
  intro i hi st ⟨g, hA⟩
  obtain ⟨hP, hM⟩ := hA.p.p
  obtain ⟨o1, o2, o3⟩ := own_at f (w := w) (i := i) (by omega)
  have hnz : D.first w + i < D.nz.length := by omega
  -- to the element
  refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k b [b2, b1] d (cGb (pd b)) (fun g d ↦ (Sc A D c b1 b2 w i g ∧ g 62 = lpW D w i ∧ g 58 = b1.1 + BitVec.ofNat 64 (24 * lp' D w i) ∧
      g 59 = b2.1 + BitVec.ofNat 64 (8 * i)) ∧ ScM A D c b1 b2 w i d) g st) ?_ fun st1 ⟨g1, h1⟩ ↦ ?_
  · obtain ⟨-, hwp, hpl⟩ := posAt h hnz fun q hq ↦ fixAt hs hA hq
    have el : elemS.eval ((cG (pd b)).envAt k g st.data) = lpW D w i := by
      have e22 : ((cG (pd b)).envAt k g st.data).base 22 = g 57 := rfl
      have hl : ld0.eval ((cG (pd b)).envAt k g st.data) = BitVec.ofNat 64 (pos D (D.first w + i)) := by
        refine load_word (b := A.nzB + BitVec.ofNat 64 (32 * (D.first w + i))) (by rw [e22, hP.g57]; exact BitVec.add_zero _) ?_
        rw [toNat_ofNat_of (by omega)]; exact hwp
      exact sub_eval hl (at_eval hP.g53 hw17).1 (by omega) o2
    refine C.run sG hA (rg hnz hP.g57) noOwn (kG b) ⟨?_, trivial⟩ ⟨⟨trivial, fun _ SS st1 hm hck hpc ↦ ?_⟩, trivial⟩
    · show (!(ltS elemS (.lit 1024)).eval _) = false
      rw [ev_ult, el, decide_eq_true]; · rfl
      show (BitVec.ofNat 64 _).toNat < (BitVec.ofNat 64 1024).toNat
      rw [toNat_ofNat_of (by omega)]; exact o3
    have q58 := data_eval (env := (cG (pd b)).envAt k g st.data) hP.g50 el
    have q59 : (addS (v 51) (mulS (v 60) (.lit 8))).eval ((cG (pd b)).envAt k g st.data) = _ := word_eval (s := v 60) hP.g51 hP.g60
    refine .done _ (C.to hA sG noOwn sGb hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (rg hnz hP.g57) (own2 (j := 58) (j' := 59) ?_ ?_ ?_) (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun q ↦
      ⟨⟨⟨hP.toWin.of fun i hi ↦ ChunkWalk.gOf_low (N := 54) (by rfl) _ hi, hP.g51, hP.g54, hP.g56, hP.g57, hP.g60⟩, el, q58, q59⟩, ?_⟩)
    · show Reg _ ((dataS elemS).eval ((cG (pd b)).envAt k g st.data)) 24
      rw [q58]; exact blkReg (by simp) N1 (by decide) (by omega)
    · show Reg _ ((addS (v 51) (mulS (v 60) (.lit 8))).eval ((cG (pd b)).envAt k g st.data)) 8
      rw [q59]; exact blkReg (by simp) N2 (by decide) (by omega)
    · show Apart ((dataS elemS).eval ((cG (pd b)).envAt k g st.data)) 24 ((addS (v 51) (mulS (v 60) (.lit 8))).eval ((cG (pd b)).envAt k g st.data)) 8
      rw [q58, q59]; unfold Apart at ap ⊢; rw [toNat_off N1 (by omega), toNat_off N2 (by omega)]; omega
    · have hq : q ∈ [(Sym.var 57, 22, (0 : Int)), (dataS (v 62), 23, 0), (addS (v 51) (mulS (v 60) (.lit 8)), 24, 0)] := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact (BitVec.add_zero _).symm
    · have kp := hs.keep0 hcl q
      exact ⟨⟨hM.kd.of h (by omega) fun q' hq' ↦ kp q' (.inl hq'), wa_keep hM.dw N1 (by omega) fun q' hq' ↦ kp q' (.inr ⟨b1, by simp, hq'⟩)⟩,
        wa_keep hM.loc N2 (by omega) fun q' hq' ↦ kp q' (.inr ⟨b2, by simp, hq'⟩)⟩
  -- the element and its position
  clear hA hP hM
  obtain ⟨⟨hP, q62, q58, q59⟩, hM⟩ := h1.p.p
  have hO : OwnOk (fxOf (Fixs A D) (fillW A D c) m S [b2, b1] d) [(58, 24), (59, 8)] g1 := by
    refine own2 ?_ ?_ ?_
    · rw [q58]; exact blkReg (by simp) N1 (by decide) (by omega)
    · rw [q59]; exact blkReg (by simp) N2 (by decide) (by omega)
    · rw [q58, q59]; unfold Apart at ap ⊢; rw [toNat_off N1 (by omega), toNat_off N2 (by omega)]; omega
  let env := (cGb (pd b)).envAt k g1 st1.data
  have r23 : env.regions[23]? = some (g1 58, 24) := sGb.own_get (i := 0) rfl g1
  have r24 : env.regions[24]? = some (g1 59, 8) := sGb.own_get (i := 1) rfl g1
  have inX : ∀ q, InLim env [(23, 0, 24), (24, 0, 8)] q → (b1.1.toNat + 24 * lp' D w i ≤ q.toNat ∧ q.toNat < b1.1.toNat + 24 * lp' D w i + 24) ∨
      (b2.1.toNat + 8 * i ≤ q.toNat ∧ q.toNat < b2.1.toNat + 8 * i + 8) := by
    rintro q ⟨r, hr, a, n, hb, e1, e2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (r23.symm.trans hb))
      have e1 : (g1 58).toNat + 0 ≤ q.toNat := e1
      have e2 : q.toNat < (g1 58).toNat + 24 := e2
      rw [q58, toNat_off N1 (by omega)] at e1 e2; omega
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (r24.symm.trans hb))
      have e1 : (g1 59).toNat + 0 ≤ q.toNat := e1
      have e2 : q.toNat < (g1 59).toNat + 8 := e2
      rw [q59, toNat_off N2 (by omega)] at e1 e2; omega
  have hlim : ∀ r ∈ [(23, 0, 24), (24, 0, 8)], ∀ a n, ((cGb (pd b)).regions g1)[r.1]? = some (a, n) → r.2.2 ≤ n := by
    intro r hr a n hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (r23.symm.trans hb)); exact Nat.le_refl _
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (r24.symm.trans hb)); exact Nat.le_refl _
  have hld : ∀ j < 3, (Sym.load 23 (8 * j) 8).eval env = tw (scT D w i) (3 * lp' D w i + j) ∧ (Sym.load 22 (8 * j + 8) 8).eval env = limb (D.nz.getD (D.first w + i) (0, 0)).2 j := fun j hj ↦ by
    constructor
    · refine load_word (b := b1.1 + BitVec.ofNat 64 (8 * (3 * lp' D w i + j))) ?_ (hM.dw _ (by omega))
      rw [Env.base_eq r23, q58, add_ofNat_add]; congr 2; omega
    · refine load_word ?_ ((nzAt h hnz fun q hq ↦ fixAt hs h1 hq).2 j hj)
      rw [← hP.g57]; rfl
  -- what the turn leaves in memory
  have mem : ∀ {SS : SState} {st' : MachineState}, Match env SS st'.data → storesG SS = true → (∀ q, ¬ scratch m S q → ¬ InLim env [(23, 0, 24), (24, 0, 8)] q → st'.data.dmem.get? q = st1.data.dmem.get? q) →
      ScM A D c b1 b2 w (i + 1) st'.data.dmem := fun {SS st'} hm hst q ↦ by
    obtain ⟨s1, s2⟩ := (Bool.and_eq_true _ _).mp hst
    refine ⟨⟨hM.kd.of h (by omega) fun p hp' ↦ q p (fun hsc ↦ (hcl.off p (LibcWitness.scratch_scratchRet hsc)).2 hp') fun hx ↦ ?_, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩
    · rcases inX p hx with hx | hx
      · exact ((hs.blk b1 (by simp)).2 p ((inRange_iff N1).2 (by omega))).2.2.1 hp'
      · exact ((hs.blk b2 (by simp)).2 p ((inRange_iff N2).2 (by omega))).2.2.1 hp'
    · rw [scT_next f (by omega)]
      by_cases e : j / 3 = lp' D w i
      · rw [ite_eq_left e]
        have := word_new hm r23 (o := 0) s1 (by decide) (s := j % 3) (Nat.mod_lt _ (by decide))
        rw [q58, add_ofNat_add, show 24 * lp' D w i + 8 * (0 + j % 3) = 8 * j by omega] at this
        obtain ⟨e1, e2⟩ := hld (j % 3) (Nat.mod_lt _ (by decide))
        have ev : (Sym.bin .xor .W64 (.load 23 (8 * (j % 3)) 8) (.load 22 (8 * (j % 3) + 8) 8)).eval env = tw (scT D w i) j ^^^ limb (D.nz.getD (D.first w + i) (0, 0)).2 (j % 3) := by
          show BinOp.apply .xor .W64 _ _ = _
          rw [xor64, e1, e2, show 3 * lp' D w i + j % 3 = j by omega]
        rw [← ev]; exact this
      · rw [ite_eq_right e]
        refine word_keep C.ok q (fun o ho' ↦ .inr (.inr ⟨b1, by simp, (in_blk N1 (by omega) ho').1⟩)) (fun o ho' hx ↦ ?_) (hM.dw j hj)
        have := (in_blk (i := j) N1 (by omega) ho').2
        rcases inX _ hx with hx | hx
        · omega
        · unfold Apart at ap; omega
    · by_cases e : j = i
      · subst e
        have := word_new hm r24 (o := 0) s2 (by decide) (s := 0) (by decide)
        rw [q59, show b2.1 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 (8 * (0 + 0)) = b2.1 + BitVec.ofNat 64 (8 * j) from BitVec.add_zero _] at this
        rw [← q62]; exact this
      · refine word_keep C.ok q (fun o ho' ↦ .inr (.inr ⟨b2, by simp, (in_blk N2 (by omega) ho').1⟩)) (fun o ho' hx ↦ ?_) (hM.loc j (by omega))
        have := (in_blk (i := j) N2 (by omega) ho').2
        rcases inX _ hx with hx | hx
        · unfold Apart at ap; omega
        · omega
  have q60 : (.bin .add .W64 (v 60) (.lit 1) : Sym).eval env = BitVec.ofNat 64 (i + 1) := add_eval (env := env) (s := v 60) hP.g60 rfl
  have q57 : (pl (v 57) 32).eval env = A.nzB + BitVec.ofNat 64 (32 * (D.first w + (i + 1))) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (g1 57) = _
    rw [add64, hP.g57, BitVec.add_comm, add_ofNat_add]; rfl
  have last : lastG.eval env = decide (i + 1 = cnt' D w) := by
    rw [lastG, ev_eq]
    refine decide_eq_decide.mpr ?_
    show (pl (v 57) 32).eval env = g1 56 ↔ _
    rw [q57, hP.g56, BitVec.add_right_inj]
    exact ⟨fun e ↦ by have := ofNat_inj (by omega) (by omega) e; omega, fun e ↦ by congr 1; omega⟩
  refine C.run sGb h1 (rg hnz hP.g57) hO (kGb b) ⟨?_, trivial⟩ ⟨⟨trivial, fun ⟨h2, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨h2, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  · show (!(eqS (v 60) (v 54)).eval _) = true
    rw [ev_eq, decide_eq_false]; · rfl
    intro e
    have e : g1 60 = g1 54 := e
    rw [hP.g60, hP.g54] at e
    have := ofNat_inj (by omega) (by omega) e; omega
  · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
    have hlt : ¬ i + 1 = cnt' D w := by simpa using last.symm.trans h2
    refine .done _ (.inr ⟨by omega, C.to h1 sGb hO sG hm hpc h3 hlim (rg (i := i + 1) (by omega) q57) noOwn (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun q ↦
      ⟨⟨hP.toWin.of fun i hi ↦ ChunkWalk.gOf_low (N := 54) (by rfl) _ hi, hP.g51, hP.g54, hP.g56, q57, q60⟩, mem hm h4 q⟩⟩)
    have hq : q ∈ [(Sym.var 57, 22, (0 : Int))] := hq
    rw [List.mem_singleton] at hq; subst hq
    exact (BitVec.add_zero _).symm
  · obtain ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp hck
    have hlt : i + 1 = cnt' D w := by simpa using last.symm.trans h2
    refine .done _ (.inl ⟨hlt, C.to h1 sGb hO sGe hm hpc h3 hlim (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun q ↦
      ⟨⟨hP.toWin.of fun i hi ↦ ChunkWalk.gOf_low (N := 54) (by rfl) _ hi, hP.g51, hP.g54, q60.trans (by rw [hlt])⟩, by have := mem hm h4 q; rwa [hlt] at this⟩⟩)

/-- **The call of `malloc` for `blocks`**: `cont` is the rest of the claim, from the first sparse step on. -/
theorem toT (hp : Placed code k) (h : Clm A D c m S) (hs : Sg (Fixs A D) (fillW A D c) m S [b2, b1] d) (h1z : b1.2 = 24576) (h2z : b2.2 = 8 * cnt' D w) (hwg : c.start ≤ w) (hwc : w < c.stop)
    (ho : D.occ.getD w false = true) (hS : 1136 + rt.budget ≤ S) (hstop : ∀ st, ClaimNull (sites k) st → stop st)
    (hA : AT A D c m S k b [b2, b1] d (cGe 60 (pd b)) (fun g d ↦ Sc' D c b1 b2 w g ∧ ScM A D c b1 b2 w (cnt' D w) d) g st)
    (cont : ∀ st b3 g d, Hd A D c m S b1 b2 b3 w d →
      AT2 A D c m S k b b1 b2 b3 d (cT 0 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w (scT D w (cnt' D w)) d) g st →
      AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop End n [b3, b2, b1] st) :
    AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop End (n + 1) [b2, b1] st := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hs hp
  have f := h.inv.fit
  have hwW : w < D.wins := by have := h.le; omega
  obtain ⟨l1, l2⟩ := first_lt f hwW ho
  have l3 := nzlt' h hs (b' := b1) (by simp)
  have hn : D.first w + cnt' D w = D.first (w + 1) := by unfold cnt'; omega
  have hc0 : 0 < cnt' D w := by omega
  have N1 := (hs.blk b1 (by simp)).1
  have N2 := (hs.blk b2 (by simp)).1
  have hF : (L (pd b)).F + rt.budget ≤ S := by
    have e : (L (pd b)).F ≤ 1136 := by cases b <;> decide
    omega
  obtain ⟨hP, hM⟩ := hA.p.p
  have sGe : Shape (L (pd b)) [] [] (cGe 54 (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  -- the number of the nonzeros, by the cut's name for it
  have hA : AT A D c m S k b [b2, b1] d (cGe 54 (pd b)) (fun g d ↦ Sc' D c b1 b2 w g ∧ ScM A D c b1 b2 w (cnt' D w) d) g st := by
    have e : g 60 = g 54 := hP.g60.trans hP.g54.symm
    refine rewrite (regs := (cGe 54 (pd b)).regs) (words := (cGe 54 (pd b)).words) (al := []) (bd := []) hA
      (fun p hp ↦ hA.m.labels p.1 p.2 ((by cases b <;> decide : ∀ p ∈ (cGe 60 (pd b)).labels, (cGe 60 (pd b)).labels.lookup p.1 = some p.2) p hp)) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun _ hq ↦ by cases hq
    · have hq : q ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rbp, .ptr 0 (1104 + pd b)), (.r12, .var 54), (.r13, .lit 1024)] := hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨_, rfl, e⟩
      · exact ⟨_, rfl, rfl⟩
    · rcases (by cases b <;> decide +kernel : ∀ q ∈ (cGe 54 (pd b)).words, q = sl 208 (v 54) ∨ q ∈ (cGe 60 (pd b)).words) q hq with rfl | hq
      · exact ⟨v 60, by cases b <;> decide +kernel, e⟩
      · exact ⟨_, hq, rfl⟩
  refine Cl.runs (C.run sGe hA (by simp) noOwn (kGe b) trivial ⟨⟨rfl, fun _ SS st1 hm hck hpc ↦ ?_⟩, trivial⟩)
  simp only [callE, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, and_true] at hck
  obtain ⟨⟨hco, hrsp⟩, hrdi⟩ := hck
  have erdi : (reg st1.data .rdi).toNat = 8 * cnt' D w := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (BinOp.apply .mul .W64 (g 54) (BitVec.ofNat 64 8)).toNat = _
    rw [mul64, hP.g54, ← BitVec.ofNat_mul, toNat_ofNat_of (by omega), Nat.mul_comm]
  have sAb : Shape (L (pd b)) [] [] (cAb (pd b)) := sCut
  have bAb : baseOk (L (pd b)) (cAb (pd b)) = true := by cases b <;> decide +kernel
  have lAb : ∀ p ∈ (cAb (pd b)).labels, (cAb (pd b)).labels.lookup p.1 = some p.2 := by cases b <;> decide
  refine .done _ (.inr (hcl.malloc (B := cAb (pd b)) (j := 52) hs hF hA sGe sAb hm hpc hco hrsp erdi (by omega) (by omega) bAb lAb rfl rfl fun st3 bs' g3 hs3 h3 hr hnl hg ↦ ?_))
  have kS : ∀ q, fillW A D c q ∨ InWords [b2, b1] q → st3.data.dmem.get? q = st.data.dmem.get? q := h3.p.p
  have hM3 : ScM A D c b1 b2 w (cnt' D w) st3.data.dmem := ⟨⟨hM.kd.of h (by omega) fun q hq ↦ kS q (.inl hq), wa_keep hM.dw N1 (by omega) fun q hq ↦ kS q (.inr ⟨b1, by simp, hq⟩)⟩,
    wa_keep hM.loc N2 (by omega) fun q hq ↦ kS q (.inr ⟨b2, by simp, hq⟩)⟩
  by_cases h0 : g3 52 = 0
  · refine Cl.runs (Eventually.monoR (hcl.null (Cs := sites k) (by simp [cAb, Lay.cut]) h3 (j := 52) (by cases b <;> rfl) h0 (hnl h0) ?_) fun _ h ↦ .inl (hstop _ h))
    have C3 := hcl.ctx (rt := rt) hs3 hp
    have C4 : Ctx (fxOf (Fixs A D) (fillW A D c) m S bs' st3.data.dmem) (L (pd b)) (Gj A D) code k (step1Acc _ _ Host.exe) := ⟨hp, fun _ _ h ↦ h, C3.ok, C3.con⟩
    refine C4.run sAb h3 (by simp) noOwn (kAb b) trivial ⟨⟨trivial, fun _ SS st4 hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨h1, _⟩ ↦ ?_⟩, trivial⟩
    · obtain ⟨g6, h8⟩ := edTo (P' := fun _ _ ↦ True) (σ := []) (y := fun _ ↦ true) C4 h3 sAb sNo hm hpc hck rfl rfl fun _ ↦ trivial
      exact errNo C4 (hnl h0) (q := (2180, 2184)) (by simp) h8
    · exact absurd h0 (of_decide_eq_false (zero_eval.symm.trans h1))
  have htop := (hr.resolve_left fun h ↦ h0 h.1).2
  obtain rfl : bs' = [(g3 52, 8 * cnt' D w), b2, b1] := (hr.resolve_left fun h ↦ h0 h.1).1
  have H : Hd A D c m S b1 b2 (g3 52, 8 * cnt' D w) w st3.data.dmem := ⟨h, hs3, h1z, h2z, rfl, hwg, hwc, ho, hM3.loc, htop⟩
  have hB : Bk D c b1 b2 (g3 52, 8 * cnt' D w) w g3 := ⟨⟨⟨(hg 3 (by decide)).trans hP.g3, (hg 4 (by decide)).trans hP.g4⟩, (hg 50 (by decide)).trans hP.g50, (hg 53 (by decide)).trans hP.g53⟩,
    (hg 51 (by decide)).trans hP.g51, rfl, (hg 54 (by decide)).trans hP.g54⟩
  have h4 := H.to2 (weaken h3 (P' := fun g d ↦ Bk D c b1 b2 (g3 52, 8 * cnt' D w) w g ∧ Mm A D c b1 w (scT D w (cnt' D w)) d) fun _ ↦ ⟨hB, hM3.toMm⟩) sAb bAb lAb
  have C2 := H.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  refine Cl.runs (run2 (C2.run sAb h4 (by simp) noOwn (kAb b) trivial ⟨⟨trivial, fun ⟨h1, _⟩ ↦ ?_⟩, ⟨trivial, fun _ SS st4 hm hck hpc ↦ ?_⟩, trivial⟩))
  · exact absurd (of_decide_eq_true (zero_eval.symm.trans h1)) h0
  obtain ⟨g5, h5⟩ := edTo (P' := fun g d ↦ Bk D c b1 b2 (g3 52, 8 * cnt' D w) w g ∧ Mm A D c b1 w (scT D w (cnt' D w)) d) (σ := []) (y := fun _ ↦ true) C2 h4 sAb (show Shape (L (pd b)) [] [] (cT0 (pd b)) from sCut) hm hpc hck rfl rfl
    fun q ↦ ⟨hB.of fun _ _ ↦ rfl, hM3.toMm.keep0 H q⟩
  refine .done _ (.inr (cont st4 _ g5 _ H ?_))
  refine rewrite (regs := (cT 0 (pd b)).regs) (words := (cT 0 (pd b)).words) (al := []) (bd := []) h5
    (fun p hp ↦ h5.m.labels p.1 p.2 ((by cases b <;> decide : ∀ p ∈ (cT0 (pd b)).labels, (cT0 (pd b)).labels.lookup p.1 = some p.2) p hp)) (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun _ hq ↦ by cases hq
  · have hq : q ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rbp, .ptr 0 (1104 + pd b)), (.r10, .lit 0), (.rcx, .var 46)] := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  · rcases (by cases b <;> decide +kernel : ∀ q ∈ (cT 0 (pd b)).words, q = sl 400 (.lit 0) ∨ q ∈ (cT0 (pd b)).words) q hq with rfl | hq
    · exact ⟨subS (v 46) (v 46), by cases b <;> decide +kernel, (sub64 _ _).trans (BitVec.sub_self _)⟩
    · exact ⟨_, hq, rfl⟩

#guard_axioms scat
#guard_axioms toT

end

end

end ProverX64V3Clmul.Whir.FillStrips
