module

public import ProverX64V3Clmul.Whir.BasisTerms.Facts

/-!
# `Terms::lift`'s blocks: the code around a block

- `Rn`: a run of the trampoline on a claim. `At`: a state at a cut, for the job whose new elements are `D`'s.
- `entry`: the prologue. `bounds`: from a block's start to its first eight elements. `n_next`: to the next block or to the epilogue. `finish`: the return.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure02 (code)

@[expose] public section

/-- **A run of the trampoline**: where it is placed, its steps and its calls, and what the claim is given. -/
structure Rn [Host] (tr : MachineState → (MachineState → Prop) → Prop) (rt : Runtime) (k : Nat) (A : BasisTermsAt) (D : Dat) (nB : Nat) (N : New) (c : Claim)
    (m : MachineData) (S : Nat) : Prop where
  hp : Placed BasisTermsClosure02.code k
  hl : ∀ s' P, step1Acc (Ctx.Rd (Xc A D nB N c m S)) (Ctx.Wr (Xc A D nB N c m S)) Host.exe s' P → tr s' P
  hms : ∀ s' P, MemCallIn rt.loose (Ctx.Rd (Xc A D nB N c m S)) (Ctx.Wr (Xc A D nB N c m S)) s' P → tr s' P
  h : Ok L.F (Xc A D nB N c m S)
  hS : frame + rt.budget ≤ S

/-- **At cut `B`**: the elements `i` to `e` are made since memory was `dT`, the ghosts meet `Q`, and memory meets `M`. -/
abbrev At [Host] (k : Nat) (A : BasisTermsAt) (D : Dat) (nB : Nat) (N : New) (c : Claim) (m : MachineData) (S : Nat) (B : Cut2) (dT : DataMem) (i e : Nat)
    (Q : (Nat → BitVec 64) → Prop) (M : (Nat → BitVec 64) → DataMem → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m L.F ((Xc A D nB N c m S).Out L.F) noH B (fun g d ↦ PB (Xc A D nB N c m S) L.N (G A D nB m) dT i e Q g d ∧ M g d.dmem) g st

/-- Nothing said of memory. -/
abbrev noM : (Nat → BitVec 64) → DataMem → Prop := fun _ _ ↦ True

/-- **The eight elements `k` of block `h`.** -/
def Qe (A : BasisTermsAt) (h k : Nat) (g : Nat → BitVec 64) : Prop :=
  Qk A h g ∧ k < 128 ∧ g 54 = ent A (1024 * h + 8 * k) ∧ g 55 = BitVec.ofNat 64 k ∧ g 56 = ent A (1024 * h + 1024)

end

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {k : Nat} {A : BasisTermsAt} {D : Dat} {nB : Nat} {N N' : New} {c : Claim}
  {m : MachineData} {S h i a e : Nat} {dT : DataMem} {B : Cut2} {Q : (Nat → BitVec 64) → Prop} {M : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-- The place of the locals is a ghost of every cut. -/
theorem g42 (hA : At k A D nB N c m S B dT a e Q M g st) : g 42 = locP m := hA.p.1.con 42 (by decide) (by decide)

/-- The same run with other new elements. -/
theorem Rn.to (R : Rn tr rt k A D nB N c m S) (ok : (jobN A D nB N').Ok) : Rn tr rt k A D nB N' c m S := ⟨R.hp, R.hl, R.hms, ok_to R.h ok, R.hS⟩

/-- **The same state for another stage**, of whose elements from `a'` to `e'` memory holds what that stage asks. -/
theorem At.to (hA : At k A D nB N c m S B dT a e Q M g st) {dT' : DataMem} {a' e' : Nat} (hi : (jobN A D nB N).ChunkInv dT') (ha : a' ≤ e') (he : e' ≤ 1024 * nB)
    (hg : (jobN A D nB N').Grown m S a' e' dT' st.data.dmem) : At k A D nB N' c m S B dT' a' e' Q M g st :=
  { hA with p := ⟨⟨hA.p.1.df, hA.p.1.con, ha, he, inv_to hi, inv_to hA.p.1.inv, hg, hA.p.1.q⟩, hA.p.2⟩ }

/-! ## The entry -/

/-- The claim's first chunk and its end, in the entry's registers. -/
theorem claim_regs (R : Rn tr rt k A D nB N c m S) (hf : Fixed m L.F g) : (g 4).toNat = c.start ∧ (g 3).toNat = c.stop := by
  refine ⟨?_, ?_⟩
  · rw [show g 4 = m.regs.get64 .rsi from hf.regs .rsi]; exact R.h.rsi
  · rw [show g 3 = m.regs.get64 .rdx from hf.regs .rdx]; exact R.h.rdx

theorem stop_lt (R : Rn tr rt k A D nB N c m S) : c.stop < 2 ^ 64 := by
  have := R.h.rdx
  rw [← show (m.regs.get64 .rdx).toNat = c.stop from this]; exact BitVec.isLt _

/-- **A region's base renamed**: the cut after the pushes, with the base as the ghost `42`. -/
theorem rename (hA : At k A D nB N c m S (cR 49) dT a e (fun g ↦ g 49 = locP m) noM g st) : At k A D nB N c m S (cR 42) dT a e (fun _ ↦ True) noM g st := by
  have e : g 49 = g 42 := hA.p.1.q.trans (g42 hA).symm
  have hr : (cR 49).regions g = (cR 42).regions g := by
    show (_ :: _ : List (BitVec 64 × Nat)) = _ :: _
    simp only [List.map_cons, List.map_append, List.map_nil, e]
  have he : ∀ d, (cR 49).envAt k g d = (cR 42).envAt k g d := fun d ↦ by
    unfold Cut.envAt Cut.env
    rw [hr]; rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hA
  rw [he] at h3 h4 h6
  exact ⟨h1, h2, h3, h4, h5, h6, fun r b n hb ↦ h7 r b n (by rw [hr]; exact hb), fun r h b n hb ↦ h8 r h b n (by rw [hr]; exact hb), ⟨{ h9.1 with q := trivial }, trivial⟩⟩

/-- **The trampoline's entry**, to the claim's first block. -/
theorem entry (R : Rn tr rt k A D nB N c m S) : Eventually tr (fun st ↦ ∃ g, At k A D nB N c m S cH m.dmem ((basisTermsJob A D nB).lo c.start)
    ((basisTermsJob A D nB).lo c.start) (Qh c.start) noM g st) ⟨m, Host.addrOf k⟩ := by
  have hf := g0_fixed (Xc A D nB N c m S) L.F (G A D nB m)
  have hc : ∀ j, 18 ≤ j → j < L.N → g0 (Xc A D nB N c m S) L.F (G A D nB m) j = G A D nB m j := fun j h1 _ ↦ ite_eq_right (by omega)
  have hE := enter (k := k) R.h (con_ok R.h) (al := [(.var 5, 1, 0)]) (bd := []) ((basisTermsJob A D nB).lo c.start) (ChunkJob.lo_le _)
    (words_at R.h (fun j hj ↦ by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) hc)
    (fun p hp ↦ by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (fun p hp ↦ by
      obtain rfl : p = (.var 5, 1, 0) := List.mem_singleton.mp hp
      exact ((hf.regs .rdi).trans R.h.rdi).trans (BitVec.add_zero _).symm)
    (fun _ hq ↦ by cases hq)
  have hsE : ShapeL L [] [] cE := ⟨rfl, rfl, rfl, rfl⟩
  have hnil : ∀ g, StOwn L.F (Xc A D nB N c m S) [] g := fun _ ↦ ⟨by simp, by simp⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hsE hE hE.p (by simp) (hnil _).own wE ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have e49 : gOf σER (cE.envAt k (g0 (Xc A D nB N c m S) L.F (G A D nB m)) m) 49 = locP m := by
    have e17 : g0 (Xc A D nB N c m S) L.F (G A D nB m) 17 = rspOf m - 48#64 := by
      rw [← show g0 (Xc A D nB N c m S) L.F (G A D nB m) 17 + 48#64 = rspOf m from hf.base, BitVec.add_sub_cancel]
    show BinOp.apply .sub .W64 (g0 (Xc A D nB N c m S) L.F (G A D nB m) 17 + BitVec.ofInt 64 0) (BitVec.ofNat 64 6064) = _
    rw [e17, sub64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, locP]
    bv_omega
  obtain ⟨g1, h1⟩ : ∃ g1, At k A D nB N c m S (cR 42) m.dmem ((basisTermsJob A D nB).lo c.start) ((basisTermsJob A D nB).lo c.start) (fun _ ↦ True) noM g1 st1 :=
    ⟨_, rename (stepS (Q' := fun g ↦ g 49 = locP m) (M := noM) R.h (con_ok R.h) hE hE.p hsE (Lay.cutL_shape ..) hm hpc eER (hnil _).1 (by simp)
    (own_all R.h R.hS (by decide) (Nat.le_refl _) e49).own (fun q hq ↦ by
      obtain rfl : q = (.var 5, 1, 0) := List.mem_singleton.mp hq
      exact ((hf.regs .rdi).trans R.h.rdi).trans (BitVec.add_zero _).symm) (fun _ hq ↦ by cases hq) e49 trivial)⟩
  have hsR : ShapeL L [] [(42, allN)] (cR 42) := ⟨rfl, rfl, rfl, rfl⟩
  have ho := own_all R.h R.hS (n := allN) (by decide) (Nat.le_refl _) (g42 h1)
  obtain ⟨h4, h3⟩ := claim_regs R h1.fixed
  have hlt := R.h.st
  refine walkL R.hl R.hp R.h (con_ok R.h) hsR h1 h1.p.1 (by simp) ho.own wR ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : (!SBool.eval _ (.cmp .ult .W64 (.var 4) (.var 3))) = true := hcd.1
    rw [ev_ult, show Sym.eval _ (.var 4) = g1 4 from rfl, show Sym.eval _ (.var 3) = g1 3 from rfl, h4, h3, decide_eq_true hlt] at h0
    cases h0
  · have e4 : g1 4 = BitVec.ofNat 64 c.start := by rw [← h4, ofNat_toNat]
    have e24 : (x3 (mul (.var 4) 8)).eval ((cR 42).envAt k g1 st1.data) = BitVec.ofNat 64 (24 * c.start) := by
      refine (x3_eval (v := c.start * 8) ?_).trans (by congr 1; omega)
      show BinOp.apply .mul .W64 (g1 4) (BitVec.ofNat 64 8) = _
      rw [e4, mul64, nmul]
    have hQ' : Qh c.start (gOf σRH ((cR 42).envAt k g1 st1.data)) := by
      refine ⟨e4, e24, ?_⟩
      show UnOp.apply .neg .W64 ((x3 (mul (.var 4) 8)).eval ((cR 42).envAt k g1 st1.data)) = _
      rw [e24]; simp [UnOp.apply, low, ext]
    exact .done _ ⟨_, stepS (M := noM) R.h (con_ok R.h) h1 h1.p.1 hsR (Lay.cutL_shape ..) hm hpc eRH ho.1 (by simp) (StOwn.own (own_loc R.h R.hS (by have h := g42 h1; exact h)))
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) hQ' trivial⟩

/-! ## A block -/

/-- The weights' vector and the terms, by the places of their parts. -/
theorem al_T {d : MachineData} (hG : ∀ j, 18 ≤ j → j < 43 → g j = G A D nB m j) : ∀ q ∈ cT.aliases, q.1.eval (cT.envAt k g d) = (cT.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  rcases List.mem_cons.mp hq with rfl | hq
  · show g 34 = g 29 + BitVec.ofInt 64 (-8)
    rw [hG 34 (by decide) (by decide), hG 29 (by decide) (by decide)]
    show A.gsv = A.gsv + BitVec.ofNat 64 8 + BitVec.ofInt 64 (-8)
    bv_omega
  · obtain rfl := List.mem_singleton.mp hq
    show g 33 = g 28 + BitVec.ofInt 64 (-56)
    rw [hG 33 (by decide) (by decide), hG 28 (by decide) (by decide)]
    show A.tp = A.tp + BitVec.ofNat 64 56 + BitVec.ofInt 64 (-56)
    bv_omega

/-- **From a block's start to its first eight elements.** -/
theorem bounds (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cH dT a e (Qh h) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cT dT a e (Qe A h 0) noM g' st') st := by
  obtain ⟨a1, -, -, a7⟩ := nums R.h hh
  refine (bcode.boundsL (own_loc R.h R.hS rfl) R.hp R.hl R.h (con_ok R.h) (show 0 < 1024 by decide) (show 1024 < 2 ^ 64 by decide) (show 1024 * nB < 2 ^ 64 by omega) rfl rfl
    (fun g j v hj hq ↦ ⟨(setG_ne (by omega)).trans hq.1, (setG_ne (by omega)).trans hq.2.1, (setG_ne (by omega)).trans hq.2.2⟩)
    (Nat.lt_of_lt_of_le hh R.h.le) (fun _ hq ↦ hq.1) (forget hA hA.p.1)).bindR fun st1 ⟨g1, h1⟩ ↦ ?_
  have hq := h1.p.q
  have g23 : g1 23 = A.base := h1.p.con 23 (by decide) (by decide)
  have g24 : g1 24 = BitVec.ofNat 64 1024 := h1.p.con 24 (by decide) (by decide)
  have g25 : g1 25 = BitVec.ofNat 64 (1024 * nB) := h1.p.con 25 (by decide) (by decide)
  have h42 : g1 42 = locP m := h1.p.con 42 (by decide) (by decide)
  have el := wtS_eval (env := cC.envAt k g1 st1.data) g24 hq.1
  have en := lenS_eval (env := cC.envAt k g1 st1.data) g24 g25 hq.1 (by decide) (by omega) (by omega)
  rw [show min (1024 * nB - 1024 * h) 1024 = 1024 by omega] at en
  have e8 : (Sym.bin .shr .W64 lenS (.lit 3)).eval (cC.envAt k g1 st1.data) = BitVec.ofNat 64 128 := by
    show BinOp.apply .shr .W64 (lenS.eval (cC.envAt k g1 st1.data)) (BitVec.ofNat 64 3) = _
    rw [en]; rfl
  have ep : (add (.var 23) (shl (x3 wtS) 3)).eval (cC.envAt k g1 st1.data) = ent A (1024 * h) := by
    show BinOp.apply .add .W64 (g1 23) ((shl (x3 wtS) 3).eval (cC.envAt k g1 st1.data)) = _
    rw [shl_eval (by decide) (x3_eval el), add64, g23, ent]; congr 2; omega
  have hown := own_loc R.h R.hS h42
  have hs : ShapeL L [] loc cC := ⟨rfl, rfl, rfl, rfl⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hs h1 h1.p (by simp) hown.own wC ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hcd, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : (SBool.cmp .eq .W64 (.bin .shr .W64 lenS (.lit 3)) (.lit 0)).eval (cC.envAt k g1 st1.data) = true := hcd.1
    rw [ev_eq, e8] at h0
    exact absurd (of_decide_eq_true h0) (show ¬ BitVec.ofNat 64 128 = BitVec.ofNat 64 0 by decide)
  · refine .done _ ⟨_, stepS (M := noM) R.h (con_ok R.h) h1 h1.p hs (Lay.cutL_shape ..) hm hpc eCT hown.1 (by simp)
      (StOwn.own (own_loc R.h R.hS h42)) (al_T (D := D) (nB := nB) (m := m) fun j h1' h2 ↦ (gOf_low (N := 43) (by decide +kernel) _ h2).trans (h1.p.con j h1' h2)) (fun _ hq ↦ by cases hq)
      ⟨⟨hq, en, ep⟩, by decide, ep, rfl, ?_⟩ trivial⟩
    show BinOp.apply .add .W64 ((add (.var 23) (shl (x3 wtS) 3)).eval (cC.envAt k g1 st1.data)) ((shl (x3 (.bin .shr .W64 lenS (.lit 3))) 6).eval (cC.envAt k g1 st1.data)) = _
    rw [ep, shl_eval (by decide) (x3_eval e8), add64, ent, ent, add_ofNat_add, show 24 * (1024 * h) + 128 * 3 * 2 ^ 6 = 24 * (1024 * h + 1024) by omega]

/-- **After a block**: the next one, or the epilogue. -/
theorem n_next (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cN dT a e (Qh h) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', (h + 1 < c.stop ∧ At k A D nB N c m S cH dT a e (Qh (h + 1)) noM g' st') ∨
      (h + 1 = c.stop ∧ At k A D nB N c m S cX dT a e (fun _ ↦ True) noM g' st')) st := by
  obtain ⟨h50, h51, h52⟩ := hA.p.1.q
  have h3 := (claim_regs R hA.fixed).2
  have hst := stop_lt R
  have hown := own_loc R.h R.hS (g42 hA)
  have hs : ShapeL L [] loc cN := ⟨rfl, rfl, rfl, rfl⟩
  have e50 : BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (h + 1) := by rw [h50, add64, nadd]
  have hz : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 3)).eval (cN.envAt k g st.data) = decide (h + 1 = c.stop) := by
    rw [ev_eq]
    show decide (BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = g 3) = _
    rw [e50, ← ofNat_toNat (g 3), h3]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj (by omega) hst h, fun h ↦ congrArg _ h⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) hown.own wN ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 : (!SBool.eval (cN.envAt k g st.data) (.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 3))) = true := hcd.1
    rw [hz] at h0
    have h0 : ¬ h + 1 = c.stop := by simpa using h0
    refine .done _ ⟨_, .inl ⟨by omega, stepS (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (Lay.cutL_shape ..) hm hpc eNH hown.1 (by simp)
      (StOwn.own (own_loc R.h R.hS (by have h := g42 hA; exact h))) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨e50, ?_, ?_⟩ trivial⟩⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 51) = _
      rw [h51, add64, nadd]; congr 1; omega
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 24)) (g 52) = _
      rw [h52, add64, show 24 * (h + 1) = 24 * h + 24 by omega, ← nadd]
      bv_omega
  · have h0 : (!SBool.eval (cN.envAt k g st.data) (.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 3))) = false := hcd.1
    rw [hz] at h0
    have h0 : h + 1 = c.stop := by simpa using h0
    exact .done _ ⟨_, .inr ⟨h0, stepS (M := noM) R.h (con_ok R.h) hA hA.p.1 hs (show ShapeL L [] [(42, allN)] cX from ⟨rfl, rfl, rfl, rfl⟩) hm hpc eNX hown.1 (by simp)
      (own_all R.h R.hS (by decide) (Nat.le_refl _) (by have h := g42 hA; exact h)).own (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) trivial trivial⟩⟩

/-! ## The return -/

/-- The stack pointer named by the frame's region. -/
theorem at_L {P : (Nat → BitVec 64) → MachineData → Prop} {Out : BitVec 64 → Prop} (hA : At2 k m L.F Out noH cX' P g st) : At2 k m L.F Out noH cL P g st := by
  have e : g 48 = (cX'.envAt k g st.data).base 0 + BitVec.ofInt 64 0 := hA.m.aliases (.var 48) 0 0 (by rfl)
  refine ⟨hA.pc, hA.fixed, hA.wf, { hA.m with regs := fun r v hv ↦ ?_, aliases := fun _ _ _ h ↦ by cases h }, hA.kept, hA.frame, hA.outer, hA.born, hA.p⟩
  cases r <;> first
    | exact hA.m.regs _ v hv
    | (obtain rfl : Sym.ptr 0 0 = v := Option.some.inj hv
       exact (hA.m.regs .rsp (.var 48) rfl).trans e)

/-- **The return**: the locals given back, the caller's registers and stack pointer, and memory as it was. -/
theorem finish (R : Rn tr rt k A D nB N c m S) {QX : (Nat → BitVec 64) → Prop}
    (hA : At2 k m L.F ((Xc A D nB N c m S).Out L.F) noH cX (PB (Xc A D nB N c m S) L.N (G A D nB m) dT a e QX) g st) :
    Eventually tr (fun st' ↦ st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧
      st'.data.df = false ∧ st'.data.dmem = st.data.dmem) st := by
  have h42 : g 42 = locP m := hA.p.con 42 (by decide) (by decide)
  have ho := own_all R.h R.hS (n := allN) (by decide) (Nat.le_refl _) h42
  have hs : ShapeL L [] [(42, allN)] cX := ⟨rfl, rfl, rfl, rfl⟩
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p (by simp) ho.own wX ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hd : st1.data.dmem = st.data.dmem := Std.ExtHashMap.ext_getElem? fun q ↦ by
    rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
    exact hm.sameOutside_within hA.wf noWriteX q fun ⟨_, h, _⟩ ↦ by cases h
  have e17 : g 17 + 48#64 = rspOf m := hA.fixed.base
  have h1 := at_L (stepS (Q' := fun _ ↦ True) (M := noM) R.h (con_ok R.h) hA hA.p hs (show ShapeL L [] [] cX' from ⟨rfl, rfl, rfl, rfl⟩) hm hpc eXX ho.1 (by simp)
    ⟨by simp, by simp⟩ (fun q hq ↦ by
      obtain rfl : q = (.var 48, 0, 0) := List.mem_singleton.mp hq
      show g 42 + BitVec.ofInt 64 6064 = g 17 + BitVec.ofInt 64 0
      rw [h42, locP, ← e17]; bv_omega) (fun _ hq ↦ by cases hq) trivial trivial)
  refine walkL R.hl R.hp R.h (con_ok R.h) (wsA := []) (show ShapeL L [] [] cL from ⟨rfl, rfl, rfl, rfl⟩) h1 h1.p.1 (by simp) ⟨by simp, by simp⟩ wL ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨r1, r2, r3, r4, r5⟩ := ChunkWalk.leave (forget h1 h1.p.1) hm hpc eX
  exact .done _ ⟨r1, r2, r3, r4, r5.trans hd⟩

end

end ProverX64V3Clmul.Whir.BasisTerms
