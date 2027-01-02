module

public import ProverX64V3Clmul.Whir.FillStrips.First

/-!
# The sparse transform's first pass: the loop over the windows

- `HAt`, `SAt`: the cut at a window's start, and the cut at the test of `occupied` for a window that holds a nonzero (`occ1`).
- `WinRun`: **what is left to prove of an occupied window**: from `SAt` at window `w` to `HAt` at `w + 1`, by four calls of the allocator.
- `windows`: from the first window to the claim's return, from `WinRun`. `fillStripsRun_of`: the job's contract from `WinRun`.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 ofNat_inj)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub)

@[expose] public section

/-- **At the start of window `w`.** -/
def HAt [Host] (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (S k : Nat) (b : Bool) (b1 : BitVec 64 × Nat) (w : Nat) (d : DataMem) (st : MachineState) : Prop :=
  ∃ g, AT A D c m S k b [b1] d (cH (pd b)) (fun g d ↦ Win c b1 w g ∧ Kd A D c w d) g st

/-- **The test of `occupied`** at window `w`, which the cut's read-only region holds. -/
structure Tst (A : FillAt) (c : Claim) (b1 : BitVec 64 × Nat) (w : Nat) (g : Nat → BitVec 64) : Prop extends Win c b1 w g where
  g56 : g 56 = BitVec.ofNat 64 c.stop
  g57 : g 57 = A.occB + BitVec.ofNat 64 w

def SAt [Host] (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (S k : Nat) (b : Bool) (b1 : BitVec 64 × Nat) (w : Nat) (d : DataMem) (st : MachineState) : Prop :=
  ∃ g, AT A D c m S k b [b1] d (cS1 (pd b)) (fun g d ↦ Tst A c b1 w g ∧ Kd A D c w d) g st

/-- **An occupied window**: from its test the claim goes to the next window's start with its strips written, by four calls of the allocator, or a refused allocation stops it. -/
def WinRun [Host] (rt : Runtime) (Q : Nat) : Prop :=
  ∀ (k S n w : Nat) (b : Bool) (tb : BitVec 64) (ids : Prop) (A : FillAt) (D : FillData) (c : Claim) (m : MachineData) (stop : MachineState → Prop)
    (End : List (BitVec 64 × Nat) → MachineState → Prop) (b1 : BitVec 64 × Nat) (d : DataMem) (st : MachineState),
    Placed code k → SortUsizeIn rt Q → 1136 + rt.budget ≤ S → 1136 + Q ≤ S → Clm A D c m S → padR m = b → (∀ st, ClaimNull (sites k) st → stop st) → b1.2 = 24576 →
    Sg (Fixs A D) (fillW A D c) m S [b1] d → c.start ≤ w → w < c.stop → D.occ.getD w false = true → SAt A D c m S k b b1 w d st →
    (∀ st d, Sg (Fixs A D) (fillW A D c) m S [b1] d → HAt A D c m S k b b1 (w + 1) d st →
      AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop End n [b1] st) →
    AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop End (n + 4) [b1] st

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {bs : List (BitVec 64 × Nat)} {d : DataMem} {b1 : BitVec 64 × Nat} {w : Nat}
  {g : Nat → BitVec 64}

/-- **The test of a window's byte.** -/
theorem occ_eval [Kraken.Labels] {env : Env} {a : BitVec 64} {v : Bool} (hb : env.base 22 = a) (h : env.mem0.get? a = some (if v then 1 else 0)) : noOcc.eval env = !v := by
  have e : env.load 22 0 1 = if v then 1#64 else 0#64 := by
    have h' : env.mem0.get? (env.base 22 + BitVec.ofNat 64 0) = some (if v then 1 else 0) := by rw [hb, BitVec.add_zero]; exact h
    rw [Env.load, show List.range 1 = [0] from rfl, List.map_singleton, Nat.zero_add, h', Option.getD_some]
    cases v <;> decide
  show CmpOp.apply .eq .W8 (env.load 22 0 1) (BitVec.ofNat 64 0) = _
  rw [e]
  cases v <;> decide

/-- Window `w`'s byte of `occupied`. -/
theorem occ_byte [Kraken.Labels] (h : Clm A D c m S) (hw : w < D.wins) {d : DataMem} (hd : ∀ q, Fixs A D q → d.get? q = m.dmem.get? q) :
    Reg (Fixs A D) (A.occB + BitVec.ofNat 64 w) 1 ∧ d.get? (A.occB + BitVec.ofNat 64 w) = some (if D.occ.getD w false then 1 else 0) := by
  have f := h.inv.fit
  have hs := f.occ
  have hr : Reg (Fixs A D) (A.occB + BitVec.ofNat 64 w) 1 :=
    reg_sub h.inv.place.occ (by rw [hs]; omega) (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inl hq)))))
  refine ⟨hr, ?_⟩
  have h0 := hr.2.2 0 (by decide)
  rw [BitVec.add_zero] at h0
  rw [hd _ h0, h.inv.src.occ w (by simpa [hs] using hw)]
  simp only [List.getElem_map, Array.getElem_toList]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hs]; exact hw)]; rfl

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k n Q : Nat} {stop : MachineState → Prop} {st : MachineState}

/-- What a claim only reads is as at its entry. -/
theorem fixAt {B : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop} (hs : Sg (Fixs A D) (fillW A D c) m S bs d) (hA : AT A D c m S k b bs d B P g st) {q : BitVec 64}
    (hq : Fixs A D q) : st.data.dmem.get? q = m.dmem.get? q := (hA.p.fix q hq).trans (hs.fix q hq)

/-- **The stop's words**: the later of the claim's end and the window is the end. -/
theorem max_eval {env : Env} (h : Win c b1 w env.vars) (hw : w ≤ c.stop) (hc : c.stop < 2 ^ 64) : maxS.eval env = BitVec.ofNat 64 c.stop := by
  show (if (gtS (v 3) (v 53)).eval env = true then env.vars 3 else env.vars 53) = _
  have e : (gtS (v 3) (v 53)).eval env = decide (w < c.stop) := by
    show ((!(ltS (v 3) (v 53)).eval env) && !(eqS (v 3) (v 53)).eval env) = _
    rw [ev_ult, ev_eq]
    show (!decide ((env.vars 3).toNat < (env.vars 53).toNat) && !decide (env.vars 3 = env.vars 53)) = _
    rw [h.g3, h.g53, toNat_ofNat_of hc, toNat_ofNat_of (by omega)]
    by_cases h1 : w = c.stop
    · subst h1; simp
    · have h2 : ¬ BitVec.ofNat 64 c.stop = BitVec.ofNat 64 w := fun e ↦ h1 (ofNat_inj (by omega) (by omega) e.symm)
      simp [h2, show ¬ c.stop < w by omega, show w < c.stop by omega]
  rw [e]
  by_cases h1 : w < c.stop
  · rw [ite_eq_left (by simpa using h1)]; exact h.g3
  · rw [ite_eq_right (by simpa using h1), h.g53, show w = c.stop by omega]

/-- The test of the claim's end. -/
theorem end_eval {env : Env} (h1 : env.vars 56 = BitVec.ofNat 64 c.stop) (h2 : env.vars 53 = BitVec.ofNat 64 w) (hw : w ≤ c.stop) (hc : c.stop < 2 ^ 64) :
    (eqS (v 56) (v 53)).eval env = decide (w = c.stop) := by
  rw [ev_eq]
  refine decide_eq_decide.mpr ?_
  show env.vars 56 = env.vars 53 ↔ _
  rw [h1, h2]
  exact ⟨fun e ↦ (ofNat_inj (by omega) (by omega) e).symm, fun e ↦ by rw [e]⟩

omit [Host] in theorem sS : Shape (L (pd b)) [] [] (cS (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
omit [Host] in theorem sS1 : Shape (L (pd b)) [(57, 1)] [] (cS1 (pd b)) := sCut

/-- **After the last window**: `free` of `data`, and the return. -/
theorem lastW (hp : Placed code k) (h : Clm A D c m S) (hS : 1136 + rt.budget ≤ S) (h2 : b1 ∈ [b1]) (hs : Sg (Fixs A D) (fillW A D c) m S [b1] d)
    (hA : AT A D c m S k b [b1] d (cS (pd b)) (fun g d ↦ (Win c b1 c.stop g ∧ g 56 = BitVec.ofNat 64 c.stop) ∧ Kd A D c c.stop d) g st) :
    AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop (fun bs st ↦ bs = [] ∧ ClaimEnd (fillEff A D) (fillW A D) c m st) (n + 1) [b1] st := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hs hp
  have hF : (L (pd b)).F + rt.budget ≤ S := by
    have e : (L (pd b)).F ≤ 1136 := by cases b <;> decide
    omega
  have hc : c.stop < 2 ^ 64 := by have := h.le; have := (sizes h.inv.fit).1; omega
  obtain ⟨⟨hW, g56⟩, hK⟩ := hA.p.p
  refine Cl.runs (C.go sS hA (by simp) noOwn (kS b) no_dead (fun e he ↦ ?_) fun e he hcs SS st1 hm hck hpc ↦ ?_)
  · simp only [eS, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial
  simp only [eS, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  swap
  · have := (end_eval (env := (cS (pd b)).envAt k g st.data) g56 hW.g53 (Nat.le_refl _) hc).symm.trans (hcs (eqS (v 56) (v 53), false) (by simp [Ed.to]))
    simp at this
  simp only [callE, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, and_true] at hck
  obtain ⟨⟨hco, hrsp⟩, hrdi⟩ := hck
  refine .done _ (.inr (hcl.free (B := cX0 (pd b)) hs hF hA sS sCut hm hpc hco hrsp (by cases b <;> decide +kernel) (by cases b <;> decide) rfl rfl h2
    ((hm.regs .rdi _ hrdi).trans hW.g50) fun st2 g2 hs2 h2 _ ↦ ?_))
  rw [List.erase_cons_head] at hs2 h2 ⊢
  have C2 := hcl.ctx (rt := rt) hs2 hp
  refine Cl.runs (C2.go sCut h2 (by simp) noOwn (kX0 b) no_dead (fun e he ↦ ?_) fun e he _ SS st3 hm hck hpc ↦ ?_)
  · simp only [eX0, List.mem_singleton] at he; subst he; trivial
  simp only [eX0, List.mem_singleton] at he
  subst he
  refine .done _ (.inr (AllocGo.wait (fun st d' ⟨h1, e1, e2, e3, e4, e5⟩ hd ↦ ⟨h1, e1, e2, e3, e4, fun q hq ↦ (hd q (.inr (.inl hq))).trans (e5 q hq)⟩) n st3
    ⟨rfl, hcl.leave hs2 h2 hm hpc hck fun q hq ↦ ?_⟩))
  exact (h2.p.p q (.inl hq)).trans (kd_eff h hK hq)

/-- **The loop over the windows**, `r` of them left, and the return. -/
theorem windows (hw : WinRun rt Q) (hp : Placed code k) (hq : SortUsizeIn rt Q) (h : Clm A D c m S) (hb : padR m = b) (hS : 1136 + rt.budget ≤ S) (hSQ : 1136 + Q ≤ S)
    (hstop : ∀ st, ClaimNull (sites k) st → stop st) (h2 : b1.2 = 24576) : ∀ r w n d st, c.start ≤ w → w + r = c.stop → Sg (Fixs A D) (fillW A D c) m S [b1] d →
    (HAt A D c m S k b b1 w d st ∨ ∃ g, AT A D c m S k b [b1] d (cS (pd b)) (fun g d ↦ (Win c b1 w g ∧ g 56 = BitVec.ofNat 64 c.stop) ∧ Kd A D c w d) g st) →
    AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop (fun bs st ↦ bs = [] ∧ ClaimEnd (fillEff A D) (fillW A D) c m st) (n + 4 * r + 1) [b1] st := by
  have hc : c.stop < 2 ^ 64 := by have := h.le; have := (sizes h.inv.fit).1; omega
  have hcl := h.cl (ids := ids) (tb := tb) b
  intro r
  induction r with
  | zero =>
    intro w n d st hw0 hr hs hst
    obtain rfl : w = c.stop := by omega
    have C := hcl.ctx (rt := rt) hs hp
    rcases hst with ⟨g, hA⟩ | ⟨g, hA⟩
    · refine Cl.runs (C.go sCut hA (by simp) noOwn (kH b) no_dead (fun e he ↦ ?_) fun e he _ SS st1 hm hck hpc ↦ ?_)
      · simp only [eH, List.mem_singleton] at he; subst he; trivial
      simp only [eH, List.mem_singleton] at he
      subst he
      obtain ⟨g1, h1⟩ := edTo (σ := [(56, maxS)]) (y := fun _ ↦ true) (P' := fun g d ↦ (Win c b1 c.stop g ∧ g 56 = BitVec.ofNat 64 c.stop) ∧ Kd A D c c.stop d) C hA sCut sS hm hpc hck rfl rfl
        fun q ↦ ⟨⟨hA.p.p.1.of fun i hi ↦ ChunkWalk.gOf_low (N := 54) (by rfl) _ hi, max_eval (env := (cH (pd b)).envAt k g st.data) hA.p.p.1 (Nat.le_refl _) hc⟩,
          hA.p.p.2.of h (Nat.le_refl _) fun q' hq' ↦ hs.keep0 hcl q q' (.inl hq')⟩
      exact .done _ (.inr (lastW (n := n) hp h hS (by simp) hs h1))
    · exact lastW (n := n) hp h hS (by simp) hs hA
  | succ r ih =>
    intro w n d st hw0 hr hs hst
    have C := hcl.ctx (rt := rt) hs hp
    have hwW : w < D.wins := by have := h.le; omega
    have hnw : D.wins ≤ 2 ^ 17 := (sizes h.inv.fit).1
    -- at the test
    suffices hT : ∀ st g, AT A D c m S k b [b1] d (cS (pd b)) (fun g d ↦ (Win c b1 w g ∧ g 56 = BitVec.ofNat 64 c.stop) ∧ Kd A D c w d) g st →
        AllocGo rt S tb (RS A D c ids tb) (fillW A D c) m (fun _ _ ↦ True) stop (fun bs st ↦ bs = [] ∧ ClaimEnd (fillEff A D) (fillW A D) c m st) (n + 4 * (r + 1) + 1) [b1] st by
      rcases hst with ⟨g, hA⟩ | ⟨g, hA⟩
      · refine Cl.runs (C.go sCut hA (by simp) noOwn (kH b) no_dead (fun e he ↦ ?_) fun e he _ SS st1 hm hck hpc ↦ ?_)
        · simp only [eH, List.mem_singleton] at he; subst he; trivial
        simp only [eH, List.mem_singleton] at he
        subst he
        obtain ⟨g1, h1⟩ := edTo (σ := [(56, maxS)]) (y := fun _ ↦ true) (P' := fun g d ↦ (Win c b1 w g ∧ g 56 = BitVec.ofNat 64 c.stop) ∧ Kd A D c w d) C hA sCut sS hm hpc hck rfl rfl
          fun q ↦ ⟨⟨hA.p.p.1.of fun i hi ↦ ChunkWalk.gOf_low (N := 54) (by rfl) _ hi, max_eval (env := (cH (pd b)).envAt k g st.data) hA.p.p.1 (by omega) hc⟩,
            hA.p.p.2.of h (by omega) fun q' hq' ↦ hs.keep0 hcl q q' (.inl hq')⟩
        exact .done _ (.inr (hT _ _ h1))
      · exact hT _ _ hA
    intro st g hA
    obtain ⟨⟨hW, g56⟩, hK⟩ := hA.p.p
    refine Cl.runs (Eventually.bindR (P := SAt A D c m S k b b1 w d) ?_ fun st1 hA1 ↦ ?_)
    · refine C.go sS hA (by simp) noOwn (kS b) no_dead (fun e he ↦ ?_) fun e he hcs SS st1 hm hck hpc ↦ ?_
      · simp only [eS, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial
      simp only [eS, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · have := (end_eval (env := (cS (pd b)).envAt k g st.data) g56 hW.g53 (by omega) hc).symm.trans (hcs (eqS (v 56) (v 53), true) (by simp [callE]))
        have : w = c.stop := by simpa using this
        omega
      · have q57 : (addS (v 39) (v 53)).eval ((cS (pd b)).envAt k g st.data) = A.occB + BitVec.ofNat 64 w := by
          show BinOp.apply .add .W64 (g 39) (g 53) = _
          rw [add64, hW.g53, hA.p.con 39 (by decide) (show 39 < 50 by decide)]; rfl
        refine .done _ (C.to hA sS noOwn sS1 hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (rx1 (g := gOf _ _) (by
            show Reg (Fixs A D) ((addS (v 39) (v 53)).eval ((cS (pd b)).envAt k g st.data)) 1
            rw [q57]; exact (occ_byte h hwW fun _ _ ↦ rfl).1)) noOwn (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun q ↦
          ⟨⟨hW.of fun i hi ↦ ChunkWalk.gOf_low (N := 54) (by rfl) _ hi, g56, q57⟩, hK.of h (by omega) fun q' hq' ↦ hs.keep0 hcl q q' (.inl hq')⟩)
        have hq : q ∈ [(Sym.bin .add .W64 (.var 39) (.var 53), 22, (0 : Int))] := hq
        rw [List.mem_singleton] at hq
        subst hq
        exact (BitVec.add_zero _).symm
    obtain ⟨g1, h1⟩ := hA1
    obtain ⟨hT, hK⟩ := h1.p.p
    obtain ⟨hr1, hbyte⟩ := occ_byte h hwW fun q hq ↦ fixAt hs h1 hq
    have hocc : noOcc.eval ((cS1 (pd b)).envAt k g1 st1.data) = !D.occ.getD w false := by
      refine occ_eval (a := A.occB + BitVec.ofNat 64 w) ?_ hbyte
      rw [← hT.g57]
      exact Env.base_eq (env := (cS1 (pd b)).envAt k g1 st1.data) (b := g1 57) (n := 1) rfl
    cases ho : D.occ.getD w false with
    | true =>
      exact .done _ (.inr (hw k S (n + 4 * r + 1) w b tb ids A D c m stop _ b1 d st1 hp hq hS hSQ h hb hstop h2 hs hw0 (by omega) ho ⟨g1, h1⟩
        fun st2 d2 hs2 h2 ↦ ih (w + 1) n d2 st2 (by omega) (by omega) hs2 (.inl h2)))
    | false =>
      refine C.go sS1 h1 (rx1 (by rw [hT.g57]; exact hr1)) noOwn (kS1 b) (fun q hq ↦ ?_) (fun e he ↦ ?_) fun e he hcs SS st2 hm hck hpc ↦ ?_
      · rw [dS1w, List.mem_singleton] at hq
        subst hq
        show (!(ltS (v 53) (v 44)).eval _) = !true
        congr 1
        rw [ev_ult]
        refine decide_eq_true ?_
        show (g1 53).toNat < (g1 44).toNat
        rw [hT.g53, h1.p.con 44 (by decide) (show 44 < 50 by decide)]
        show _ < (BitVec.ofNat 64 D.occ.size).toNat
        rw [h.inv.fit.occ, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]; exact hwW
      · simp only [eS1w, eS1, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> trivial
      simp only [eS1w, eS1, List.mem_cons, List.not_mem_nil, or_false] at he
      have no : ∀ {e : Ed}, (noOcc, false) ∈ e.cs → (∀ q ∈ e.cs, q.1.eval ((cS1 (pd b)).envAt k g1 st1.data) = q.2) → False := fun h1 h2 ↦ by
        have := hocc.symm.trans (h2 _ h1)
        rw [ho] at this; cases this
      rcases he with rfl | rfl | rfl | rfl
      · exact (no (by simp [failE]) hcs).elim
      · obtain ⟨g2, h2⟩ := C.to (own := []) (rx := []) (P' := fun g d ↦ (Win c b1 (w + 1) g ∧ g 56 = BitVec.ofNat 64 c.stop) ∧ Kd A D c (w + 1) d) h1 sS1 noOwn sS hm hpc ((Bool.and_eq_true _ _).mp hck).1
          (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun q ↦ by
            refine ⟨⟨⟨⟨hT.g3, hT.g4⟩, hT.g50, ?_⟩, hT.g56⟩, ?_⟩
            · show BinOp.apply .add .W64 (BitVec.ofNat 64 1) (g1 53) = _
              rw [add64, hT.g53, ← BitVec.ofNat_add, Nat.add_comm]
            · have hk := hK.of h (by omega) fun q' hq' ↦ hs.keep0 hcl q q' (.inl hq')
              intro u hu e1 e2 e3
              rcases Nat.lt_succ_iff_lt_or_eq.mp e2 with e2 | e2
              · exact hk u hu e1 e2 e3
              · rw [e2, ho] at e3; cases e3
        have := ih (w + 1) (n + 4) d st2 (by omega) (by omega) hs (.inr ⟨g2, h2⟩)
        rw [show n + 4 + 4 * r + 1 = n + 4 * (r + 1) + 1 by omega] at this
        exact .done _ (.inr this)
      · exact (no (by simp [Ed.to]) hcs).elim
      · exact (no (by simp [Ed.to]) hcs).elim

/-- **The job's contract**, from the run of an occupied window. -/
theorem fillStripsRun_of (hw : ∀ (rt : Runtime) (Q : Nat), WinRun rt Q) : FillStripsRun :=
    fun k hp rt S Q T tbs ids vt cell A D stop hq hS hSQ hstop c hc m hpre hgot _ _ ↦ by
  have he : (Kraken.label! fillLabel : Int64) = Host.addrOf k := hp.label (j := 0) rfl
  obtain ⟨p1, p2, p3, p4, p5, p6, -, ⟨p7, p8⟩, -, p9⟩ := hpre
  have e2 : reg m .rsi = BitVec.ofNat 64 c.start := by rw [← p2]; exact BitVec.eq_of_toNat_eq (toNat_ofNat_of (BitVec.isLt _)).symm
  have e3 : reg m .rdx = BitVec.ofNat 64 c.stop := by rw [← p3]; exact BitVec.eq_of_toNat_eq (toNat_ofNat_of (BitVec.isLt _)).symm
  have h : Clm A D c m S := ⟨p7, p8, fun l hl ↦ hgot.1 l (got_mem hl).1, hc.1, hc.2.1, p4, by omega, p5, p9, p6, p1, e2, e3⟩
  rw [show (⟨A.env, vt, D.wins, Kraken.label! fillLabel⟩ : Job).entry = Host.addrOf k from he]
  show AllocGo _ _ _ _ _ _ _ _ _ (2 + 4 * (c.stop - c.start)) _ _
  rw [show 2 + 4 * (c.stop - c.start) = (0 + 4 * (c.stop - c.start) + 1) + 1 by omega]
  refine toH hp h rfl hS hstop fun st b1 g d h2 hs hA ↦ ?_
  exact windows (hw rt Q) hp hq h rfl hS hSQ hstop h2 _ c.start 0 d st (Nat.le_refl _) (by have := hc.1; omega) hs
    (.inl ⟨g, weaken hA fun q ↦ ⟨q, fun u _ e1 e2 _ ↦ absurd e2 (by omega)⟩⟩)

#guard_axioms fillStripsRun_of

end

end

end ProverX64V3Clmul.Whir.FillStrips
