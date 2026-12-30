module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Entry12
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Row12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl12

/-!
# `Closure12`: from the call's return to the worker's slot

- `atBack`: a machine that goes on from the return of `__tls_get_addr`'s call, with the claim's bytes as they were, is at `c14`;
- `s14`: the slot of the worker's number, and the ghosts of its words and of the vectors' headers;
- `s23`: an empty slot is made full, with zero sums.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12 (code)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll)
open ProverAsm.Bus.X64.Sort (ev_add ev_eq)

@[expose] public section

/-- At `c14`: the ghosts are the entry's, and memory too. -/
def P14 [Kraken.Labels] (x : Cx) (A : OpenAddrs) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g = gE x A ∧ d.dmem = x.m0.dmem ∧ d.df = false

end

public section

variable [Host] {x : Cx} {A : OpenAddrs} {I : OpenIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop}

/-- **Back from the call**, at `c14`: over the memory from which the claim goes on. -/
theorem atBack (h : Hyp x A I) {st : MachineState} (hd : st.data.dmem = x.m0.dmem) (hdf : st.data.df = false) (hpc : st.pc = Host.addrOf (k + 14))
    (hsp : rspOf st.data = gE x A 17 + 8#64) (hax : reg st.data .rax = x.tb) (hbx : st.data.regs.get64 .rbx = x.E.view)
    (hbp : st.data.regs.get64 .rbp = gE x A 4) (h15 : st.data.regs.get64 .r15 = x.E.env)
    (hw : ∀ w ∈ frameW, ∀ i < 8, ∃ j, w.v = .var j ∧ x.m0.dmem.get? (gE x A 17 + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (gE x A j) i)) :
    At2 k x.m0 x.fsz x.Out noH c14 (P14 x A) (gE x A) st := by
  have hf := gE_fixed h
  have hc := gE_cst h
  have g5 : gE x A 5 = x.E.env := hc (5, x.E.env) (by simp [cst])
  have g3 : gE x A 3 = gE x A 55 := by
    have := hf.regs .rdx
    refine (show gE x A 3 = x.m0.regs.get64 .rdx from this).trans ?_
    show _ = BitVec.ofNat 64 x.c.stop
    rw [← h.rdx]
    exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (reg x.m0 .rdx).isLt])).symm
  refine atCut h.toGood hf (h.regsB hc rfl (by decide +kernel)) hd hpc (Cut2.match_of (fun p hp ↦ ?_) (fun w hw' i hi ↦ ?_) (fun p hp ↦ ?_)
    (fun p hp ↦ ?_) (fun p hp ↦ by cases hp) (h.bounds hf rfl rfl)) ⟨rfl, hd, hdf⟩
  · have hp : p ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rax, .var 36), (.rbx, .ptr 2 0), (.rbp, .var 4), (.r15, .ptr 1 0)] := hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hsp
    · exact hax
    · exact hbx.trans (BitVec.add_zero _).symm
    · exact hbp
    · exact h15.trans (g5.symm.trans (BitVec.add_zero _).symm)
  · rw [hd]
    have hw' : w = ⟨10, 0, 8, .var 38⟩ ∨ w = ⟨0, 48, 8, .var 55⟩ ∨ w ∈ savedWords ∨ w ∈ chainWords := by
      rcases List.mem_cons.mp hw' with h | h
      · exact .inl h
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (List.mem_append.mp h))
    rcases hw' with rfl | rfl | hw' | hw'
    · refine StepSums.word_bytes h.num.word (BitVec.add_zero _) ?_ i hi
      show (BitVec.ofNat 64 x.c.worker).toNat = _
      have := h.w; have h1 := h.geo.slotsN
      unfold NoWrap at h1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · obtain ⟨j, hj, h1⟩ := hw ⟨0, 48, 8, .var 3⟩ List.mem_cons_self i hi
      cases hj
      rw [g3] at h1
      exact h1
    · have hs : ∀ w ∈ savedWords, w.r = 0 ∧ w.n = 8 := by decide
      obtain ⟨s1, s2⟩ := hs w hw'
      obtain ⟨j, hj, h1⟩ := hw w (List.mem_cons_of_mem _ hw') i (by omega)
      rw [hj]
      show x.m0.dmem.get? ((c14.envAt k (gE x A) st.data).base w.r + _) = _
      rw [s1]
      exact h1
    · have h8 : w.n = 8 := by
        have : ∀ w ∈ chainWords, w.n = 8 := by decide
        exact this w hw'
      refine chain_words h (env := c14.envAt k (gE x A) st.data) hc (fun r hr ↦ ?_) w hw' i (h8 ▸ hi)
      interval_cases r <;> first | rfl | exact g5
  · have hp' : p ∈ labsB := hp
    simp only [labsB, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl <;> rfl
  · have hp : p ∈ [(Sym.bin .add .W64 (.var 36) (.label (workerId ++ "@DTPOFF")), 10, (0 : Int))] := hp
    rw [List.mem_singleton] at hp
    subst hp
    show (Sym.bin .add .W64 (.var 36) (.label (workerId ++ "@DTPOFF"))).eval (c14.envAt k (gE x A) st.data) = gE x A 37 + BitVec.ofInt 64 0
    rw [ev_add, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl

omit [Host] in
/-- The ghosts from the slot's cut on. -/
theorem slot_ghosts [Kraken.Labels] {E : Env} (hc : Holds E.vars (cst x A)) (h38 : E.vars 38 = BitVec.ofNat 64 x.c.worker) :
    Holds (gOf slotσ E) (cst x A) ∧ Holds (gOf slotσ E) (cstH x A) := by
  refine ⟨hc.keep fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hb : ∀ j ∈ (cst x A).map (·.1), sv slotσ j = .var j := by
      show ∀ j ∈ [5, 18, 19, 20, 21, 22, 23, 24, 25, 31, 32, 33, 35, 53, 55, 81, 82, 83, 84, 85], sv slotσ j = .var j
      decide +kernel
    unfold gOf
    rw [hb _ (List.mem_map_of_mem hp)]; rfl
  · have at' : ∀ (i : Nat) {p : Nat × BitVec 64}, (cst x A)[i]? = some p → E.vars p.1 = p.2 := fun _ _ hi ↦ hc _ (List.mem_of_getElem? hi)
    simp only [cstH, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · refine (pv_add (pv_zero (a := .var 31) (at' 9 rfl)) (nv_shl (a := .var 38) h38 (n := 7) (by decide))).trans ?_
      show x.E.slots + _ = x.E.slots + BitVec.ofNat 64 (128 * x.c.worker)
      exact congrArg _ (num_eq (by omega))
    · exact (ev_add (.var 81) (.lit 8)).trans (congrArg (· + 8#64) (at' 15 rfl))
    · exact (ev_add (.var 82) (.lit 8)).trans (congrArg (· + 8#64) (at' 16 rfl))
    · exact (ev_add (.var 83) (.lit 8)).trans (congrArg (· + 8#64) (at' 17 rfl))
    · exact (ev_add (.var 85) (.lit 8)).trans (congrArg (· + 8#64) (at' 19 rfl))
    · exact at' 18 rfl

omit [Host] in
/-- The addresses that `c23'` knows. -/
theorem slot_alias [Kraken.Labels] {E : Env} (hc : Holds E.vars (cst x A)) (hh : Holds E.vars (cstH x A)) (h38 : E.vars 38 = BitVec.ofNat 64 x.c.worker)
    (hb : ∀ r ∈ [(10, 26), (11, 40), (12, 41), (13, 42), (14, 43), (15, 44)], E.base r.1 = E.vars r.2) :
    ∀ q ∈ c23'.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have at' : ∀ (i : Nat) {p : Nat × BitVec 64}, (cst x A)[i]? = some p → E.vars p.1 = p.2 := fun _ _ hi ↦ hc _ (List.mem_of_getElem? hi)
  have at2 : ∀ (i : Nat) {p : Nat × BitVec 64}, (cstH x A)[i]? = some p → E.vars p.1 = p.2 := fun _ _ hi ↦ hh _ (List.mem_of_getElem? hi)
  have bs : ∀ (i : Nat) {r : Nat × Nat}, [(10, 26), (11, 40), (12, 41), (13, 42), (14, 43), (15, 44)][i]? = some r → E.base r.1 = E.vars r.2 :=
    fun _ _ hi ↦ hb _ (List.mem_of_getElem? hi)
  have m8 : ∀ b : BitVec 64, b = b + 8#64 + BitVec.ofInt 64 (-8) := fun b ↦ by
    rw [BitVec.add_assoc]; exact (BitVec.add_zero b).symm
  have z : ∀ b : BitVec 64, b = b + BitVec.ofInt 64 0 := fun b ↦ (BitVec.add_zero b).symm
  intro q hq
  have hq : q ∈ (Sym.bin .add .W64 (.var 31) (.bin .shl .W64 (.var 38) (.lit 7)), 10, (0 : Int)) :: alH := hq
  simp only [alH, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · refine Eq.trans ?_ (z _)
    refine (pv_add (pv_zero (a := .var 31) (at' 9 rfl)) (nv_shl (a := .var 38) h38 (n := 7) (by decide))).trans ?_
    refine Eq.trans ?_ ((bs 0 rfl).trans (at2 0 rfl)).symm
    show x.E.slots + _ = x.E.slots + BitVec.ofNat 64 (128 * x.c.worker)
    exact congrArg _ (num_eq (by omega))
  · exact (at' 15 rfl).trans ((m8 _).trans (congrArg (· + BitVec.ofInt 64 (-8)) ((bs 1 rfl).trans (at2 1 rfl)).symm))
  · exact (at' 16 rfl).trans ((m8 _).trans (congrArg (· + BitVec.ofInt 64 (-8)) ((bs 2 rfl).trans (at2 2 rfl)).symm))
  · exact (at' 17 rfl).trans ((m8 _).trans (congrArg (· + BitVec.ofInt 64 (-8)) ((bs 3 rfl).trans (at2 3 rfl)).symm))
  · exact (at' 19 rfl).trans ((m8 _).trans (congrArg (· + BitVec.ofInt 64 (-8)) ((bs 4 rfl).trans (at2 4 rfl)).symm))
  · exact (at' 18 rfl).trans ((z _).trans (congrArg (· + BitVec.ofInt 64 0) ((bs 5 rfl).trans (at2 5 rfl)).symm))

/-- What `c23'` says. -/
@[expose] def Q23 (x : Cx) (A : OpenAddrs) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Holds g (cst x A) ∧ Holds g (cstH x A) ∧ Keep x d ∧ SameOutside x.m0.dmem d.dmem (scratch x.m0 x.S)

/-- The walk's leaf at the slot. -/
theorem s14_leaf (h : Hyp x A I) {st st1 : MachineState} (hA : At2 k x.m0 x.fsz x.Out noH c14 (P14 x A) (gE x A) st)
    (hm : Match (c14.envAt k (gE x A) st.data) w14.S0 st1.data) (hpc : st1.pc = Host.addrOf (k + c23'.i)) : AtC k x c23' (Q23 x A) st1 := by
  obtain ⟨-, hd, hdf⟩ := hA.p
  have hc := gE_cst h
  have hR := h.regsB (B := c14) hc rfl (by decide +kernel)
  have hli : limC x.fsz c14 limF limF = true := by rw [h.hfsz]; rfl
  obtain ⟨hK, hS⟩ := leafX h.toGood hA hR hm (edgeC_low k14_23).1 hli
  have hK1 : Keep x st1.data := hK ⟨hdf, by rw [hd]; exact .refl _ _⟩
  have hS1 : SameOutside x.m0.dmem st1.data.dmem (scratch x.m0 x.S) := by
    rw [← hd]
    refine hS.mono fun a ha ↦ ha.elim id fun ⟨q, hq, h0, _⟩ ↦ ?_
    rw [show limF = [(0, 0, 416)] from rfl, List.mem_singleton] at hq
    subst hq
    exact absurd h0 (by decide)
  obtain ⟨hcb, hch⟩ := slot_ghosts (E := c14.envAt k (gE x A) st.data) (x := x) (A := A) hc rfl
  have hR' := h.regsH hcb hch (B := c23') (by decide +kernel)
  have hal := slot_alias (E := c23'.envAt k (gOf slotσ (c14.envAt k (gE x A) st.data)) st1.data) (x := x) (A := A) hcb hch rfl fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact ⟨_, edgeX h.toGood hA hR hm hpc k14_23 hli hR' hal ⟨hcb, hch, hK1, hS1⟩⟩

omit [Host] in
/-- **The words of the headers and of `gamma`.** -/
theorem head_vals [Kraken.Labels] (h : Hyp x A I) {g : Nat → BitVec 64} {d : MachineData} (hK : Keep x d) (hh : Holds g (cstH x A))
    (kn : ∀ w ∈ headW, ∀ i < 8, d.dmem.get? ([(11, g 40), (12, g 41), (13, g 42), (14, g 43), (15, g 44)].lookup w.1 |>.getD 0 |> (· + BitVec.ofNat 64 (w.2.1 + i))) =
      some (Sym.byteOf (g w.2.2) i)) : Holds g (cstW A I) := by
  obtain ⟨-, s1, s2, s3, s4, -, -, -, -, -, i6, -, -, -, -, -, -, w3, w4, w5, w6, w7, -⟩ := h.src_inv
  have at2 : ∀ (i : Nat) {p : Nat × BitVec 64}, (cstH x A)[i]? = some p → g p.1 = p.2 := fun _ _ hi ↦ hh _ (List.mem_of_getElem? hi)
  have k' : ∀ (n : Nat) {w : Nat × Nat × Nat}, headW[n]? = some w → _ := fun n w hw ↦ kn w (List.mem_of_getElem? hw)
  have hg : inG g 11 = I.gamma := by
    refine inG_of (d := d.dmem) (a := A.gp) (fun o ho ↦ ?_) fun q hq o ho ↦ ?_
    · rw [hK.read h.toGood (.inl (h.rd (.inr (.inr (.inr (.inr (.inr (.inr (.inl (in_of w7 ho))))))))))]
      have h6 := i6 0 (by decide) o ho
      rwa [Nat.mul_zero, Nat.zero_add] at h6
    · have h44 : g 44 = A.gp := at2 5 rfl
      rw [← h44]
      interval_cases q
      · exact k' 8 rfl o ho
      · exact k' 9 rfl o ho
      · exact k' 10 rfl o ho
  intro p hp
  simp only [cstW, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact head_word h.toGood hK (j := 0) s1 w3 (fun q hq ↦ h.rd (.inr (.inr (.inl hq)))) (at2 1 rfl) (by decide) (k' 0 rfl)
  · exact head_word h.toGood hK (j := 1) s1 w3 (fun q hq ↦ h.rd (.inr (.inr (.inl hq)))) (at2 1 rfl) (by decide) (k' 1 rfl)
  · exact head_word h.toGood hK (j := 0) s2 w4 (fun q hq ↦ h.rd (.inr (.inr (.inr (.inl hq))))) (at2 2 rfl) (by decide) (k' 2 rfl)
  · exact head_word h.toGood hK (j := 1) s2 w4 (fun q hq ↦ h.rd (.inr (.inr (.inr (.inl hq))))) (at2 2 rfl) (by decide) (k' 3 rfl)
  · exact head_word h.toGood hK (j := 0) s3 w5 (fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inl hq)))))) (at2 3 rfl) (by decide) (k' 4 rfl)
  · exact head_word h.toGood hK (j := 1) s3 w5 (fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inl hq)))))) (at2 3 rfl) (by decide) (k' 5 rfl)
  · exact head_word h.toGood hK (j := 0) s4 w6 (fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inr (.inl hq))))))) (at2 4 rfl) (by decide) (k' 6 rfl)
  · exact head_word h.toGood hK (j := 1) s4 w6 (fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inr (.inl hq))))))) (at2 4 rfl) (by decide) (k' 7 rfl)
  · exact congrArg F192.c0 hg
  · exact congrArg F192.c1 hg
  · exact congrArg F192.c2 hg

omit [Host] in
theorem r23 : (headW ++ (10, 0, 80) :: slotW).all (fun w ↦ decide (⟨w.1, w.2.1, 8, .var w.2.2⟩ ∈ c23.S.known)) = true := by decide +kernel

/-- **The slot's and the headers' words named.** -/
theorem names23 (h : Hyp x A I) {g : Nat → BitVec 64} {st1 : MachineState} (hA1 : At2 k x.m0 x.fsz x.Out noH c23' (Q23 x A) g st1) :
    AtC k x c23 (P23 x A I) st1 := by
  obtain ⟨g', hA2, -⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) (headW ++ (10, 0, 80) :: slotW) hA1 learn23 fun g' hg' ↦ by
    obtain ⟨hcb, hch, hK1, hS1⟩ := hA1.p
    have hb : ∀ j ∈ (cst x A ++ cstH x A).map (·.1), ∀ w ∈ headW ++ (10, 0, 80) :: slotW, j ≠ w.2.2 := by
      show ∀ j ∈ [5, 18, 19, 20, 21, 22, 23, 24, 25, 31, 32, 33, 35, 53, 55, 81, 82, 83, 84, 85, 26, 40, 41, 42, 43, 44], _
      decide +kernel
    have e : ∀ p ∈ cst x A ++ cstH x A, g' p.1 = g p.1 := fun p hp ↦ hg' _ (hb _ (List.mem_map_of_mem hp))
    exact ⟨hcb.keep fun p hp ↦ e p (List.mem_append_left _ hp), hch.keep fun p hp ↦ e p (List.mem_append_right _ hp), hK1, hS1⟩
  have hA2 : At2 k x.m0 x.fsz x.Out noH c23 (Q23 x A) g' st1 := hA2
  obtain ⟨c1, c2, c3, c4⟩ := hA2.p
  have kn : ∀ w ∈ headW ++ (10, 0, 80) :: slotW, ∀ i < 8, st1.data.dmem.get? ((c23.envAt k g' st1.data).base w.1 + BitVec.ofNat 64 (w.2.1 + i)) =
      some (Sym.byteOf (g' w.2.2) i) := fun w hw i hi ↦ hA2.m.known _ (of_decide_eq_true (List.all_eq_true.mp r23 _ hw)) i hi
  have b10 : (c23.envAt k g' st1.data).base 10 = x.sl := c2 _ (List.mem_of_getElem? (i := 0) rfl)
  refine ⟨g', withP hA2 ⟨c3, c1, c2, head_vals h c3 c2 fun w hw i hi ↦ ?_,
    fun q hq ↦ c4 q fun hs ↦ (h.toGood.own hq).2.1 (LibcWitness.scratch_scratchRet hs), fun i hi ↦ ?_, fun j hj i hi ↦ ?_⟩⟩
  · have hk := kn w (List.mem_append_left _ hw) i hi
    simp only [headW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hk
  · have := kn (10, 0, 80) (List.mem_append_right _ List.mem_cons_self) i hi
    rw [b10] at this
    rwa [show (10, 0, 80).2.1 + i = i from Nat.zero_add i] at this
  · have := kn (10, 8 + 8 * j, 180 + j) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) i hi
    rw [b10] at this
    exact this

/-- **The worker's slot.** -/
theorem s14 (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c14 (P14 x A) g st) : Eventually tr (AtC k x c23 (P23 x A I)) st := by
  obtain ⟨rfl, -, -⟩ := hA.p
  have hc := gE_cst h
  have hR := h.regsB (B := c14) hc rfl (by decide +kernel)
  have hs := slot_check h.toGood (E := c14.envAt k (gE x A) st.data) (hc _ (List.mem_of_getElem? (i := 10) rfl)) rfl
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w14 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨-, hc', -⟩
    exact absurd (hs.symm.trans hc'.1) (by decide)
  · rintro st1 ⟨hm, -, hpc⟩
    obtain ⟨_, h1⟩ := s14_leaf h hA hm hpc
    exact .done _ (names23 h h1)

/-- The slot's ghosts of a full slot. -/
theorem ghosts48 {g : Nat → BitVec 64} {E : Env} (hE : E.vars = g) (h1 : Holds g (cst x A)) (h2 : Holds g (cstH x A)) (h3 : Holds g (cstW A I))
    {σ : List (Nat × Sym)} (hσ : σ = g23_48e ∨ σ = g23_48f)
    (w38 : (Sym.bin .add .W64 (.var 31) (.bin .shl .W64 (.var 38) (.lit 7))).eval E = x.sl) : Holds (gOf σ E) (cstS x A I) := by
  have hb : ∀ j ∈ (cst x A ++ (cstH x A ++ cstW A I)).map (·.1), sv σ j = .var j := by
    show ∀ j ∈ (keysS.drop 2).dropLast, sv σ j = .var j
    rcases hσ with rfl | rfl <;> decide +kernel
  have e29 : (Sym.bin .add .W64 (.bin .add .W64 (.var 31) (.bin .shl .W64 (.var 38) (.lit 7))) (.lit 8)).eval E = x.sl + 8#64 :=
    (ev_add _ _).trans (congrArg (· + 8#64) w38)
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · rcases hσ with rfl | rfl <;> exact w38
  rcases List.mem_cons.mp hp with rfl | hp
  · rcases hσ with rfl | rfl
    · exact e29
    · exact (ev_add _ _).trans ((congrArg (8#64 + ·) w38).trans (BitVec.add_comm _ _))
  have e : gOf σ E p.1 = g p.1 := by
    unfold gOf
    rw [hb _ (List.mem_map_of_mem hp), ← hE]; rfl
  rw [e]
  rcases List.mem_append.mp hp with hp | hp
  · exact h1 p hp
  · exact (List.mem_append.mp hp).elim (h2 p) (h3 p)

/-- A walk's leaf at the full slot. -/
theorem s23_leaf (h : Hyp x A I) {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 x.fsz x.Out noH c23 (P23 x A I) g st)
    {S : SState} {σ : List (Nat × Sym)} (hσ : σ = g23_48e ∨ σ = g23_48f) (hm : Match (c23.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + c48.i)) (hok : edgeC σ c23 c48 16 S [(0, 0, 416), (10, 0, 104)] limF [(.var 39, 10, 0), (.var 29, 10, 8)] = true)
    (ht : Tag x (gOf σ (c23.envAt k g st.data) 80)) (ha : AccS (gOf σ (c23.envAt k g st.data)) (accAt x x.c.start)) : AtC k x c48 (P48 x A I) st1 := by
  have hP := hA.p
  have hR := h.regsH hP.cs hP.ch (B := c23) (by decide +kernel)
  have hli : limC x.fsz c23 [(0, 0, 416), (10, 0, 104)] limF = true := by rw [h.hfsz]; decide +kernel
  have w38 : (Sym.bin .add .W64 (.var 31) (.bin .shl .W64 (.var 38) (.lit 7))).eval (c23.envAt k g st.data) = x.sl := by
    refine (hA.m.aliases (.bin .add .W64 (.var 31) (.bin .shl .W64 (.var 38) (.lit 7))) 10 0 (by decide +kernel)).trans ?_
    exact (BitVec.add_zero _).trans (hP.ch _ (List.mem_of_getElem? (i := 0) rfl))
  have hc := ghosts48 (E := c23.envAt k g st.data) (I := I) rfl hP.cs hP.ch hP.cw hσ w38
  obtain ⟨hK, -⟩ := leafX h.toGood hA hR hm (edgeC_low hok).1 hli
  have e26 : gOf σ (c23.envAt k g st.data) 26 = x.sl := (Holds.head hc) _ (List.mem_of_getElem? (i := 0) rfl)
  have e39 : gOf σ (c23.envAt k g st.data) 39 = x.sl := hc _ (List.mem_of_getElem? (i := 0) rfl)
  have e29 : gOf σ (c23.envAt k g st.data) 29 = x.sl + 8#64 := hc _ (List.mem_of_getElem? (i := 1) rfl)
  refine ⟨_, edgeX h.toGood hA hR hm hpc hok hli (h.regsS hc (by decide +kernel)) (fun q hq ↦ ?_) ⟨⟨hK hP.keep, hc, ht⟩, ha⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show gOf σ (c23.envAt k g st.data) 39 = gOf σ (c23.envAt k g st.data) 26 + BitVec.ofInt 64 0
    rw [e39, e26]; exact (BitVec.add_zero _).symm
  · show gOf σ (c23.envAt k g st.data) 29 = gOf σ (c23.envAt k g st.data) 26 + BitVec.ofInt 64 8
    rw [e29, e26]; rfl

/-- **The slot is full.** -/
theorem s23 (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c23 (P23 x A I) g st) : Eventually tr (AtC k x c48 (P48 x A I)) st := by
  have hP := hA.p
  have hR := h.regsH hP.cs hP.ch (B := c23) (by decide +kernel)
  have hsl := h.toGood.slotW
  have m0w : ∀ i < 104, st.data.dmem.get? (x.sl + BitVec.ofNat 64 i) = x.m0.dmem.get? (x.sl + BitVec.ofNat 64 i) := fun i hi ↦ hP.sl _ (hsl.2.2 i hi)
  have m80 : ∀ i < 8, x.m0.dmem.get? (x.sl + BitVec.ofNat 64 i) = some (Sym.byteOf (g 80) i) := fun i hi ↦ by rw [← m0w i (by omega)]; exact hP.w80 i hi
  have hfull := full_iff m80
  have hc1 := full_cmp (E := c23.envAt k g st.data) 80
  have hstop : x.c.stop < 2 ^ 64 := h.rdx ▸ (reg x.m0 .rdx).isLt
  have hst := h.st
  have h4 : (Sym.var 4).eval (c23.envAt k g st.data) = BitVec.ofNat 64 x.c.start := h.toGood.start_eq hA.fixed
  have hlt : (SBool.cmp .ult .W64 (.var 4) (.var 55)).eval (c23.envAt k g st.data) = true :=
    (nv_lt (b := .var 55) h4 (hP.cs _ (List.mem_of_getElem? (i := 14) rfl)) (by omega) hstop).trans (decide_eq_true hst)
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w23 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, ?_, ?_, ?_, trivial⟩
  · rintro st1 ⟨-, hc, -⟩
    exact absurd ((congrArg (!·) hlt).symm.trans hc.1) (by decide)
  · rintro st1 ⟨hm, hc, hpc⟩
    have h1 : (!decide ((g 80).toNat % 2 ^ 32 = 1)) = true := (congrArg (!·) hc1).symm.trans hc.2.1
    have hf : ¬ slotFull x.m0.dmem x.sl := fun hf ↦ by
      rw [decide_eq_true (hfull.1 hf)] at h1
      exact absurd h1 (by decide)
    refine .done _ (s23_leaf h hA (.inl rfl) hm hpc k23_48e (tag_none hf) fun i hi ↦ ?_)
    rw [accAt_start, slot_none hf hi]
    interval_cases i <;> rfl
  · rintro st1 ⟨hm, hc, hpc⟩
    have h1 : (!decide ((g 80).toNat % 2 ^ 32 = 1)) = false := (congrArg (!·) hc1).symm.trans hc.2.1
    have hf : slotFull x.m0.dmem x.sl := hfull.2 (by simpa using h1)
    refine .done _ (s23_leaf h hA (.inr rfl) hm hpc k23_48f (tag_full hf m80) fun i hi ↦ ?_)
    have e : g (180 + i) = accW (accAt x x.c.start) i := byteOf_inj fun q hq ↦ by
      have h2 := hP.ws i hi q hq
      rw [m0w _ (by omega), slot_acc hf (fun i hi ↦ (h.toGood.own (hsl.2.2 i hi)).1) hi hq] at h2
      rw [accAt_start]
      exact (Option.some.inj h2).symm
    interval_cases i <;> exact e
  · rintro st1 ⟨-, hc, -⟩
    exact absurd (hlt.symm.trans hc.1) (by decide)

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
