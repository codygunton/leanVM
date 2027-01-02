module

public import ProverX64V3Clmul.Whir.Project.Body.FinPat
public import ProverX64V3Clmul.Whir.Project.Body.FinFams
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks
import all ProverX64V3Clmul.Whir.Project.Body.FinChecks

/-!
# The closure of `Terms::project`: the transposed sums of the finish

The code clears 192 words of the frame, then takes the 64 sums one after the other: each set bit `w` of element `i` sets bit `i` of word `w`.

- `Kw`: the words in the frame, by the bits that are set so far (`kbit`). `AtBf`: a cut's facts. `AtBt`: inside an element, `Cur` the bits of a limb that are left.
- `bit_run`: the loop over the bits of a limb. `elem`, `elems`: an element, all of them. `ring_bits`: from the last pattern to the copy, where the words are those of the model (`ksW`).
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection)

@[expose] public section

/-- The sums, by their number. -/
def sg (Q : Projection) (i : Nat) : E := Q.sigmas.getD i 0

/-- **The transposed words in the frame**: the elements below `i`, and the bits below `n` of element `i`. -/
def Kw (x : Fx) (Q : Projection) (i n : Nat) (d : DataMem) : Prop :=
  ∀ w < 192, ∃ v, W8 d (x.fb + BitVec.ofNat 64 (664 + 8 * w)) v ∧ ∀ b < 64, v.getLsbD b = kbit (sg Q) i n w b

section
variable [Kraken.Labels] (x : Fx) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (Q : Projection)

/-- **The facts of these cuts**, the row without the ring's terms. -/
structure AtBf (i n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  f : AtF y t o b Q (rowP y Q y.P) g d
  ks : Kw x Q i n d.dmem

/-- **Before element `i`.** -/
structure AtBe (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  b : AtBf x y t o b Q i 0 g d
  hi : i < 64
  v178 : (g 178).toNat = i
  v179 : (g 179).toNat = 24 * i

/-- **In element `i`**, the bits from `n` on left: limb `l` from `j` on, and the later limbs. -/
structure AtBt (i n : Nat) (L : List (Nat × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  b : AtBf x y t o b Q i n g d
  hi : i < 64
  v178 : (g 178).toNat = i
  v179 : (g 179).toNat = 24 * i
  v184 : g 184 = 1#64 <<< i
  cur : ∀ p ∈ L, Cur (sg Q) i p.1 p.2 (g (181 + p.1))

end

end

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {Q : Projection} {i n l j : Nat} {g : Nat → BitVec 64} {st st' : MachineState}

omit [Host] in
theorem Kw.congr {d : DataMem} {i' n' : Nat} (h : Kw x Q i n d) (e : ∀ w < 192, ∀ b < 64, kbit (sg Q) i n w b = kbit (sg Q) i' n' w b) : Kw x Q i' n' d := fun w hw ↦ by
  obtain ⟨v, h1, h2⟩ := h w hw
  exact ⟨v, h1, fun b hb ↦ (h2 b hb).trans (e w hw b hb)⟩

/-- A leaf that writes no byte of these words keeps them. -/
theorem Kw.leaf {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {new : List (BitVec 64 × Nat)} (h : Kw x Q i n st.data.dmem) (H : HAt x k A new P g st) (T : Tk x k kf ka kd y t o) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hw : writesWithin S [] = true) : Kw x Q i n st'.data.dmem := fun w hw' ↦ by
  obtain ⟨v, h1, h2⟩ := h w hw'
  refine ⟨v, h1.same fun u hu ↦ ?_, h2⟩
  rw [shift_add]; exact H.frameB T.ok hm hw (by rw [T.F]; omega) (fun _ h ↦ absurd h List.not_mem_nil)

/-! ## A bit -/

/-- The word that a bit's leaf writes. -/
theorem bit_ks (T : Tk x k kf ka kd y t o) {L' : List (Nat × Nat)} (H : HAt x k (cBit l j) (six y t b) (AtBt x y t o b Q i (64 * l + j) L') g st) {S : SState}
    (hm : Match ((cBit l j).envAt k g st.data) S st'.data) (hw : bitW S l j = true) (h1 : ProverAsm.Model.Whir.StackOpen.eBit (sg Q i) (64 * l + j) = true) : Kw x Q i (64 * l + j + 1) st'.data.dmem := by
  simp only [bitW, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := hw
  have A := H.p
  have ho : ksO l j = 664 + 8 * (64 * l + j) := by unfold ksO; omega
  have hF := T.F
  have f0 : ((cBit l j).envAt k g st.data).base 0 = x.fb := (rs_base H.regs.fr).trans H.fbase
  intro w hw
  obtain ⟨v, v1, v2⟩ := A.b.ks w hw
  by_cases e : w = 64 * l + j
  · refine ⟨v ||| 1#64 <<< i, ?_, fun b hb ↦ ?_⟩
    · have h := H.frameW hm (i := ksO l j) (by rw [hF, ho]; omega) (by rw [ho]; omega) w2 w3
      rw [w4, ho, ← e] at h
      have ld : (Sym.load 0 (ksO l j) 8).eval ((cBit l j).envAt k g st.data) = v := load8 f0 (by rw [ho, ← e]; exact v1)
      have ev : (orS l j).eval ((cBit l j).envAt k g st.data) = v ||| 1#64 <<< i := by
        show BinOp.apply .or .W64 _ (g 184) = _
        rw [or64, ld, A.v184]
      rwa [ev] at h
    · have := kbit_set A.hi v2 h1 b hb
      rwa [ite_eq_left e] at this
  · refine ⟨v, v1.same fun u hu ↦ ?_, fun b hb ↦ ?_⟩
    · rw [shift_add]
      refine H.frameB T.ok hm w1 (by rw [hF]; omega) fun q hq ↦ ?_
      obtain rfl := List.mem_singleton.mp hq
      rw [ite_eq_left rfl]; simp only [ho]; omega
    · have := kbit_set A.hi v2 (S := sg Q) (n := 64 * l + j) h1 b hb
      rwa [ite_eq_right e] at this

omit [Host] in
theorem bitRun (hl : l < 2) (hj : j < 64) : ∃ S0 S1, run ProjectClosure0.code jl cutsX (cBit l j).i (cBit l j).S = some [⟨[(bitT l, true)], S0, .at (cBitp l).i⟩, ⟨[(bitT l, false)], S1, .at (nxB l).i⟩] ∧
    edgeC 11984 [(181 + l, blsr (181 + l))] (cBit l j) (cBitp l) S0 = true ∧ edgeC 11984 [] (cBit l j) (nxB l) S1 = true ∧ bitW S0 l j = true ∧ bitW S1 l j = true := by
  have h : bitC l j = true := by
    have : l = 0 ∨ l = 1 := by omega
    rcases this with rfl | rfl
    · exact bits0 j hj
    · exact bits1 j hj
  unfold bitC at h
  split at h
  · rename_i hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩ := h
    exact ⟨_, _, hr, h1, h2, h3, h4⟩
  · cases h

omit [Host] in
theorem bitRun2 (hj : j < 64) : ∃ S0 S1 S2, run ProjectClosure0.code jl cutsX (cBit 2 j).i (cBit 2 j).S = some [⟨[(bitT 2, true)], S0, .at (cBitp 2).i⟩, ⟨[(bitC2.endT, true), (bitT 2, false)], S1, .at c4606.i⟩,
      ⟨[(bitC2.endT, false), (bitT 2, false)], S2, .at c4573p.i⟩] ∧
    edgeC 11984 [(183, blsr 183)] (cBit 2 j) (cBitp 2) S0 = true ∧ edgeC 11984 [] (cBit 2 j) c4606 S1 = true ∧ edgeC 11984 fNext (cBit 2 j) c4573p S2 = true ∧ bitW S0 2 j = true ∧ bitW S1 2 j = true ∧ bitW S2 2 j = true := by
  have h := bits2 j hj
  unfold bitC2 at h
  split at h
  · rename_i hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨_, _, _, hr, h1, h2, h3, h4, h5, h6⟩
  · cases h

/-- The test of the bits that are left. -/
theorem bitT_ev {E : Env} : (bitT l).eval E = decide ((E.vars (181 + l)) &&& (E.vars (181 + l) - 1#64) ≠ 0) := by
  unfold bitT blsr
  rw [SBool.eval, ev_eq, ← decide_not]
  show decide (¬ BinOp.apply .and .W64 _ (BinOp.apply .sub .W64 _ _) = _) = _
  rw [and64, sub64]; rfl

theorem blsr_ev {E : Env} {j : Nat} : (blsr j).eval E = E.vars j &&& (E.vars j - 1#64) := by
  show BinOp.apply .and .W64 _ (BinOp.apply .sub .W64 _ _) = _
  rw [and64, sub64]; rfl

/-- The register of a bit's index. -/
@[expose] def bR (l : Nat) : Reg64 := if l = 0 then .r9 else if l = 1 then .r8 else .rdi

omit [Host] in
theorem bitReg : ∀ l < 3, (∀ c < 64, recutOk (cBitp l) (cBit l c) [(bR l).idx] [] = true ∧ ((cBit l c).regs.all fun p ↦ !(Nat.beq p.1.idx (bR l).idx) || decide (p = (bR l, .lit c))) = true) ∧
    (cBitp l).S.reg (bR l) = some (.un .ctz .W64 (.var (181 + l))) := by decide +kernel

omit [Host] in
theorem cB_shape (l j : Nat) : Walk.Shape { L0 with words := [] } [] [] [] (cBit l j) ∧ (cBit l j).aliases = jobA ∧ Walk.Shape { L0 with words := [] } [] [] [] (cBitp l) ∧ (cBitp l).aliases = jobA :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

omit [Host] in
theorem AtBt.to [Kraken.Labels] {n' : Nat} {L' : List (Nat × Nat)} {g' : Nat → BitVec 64} {d d' : MachineData} (H : AtBt x y t o b Q i n L' g d) (hg : ∀ j, j = 178 ∨ j = 179 ∨ j = 184 ∨ (∃ p ∈ L', j = 181 + p.1) → g' j = g j)
    (hf : AtF y t o b Q (rowP y Q y.P) g' d') (hk : Kw x Q i n' d'.dmem) : AtBt x y t o b Q i n' L' g' d' :=
  ⟨⟨hf, hk⟩, H.hi, by rw [hg _ (.inl rfl)]; exact H.v178, by rw [hg _ (.inr (.inl rfl))]; exact H.v179, by rw [hg _ (.inr (.inr (.inl rfl)))]; exact H.v184,
    fun p hp ↦ by rw [hg _ (.inr (.inr (.inr ⟨p, hp, rfl⟩)))]; exact H.cur p hp⟩

/-- **The index of the lowest bit that is left.** -/
theorem bit_at (T : Tk x k kf ka kd y t o) {L' : List (Nat × Nat)} (hl : l < 3) (H : HAt x k (cBitp l) (six y t b) (AtBt x y t o b Q i (64 * l + j) L') g st) (hc : Cur (sg Q) i l j (g (181 + l)))
    (h0 : g (181 + l) ≠ 0) : ∃ c < 64, HAt x k (cBit l c) (six y t b) (AtBt x y t o b Q i (64 * l + c) L') g st ∧ ProverAsm.Model.Whir.StackOpen.eBit (sg Q i) (64 * l + c) = true ∧
      Cur (sg Q) i l (c + 1) (g (181 + l) &&& (g (181 + l) - 1#64)) := by
  obtain ⟨c, c1, -, c3, c4, c5, c6⟩ := hc.step h0
  have A := H.p
  have hP : AtBt x y t o b Q i (64 * l + c) L' g st.data := A.to (fun _ _ ↦ rfl) A.b.f (A.b.ks.congr fun w _ b _ ↦ c5 w b)
  obtain ⟨h1, h2⟩ := bitReg l hl
  have gd := gd0 T (cB_shape l c).1 (cB_shape l c).2.1 (fun _ _ (h : AtBt x y t o b Q i (64 * l + c) L' _ _) ↦ h.b.f.gh) _ _ hP H.hp
  refine ⟨c, c1, H.recut T.ok _ [] (h1 c c1).1 gd.1 gd.2 (fun q hq hi ↦ ?_) (fun _ _ h ↦ absurd h List.not_mem_nil) hP, c4, c6⟩
  have hq' := List.all_eq_true.mp (h1 c c1).2 q hq
  rw [List.mem_singleton.mp hi, show Nat.beq (bR l).idx (bR l).idx = true by rw [Nat.beq_eq]] at hq'
  simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at hq'
  rw [hq']
  exact (H.reg h2).trans c3

omit [Host] in
/-- The bits of a limb are done. -/
theorem Kw.done {d : DataMem} {c : Nat} (hc : c < 64) (h : Kw x Q i (64 * l + c + 1) d) (hz : Cur (sg Q) i l (c + 1) 0) : Kw x Q i (64 * (l + 1)) d := h.congr fun w _ b _ ↦ by
  have := hz.zero w b
  rwa [show max (c + 1) 64 = 64 by omega, ← Nat.add_assoc, show 64 * l + 64 = 64 * (l + 1) by omega] at this

/-- **The bits of a limb**, but the last one's. -/
theorem bit_run (T : Tk x k kf ka kd y t o) {L' : List (Nat × Nat)} (hl : l < 2) (hL : ∀ p ∈ L', l < p.1 ∧ p.1 < 3) : ∀ N j g st, (g (181 + l)).toNat ≤ N →
    HAt x k (cBitp l) (six y t b) (AtBt x y t o b Q i (64 * l + j) L') g st → Cur (sg Q) i l j (g (181 + l)) → g (181 + l) ≠ 0 →
      Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k (nxB l) (six y t b) (AtBt x y t o b Q i (64 * (l + 1)) L') g' st') st
  | 0, _, _, _, hN, _, _, h0 => absurd (BitVec.eq_of_toNat_eq (by simpa using hN)) h0
  | N + 1, j, g, st, hN, H, hc, h0 => by
    obtain ⟨c, c1, H1, c2, c3⟩ := bit_at T (by omega) H hc h0
    obtain ⟨S0, S1, hr, e1, e2, w1, w2⟩ := bitRun hl c1
    have A := H1.p
    refine H1.walk T.ok T.pc hr ⟨trivial, trivial, trivial⟩ ⟨fun st' hl' ↦ ?_, fun st' hl' ↦ ?_, trivial⟩
    · have hne := of_decide_eq_true (bitT_ev.symm.trans hl'.2.1.1)
      have hk := bit_ks T H1 hl'.1 w1 c2
      have gl : gOf [(181 + l, blsr (181 + l))] ((cBit l c).envAt k g st.data) (181 + l) = g (181 + l) &&& (g (181 + l) - 1#64) := by
        show (sv _ _).eval _ = _
        rw [show sv [(181 + l, blsr (181 + l))] (181 + l) = blsr (181 + l) by simp [sv], blsr_ev]; rfl
      have go : ∀ v, v ≠ 181 + l → gOf [(181 + l, blsr (181 + l))] ((cBit l c).envAt k g st.data) v = g v := fun v hv ↦ gOf_out fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact Ne.symm hv
      have H2 := H1.to (P' := AtBt x y t o b Q i (64 * l + (c + 1)) L') T.ok (gd0 T (cB_shape l c).2.2.1 (cB_shape l c).2.2.2 fun _ _ h ↦ h.b.f.gh) T.F hl' e1 fun _ hs ↦
        A.to (fun v hv ↦ go v (by rcases hv with rfl | rfl | rfl | ⟨p, hp, rfl⟩ <;> [omega; omega; omega; (have := hL p hp; omega)])) (A.b.f.calm (fun v _ h2 ↦ go v (by omega)) hs) hk
      refine bit_run T hl hL N (c + 1) _ st' ?_ H2 (by rw [gl]; exact c3) (by rw [gl]; exact hne)
      rw [gl]
      have h3 : (g (181 + l) &&& (g (181 + l) - 1#64)).toNat ≤ (g (181 + l) - 1#64).toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right
      have hpos : 0 < (g (181 + l)).toNat := Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h)
      have h4 : (g (181 + l) - 1#64).toNat = (g (181 + l)).toNat - 1 := by
        rw [BitVec.toNat_sub]; have := (g (181 + l)).isLt; simp only [BitVec.toNat_ofNat]; omega
      omega
    · have hz := of_decide_eq_false (bitT_ev.symm.trans hl'.2.1.1)
      have hk := bit_ks T H1 hl'.1 w2 c2
      have hz : g (181 + l) &&& (g (181 + l) - 1#64) = 0 := Classical.not_not.mp hz
      rw [hz] at c3
      refine .done _ ⟨_, H1.to T.ok (gd0 T (W := []) (B := nxB l) ?_ ?_ fun _ _ h ↦ h.b.f.gh) T.F hl' e2 fun _ hs ↦ A.to (fun _ _ ↦ rfl) (A.b.f.calm (fun _ _ _ ↦ rfl) hs) (hk.done c1 c3)⟩
      · unfold nxB; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · unfold nxB; split <;> rfl

/-- **The next element, or the copy.** -/
@[expose] def NxE (x : Fx) (k : Nat) (y : Project.Lay) (t : Nat) (o : BitVec 64) (b : Pt) (Q : Projection) (i : Nat) (st : MachineState) : Prop :=
  (∃ g, HAt x k c4573p (six y t b) (AtBe x y t o b Q (i + 1)) g st) ∨ i = 63 ∧ ∃ g, HAt x k c4606 (six y t b) (AtBf x y t o b Q 64 0) g st

omit [Host] in
theorem endT_iff [Kraken.Labels] {E : Env} {v : Bool} (h : bitC2.endT.eval E = v) (hi : (E.vars 179).toNat = 24 * i) (h64 : i < 64) : v = true ↔ i = 63 := by
  have e : bitC2.endT.eval E = decide (i = 63) := by
    unfold bitC2.endT
    rw [ev_eq, decide_eq_decide]
    have : (Sym.eval E (.bin .add .W64 (.lit 24) (.var 179))).toNat = 24 + 24 * i := by
      show (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (E.vars 179)).toNat = _
      rw [add64, BitVec.toNat_add, hi, BitVec.toNat_ofNat]; omega
    exact ⟨fun h ↦ by rw [h] at this; have : 1536 = 24 + 24 * i := this; omega, fun h ↦ BitVec.eq_of_toNat_eq (by rw [this, h]; rfl)⟩
  rw [← h, e, decide_eq_true_eq]

/-- The next element, from a leaf that ends this one. -/
theorem nxE_go (T : Tk x k kf ka kd y t o) {A : Cut2} {L' : List (Nat × Nat)} (H : HAt x k A (six y t b) (AtBt x y t o b Q i n L') g st) {S : SState} {cs : List (SBool × Bool)}
    (hl : (⟨cs, S, .at c4573p.i⟩ : Leaf).Holds (A.envAt k g st.data) k st') (he : edgeC 11984 fNext A c4573p S = true) (hk : Kw x Q i 192 st'.data.dmem) (hi : i ≠ 63) : NxE x k y t o b Q i st' := by
  have B := H.p
  have h64 := B.hi
  have go : ∀ v, v < 93 → gOf fNext (A.envAt k g st.data) v = g v := fun v hv ↦ gOf_out fun p hp ↦ by
    simp only [fNext, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp only <;> omega
  refine .inl ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.b.f.gh) T.F hl he fun _ hs ↦ ⟨⟨B.b.f.calm (fun v _ h ↦ go v h) hs, hk.congr fun w hw b _ ↦ kbit_row hw⟩, by omega, ?_, ?_⟩⟩
  · show (BinOp.apply .add .W64 (g 178) (BitVec.ofNat 64 1)).toNat = _
    rw [add64, BitVec.toNat_add, B.v178, BitVec.toNat_ofNat]; omega
  · show (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 179)).toNat = _
    rw [add64, BitVec.toNat_add, B.v179, BitVec.toNat_ofNat]; omega

theorem cpy_go (T : Tk x k kf ka kd y t o) {A : Cut2} {L' : List (Nat × Nat)} (H : HAt x k A (six y t b) (AtBt x y t o b Q i n L') g st) {S : SState} {cs : List (SBool × Bool)}
    (hl : (⟨cs, S, .at c4606.i⟩ : Leaf).Holds (A.envAt k g st.data) k st') (he : edgeC 11984 [] A c4606 S = true) (hk : Kw x Q i 192 st'.data.dmem) (hi : i = 63) : NxE x k y t o b Q i st' :=
  .inr ⟨hi, _, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.f.gh) T.F hl he fun _ hs ↦ ⟨H.p.b.f.calm (fun _ _ _ ↦ rfl) hs, hk.congr fun w hw b _ ↦ by rw [kbit_row hw, hi]⟩⟩

/-- **The bits of the last limb.** -/
theorem bit_run2 (T : Tk x k kf ka kd y t o) : ∀ N j g st, (g 183).toNat ≤ N → HAt x k (cBitp 2) (six y t b) (AtBt x y t o b Q i (64 * 2 + j) []) g st → Cur (sg Q) i 2 j (g 183) → g 183 ≠ 0 →
      Eventually (x.c.tr (six y t b ++ x.old)) (NxE x k y t o b Q i) st
  | 0, _, _, _, hN, _, _, h0 => absurd (BitVec.eq_of_toNat_eq (by simpa using hN)) h0
  | N + 1, j, g, st, hN, H, hc, h0 => by
    obtain ⟨c, c1, H1, c2, c3⟩ := bit_at (l := 2) T (by omega) H hc h0
    obtain ⟨S0, S1, S2, hr, e1, e2, e3, w1, w2, w3⟩ := bitRun2 c1
    have A := H1.p
    refine H1.walk T.ok T.pc hr ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl' ↦ ?_, fun st' hl' ↦ ?_, fun st' hl' ↦ ?_, trivial⟩
    · have hne := of_decide_eq_true (bitT_ev.symm.trans hl'.2.1.1)
      have hk := bit_ks T H1 hl'.1 w1 c2
      have gl : gOf [(183, blsr 183)] ((cBit 2 c).envAt k g st.data) 183 = g 183 &&& (g 183 - 1#64) := blsr_ev
      have go : ∀ v, v ≠ 183 → gOf [(183, blsr 183)] ((cBit 2 c).envAt k g st.data) v = g v := fun v hv ↦ gOf_out fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact Ne.symm hv
      have H2 := H1.to (P' := AtBt x y t o b Q i (64 * 2 + (c + 1)) []) T.ok (gd0 T (cB_shape 2 c).2.2.1 (cB_shape 2 c).2.2.2 fun _ _ h ↦ h.b.f.gh) T.F hl' e1 fun _ hs ↦
        A.to (fun v hv ↦ go v (by rcases hv with rfl | rfl | rfl | ⟨p, hp, rfl⟩ <;> [omega; omega; omega; cases hp])) (A.b.f.calm (fun v _ h2 ↦ go v (by omega)) hs) hk
      refine bit_run2 T N (c + 1) _ st' ?_ H2 (by rw [gl]; exact c3) (by rw [gl]; exact hne)
      rw [gl]
      have h3 : (g 183 &&& (g 183 - 1#64)).toNat ≤ (g 183 - 1#64).toNat := by rw [BitVec.toNat_and]; exact Nat.and_le_right
      have hpos : 0 < (g 183).toNat := Nat.pos_of_ne_zero fun h ↦ h0 (BitVec.eq_of_toNat_eq h)
      have h4 : (g 183 - 1#64).toNat = (g 183).toNat - 1 := by
        rw [BitVec.toNat_sub]; have := (g 183).isLt; simp only [BitVec.toNat_ofNat]; omega
      omega
    · have hz : g 183 &&& (g 183 - 1#64) = 0 := Classical.not_not.mp (of_decide_eq_false (bitT_ev.symm.trans hl'.2.1.2.1))
      have c3 : Cur (sg Q) i 2 (c + 1) 0 := by rw [← hz]; exact c3
      exact .done _ (cpy_go T H1 hl' e2 ((bit_ks T H1 hl'.1 w2 c2).done c1 c3) ((endT_iff hl'.2.1.1 A.v179 A.hi).1 rfl))
    · have hz : g 183 &&& (g 183 - 1#64) = 0 := Classical.not_not.mp (of_decide_eq_false (bitT_ev.symm.trans hl'.2.1.2.1))
      have c3 : Cur (sg Q) i 2 (c + 1) 0 := by rw [← hz]; exact c3
      exact .done _ (nxE_go T H1 hl' e3 ((bit_ks T H1 hl'.1 w3 c2).done c1 c3) (mt (endT_iff hl'.2.1.1 A.v179 A.hi).2 (by decide)))

/-! ## An element -/

theorem tst {E : Env} {s : Sym} : (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)).eval E = decide (s.eval E = 0) := by
  rw [ev_eq]
  show decide (BinOp.apply .and .W64 (s.eval E) (s.eval E) = BitVec.ofNat 64 0) = _
  rw [and64, BitVec.and_self]; rfl

/-- **From the last limb on.** -/
theorem from3 (T : Tk x k kf ka kd y t o) (H : HAt x k c4595 (six y t b) (AtBt x y t o b Q i (64 * 2) [(2, 0)]) g st) : Eventually (x.c.tr (six y t b ++ x.old)) (NxE x k y t o b Q i) st := by
  have A := H.p
  have hc := A.cur (2, 0) (List.mem_singleton_self _)
  have skip : ∀ {d : DataMem}, g 183 = 0 → Kw x Q i (64 * 2) d → Kw x Q i 192 d := fun h hk ↦ hk.congr fun w _ b _ ↦ by
    have hc : Cur (sg Q) i 2 0 (g 183) := hc
    rw [h] at hc; exact hc.zero w b
  refine H.walk T.ok T.pc E4595 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have hz : g 183 = 0 := of_decide_eq_true (tst.symm.trans hl.2.1.2.1)
    exact .done _ (cpy_go T H hl g4595a (skip hz (A.b.ks.leaf H T hl.1 (by decide +kernel))) ((endT_iff hl.2.1.1 A.v179 A.hi).1 rfl))
  · have hz : g 183 = 0 := of_decide_eq_true (tst.symm.trans hl.2.1.2.1)
    exact .done _ (nxE_go T H hl g4595b (skip hz (A.b.ks.leaf H T hl.1 (by decide +kernel))) (mt (endT_iff hl.2.1.1 A.v179 A.hi).2 (by decide)))
  · have hz : g 183 ≠ 0 := of_decide_eq_false (tst.symm.trans hl.2.1.1)
    have hk := A.b.ks.leaf H T hl.1 (by decide +kernel)
    exact bit_run2 T _ 0 _ st' (Nat.le_refl _) (H.to T.ok (gd0 T (cB_shape 2 0).2.2.1 (cB_shape 2 0).2.2.2 fun _ _ h ↦ h.b.f.gh) T.F hl g4595c fun _ hs ↦
      ⟨⟨A.b.f.calm (fun _ _ _ ↦ rfl) hs, hk⟩, A.hi, A.v178, A.v179, A.v184, fun _ h ↦ absurd h List.not_mem_nil⟩) hc hz

/-- **From the second limb on.** -/
theorem from2 (T : Tk x k kf ka kd y t o) (H : HAt x k c4586 (six y t b) (AtBt x y t o b Q i (64 * 1) [(1, 0), (2, 0)]) g st) : Eventually (x.c.tr (six y t b ++ x.old)) (NxE x k y t o b Q i) st := by
  have A := H.p
  have hc : Cur (sg Q) i 1 0 (g 182) := A.cur (1, 0) (by simp)
  have c2 : ∀ p ∈ [(2, 0)], Cur (sg Q) i p.1 p.2 (g (181 + p.1)) := fun p hp ↦ A.cur p (List.mem_cons_of_mem _ hp)
  refine H.walk T.ok T.pc E4586 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have hz : g 182 = 0 := of_decide_eq_true (tst.symm.trans hl.2.1.1)
    have hk : Kw x Q i (64 * 2) st'.data.dmem := (A.b.ks.leaf H T hl.1 (by decide +kernel)).congr fun w _ b _ ↦ by rw [hz] at hc; exact hc.zero w b
    exact from3 T (H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.b.f.gh) T.F hl g4586a fun _ hs ↦ ⟨⟨A.b.f.calm (fun _ _ _ ↦ rfl) hs, hk⟩, A.hi, A.v178, A.v179, A.v184, c2⟩)
  · have hz : g 182 ≠ 0 := of_decide_eq_false (tst.symm.trans hl.2.1.1)
    have hk := A.b.ks.leaf H T hl.1 (by decide +kernel)
    refine (bit_run (l := 1) (L' := [(2, 0)]) T (by decide) (by decide) _ 0 _ st' (Nat.le_refl _) (H.to T.ok (gd0 T (cB_shape 1 0).2.2.1 (cB_shape 1 0).2.2.2 fun _ _ h ↦ h.b.f.gh) T.F hl g4586b fun _ hs ↦
      ⟨⟨A.b.f.calm (fun _ _ _ ↦ rfl) hs, hk⟩, A.hi, A.v178, A.v179, A.v184, c2⟩) hc hz).bindR fun st2 ⟨g2, H2⟩ ↦ from3 T H2

omit [Host] in
theorem w4573 : openOk c4573p c4573 [180] [] = true ∧ writesWithin E4573.S0 [] = true ∧ writesWithin E4573.S1 [] = true := by decide +kernel

/-- **An element.** -/
theorem elem (T : Tk x k kf ka kd y t o) (H : HAt x k c4573p (six y t b) (AtBe x y t o b Q i) g st) : Eventually (x.c.tr (six y t b ++ x.old)) (NxE x k y t o b Q i) st := by
  have A := H.p
  have hi := A.hi
  have hbl : Bl (six y t b) (b.s + BitVec.ofNat 64 (24 * i)) 24 := Bl.part (five_six _ mem_s) (by show _ ≤ 1536; omega) (by decide)
  obtain ⟨g1, H1⟩ := H.opens (B := c4573) (P' := fun g d ↦ AtBe x y t o b Q i g d ∧ g 180 = b.s + BitVec.ofNat 64 (24 * i)) T.ok [180] [] (fun _ ↦ b.s + BitVec.ofNat 64 (24 * i)) w4573.1
    (T.good (W := []) (rd := []) (ow := [(180, 24)]) (al := [(.bin .add .W64 (.var 71) (.var 179), 33, 0)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
      fun g d _ A ↦ ⟨A.1.b.f.gh, by simp, fun q hq ↦ by obtain rfl := List.mem_singleton.mp hq; show Bl _ (g 180) 24; rw [A.2]; exact hbl, List.pairwise_singleton _ _, fun q hq ↦ by
          obtain rfl := List.mem_singleton.mp hq
          refine ⟨(180, 24), rfl, by decide, ?_⟩
          show BinOp.apply .add .W64 (g 71) (g 179) = g 180 + 0#64
          rw [add64, A.2, BitVec.add_zero, A.1.b.f.gh 71 (by decide) (by decide), ofN A.1.v179]; rfl⟩)
    (fun g' hg ↦ by
      have k0 : ∀ v, v ≠ 180 → g' v = g v := fun v h1 ↦ by rw [hg, ite_eq_right (by simp [h1])]
      exact ⟨⟨⟨⟨fun v h1 h2 ↦ (k0 v (by omega)).trans (A.b.f.gh v h1 h2), A.b.f.pj, A.b.f.sz, A.b.f.row⟩, A.b.ks⟩, hi, by rw [k0 _ (by decide)]; exact A.v178, by rw [k0 _ (by decide)]; exact A.v179⟩, by rw [hg]; simp⟩)
    (fun _ _ _ _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨B, v180⟩ := H1.p
  have ld : ∀ l < 3, (Sym.load 33 (8 * l) 8).eval (c4573.envAt k g1 st.data) = limb (sg Q i) l := fun l hl ↦ load8 ((rs_base (p := (180, 24)) rfl).trans v180) (by
    have := B.b.f.pj.s i hi l hl; rwa [← shift_add] at this)
  have hc : ∀ l < 3, Cur (sg Q) i l 0 (gOf f4573 (c4573.envAt k g1 st.data) (181 + l)) := fun l hl ↦ by
    have : gOf f4573 (c4573.envAt k g1 st.data) (181 + l) = limb (sg Q i) l := by
      rw [← ld l hl]; have : l = 0 ∨ l = 1 ∨ l = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl
    rw [this]; exact Cur.start hl
  have v184 : gOf f4573 (c4573.envAt k g1 st.data) 184 = 1#64 <<< i := by
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (g1 178) = _
    rw [ofN B.v178, shl64 _ hi]
  have go : ∀ v, v < 181 → gOf f4573 (c4573.envAt k g1 st.data) v = g1 v := fun v hv ↦ gOf_out fun p hp ↦ by
    simp only [f4573, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl <;> simp only <;> omega
  have c12 : ∀ p ∈ [(1, 0), (2, 0)], Cur (sg Q) i p.1 p.2 (gOf f4573 (c4573.envAt k g1 st.data) (181 + p.1)) := fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl
    · exact hc 1 (by decide)
    · exact hc 2 (by decide)
  have h0 := hc 0 (by decide)
  refine H1.walk T.ok T.pc E4573 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have hz : gOf f4573 (c4573.envAt k g1 st.data) (181 + 0) = 0 := of_decide_eq_true (tst.symm.trans hl.2.1.1)
    have hk : Kw x Q i (64 * 1) st'.data.dmem := (B.b.ks.leaf H1 T hl.1 w4573.2.1).congr fun w _ b _ ↦ by rw [hz] at h0; exact h0.zero w b
    exact from2 T (H1.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.b.f.gh) T.F hl g4573a fun _ hs ↦
      ⟨⟨B.b.f.calm (fun v _ h ↦ go v (by omega)) hs, hk⟩, hi, by rw [go _ (by decide)]; exact B.v178, by rw [go _ (by decide)]; exact B.v179, v184, c12⟩)
  · have hz : gOf f4573 (c4573.envAt k g1 st.data) (181 + 0) ≠ 0 := of_decide_eq_false (tst.symm.trans hl.2.1.1)
    have hk := B.b.ks.leaf H1 T hl.1 w4573.2.2
    exact (bit_run (l := 0) (L' := [(1, 0), (2, 0)]) T (by decide) (by decide) _ 0 _ st' (Nat.le_refl _) (H1.to T.ok (gd0 T (cB_shape 0 0).2.2.1 (cB_shape 0 0).2.2.2 fun _ _ h ↦ h.b.f.gh) T.F hl g4573b fun _ hs ↦
      ⟨⟨B.b.f.calm (fun v _ h ↦ go v (by omega)) hs, hk⟩, hi, by rw [go _ (by decide)]; exact B.v178, by rw [go _ (by decide)]; exact B.v179, v184, c12⟩) h0 hz).bindR fun st2 ⟨g2, H2⟩ ↦ from2 T H2

/-- **All elements.** -/
theorem elems (T : Tk x k kf ka kd y t o) : ∀ r i g st, r + i = 64 → HAt x k c4573p (six y t b) (AtBe x y t o b Q i) g st →
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ ∃ g', HAt x k c4606 (six y t b) (AtBf x y t o b Q 64 0) g' st') st
  | 0, _, _, _, hr, H => absurd H.p.hi (by omega)
  | r + 1, i, _, _, hr, H => (elem T H).bindR fun st2 h2 ↦ by
    rcases h2 with ⟨g2, H2⟩ | ⟨-, h2⟩
    · exact elems T r (i + 1) g2 st2 (by omega) H2
    · exact .done _ h2

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
