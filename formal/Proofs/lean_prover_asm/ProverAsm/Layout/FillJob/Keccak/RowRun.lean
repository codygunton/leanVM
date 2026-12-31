module

public import ProverAsm.Layout.FillJob.Keccak.RowSteps
public import ProverAsm.Layout.FillJob.Keccak.RowOpen
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWin
public import ProverAsm.Layout.FillJob.Keccak.RowWalksStore
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulA
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulB
public import ProverAsm.Layout.FillJob.Keccak.RowWalksClmulC

/-!
# `KECCAK`'s rows: a row's run

`row_run`: from the rows' head at row `j` to the next row's head, or to the end after the last, or a stop that the
row's `pc` and instruction do not refute (`StopsTo`). `rows_run`: all the rows left.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code)
open ProverAsm.Model.Witness.Tables (runRows)

public section

/-- The checks of count `q`'s walks. -/
theorem q_all {q : Nat} (hq : q < 30) : QChk (qG q) [] q .G ∧ TqChk (qT q) (qR q) q ∧
    ∃ v, prodOk v = true ∧ QChk (qR q) clWs q (.R v) := by
  interval_cases q
  · exact ⟨hq_G0, hq_T0, prodA, prodA_ok, hq_R0⟩
  · exact ⟨hq_G1, hq_T1, prodA, prodA_ok, hq_R1⟩
  · exact ⟨hq_G2, hq_T2, prodA1, prodA1_ok, hq_R2⟩
  · exact ⟨hq_G3, hq_T3, prodA1, prodA1_ok, hq_R3⟩
  · exact ⟨hq_G4, hq_T4, prodA2, prodA2_ok, hq_R4⟩
  · exact ⟨hq_G5, hq_T5, prodA2, prodA2_ok, hq_R5⟩
  · exact ⟨hq_G6, hq_T6, prodA3, prodA3_ok, hq_R6⟩
  · exact ⟨hq_G7, hq_T7, prodA3, prodA3_ok, hq_R7⟩
  · exact ⟨hq_G8, hq_T8, prodA4, prodA4_ok, hq_R8⟩
  · exact ⟨hq_G9, hq_T9, prodA4, prodA4_ok, hq_R9⟩
  · exact ⟨hq_G10, hq_T10, prodB, prodB_ok, hq_R10⟩
  · exact ⟨hq_G11, hq_T11, prodB, prodB_ok, hq_R11⟩
  · exact ⟨hq_G12, hq_T12, prodB1, prodB1_ok, hq_R12⟩
  · exact ⟨hq_G13, hq_T13, prodB1, prodB1_ok, hq_R13⟩
  · exact ⟨hq_G14, hq_T14, prodB2, prodB2_ok, hq_R14⟩
  · exact ⟨hq_G15, hq_T15, prodB2, prodB2_ok, hq_R15⟩
  · exact ⟨hq_G16, hq_T16, prodB3, prodB3_ok, hq_R16⟩
  · exact ⟨hq_G17, hq_T17, prodB3, prodB3_ok, hq_R17⟩
  · exact ⟨hq_G18, hq_T18, prodB4, prodB4_ok, hq_R18⟩
  · exact ⟨hq_G19, hq_T19, prodB4, prodB4_ok, hq_R19⟩
  · exact ⟨hq_G20, hq_T20, prodC, prodC_ok, hq_R20⟩
  · exact ⟨hq_G21, hq_T21, prodC, prodC_ok, hq_R21⟩
  · exact ⟨hq_G22, hq_T22, prodC1, prodC1_ok, hq_R22⟩
  · exact ⟨hq_G23, hq_T23, prodC1, prodC1_ok, hq_R23⟩
  · exact ⟨hq_G24, hq_T24, prodC2, prodC2_ok, hq_R24⟩
  · exact ⟨hq_G25, hq_T25, prodC2, prodC2_ok, hq_R25⟩
  · exact ⟨hq_G26, hq_T26, prodC3, prodC3_ok, hq_R26⟩
  · exact ⟨hq_G27, hq_T27, prodC3, prodC3_ok, hq_R27⟩
  · exact ⟨hq_G28, hq_T28, prodC4, prodC4_ok, hq_R28⟩
  · exact ⟨hq_G29, hq_T29, prodC4, prodC4_ok, hq_R29⟩

/-- The stores' cuts. -/
@[expose] def sC (i : Nat) : Cut2 :=
  [rS0, rS1, rS2, rS3, rS4, rS5, rS6, rS7, rS8, rS9, rS10, rS11, rS12, rS13, rS14, rS15, rS16, rS17, rS18, rS19, rS20,
    rS21, rS22, rS23, rS24, rS25, rS26, rS27, rS28, rS29, rS30, rS31, rS32, rS33].getD i cE

/-- The checks of the stores' walks. -/
theorem s_all {i : Nat} (hi : i < 33) :
    StChk (sC i) (sC (i + 1)) [] (colL (1 + 4 * i)) (1 + 4 * i) (stVs (1 + 4 * i)) := by
  interval_cases i
  · exact st_S0
  · exact st_S1
  · exact st_S2
  · exact st_S3
  · exact st_S4
  · exact st_S5
  · exact st_S6
  · exact st_S7
  · exact st_S8
  · exact st_S9
  · exact st_S10
  · exact st_S11
  · exact st_S12
  · exact st_S13
  · exact st_S14
  · exact st_S15
  · exact st_S16
  · exact st_S17
  · exact st_S18
  · exact st_S19
  · exact st_S20
  · exact st_S21
  · exact st_S22
  · exact st_S23
  · exact st_S24
  · exact st_S25
  · exact st_S26
  · exact st_S27
  · exact st_S28
  · exact st_S29
  · exact st_S30
  · exact st_S31
  · exact st_S32

section
variable [Host] {k : Nat} {J : Job} {Y : MachineState → Prop}

/-- A run to a cut of the row, then a run from it. -/
theorem thenG {X : (Nat → BitVec 64) → MachineState → Prop} {w : BitVec 64} {st : MachineState}
    (h : Eventually (J.tr shape) (fun s => ∃ g', g' 50 = w ∧ X g' s) st)
    (f : ∀ g' s, g' 50 = w → X g' s → Eventually (J.tr shape) Y s) : Eventually (J.tr shape) Y st :=
  h.bindR fun s ⟨g', e, hx⟩ => f g' s e hx

omit [Host] in
theorem noK_eval [Kraken.Labels] {E : Env} {j : Nat} (S : SState) : ∀ p ∈ noK S, p.1.eval E = J.val j p.2 :=
  fun _ h => absurd h List.not_mem_nil

omit [Host] in
theorem zK_eval [Kraken.Labels] {E : Env} {j : Nat} (S : SState) : ∀ p ∈ zK S, p.1.eval E = J.val j p.2 := fun p h => by
  obtain rfl := List.mem_singleton.mp h
  rfl

/-- **From lookup `i` to lookup `i + 1`**, `i < 11`. -/
theorem look_next {Sc : Nat} (hcl : J.Clmul shape Sc) (hSc : Sc + 8 ≤ J.S) (hp : Placed code k) (hJ : Start J)
    {i : Nat} (hi : i < 11) {g : Nat → BitVec 64} {st : MachineState} (h : AtNx J k (hN i) noF g st) :
    Eventually (J.tr shape) (fun s => ∃ g', g' 50 = g 50 ∧ AtNx J k (hN (i + 1)) noF g' s) st := by
  unfold AtNx at h
  simp only [hN, hi, ↓reduceIte] at h
  rcases h with h | h | h
  · exact head_step hp hJ (.inr ⟨.inl rfl, (head_25 i (by omega)).1⟩) (head_chk hi).1 h
  · refine thenG (head_mul hcl hSc hp hJ (by omega) h) fun g1 s e1 h1 => ?_
    rw [← e1]
    exact head_step hp hJ (.inl rfl) (head_chk hi).2.1 h1
  · exact head_step hp hJ (.inr ⟨.inr rfl, (head_25 i (by omega)).2⟩) (head_chk hi).2.2 h

/-- **The lookups of `pc`, `fp` and the offsets.** -/
theorem looks {Sc : Nat} (hcl : J.Clmul shape Sc) (hSc : Sc + 8 ≤ J.S) (hp : Placed code k) (hJ : Start J)
    {g : Nat → BitVec 64} {st : MachineState} (h : AtNx J k (hN 0) noF g st) : ∀ i ≤ 11,
    Eventually (J.tr shape) (fun s => ∃ g', g' 50 = g 50 ∧ AtNx J k (hN i) noF g' s) st
  | 0, _ => .done _ ⟨g, rfl, h⟩
  | i + 1, hi => thenG (looks hcl hSc hp hJ h i (by omega)) fun g1 s e1 h1 => by
    rw [← e1]
    exact look_next hcl hSc hp hJ (by omega) h1

/-- **From lookup 11 to the first count's.** -/
theorem windows {Sc Sm : Nat} (hcl : J.Clmul shape Sc) (hSc : Sc + 8 ≤ J.S) (hmc : J.rt.budget ≤ Sm)
    (hSm : Sm + 8 ≤ J.S) (hp : Placed code k) (hJ : Start J) {g : Nat → BitVec 64} {st : MachineState}
    (h : AtNx J k (hN 11) noF g st) :
    Eventually (J.tr shape) (fun s => ∃ g', g' 50 = g 50 ∧ AtNx J k (qN 0) (QX J (qL' 0)) g' s) st := by
  have h1 : Eventually (J.tr shape) (SegTo J k rWin winT0 g) st := by
    unfold AtNx at h
    rcases h with h | h | h
    · exact seg_step hp hJ sg_G11 h (.inr (.inr (.inr ⟨.inl rfl, (head_25 11 (by decide)).1⟩)))
        fun _ S _ _ _ _ => noK_eval S
    · refine thenG (head_mul hcl hSc hp hJ (i := 11) (by decide) h) fun g1 s e1 h1 => ?_
      refine (seg_step hp hJ sg_M11 h1 (.inl rfl) fun _ S _ _ _ _ => noK_eval S).monoR fun _ ⟨g', e, h⟩ =>
        ⟨g', e.trans e1, h⟩
    · exact seg_step hp hJ sg_Z11 h (.inr (.inr (.inr ⟨.inr rfl, (head_25 11 (by decide)).2⟩)))
        fun _ S _ _ _ _ => noK_eval S
  refine thenG h1 fun g1 s1 e1 h1 => ?_
  refine thenG (seg_step hp hJ sg_Win h1 (.inr (.inl rfl)) fun _ S _ _ _ _ => noK_eval S) fun g2 s2 e2 h2 => ?_
  refine thenG (seg_step hp hJ sg_Wi h2 (.inr (.inl rfl)) fun _ _ hcA hR hT ho => inK_eval hcA h2 hR hT ho)
    fun g3 s3 e3 h3 => ?_
  refine thenG (copy_step hmc hSm hp hJ cp_Wo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h3
    (.inr (.inl rfl)) fun _ _ hcA hR _ ho => outK_eval hcA h3 hR ho) fun g4 s4 e4 h4 => ?_
  exact (c2_step hp hJ c2_chk h4).monoR fun _ ⟨g', e, h⟩ => ⟨g', by rw [e, e4, e3, e2, e1], h⟩

/-- **From count `q` to the next lookup.** -/
theorem count_next (hp : Placed code k) (hJ : Start J) {q : Nat} (hq : q < 30) {g : Nat → BitVec 64} {st : MachineState}
    (h : AtNx J k (qN q) (QX J (qL' q)) g st) :
    Eventually (J.tr shape) (fun s => ∃ g', g' 50 = g 50 ∧ AtNx J k (qN (q + 1)) (QX J (qL' (q + 1))) g' s) st := by
  obtain ⟨hG, hT, v, hv, hR⟩ := q_all hq
  have h25 : ∀ q < 30, (qG q).rs[25]? = some (28, 8) := by decide +kernel
  unfold AtNx at h
  simp only [qN, qL', hq, ↓reduceIte] at h
  rcases h with h | h | h
  · exact q_step hp hJ (.inr ⟨.inl rfl, h25 q hq⟩) hG h
  · refine thenG (tq_step hp hJ hT h v) fun g1 s e1 h1 => ?_
    rw [← e1]
    exact q_step hp hJ (.inl ⟨v, rfl, hv⟩) hR h1
  · exact q_step hp hJ (.inr ⟨.inr rfl, h25 q hq⟩) (show QChk (qG q) [] q .Z from hG) h

/-- **The 30 counts.** -/
theorem counts (hp : Placed code k) (hJ : Start J) {g : Nat → BitVec 64} {st : MachineState}
    (h : AtNx J k (qN 0) (QX J (qL' 0)) g st) : ∀ q ≤ 30,
    Eventually (J.tr shape) (fun s => ∃ g', g' 50 = g 50 ∧ AtNx J k (qN q) (QX J (qL' q)) g' s) st
  | 0, _ => .done _ ⟨g, rfl, h⟩
  | q + 1, hq => thenG (counts hp hJ h q (by omega)) fun g1 s e1 h1 => by
    rw [← e1]
    exact count_next hp hJ (by omega) h1

/-- More facts of a lookup's cut in its table. -/
theorem to_tab {A : Cut2} {i : Nat} {T : List (Nat × Val)} {ph : Ph} {L : List (Nat × Nat × Val)} {g : Nat → BitVec 64}
    {st : MachineState} (h : At2 k J.m0 8 J.Out H0 A (LkAt J i T (QX J L) ph) g st) :
    At2 k J.m0 8 J.Out H0 A (LkAt J i (T ++ ioT) noF ph) g st := by
  obtain ⟨j, hR, hT, hx, hF⟩ := h.p
  exact { h with p := ⟨j, hR, fun p hp => (List.mem_append.mp hp).elim (hT p) (hx.2 p), trivial, hF⟩ }

/-- **`bytecode_read`'s lookup and the copy of the row's words.** -/
theorem last_look {Sc Sm : Nat} (hcl : J.Clmul shape Sc) (hSc : Sc + 8 ≤ J.S) (hmc : J.rt.budget ≤ Sm)
    (hSm : Sm + 8 ≤ J.S) (hp : Placed code k) (hJ : Start J) {g : Nat → BitVec 64} {st : MachineState}
    (h : AtNx J k (qN 30) (QX J (qL' 30)) g st) : Eventually (J.tr shape) (SegTo J k rC3 c3T g) st := by
  unfold AtNx at h
  rcases h with h | h | h
  · exact copy_step hmc hSm hp hJ cp_G12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (to_tab h) (.inr (.inr (.inr ⟨.inl rfl, by decide +kernel⟩))) fun _ S _ _ _ _ => zK_eval S
  · obtain ⟨lv, hw, hchk⟩ := hd_T12
    have hcA : RCut rT12 := by decide +kernel
    have h' := to_tab h
    refine thenG (clmul_step hcl hSc hJ h' hchk fun hret _ cont => walkK hp hJ hcA.k h' hw hret cont)
      fun g1 s e1 h1 => ?_
    refine (copy_step hmc hSm hp hJ cp_M12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      h1 (.inl rfl) fun _ S _ _ _ _ => zK_eval S).monoR fun _ ⟨g', e, h⟩ => ⟨g', e.trans e1, h⟩
  · exact copy_step hmc hSm hp hJ cp_Z12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (to_tab h) (.inr (.inr (.inr ⟨.inr rfl, by decide +kernel⟩))) fun _ S _ _ _ _ => zK_eval S

/-- **The column stores but the last four.** -/
theorem stores (hp : Placed code k) (hJ : Start J) {g : Nat → BitVec 64} {st : MachineState}
    (h : At2 k J.m0 8 J.Out H0 rC3 (LkAt J 0 c3T noF .N) g st) : ∀ i ≤ 33,
    Eventually (J.tr shape) (fun s => ∃ g', g' 50 = g 50 ∧ At2 k J.m0 8 J.Out H0 (sC i) (StAt' J (1 + 4 * i)) g' s) st
  | 0, _ => by
    obtain ⟨j, hR, hT, -⟩ := h.p
    exact st_step hp hJ st_C3 { h with p := ⟨j, ⟨hR.com, hR.hst, hR.post, hR.lanes, hR.outs, bufP_zero hR.buf, hR.hj,
      hR.row, hR.ali, hR.lt, hR.len10, hR.len30⟩, hT, fun p hp => absurd hp List.not_mem_nil⟩ }
  | i + 1, hi => thenG (stores hp hJ h i (by omega)) fun g1 s e1 h1 => by
    rw [← e1]
    obtain ⟨j, hR, hL⟩ := h1.p
    exact st_step hp hJ (s_all (by omega)) { h1 with p := ⟨j, hR, fun p hp => absurd hp List.not_mem_nil, hL⟩ }

/-- **A row's run.** -/
theorem row_run {Sc Sm : Nat} (hcl : J.Clmul shape Sc) (hSc : Sc + 8 ≤ J.S) (hmc : J.rt.budget ≤ Sm)
    (hSm : Sm + 8 ≤ J.S) (hp : Placed code k) (hJ : Start J) {Stp : MachineState → Prop} (hst : StopsTo J Stp) {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (h : At2 k J.m0 8 J.Out H0 cW (RowH J j) g st) :
    Eventually (J.tr shape) (fun s => Stp s ∨ ∃ g', (j + 1 < J.n ∧ At2 k J.m0 8 J.Out H0 cW (RowH J (j + 1)) g' s) ∨
      At2 k J.m0 8 J.Out H0 cE (EAt J) g' s) st := by
  have hj := h.p.hj
  have h50 := h.p.row
  have hn32 := (Job.n_bounds hJ h.p.hst).2.1
  have hrr : runRows = 32 := rfl
  refine (step_cW hJ hp hst h).bindR fun s1 h1 => ?_
  rcases h1 with h1 | ⟨g1, e1, h1⟩
  · exact .done _ (.inl h1)
  refine (step_rO hJ hp hst h1).bindR fun s2 h2 => ?_
  rcases h2 with h2 | ⟨g2, e2, h2⟩
  · exact .done _ (.inl h2)
  refine thenG (looks hcl hSc hp hJ h2 11 le_rfl) fun g3 s3 e3 h3 => ?_
  refine thenG (windows hcl hSc hmc hSm hp hJ h3) fun g4 s4 e4 h4 => ?_
  refine thenG (counts hp hJ h4 30 le_rfl) fun g5 s5 e5 h5 => ?_
  refine thenG (last_look hcl hSc hmc hSm hp hJ h5) fun g6 s6 e6 h6 => ?_
  refine thenG (stores hp hJ h6 33 le_rfl) fun g7 s7 e7 h7 => ?_
  refine (last_step hp hJ st_S33 h7).monoR fun s ⟨g', h⟩ => .inr ⟨g', ?_⟩
  rcases h with ⟨j', hj', e8, hW⟩ | hE
  · have e : BitVec.ofNat 64 j' = BitVec.ofNat 64 j := by rw [← e8, e7, e6, e5, e4, e3, e2, e1, h50]
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    subst this
    exact .inl ⟨hj', hW⟩
  · exact .inr hE

/-- **The rows left**, from row `j`. -/
theorem rows_run {Sc Sm : Nat} (hcl : J.Clmul shape Sc) (hSc : Sc + 8 ≤ J.S) (hmc : J.rt.budget ≤ Sm)
    (hSm : Sm + 8 ≤ J.S) (hp : Placed code k) (hJ : Start J) {Stp : MachineState → Prop} (hst : StopsTo J Stp) :
    ∀ (d j : Nat), J.n - j = d → ∀ (g : Nat → BitVec 64) (st : MachineState),
      At2 k J.m0 8 J.Out H0 cW (RowH J j) g st →
      Eventually (J.tr shape) (fun s => Stp s ∨ ∃ g', At2 k J.m0 8 J.Out H0 cE (EAt J) g' s) st := by
  intro d
  induction d with
  | zero => exact fun j hd g st h => absurd h.p.hj (by omega)
  | succ d ih =>
    intro j hd g st h
    refine (row_run hcl hSc hmc hSm hp hJ hst h).bindR fun s h1 => ?_
    rcases h1 with h1 | ⟨g', ⟨-, h1⟩ | h1⟩
    · exact .done _ (.inl h1)
    · exact ih (j + 1) (by omega) g' s h1
    · exact .done _ (.inr ⟨g', h1⟩)

end

end

end ProverAsm.Layout.FillJob.Keccak
