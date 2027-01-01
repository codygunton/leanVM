module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundHead
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.PairLoop
public import ProverAsm.Transcript.X64Tier.AddRoot.Store
public import ProverAsm.Transcript.X64Tier.Draw
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundWalks

/-!
# The position rounds of `prove_layer`: the coefficients and the challenge (x86-64)

- `pairs`: from 8389 to 9020: the sums over the pairs are the round's four coefficients;
- `send_one`, `sends`: three of them are sent;
- `draw`: the challenge is drawn, at 9059.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr psSize DuplexSpec duplexSym addScalarStack)
open ProverAsm.Statement.Transcript (observed sampled)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll learnOk)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (inRange_of_lt eq_add_of_inRange)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Row (layerCode addScalarSym)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry zeroEntry localPad localRound)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code jumpTargets)
open Pair (c8408 c9020 HP HypP pair_loop acc kept)
open LeanVM.Parameters LeanVM.Protocol.Compile

open ProverAsm.Bus.X64.Sort (ev_add ev_eq)

set_option Elab.async false

@[expose] public section

/-- The tables' pairs and the round's four coefficients `co`. -/
def QSum (half : Nat) (co : Nat → E) (g : Nat → BitVec 64) : Prop := g 57 = BitVec.ofNat 64 half ∧ ∀ j < 4, inG g (20 + j) = toF (co j)

/-- The tables' pairs. -/
def QHalf (half : Nat) (g : Nat → BitVec 64) : Prop := g 57 = BitVec.ofNat 64 half

/-- The pairs and the challenge. -/
def QChal (half : Nat) (b : E) (g : Nat → BitVec 64) : Prop := g 57 = BitVec.ofNat 64 half ∧ inG g 9 = toF b

/-- The coefficient `j` of a round. -/
def coef (κ : E) (t : Array LocalEntry) (j : Nat) : E := (localRound t κ).getD j 0

/-- The model's state after a scalar. -/
def sendV (v : RV) (y : E) : RV := { v with sp := observed v.sp y, pf := v.pf ++ y.toBytes }

/-- … after a draw. -/
def drawV (v : RV) : RV := { v with sp := (sampled v.sp).2 }

end

public section

/-! ## The pairs -/

theorem low_8408 : lowOk σ8408 [] [55, 56, 57] = true := by decide +kernel

theorem sums_8408 : (List.range 12).all (fun i ↦ decide (sv σ8408 (160 + i) = .lit 0)) = true := by decide +kernel

theorem acc_half {κ : E} {t : Array LocalEntry} {half : Nat} (h : t.size = 2 * half) (j : Nat) : acc κ t half j = coef κ t j := by
  unfold acc coef localRound
  rw [h, Nat.mul_div_cancel_left _ (by decide)]

theorem acc_zero (κ : E) (t : Array LocalEntry) {j : Nat} (hj : j < 4) : acc κ t 0 j = 0 := by
  interval_cases j <;> rfl

variable [Host] {k S : Nat} {c : LCall} {E : RK} {v : RV} {s0 st : MachineState} {half : Nat}

/-- **The sums over the pairs.** -/
theorem pairs (hp : Placed code k) (he : LEntry c) (hE : GS c E) (hsz : v.t.size = 2 * half) (h1 : 0 < half) (h2 : half ≤ 2000)
    (hA : RAt k c E v c8389 (QLen v) st) : Goes k s0 (RAt k c E v c9020 (QSum half (coef E.κ v.t))) st := by
  obtain ⟨x, g, hA⟩ := hA
  obtain ⟨hP, hq⟩ := hA.p
  have h61 : (Sym.var 61).eval (c8389.envAt k g st.data) = BitVec.ofNat 64 (2 * half) := by rw [← hsz]; exact hq
  have hh : halfS.eval (c8389.envAt k g st.data) = BitVec.ofNat 64 half := (nv_shr h61 (by omega) (by decide)).trans (congrArg _ (by omega))
  have hcond : (SBool.cmp .eq .W64 halfS (.lit 0)).eval (c8389.envAt k g st.data) = decide (half = 0) := nv_eq hh (nv_lit 0) (by omega) (by decide)
  refine Goes.of (hA.walk hp w8389 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨_, hc, _⟩ ↦ absurd (of_decide_eq_true (hcond.symm.trans hc.1)) (by omega), fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩)
  obtain ⟨hR, -⟩ := hP.leaf he hA hm (lim := l8389) (by decide) (by decide) (by decide +kernel)
  have hl : ∀ j < 130, j ≠ 55 → j ≠ 56 → j ≠ 57 → gOf σ8408 (c8389.envAt k g st.data) j = g j := fun j hj a b d ↦ (gOf_low (d' := st.data) low_8408 hj (by simp [a, b, d])).1
  have hA1 : TAt k c c8408 (fun g' d ↦ g' = gOf σ8408 (c8389.envAt k g st.data) ∧ RS c E v x g' d) (gOf σ8408 (c8389.envAt k g st.data)) st1 :=
    hA.edge (B := c8408) he hm hpc k8408 (fresh2_none (Nat.le_refl _)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      ⟨rfl, hR.ghost fun j hj ↦ hl j (stab_lt hj).1 (stab_lt hj).2.2.1 (stab_lt hj).2.2.2.1 (stab_lt hj).2.2.2.2.1⟩
  have e55 : gOf σ8408 (c8389.envAt k g st.data) 55 = BitVec.ofNat 64 (192 * 0) := rfl
  have e57 : gOf σ8408 (c8389.envAt k g st.data) 57 = BitVec.ofNat 64 half := hh
  have e56 : gOf σ8408 (c8389.envAt k g st.data) 56 = BitVec.ofNat 64 (192 * half) := by
    have h6 := nv_shl hh (n := 6) (by decide)
    exact (nv_add h6 (nv_mul h6 2)).trans (congrArg _ (by omega))
  have es : ∀ j < 4, inG (gOf σ8408 (c8389.envAt k g st.data)) (20 + j) = toF (acc E.κ v.t 0 j) := fun j hj ↦ by
    have e : ∀ i < 12, gOf σ8408 (c8389.envAt k g st.data) (160 + i) = 0#64 := fun i hi ↦ by
      unfold gOf
      rw [of_decide_eq_true (List.all_eq_true.mp sums_8408 i (List.mem_range.mpr hi))]
      rfl
    rw [acc_zero _ _ hj]
    unfold inG
    rw [show 100 + 3 * (20 + j) = 160 + 3 * j by omega, show 101 + 3 * (20 + j) = 160 + (3 * j + 1) by omega, show 102 + 3 * (20 + j) = 160 + (3 * j + 2) by omega, e _ (by omega), e _ (by omega), e _ (by omega)]
    rfl
  generalize gOf σ8408 (c8389.envAt k g st.data) = g0 at hA1 e55 e56 e57 es
  have hR1 := hA1.p.2
  have H : HypP c x E.κ v.t half st1.data.dmem g0 := by
    refine ⟨hsz, by omega, ⟨_, hR1.tabMem, rfl, ?_⟩, hR1.tab, ?_, e56⟩
    · show 192 * half ≤ 96 * (g0 39).toNat
      have := hR1.cap.1
      omega
    · rw [← hE.kap]
      show (⟨g0 124, g0 125, g0 126⟩ : ProverAsm.FieldE.F192) = ⟨E.gS 124, E.gS 125, E.gS 126⟩
      rw [hR1.low 124 (by unfold stab; decide), hR1.low 125 (by unfold stab; decide), hR1.low 126 (by unfold stab; decide)]
  refine (pair_loop hp he he.link H (half - 1) (p := 0) (by omega) (hA1.facts ⟨hR1.run, hR1.df, fun _ _ ↦ rfl, e55, es, SameOutside.refl _ _⟩)).mono fun st2 ⟨g2, hA2⟩ ↦ ?_
  have hP2 := hA2.p
  have hl2 : ∀ j, (stab j ∨ j = 39 ∨ j = 42 ∨ j = 54 ∨ j = 58) → j ≠ 18 → g2 j = g0 j := fun j hj h18 ↦ hP2.low j (by have := stab_lt hj; unfold kept; omega)
  refine ⟨x, g2, hA2.facts ⟨hR1.next hP2.run rfl hP2.df (hR1.run.saved he hR1.saved (D := fun _ ↦ False) (hP2.ch.mono fun _ h ↦ .inl h) fun _ h ↦ h.elim) hR1.sp hR1.pf ⟨rfl, rfl, rfl⟩
    (fun _ hb _ hq ↦ hR1.run.same_frame he hP2.ch hb hq) fun j hj ↦ hl2 j hj (by unfold stab at hj; omega), ?_, fun j hj ↦ ?_⟩⟩
  · exact (hP2.low 57 (by unfold kept; decide)).trans e57
  · rw [hP2.sums j hj, acc_half hsz]

/-! ## A scalar -/

/-- A ghost address of the frame, as a leaf leaves it in a register. -/
theorem TAt.ptr0 {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {S1 : SState} {st' : MachineState} (hA : TAt k c A P g st) (h0 : fr0 A = true)
    (hm : Match (A.envAt k g st.data) S1 st'.data) {r : Reg64} {o : Nat} (hs : S1.reg r = some (.ptr 0 (.ofNat o))) : reg st'.data r = c.l + BitVec.ofNat 64 o := by
  refine (hm.regs r _ hs).trans ?_
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
  rw [show (A.envAt k g st.data).base 0 = c.l from Env.base_eq (reg0 hA.fixed h0), BitVec.ofInt_natCast]

omit [Host] in
/-- An element from its three words. -/
theorem elem_words {d : DataMem} {p : BitVec 64} {y : LeanVM.Parameters.E} {w : Nat → BitVec 64} (hw : ∀ i < 3, WordAt d (p + BitVec.ofNat 64 (8 * i)) 8 (w i).toNat) (hy : ∀ i < 3, w i = limb (toF y) i) :
    ElemAt d p y := elemAt_iff.mpr fun i hi o ho ↦ by
  have := known_of (hw i hi) ho
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hy i hi] at this
  exact this

/-- **`add_scalar` of an element of the frame**, from a template with the frame alone. -/
theorem send_one {A B : Cut2} {cts : List Nat} {S1 : SState} {lim : List (Nat × Nat × Nat)} {o i : Nat} {y : LeanVM.Parameters.E} {x : Rx} {g : Nat → BitVec 64} (hp : Placed code k) (he : LEntry c)
    (hadd : AddScalarAt c.rt S) (hSi : addScalarStack S ≤ 32760) (hE : GS c E) (hw : run code jumpTargets cts A.i A.S = some [⟨[], S1, .call addScalarSym B.i⟩])
    (hA : TAt k c A (RS c E v x) g st) (h0 : fr0 A = true) (hrs : A.rs.length = 1) (hrt : (Host.addrOf (k + A.ret)).toBitVec = (Host.addrOf (k + B.i)).toBitVec) (hl : lim.all (fun q ↦ decide (q.1 = 0) && decide (q.2.2 ≤ 74480)) = true) (hwr : writesWithin S1 lim = true)
    (hrg : S1.reg .rsp = some (.ptr 0 8) ∧ S1.reg .rdi = some (.var 24) ∧ S1.reg .rsi = some (.ptr 0 (.ofNat o))) (ho : 16 ≤ o) (ho' : o + 24 ≤ 74480)
    (hx : ∀ st1 : MachineState, Match (A.envAt k g st.data) S1 st1.data → SameOutside st.data.dmem st1.data.dmem (InLim (A.envAt k g st.data) lim) → ElemAt st1.data.dmem (c.l + BitVec.ofNat 64 o) y)
    (hgr : v.sp.ground = none) (hlen : v.pf.length < 2 ^ 61) (hi : (i, some addScalarSym) ∈ callsIn layerCode 0 layerCode.length)
    (hb : backT [] [] A B S1 lim [(0, 16)] = true) : Goes k s0 (fun st' ↦ ∃ x', TAt k c B (RS c E (sendV v y) x') g st') st := by
  have hP := hA.p
  refine Goes.bind (Goes.of (hA.walk hp hw ⟨hrt, trivial⟩ (R := fun st1 ↦ Match (A.envAt k g st.data) S1 st1.data ∧ st1.pc = Kraken.label! addScalarSym ∧ retOf st1.data = Host.addrOf (k + B.i))
    ⟨fun st1 ⟨hm, _, h⟩ ↦ .done _ ⟨hm, h⟩, trivial⟩)) fun st1 ⟨hm, hpc, hret⟩ ↦ ?_
  obtain ⟨hR, hS⟩ := hP.leaf he hA hm h0 hl hwr
  have hrsp := hA.rsp8 h0 hm hrg.1
  have hdi : reg st1.data .rdi = c.ps := by
    refine (hm.regs .rdi _ hrg.2.1).trans ?_
    show g 24 = _
    rw [hP.low 24 (by unfold stab; decide), hE.ps]
  have hsi := TAt.ptr0 hA h0 hm hrg.2.2
  refine Goes.cpsStop (Stp := AllocAbort) (P := fun st2 ↦ ∃ σ2 pv2, st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧
      LRun c x.lines x.bl (observed x.sp y) (x.pf ++ y.toBytes) pv2 σ2 st2.data ∧
      LSt c.dc 16 (KeepBut c x.σ st1.data.dmem (InRegions (x.pv.block 1)) (InRange c.ps psSize)) [(0, 16)] st1.data σ2 st2.data)
    (fun R hab cont ↦ LRun.addScalar hadd hSi he hR.run hrsp hR.df hpc hdi hsi ho ho' (elemAt_bytes.mp (hx st1 hm hS)) (hP.sp ▸ hgr) (hP.pf ▸ hlen) hab
      fun st2 σ2 pv2 a1 a2 a3 a4 ↦ cont st2 ⟨σ2, pv2, a1, a2, a3, a4⟩)
    (fun s hs hr1 hr2 ↦ refused_sub hi (by decide +kernel) hr1 hpc hs hr2) ?_
  rintro st2 ⟨σ2, pv2, hpc2, hsv, hR2, hL⟩
  refine .done ⟨{ x with sp := observed x.sp y, pf := x.pf ++ y.toBytes, pv := pv2, σ := σ2 }, ?_⟩
  have h := hA.back he hm hL (dx := []) (P' := RS c E (sendV v y) { x with sp := observed x.sp y, pf := x.pf ++ y.toBytes, pv := pv2, σ := σ2 }) (B := B) (σ := []) (res := [])
    (fun r b n hr hb ↦ by rw [Cut.regions_get, show A.rs[r]? = none from List.getElem?_eq_none (by omega)] at hb; cases hb) hsv (hpc2.trans hret)
    (by rw [hL.rsp, hrsp, BitVec.add_assoc]; rfl) hb (by
      rw [gC_nil]
      exact hR.call he hR2 rfl (by show observed x.sp y = observed v.sp y; rw [hR.sp]) (by show x.pf ++ _ = v.pf ++ _; rw [hR.pf]) ⟨rfl, rfl, rfl⟩ hL (fun _ hq ↦ ps_stk he hR.run hq)
        fun _ hb _ hq ↦ hR.run.keepP he hb hq)
  rw [gC_nil] at h
  exact h

/-! ## The three coefficients -/

omit [Host] in
theorem calls_add : (9033, some addScalarSym) ∈ callsIn layerCode 0 layerCode.length ∧ (9036, some addScalarSym) ∈ callsIn layerCode 0 layerCode.length ∧
    (9039, some addScalarSym) ∈ callsIn layerCode 0 layerCode.length ∧ (9058, some duplexSym) ∈ callsIn layerCode 0 layerCode.length := by decide +kernel

omit [Host] in
theorem sum_words : (List.range 3).all (fun i ↦ ProverX64V3Clmul.Runtime.wroteAt 0 (11472 + 8 * i) 8 (.var (160 + i)) w9020.S0.mem && decide ((⟨0, 11520 + 8 * i, 8, .var (166 + i)⟩ : Write) ∈ c9034.words) &&
    decide ((⟨0, 11544 + 8 * i, 8, .var (169 + i)⟩ : Write) ∈ c9037.words)) = true := by decide +kernel

omit [Host] in
theorem regs_send : (w9020.S0.reg .rsp = some (.ptr 0 8) ∧ w9020.S0.reg .rdi = some (.var 24) ∧ w9020.S0.reg .rsi = some (.ptr 0 (.ofNat 11472))) ∧
    (w9034.S0.reg .rsp = some (.ptr 0 8) ∧ w9034.S0.reg .rdi = some (.var 24) ∧ w9034.S0.reg .rsi = some (.ptr 0 (.ofNat 11520))) ∧
    (w9037.S0.reg .rsp = some (.ptr 0 8) ∧ w9037.S0.reg .rdi = some (.var 24) ∧ w9037.S0.reg .rsi = some (.ptr 0 (.ofNat 11544))) := by decide +kernel

omit [Host] in
/-- The ghosts of a sum are its limbs. -/
theorem sum_limb {g : Nat → BitVec 64} {j : Nat} {y : LeanVM.Parameters.E} (h : inG g (20 + j) = toF y) : ∀ i < 3, g (160 + 3 * j + i) = limb (toF y) i := fun i hi ↦ by
  rw [← h]
  unfold limb inG
  interval_cases i
  · exact congrArg g (by omega)
  · exact congrArg g (by omega)
  · exact congrArg g (by omega)

/-- **The coefficients `0`, `2` and `3` are sent.** -/
theorem sends {co : Nat → LeanVM.Parameters.E} (hp : Placed code k) (he : LEntry c) (hadd : AddScalarAt c.rt S) (hSi : addScalarStack S ≤ 32760) (hE : GS c E) (hgr : v.sp.ground = none) (hlen : v.pf.length + 72 < 2 ^ 61)
    (hA : RAt k c E v c9020 (QSum half co) st) : Goes k s0 (RAt k c E (sendV (sendV (sendV v (co 0)) (co 2)) (co 3)) c9040 (QHalf half)) st := by
  obtain ⟨x, g, hA⟩ := hA
  obtain ⟨hP, h57, hco⟩ := hA.p
  have hwd := fun i (hi : i < 3) ↦ List.all_eq_true.mp sum_words i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwd
  have hlb : ∀ y : LeanVM.Parameters.E, y.toBytes.length = 24 := ProverAsm.Bus.X64.ProductsInto.E.toBytes_length
  refine Goes.bind (send_one (B := c9034) (lim := l9020) (y := co 0) hp he hadd hSi hE w9020 (hA.facts hP) (by decide) rfl rfl (by decide) (by decide +kernel) regs_send.1 (by decide) (by decide)
    (fun st1 hm _ ↦ elem_words (w := fun i ↦ g (160 + i)) (fun i hi ↦ ?_) (sum_limb (j := 0) (hco 0 (by decide)))) hgr (by omega) calls_add.1 b9034) ?_
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact TAt.wrote hm (reg0 hA.fixed (by decide)) (by omega) (hwd i hi).1.1
  rintro st1 ⟨x1, hA1⟩
  refine Goes.bind (send_one (B := c9037) (lim := lC) (y := co 2) hp he hadd hSi hE w9034 hA1 (by decide) rfl rfl (by decide) (by decide +kernel) regs_send.2.1 (by decide) (by decide)
    (fun st2 hm hs ↦ elem_words (w := fun i ↦ g (166 + i)) (fun i hi ↦ ?_) (sum_limb (j := 2) (hco 2 (by decide)))) ?_ ?_ calls_add.2.1 b9037) ?_
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hA1.word (by decide) hs (hwd i hi).1.2 (by omega) (by simp [lC]; omega)
  · exact (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans hgr
  · show (v.pf ++ _).length < _
    rw [List.length_append, hlb]; omega
  rintro st2 ⟨x2, hA2⟩
  refine (send_one (B := c9040) (lim := lC) (y := co 3) hp he hadd hSi hE w9037 hA2 (by decide) rfl rfl (by decide) (by decide +kernel) regs_send.2.2 (by decide) (by decide)
    (fun st3 hm hs ↦ elem_words (w := fun i ↦ g (169 + i)) (fun i hi ↦ ?_) (sum_limb (j := 3) (hco 3 (by decide)))) ?_ ?_ calls_add.2.2.1 b9040).mono ?_
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hA2.word (by decide) hs (hwd i hi).2 (by omega) (by simp [lC]; omega)
  · exact (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans hgr)
  · show ((v.pf ++ _) ++ _).length < _
    rw [List.length_append, List.length_append, hlb, hlb]; omega
  rintro st3 ⟨x3, hA3⟩
  exact ⟨x3, g, hA3.facts ⟨hA3.p, h57⟩⟩

/-! ## The challenge -/

omit [Host] in
theorem low_9040 : lowOk σ9040 [] [19] = true := by decide +kernel

omit [Host] in
theorem got_free : ∀ [Kraken.Labels], gotAddr "free" = (Kraken.Labels.label! "free@GOTPCREL").toBitVec ∧ gotAddr "malloc" = (Kraken.Labels.label! "malloc@GOTPCREL").toBitVec := ⟨rfl, rfl⟩

omit [Host] in
theorem draw_9040 : ProverX64V3Clmul.Runtime.wroteAt 1 0 8 (.lit 0) w9040.S0.mem = true ∧ w9040.S0.reg .rsp = some (.ptr 0 8) ∧ w9040.S0.reg .rdi = some (.ptr 0 (.ofNat 1776)) ∧
    w9040.S0.reg .rsi = some (.var 24) := by decide +kernel

/-- The transcript's first word and the GOT slot are known. -/
theorem draw_place (he : LEntry c) (hE : GS c E) (hgr : v.sp.ground = none) {x : Rx} {g : Nat → BitVec 64} (hA : TAt k c c9040 (fun g d ↦ RS c E v x g d ∧ QHalf half g) g st) :
    ∃ g1, TAt k c c9040W (RS c E v x) g1 st ∧ g1 24 = c.ps ∧ g1 19 = gotAddr "free" ∧ g1 57 = BitVec.ofNat 64 half := by
  obtain ⟨hP, h57⟩ := hA.p
  have g24 : g 24 = c.ps := (hP.low 24 (by unfold stab; decide)).trans hE.ps
  have hgr' : x.sp.ground = none := by rw [hP.sp]; exact hgr
  -- The transcript's first word and the GOT slot.
  have tag := ProverAsm.Transcript.X64Tier.FsAt.tag_zero hP.run.ps.1 hgr'
  have hps : Reg1 c.dc st.data (c.ps, 8) := by
    refine ⟨Nat.succ_pos 7, fun i hi ↦ by rw [tag i hi]; rfl, ?_, fun q hq hf ↦ hP.run.obj_ps he (.inl (frame_ret he hf)) (.inl ?_)⟩
    · have : c.ps.toNat + psSize ≤ 2 ^ 64 := hP.run.ps.2.2.2.2.2.2.1 _ (List.mem_cons_self ..)
      have h8 : 8 ≤ psSize := by decide
      show c.ps.toNat + 8 ≤ _
      omega
    · exact Nat.lt_of_lt_of_le (show (q - c.ps).toNat < 8 from hq) (by decide)
  have hrsp : rspOf st.data = c.l + BitVec.ofNat 64 16 := TAt.ptr0 hA (by decide) hA.m (r := .rsp) (o := 16) (by decide +kernel)
  obtain ⟨hgot, hgw⟩ := (hP.run.lst he hrsp hP.df).regGot (f := "free") (by decide)
  let E0 := c9040.envAt k g st.data
  have e19 : gOf σ9040 E0 19 = gotAddr "free" := rfl
  have vl : ∀ j, j ≠ 19 → gOf σ9040 E0 j = g j := fun j h ↦ gOf_ne fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact h
  have hf1 : Fixed (blank c) 74472 (gOf σ9040 E0) := hA.fixed.of_low fun j hj ↦ vl j (by omega)
  have hr1 : RegsAt c st.data c9040R (gOf σ9040 E0) := by
    refine RegsAt.of (rs := [(24, 8), (19, 8)]) (wr := [(24, 8)]) rfl (by decide) (by decide) (fun e he' ↦ ?_) fun e he' e' hee hne q hq hq' ↦ ?_
    · rcases List.mem_cons.mp he' with rfl | he'
      · show Reg1 c.dc st.data (gOf σ9040 E0 24, 8)
        rw [vl 24 (by decide), g24]; exact hps
      · rw [List.mem_singleton] at he'
        subst he'
        exact hgot
    · rw [List.mem_singleton] at he'
      subst he'
      rcases List.mem_cons.mp hee with rfl | hee
      · exact hne rfl
      · rw [List.mem_singleton] at hee
        subst hee
        have hq : InRange (gOf σ9040 E0 24) 8 q := hq
        rw [vl 24 (by decide), g24] at hq
        obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange (show InRange (gotAddr "free") 8 q from hq')
        exact (hP.run.got_off he (by decide) hi).2.2.1 (Nat.lt_of_lt_of_le hq (by decide))
  have hA1 : TAt k c c9040R (fun g' _ ↦ g' = gOf σ9040 E0) (gOf σ9040 E0) st :=
    hA.edge (B := c9040R) he hA.m hA.pc k9040 (hr1.fresh he hf1 (by decide)) (fun q hq ↦ by
      have hq : q ∈ [((.var 24 : Sym), 1, (0 : Int)), (.label "free@GOTPCREL", 2, 0)] := hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (BitVec.add_zero _).symm
      · rw [List.mem_singleton] at hq
        subst hq
        exact (BitVec.add_zero _).symm) (fun q hq ↦ absurd hq List.not_mem_nil) rfl
  generalize hg1 : gOf σ9040 E0 = g1 at hA1 e19 vl
  have hR1 : RS c E v x g1 st.data := hP.ghost fun j hj ↦ vl j (stab_lt hj).2.1
  have b1 : (c9040W.regions g1)[1]? = some (c.ps, 8) := by
    rw [Cut.regions_get]; show some (g1 24, 8) = _; rw [vl 24 (by decide), g24]
  have b2 : (c9040W.regions g1)[2]? = some (gotAddr "free", 8) := by
    rw [Cut.regions_get]; show some (g1 19, 8) = _; rw [e19]
  have hA2 : TAt k c c9040W (RS c E v x) g1 st := (TAt.know (A := c9040R) hA1 (ws := [⟨1, 0, 8, .lit 0⟩, ⟨2, 0, 8, .label "free"⟩]) fun w hw i hi ↦ by
    rcases List.mem_cons.mp hw with rfl | hw
    · rw [show (c9040R.envAt k g1 st.data).base 1 = c.ps from Env.base_eq b1]
      show st.data.dmem.get? (c.ps + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add, tag i hi]
      show some 0 = some (Sym.byteOf 0#64 i)
      simp [Sym.byteOf]
    · rw [List.mem_singleton] at hw
      subst hw
      rw [show (c9040R.envAt k g1 st.data).base 2 = gotAddr "free" from Env.base_eq b2]
      show st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact known_of hgw hi).facts hR1
  exact ⟨g1, hA2, (vl 24 (by decide)).trans g24, e19, (vl 57 (by decide)).trans h57⟩

/-- **What `duplex` leaves.** -/
@[expose] def Drawn (c : LCall) (x : Rx) (st1 st2 : MachineState) : Prop :=
  st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ LRun c x.lines x.bl (sampled x.sp).2 x.pf x.pv x.σ st2.data ∧
      LSt c.dc 16 (KeepBut c x.σ st1.data.dmem (InRegions (x.pv.block 1)) (InRange c.ps psSize)) [(0, 16), (1776, 1776 + 24)] st1.data x.σ st2.data ∧
      BytesAt st2.data.dmem (c.l + BitVec.ofNat 64 1776) (sampled x.sp).1.toBytes

/-- The word that the leaf writes past the frame is the word that was there. -/
theorem draw_same {x : Rx} {g : Nat → BitVec 64} (hgr : v.sp.ground = none) (hA2 : TAt k c c9040W (RS c E v x) g st) (g24 : g 24 = c.ps) {st1 : MachineState}
    (hm : Match (c9040W.envAt k g st.data) w9040.S0 st1.data) : SameOutside st.data.dmem st1.data.dmem (InRange c.l 74480) := by
  have hP := hA2.p
  have tag := ProverAsm.Transcript.X64Tier.FsAt.tag_zero hP.run.ps.1 (by rw [hP.sp]; exact hgr)
  have b1 : (c9040W.regions g)[1]? = some (c.ps, 8) := by
    rw [Cut.regions_get]; show some (g 24, 8) = _; rw [g24]
  intro q hq
  by_cases hin : InLim (c9040W.envAt k g st.data) l9040 q
  · obtain ⟨w, hw, b, sz, hb, q1, q2⟩ := hin
    have hb : (c9040W.regions g)[w.1]? = some (b, sz) := hb
    simp only [l9040, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · rw [reg0 hA2.fixed (by decide)] at hb
      cases hb
      exact absurd (show InRange c.l 74480 q by unfold InRange; bv_omega) hq
    · rw [b1] at hb
      cases hb
      have hq' : InRange c.ps 8 q := by unfold InRange; bv_omega
      obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq'
      have := known_of (w := 0#64) (show WordAt st1.data.dmem c.ps 8 (0#64 : BitVec 64).toNat from BitVec.add_zero c.ps ▸ TAt.wrote hm b1 (by decide) draw_9040.1) hi
      rw [this, tag i hi]
      simp [Sym.byteOf]
  · exact hm.sameOutside_within hA2.wf (lim := l9040) (by decide +kernel) q hin

/-- **The call of `duplex`.** -/
theorem draw_call (hp : Placed code k) (he : LEntry c) (hdup : DuplexSpec) (hgr : v.sp.ground = none) {x : Rx} {g : Nat → BitVec 64} (hA2 : TAt k c c9040W (RS c E v x) g st) (g24 : g 24 = c.ps) :
    Goes k s0 (fun st2 ↦ ∃ st1 : MachineState, Match (c9040W.envAt k g st.data) w9040.S0 st1.data ∧ retOf st1.data = Host.addrOf (k + 9059) ∧ RS c E v x g st1.data ∧ Drawn c x st1 st2) st := by
  have hR1 := hA2.p
  have hgr' : x.sp.ground = none := by rw [hR1.sp]; exact hgr
  refine Goes.bind (Goes.of (hA2.walk hp w9040 ⟨rfl, trivial⟩ (R := fun st1 ↦ Match (c9040W.envAt k g st.data) w9040.S0 st1.data ∧ st1.pc = Kraken.label! duplexSym ∧ retOf st1.data = Host.addrOf (k + 9059))
    ⟨fun st1 ⟨hm, _, h⟩ ↦ .done _ ⟨hm, h⟩, trivial⟩)) fun st1 ⟨hm, hpc, hret⟩ ↦ ?_
  have hS := draw_same hgr hA2 g24 hm
  have hR2 : RS c E v x g st1.data := hR1.frame he (hm.kept_ro hA2.wf) hS (hm.df.trans hR1.df)
  have hrsp1 := hA2.rsp8 (by decide) hm draw_9040.2.1
  have hdi := TAt.ptr0 hA2 (by decide) hm draw_9040.2.2.1
  have hsi : reg st1.data .rsi = c.ps := by
    refine (hm.regs .rsi _ draw_9040.2.2.2).trans ?_
    show g 24 = _
    rw [g24]
  refine Goes.cps (P := fun st2 ↦ st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧ LRun c x.lines x.bl (sampled x.sp).2 x.pf x.pv x.σ st2.data ∧
      LSt c.dc 16 (KeepBut c x.σ st1.data.dmem (InRegions (x.pv.block 1)) (InRange c.ps psSize)) [(0, 16), (1776, 1776 + 24)] st1.data x.σ st2.data ∧
      BytesAt st2.data.dmem (c.l + BitVec.ofNat 64 1776) (sampled x.sp).1.toBytes)
    (fun R cont ↦ LRun.duplex hdup he hR2.run hrsp1 hR2.df hpc hdi hsi (by decide) (by decide) hgr' fun st2 a1 a2 a3 a4 a5 ↦ cont st2 ⟨a1, a2, a3, a4, a5⟩) fun st2 h ↦ .done ⟨st1, hm, hret, hR2, h⟩

/-- **The challenge is drawn.** -/
theorem draw (hp : Placed code k) (he : LEntry c) (hdup : DuplexSpec) (hE : GS c E) (hgr : v.sp.ground = none) (hA : RAt k c E v c9040 (QHalf half) st) :
    Goes k s0 (RAt k c E (drawV v) c9059L (QChal half (sampled v.sp).1)) st := by
  obtain ⟨x, g, hA⟩ := hA
  have hP := hA.p.1
  obtain ⟨g1, hA2, g24, e19, h57⟩ := draw_place he hE hgr hA
  refine (draw_call hp he hdup hgr hA2 g24).bind fun st2 ⟨st1, hm, hret, hR2, hpc2, hsv, hR3, hL, hby⟩ ↦ ?_
  have hrsp1 := hA2.rsp8 (by decide) hm draw_9040.2.1
  have b1 : (c9040W.regions g1)[1]? = some (c.ps, 8) := by
    rw [Cut.regions_get]; show some (g1 24, 8) = _; rw [g24]
  have b2 : (c9040W.regions g1)[2]? = some (gotAddr "free", 8) := by
    rw [Cut.regions_get]; show some (g1 19, 8) = _; rw [e19]
  have tag2 := ProverAsm.Transcript.X64Tier.FsAt.tag_zero hR3.ps.1 (ProverAsm.Transcript.X64Tier.sampled_ground _)
  let x2 : Rx := { x with sp := (sampled x.sp).2 }
  have hA3 : TAt k c c9059 (fun g' d ↦ g' = g1 ∧ RS c E (drawV v) x2 g' d) g1 st2 := by
    have h := hA2.back he hm hL (dx := [(1, 0, 8)]) (P' := fun g' d ↦ g' = g1 ∧ RS c E (drawV v) x2 g' d) (B := c9059) (σ := []) (res := [])
      (fun r b n hr hb i hi ↦ by
        match r, hr with
        | 1, _ =>
          rw [b1] at hb
          cases hb
          exact .inr ⟨List.mem_singleton_self _, by rw [tag2 i hi]; rfl⟩
        | 2, _ =>
          rw [b2] at hb
          cases hb
          have hg := hR2.run.got_off he (l := "free") (by decide) hi
          refine .inl ⟨⟨?_, fun ho ↦ ?_, fun hs ↦ hg.1 (he.stk_ret hs)⟩, fun ⟨b', hb', hq'⟩ ↦ hg.2.2.2 b' (hR2.run.psLive b' (List.mem_append_left _ (List.mem_append_left _ hb'))) hq', hg.2.2.1⟩
          · exact ((hR2.run.lst he hrsp1 hR2.df).regGot (f := "free") (by decide)).1.2.1 i hi
          · exact ((hR2.run.lst he hrsp1 hR2.df).rt.2.2.1 "free" (by decide)).2.2 i hi ho
        | r + 3, _ =>
          rw [Cut.regions_get, show c9040W.rs[r + 3]? = none from List.getElem?_eq_none (Nat.le_add_left 3 r)] at hb
          cases hb) hsv (hpc2.trans hret)
      (by rw [hL.rsp, hrsp1, BitVec.add_assoc]; rfl) b9059 (by
        rw [gC_nil]
        exact ⟨rfl, hR2.call he hR3 rfl (by show (sampled x.sp).2 = (sampled v.sp).2; rw [hP.sp]) hP.pf ⟨rfl, rfl, rfl⟩ hL (fun _ hq ↦ ps_stk he hR2.run hq) fun _ hb _ hq ↦ hR2.run.keepP he hb hq⟩)
    rw [gC_nil] at h
    exact h
  obtain ⟨g3, hA4, hg3⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) chalW (hA3.facts (P' := fun _ _ ↦ True) trivial) k9059.1 fun _ _ ↦ trivial
  have hA4 : TAt k c c9059L (fun _ _ ↦ True) g3 st2 := hA4
  have l3 : ∀ j, j < 127 → g3 j = g1 j := fun j hj ↦ hg3 j fun w hw ↦ by
    simp only [chalW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp only <;> omega
  refine .done ⟨x2, g3, hA4.facts ⟨hA3.p.2.ghost fun j hj ↦ l3 j (by have := stab_lt hj; omega), ?_, ?_⟩⟩
  · rw [l3 57 (by decide)]; exact h57
  · refine elem_ghost (d := st2.data.dmem) (p := c.l + BitVec.ofNat 64 1776) (elemAt_bytes.mpr (hP.sp ▸ hby)) fun i hi o ho ↦ ?_
    have hm4 : (⟨0, 1776 + 8 * i, 8, .var (100 + 3 * 9 + i)⟩ : Write) ∈ c9059L.words := by
      have : ∀ i < 3, (⟨0, 1776 + 8 * i, 8, .var (100 + 3 * 9 + i)⟩ : Write) ∈ c9059L.words := by decide +kernel
      exact this i hi
    have := hA4.m.known _ hm4 o ho
    rw [show (c9059L.envAt k g3 st2.data).base 0 = c.l from Env.base_eq (reg0 hA4.fixed (by decide))] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 1776 + (8 * i + o) = 1776 + 8 * i + o by omega]
    exact this

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round.pairs
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round.sends
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round.draw
