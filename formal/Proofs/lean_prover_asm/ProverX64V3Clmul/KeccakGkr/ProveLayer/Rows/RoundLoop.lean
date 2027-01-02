module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundFold
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Model
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.RoundWalks

/-!
# The position rounds of `prove_layer`: the loop (x86-64)

- `next_round`: the old tables are freed, and the run is at the next round's head or after the last round;
- `round`: a whole round;
- `rounds`: from the first round's head to 9317, with one entry left of the tables and the model's transcript.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr DuplexSpec addScalarStack)
open ProverAsm.Statement.Transcript (observed sampled)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (inRange_of_lt eq_add_of_inRange drive)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Model.KeccakGkr.Layer
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code)
open Fold (c9302)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr

open ProverAsm.Bus.X64.Sort (ev_add ev_eq)

set_option Elab.async false

@[expose] public section

/-- After a round: the next one's head, or the end of the rounds. -/
def Next [Host] (k : Nat) (c : LCall) (E : RK) (v : RV) (st : MachineState) : Prop := (v.n ≠ 11 ∧ RAt k c E v c8373 (QHead v) st) ∨ (v.n = 11 ∧ RAt k c E v c9317 (QHead v) st)

/-- The model's state after a round's message. -/
def sentV (κ : E) (v : RV) : RV := sendV (sendV (sendV (padV v) (coef κ (localPad v.t) 0)) (coef κ (localPad v.t) 2)) (coef κ (localPad v.t) 3)

/-- **The model's state after a round.** -/
def stepV (κ : E) (v : RV) : RV := foldV (chalV (drawV (sentV κ v)) (sampled (sentV κ v).sp).1) (sampled (sentV κ v).sp).1

/-- The tables' length before round `n`. -/
def lenAt : Nat → Nat
  | 0 => 1600
  | n + 1 => (lenAt n + 1) / 2

/-- **The model at a round's head**: the sizes, the transcript so far, and what is left of the layer's script, which gives `W`. -/
structure ModAt (s : E) (point : List E) (L : Nat) (W : Option (KeccakClaim × Sponge × List UInt8)) (v : RV) : Prop where
  size : v.t.size = lenAt v.n
  cs : v.cs.length = v.n
  le : v.n ≤ 11
  ground : v.sp.ground = none
  len : v.pf.length = L + 72 * v.n
  model : drive (restAt s point v.n v.t v.cs) v.sp v.pf = W

end

public section

theorem lenAt_ok : ∀ n < 12, 0 < lenAt n ∧ lenAt n ≤ 1600 := by decide

theorem pad_size (t : Array LocalEntry) : (localPad t).size = 2 * ((t.size + 1) / 2) := by
  unfold localPad
  split
  · rw [Array.size_push]; omega
  · omega

theorem pad_even {t : Array LocalEntry} (h : ¬t.size % 2 = 1) : localPad t = t := by
  unfold localPad
  exact ite_eq_right h

theorem fold_pad (t : Array LocalEntry) (b : E) : localFold (localPad t) b = localFold t b := by
  have h : localPad (localPad t) = localPad t := pad_even (by have := pad_size t; omega)
  unfold localFold
  rw [h]

/-- **The model's round.** -/
theorem ModAt.step {s : E} {point : List E} {L : Nat} {W : Option (KeccakClaim × Sponge × List UInt8)} {v : RV} (h : ModAt s point L W v) (hn : v.n ≠ 11) :
    ModAt s point L W (stepV (sumE (muAt s)) v) := by
  have hl : ∀ y : E, y.toBytes.length = 24 := ProverAsm.Bus.X64.ProductsInto.E.toBytes_length
  have hlt : v.n < 11 := lt_of_le_of_ne h.le hn
  refine ⟨?_, ?_, hlt, ProverAsm.Transcript.X64Tier.sampled_ground _, ?_, ?_⟩
  · show (localFold (localPad v.t) _).size = lenAt (v.n + 1)
    have hp := pad_size v.t
    by_cases h0 : (v.t.size + 1) / 2 = 0
    · have := (lenAt_ok v.n (by omega)).1; have := h.size; omega
    · rw [(fold_get (half := (v.t.size + 1) / 2) hp (Nat.pos_of_ne_zero h0)).1, h.size]; rfl
  · show (v.cs ++ [_]).length = v.n + 1
    rw [List.length_append, h.cs]; rfl
  · show (((v.pf ++ _) ++ _) ++ _).length = L + 72 * (v.n + 1)
    rw [List.length_append, List.length_append, List.length_append, hl, hl, hl, h.len]; omega
  · have hr := drive_round (s := s) (point := point) (cs := v.cs) (sp := v.sp) (pf := v.pf) hlt (c0 := coef _ (localPad v.t) 0) (c2 := coef _ (localPad v.t) 2) (c3 := coef _ (localPad v.t) 3) rfl rfl rfl
    rw [h.model] at hr
    refine Eq.trans ?_ hr.symm
    have ht : (stepV (sumE (muAt s)) v).t = localFold v.t (sent3 v.sp (coef (sumE (muAt s)) (localPad v.t) 0) (coef (sumE (muAt s)) (localPad v.t) 2) (coef (sumE (muAt s)) (localPad v.t) 3)).1 := fold_pad _ _
    rw [ht]
    congr 1

variable [Host] {k S Sg Sa : Nat} {c : LCall} {E : RK} {v : RV} {s0 st : MachineState} {half : Nat}

omit [Host] in
theorem words_9302 : w9302.S1.reg .rsp = some (.ptr 0 8) ∧ w9302.S1.reg .rdi = some (.var 54) := by decide +kernel

/-- **The old tables are freed.** -/
theorem next_round (hp : Placed code k) (he : LEntry c) (hfree : FreeSpec c.rt S) (hSi : S ≤ 32760) (hsz : v.t.size = half) (hn : v.n ≤ 11) {g : Nat → BitVec 64}
    (hA : TAt k c c9302 (Folded c E v half) g st) : Goes k s0 (Next k c E v) st := by
  obtain ⟨h57, h39, x, hP, hbl, hrun⟩ := hA.p
  have hrsp : rspOf st.data = c.l + BitVec.ofNat 64 16 := TAt.ptr0 hA (by decide) hA.m (r := .rsp) (o := 16) (by decide +kernel)
  obtain ⟨hgot, hgw⟩ := (hP.run.lst he hrsp hP.df).regGot (f := "free") (by decide)
  let E0 := c9302.envAt k g st.data
  have e19 : gOf σ9040 E0 19 = gotAddr "free" := rfl
  have vl : ∀ j, j ≠ 19 → gOf σ9040 E0 j = g j := fun j h ↦ gOf_ne fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact h
  have hf1 : Fixed (blank c) 74472 (gOf σ9040 E0) := hA.fixed.of_low fun j hj ↦ vl j (by omega)
  have hr1 : RegsAt c st.data c9302R (gOf σ9040 E0) := RegsAt.ro (rs := [(19, 8)]) rfl (by decide) fun e he' ↦ by
    rw [List.mem_singleton] at he'
    subst he'
    exact hgot
  have hA1 : TAt k c c9302R (fun g' _ ↦ g' = gOf σ9040 E0) (gOf σ9040 E0) st :=
    hA.edge (B := c9302R) he hA.m hA.pc k9302 (hr1.fresh he hf1 (by decide)) (fun q hq ↦ by
      have hq : q ∈ [_] := hq
      rw [List.mem_singleton] at hq
      subst hq
      exact (BitVec.add_zero _).symm) (fun q hq ↦ absurd hq List.not_mem_nil) rfl
  generalize hg1 : gOf σ9040 E0 = g1 at hA1 e19 vl
  have b1 : (c9302W.regions g1)[1]? = some (gotAddr "free", 8) := by
    rw [Cut.regions_get]; show some (g1 19, 8) = _; rw [e19]
  have hA2 : TAt k c c9302W (fun _ _ ↦ True) g1 st := (TAt.know (A := c9302R) hA1 (ws := [⟨1, 0, 8, .label "free"⟩]) fun w hw i hi ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    rw [show (c9302R.envAt k g1 st.data).base 1 = gotAddr "free" from Env.base_eq b1]
    show st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 (0 + i)) = _
    rw [Nat.zero_add]
    exact known_of hgw hi).facts trivial
  have hcap : (SBool.cmp .eq .W64 (.var 39) (.lit 0)).eval (c9302W.envAt k g1 st.data) = false := by
    rw [ev_eq]
    refine decide_eq_false fun e ↦ h39 ?_
    have e : g1 39 = 0#64 := e
    rw [← vl 39 (by decide), e]
    rfl
  refine Goes.bind (Goes.of (hA2.walk hp w9302 ⟨trivial, trivial, rfl, trivial⟩ (R := fun st1 ↦ Match (c9302W.envAt k g1 st.data) w9302.S1 st1.data ∧ st1.pc = Kraken.label! "free" ∧ retOf st1.data = Host.addrOf (k + 9316))
    ⟨fun st1 ⟨_, hc, _⟩ ↦ absurd (hcap.symm.trans hc.2.1) (by decide), fun st1 ⟨_, hc, _⟩ ↦ absurd (hcap.symm.trans hc.2.1) (by decide), fun st1 ⟨hm, _, h⟩ ↦ .done _ ⟨hm, h⟩, trivial⟩)) fun st1 ⟨hm, hpc, hret⟩ ↦ ?_
  obtain ⟨hrun1, hS, hk, hdf⟩ := hA2.leaf he (sp' := x.sp) (pf' := x.pf) (pv := x.pv) (σc := x.σ) (lines := x.lines) hrun hm (by decide) (lim := lC) (by decide) (by decide +kernel)
    fun q ⟨w, hw, _⟩ ↦ by rw [show lC.filter (·.1 != 0) = [] by decide] at hw; cases hw
  have hF : SameOutside st.data.dmem st1.data.dmem (InRange c.l 74480) := hS.mono fun q ⟨w, hw, b, sz, hb, q1, q2⟩ ↦ by
    have hb : (c9302W.regions g1)[w.1]? = some (b, sz) := hb
    rw [show lC = [(0, 8, 16)] from rfl, List.mem_singleton] at hw
    subst hw
    rw [reg0 hA2.fixed (by decide)] at hb
    cases hb
    unfold InRange; bv_omega
  have hR1 := hP.frame he hk hF (hdf.trans hP.df)
  have hrsp1 := hA2.rsp8 (by decide) hm words_9302.1
  have hdi : reg st1.data .rdi = (tabB g).1 := (hm.regs .rdi _ words_9302.2).trans (vl 54 (by decide))
  have hpw := hrun1.blApart
  have hnd : tabB g ∉ (g 60, 96 * half) :: (g 41, 264) :: E.K := fun hin ↦ by
    have hpos := (hrun1.blocks (tabB g) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.1
    rcases List.mem_cons.mp hin with e | hin
    · have := (List.pairwise_cons.mp hpw).1 (tabB g) (List.mem_cons_self ..)
      rw [← e] at this
      unfold Apart at this; omega
    · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ hin
      unfold Apart at this; omega
  refine Goes.cps (P := fun st2 ↦ ∃ σ2, st2.pc = retOf st1.data ∧ (∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r) ∧
      LRun c x.lines ((g 60, 96 * half) :: (g 41, 264) :: E.K) x.sp x.pf x.pv σ2 st2.data ∧
      LSt c.dc 16 (KeepBut c x.σ st1.data.dmem (InRange (tabB g).1 (tabB g).2) fun _ ↦ False) [(0, 16)] st1.data σ2 st2.data)
    (fun R cont ↦ hrun1.free hfree hSi he hrsp1 hR1.df hpc hdi (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ((List.sublist_cons_self ..).cons_cons _) hnd
      fun st2 σ2 a1 a2 a3 a4 ↦ cont st2 ⟨σ2, a1, a2, a3, a4⟩) ?_
  rintro st2 ⟨σ2, hpc2, hsv, hR2, hL⟩
  let xb : Rx := { x with bl := (g 60, 96 * half) :: tabB g :: (g 41, 264) :: E.K }
  have htb : tabB g ∈ xb.bl := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  let x2 : Rx := { x with σ := σ2 }
  have hRS2 : RS c E v x2 (ren g) st2.data := hR1.next (x' := x2) (by rw [← hbl] at hR2; exact hR2) rfl hL.df
    (saved_keep he hR1.run hR1.saved (G := InRange (tabB g).1 (tabB g).2) (D := fun _ ↦ False) hL fun q hq ↦ (Rx.Run.block_ret (x := xb) he hrun1 htb (hq.resolve_right id))) hR1.sp hR1.pf ⟨rfl, rfl, rfl⟩
    (fun b hb q hq ↦ (hL.keep q ⟨hR1.run.keepB he hb hq, fun hq' ↦ Rx.Run.apart (x := xb) hrun1 (b := b) (b' := tabB g) (by
      rw [hbl] at hb
      exact (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self ..) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) htb (fun e ↦ hnd (by rw [← e, ← hbl]; exact hb)) hq hq', id⟩).1) fun _ _ ↦ rfl
  have hA3 : TAt k c c9316 (fun g' _ ↦ g' = g1) g1 st2 := by
    have h := hA2.back he hm hL (dx := []) (P' := fun g' _ ↦ g' = g1) (B := c9316) (σ := []) (res := [])
      (fun r b n hr hb i hi ↦ by
        match r, hr with
        | 1, _ =>
          rw [b1] at hb
          cases hb
          have hg := hrun1.got_off he (l := "free") (by decide) hi
          exact .inl ⟨⟨((hR1.run.lst he hrsp1 hR1.df).regGot (f := "free") (by decide)).1.2.1 i hi, ((hR1.run.lst he hrsp1 hR1.df).rt.2.2.1 "free" (by decide)).2.2 i hi, fun hs ↦ hg.1 (he.stk_ret hs)⟩,
            hg.2.2.2 _ (hrun1.blocks _ htb).1, id⟩
        | r + 2, _ =>
          rw [Cut.regions_get, show c9302W.rs[r + 2]? = none from List.getElem?_eq_none (Nat.le_add_left 2 r)] at hb
          cases hb) hsv (hpc2.trans hret)
      (by rw [hL.rsp, hrsp1, BitVec.add_assoc]; rfl) b9316 (by rw [gC_nil])
    rw [gC_nil] at h
    exact h
  -- To the next round.
  have hnum : ren g 58 = BitVec.ofNat 64 v.n := hRS2.rnd
  have hcond : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 58) (.lit 1)) (.lit 11)).eval (c9316.envAt k g1 st2.data) = decide (v.n = 11) := by
    refine nv_eq ?_ (nv_lit 11) (by omega) (by decide)
    rw [← hnum]
    refine (ev_add ..).trans ?_
    show g1 58 + 1#64 = _
    rw [vl 58 (by decide)]
    rfl
  have key : ∀ {st3 : MachineState}, Match (c9316.envAt k g1 st2.data) w9316.S0 st3.data → RS c E v x2 (gOf σ8373 (c9316.envAt k g1 st2.data)) st3.data ∧ QHead v (gOf σ8373 (c9316.envAt k g1 st2.data)) := fun {st3} hm3 ↦ by
    obtain ⟨-, hS3, hk3, hdf3⟩ := hA3.leaf he hRS2.run hm3 (by decide) (lim := l9316) (by decide) (by decide +kernel)
      fun q ⟨w, hw, _⟩ ↦ by rw [show l9316.filter (·.1 != 0) = [] by decide] at hw; cases hw
    have hF3 : SameOutside st2.data.dmem st3.data.dmem (InRange c.l 74480) := hS3.mono fun q ⟨w, hw, b, sz, hb, q1, q2⟩ ↦ by
      have hb : (c9316.regions g1)[w.1]? = some (b, sz) := hb
      rw [show l9316 = [(0, 1264, 1288)] from rfl, List.mem_singleton] at hw
      subst hw
      rw [reg0 hA3.fixed (by decide)] at hb
      cases hb
      unfold InRange; bv_omega
    have e57 : g1 57 = BitVec.ofNat 64 v.t.size := by rw [vl 57 (by decide), h57, hsz]
    refine ⟨(hRS2.frame he hk3 hF3 (hdf3.trans hRS2.df)).ghost fun j hj ↦ ?_, e57, e57⟩
    by_cases h54 : j = 54
    · subst h54; exact vl 60 (by decide)
    by_cases h39 : j = 39
    · subst h39; exact vl 57 (by decide)
    by_cases h58 : j = 58
    · subst h58
      refine (ev_add ..).trans ?_
      show g1 58 + 1#64 = _
      rw [vl 58 (by decide)]
      rfl
    have hs := stab_lt hj
    rw [(gOf_low (d' := st2.data) low_9059.2.2.2 hs.1 (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).1, vl j hs.2.1]
    unfold ren
    rw [ite_eq_right h54, ite_eq_right h39, ite_eq_right h58]
  refine Goes.of (hA3.walk hp w9316 ⟨trivial, trivial, trivial⟩ ⟨fun st3 ⟨hm3, hc, hpc3⟩ ↦ .done _ ?_, fun st3 ⟨hm3, hc, hpc3⟩ ↦ .done _ ?_, trivial⟩)
  · exact .inr ⟨of_decide_eq_true (hcond.symm.trans hc.1), x2, _, hA3.edge (B := c9317) he hm3 hpc3 k9317 (fresh2_none (Nat.le_refl _)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (key hm3)⟩
  · exact .inl ⟨of_decide_eq_false (hcond.symm.trans hc.1), x2, _, hA3.edge (B := c8373) he hm3 hpc3 k8373 (fresh2_none (Nat.le_refl _)) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (key hm3)⟩

/-- **The callees of a round**, by their contracts. -/
structure Callees (c : LCall) (S Sg Sa : Nat) : Prop where
  mal : MallocSpec c.rt S
  free : FreeSpec c.rt S
  hS : S ≤ 32760
  grow : GrowOneAbortFor growSym 96 8 c.rt Sg
  hSg : Sg ≤ 32760
  add : AddScalarAt c.rt Sa
  hSa : addScalarStack Sa ≤ 32760
  dup : DuplexSpec

/-- **A whole round.** -/
theorem round (hp : Placed code k) (he : LEntry c) (hC : Callees c S Sg Sa) (hE : GS c E) (hsz : v.t.size = lenAt v.n) (hcs : v.cs.length = v.n) (hn : v.n < 11) (hgr : v.sp.ground = none)
    (hlen : v.pf.length + 72 < 2 ^ 61) (hA : RAt k c E v c8373 (QHead v) st) : Goes k s0 (Next k c E (stepV E.κ v)) st := by
  have hok := lenAt_ok v.n (by omega)
  rw [← hsz] at hok
  have hps := pad_size v.t
  have h1 : 0 < (v.t.size + 1) / 2 := by omega
  have h2 : (v.t.size + 1) / 2 ≤ 2000 := by omega
  have hg3 : (sentV E.κ v).sp.ground = none :=
    (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans hgr))
  refine (head_pad hp he hC.grow hC.hSg hok.1 hok.2 hA).bind fun st hA ↦ ?_
  refine (pairs hp he hE (v := padV v) hps h1 h2 hA).bind fun st hA ↦ ?_
  refine (sends hp he hC.add hC.hSa hE (v := padV v) hgr hlen hA).bind fun st hA ↦ ?_
  refine (draw hp he hC.dup hE hg3 hA).bind fun st hA ↦ ?_
  refine (ask hp he hC.mal hC.hS hE h1 h2 (by show v.cs.length < 11; omega) hA).bind fun st ⟨x, g, hA, hans⟩ ↦ ?_
  refine (fold hp he (v := chalV (drawV (sentV E.κ v)) _) hps h1 h2 hA hans).bind fun st ⟨g, hA⟩ ↦ ?_
  exact next_round hp he hC.free hC.hS (fold_get hps h1).1 (by show v.n + 1 ≤ 11; omega) hA

/-- **All the rounds**: after the last one, one entry of the tables is left. The conditions are not shown together: no example state meets them all here. -/
theorem rounds (hp : Placed code k) (he : LEntry c) (hC : Callees c S Sg Sa) (hE : GS c E) {s : LeanVM.Parameters.E} {point : List LeanVM.Parameters.E} {L : Nat} {W : Option (KeccakClaim × Sponge × List UInt8)}
    (hκ : E.κ = sumE (muAt s)) (hL : L < 2 ^ 60) :
    ∀ m {v : RV} {st : MachineState}, v.n + m = 11 → ModAt s point L W v → Next k c E v st → Goes k s0 (fun st' ↦ ∃ v', v'.n = 11 ∧ ModAt s point L W v' ∧ RAt k c E v' c9317 (QHead v') st') st
  | 0, v, st, hm, hM, hA => .done (hA.elim (fun h ↦ absurd (by omega) h.1) fun h ↦ ⟨v, h.1, hM, h.2⟩)
  | m + 1, v, st, hm, hM, hA => hA.elim (fun h ↦ (round hp he hC hE hM.size hM.cs (by omega) hM.ground (by rw [hM.len]; omega) h.2).bind fun st' h' ↦
      rounds hp he hC hE hκ hL m (by show v.n + 1 + m = 11; omega) (hκ ▸ hM.step h.1) h') fun h ↦ absurd h.1 (by omega)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round.next_round
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round.rounds
