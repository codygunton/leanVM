module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Obj
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Sent
public import ProverAsm.Model.KeccakGkr.Layer.Final
import all ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.StartWalks

/-!
# The position tables of `prove_layer`: the start of the rounds (x86-64)

- `start`: from directive 8263 to the first round's head (8373): the tables `tab0` of the weights and the row, the empty buffer of the challenges, or an allocation was refused;
- `row_in`: `RowCut` gives what the start needs;
- `to_end`: from `RowCut` to the end of the eleven rounds (9317).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (InRegions Region VecHdr)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive claimBlocks vecBlock inRange_of_lt eq_add_of_inRange)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Model.KeccakGkr.Layer
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer (code)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode lf LayerArgs)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round (RK RV RS GS RAt QHead c8373 c9317 tabB ModAt Callees)
open Pair (keepO)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

@[expose] public section

/-- The ghosts that the start keeps to the rounds. -/
def low1 (j : Nat) : Prop := low0 j ∧ j ≠ 30 ∧ j ≠ 39 ∧ j ≠ 40 ∧ j ≠ 41 ∧ j ≠ 42

/-- The kept words' ghosts in the rounds: the words of the frame at 8263. -/
def KeptG (c : LCall) (d0 : DataMem) (g : Nat → BitVec 64) : Prop :=
  ∀ i < 33, i ≠ 10 → i ≠ 19 → i ≠ 20 → i ≠ 21 → i ≠ 22 → g (20 + i) = word d0 (c.l + BitVec.ofNat 64 (keepO.getD i 0 + 16))

/-- The model's state before the first round. -/
def v0 (w row : Nat → E) (sp : Sponge) (pf : List UInt8) : RV := ⟨0, [], tab0 w row, sp, pf⟩

/-- The ghosts at the first round's head. -/
structure QS (gA : Nat → BitVec 64) (p q : BitVec 64) (g : Nat → BitVec 64) : Prop where
  low : ∀ j, low1 j → g j = gA j
  g39 : g 39 = 1600#64
  g40 : g 40 = 11#64
  g41 : g 41 = q
  g42 : g 42 = 0#64
  g54 : g 54 = p
  g58 : g 58 = 0#64
  g61 : g 61 = 1600#64

end

public section

theorem call_8265 : (8265, some "malloc@GOTPCREL") ∈ callsIn layerCode 0 layerCode.length := by decide +kernel
theorem call_8354 : (8354, some "malloc@GOTPCREL") ∈ callsIn layerCode 0 layerCode.length := by decide +kernel
theorem rdi_8263 : w8263.S0.reg .rdi = some (.lit 153600) := by decide +kernel
theorem rdi_8352 : w8352.S0.reg .rdi = some (.lit 264) := by decide +kernel
theorem ref_8266 : w8266.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem ref_8355 : w8355.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem size_tab0 (w row : Nat → E) : (tab0 w row).size = 1600 := Array.size_ofFn

theorem get_tab0 (w row : Nat → E) {i : Nat} (hi : i < 1600) : (tab0 w row).getD i zeroEntry = ent w row i := by
  have hi' : i < keccakBits := hi
  rw [tab0, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hi', Option.getD_some]
  rfl

attribute [local irreducible] tab0

variable [Host] {k S : Nat} {c : LCall} {x : Rx} {w row : Nat → LeanVM.Parameters.E} {κ : LeanVM.Parameters.E} {rp wp : BitVec 64} {s0 st : MachineState}

/-- **From 8263 to the first round's head.** -/
theorem start (hp : Placed code k) (he : LEntry c) (hmal : MallocSpec c.rt S) (hSi : Fits c S) (h : RowIn c x w row κ rp wp st.data) (hpc : st.pc = Host.addrOf (k + 8263)) :
    Goes k s0 (fun st' ↦ ∃ gS, GS c ⟨x.bl, st.data.dmem, gS, κ⟩ ∧ KeptG c st.data.dmem gS ∧
      RAt k c ⟨x.bl, st.data.dmem, gS, κ⟩ (v0 w row x.sp x.pf) c8373 (QHead (v0 w row x.sp x.pf)) st') st := by
  generalize hd0 : st.data.dmem = d0
  have hA := enter (k := k) he h hpc
  rw [hd0] at hA
  generalize hgA : g0 c κ wp d0 = gA at hA
  have hA : Pl k c c8263 x [] (Same x.bl d0) (fun g ↦ ∀ j, low0 j → g j = gA j) gA st := hA.facts ⟨hA.p.1, fun _ _ ↦ rfl⟩
  -- The tables' block.
  refine (stepMalloc (n := 153600) (r := 60) hp he hmal hSi hA o8263 w8263 rfl rdi_8263 (by decide) fun g' hg j hj ↦ (hg j (by unfold low0 at hj; omega) (by unfold low0 at hj; omega)).trans (hA.p.2 j hj)).bind
    fun s1 ⟨x1, g1, A1, ⟨y1, y2, _⟩, _, hans⟩ ↦ ?_
  have hlow1 := A1.p.2
  refine (stepTest (r := 60) (i := 8265) (B := c8277) (Q' := fun g ↦ g1 60 ≠ 0 ∧ QI gA (g1 60) 0 g) hp he A1 w8266 call_8265 rfl rfl ref_8266 (by decide) k8277 (hans.imp (fun h ↦ ⟨h.1, h.2.1⟩) And.left) fun hne ↦ ⟨hne, ?_⟩).bind fun s2 A2 ↦ ?_
  · have vl : ∀ j, j ≠ 55 → j ≠ 56 → gOf σ8277 (c8266.envAt k g1 s1.data) j = g1 j := fun j a b ↦ gOf_ne fun q hq ↦ by
      simp only [σ8277, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact a
      · exact b
    exact ⟨⟨fun j hj ↦ (vl j (by unfold low0 at hj; omega) (by unfold low0 at hj; omega)).trans (hlow1 j hj), vl 60 (by decide) (by decide)⟩, rfl, rfl⟩
  obtain ⟨-, hne, hq2⟩ := A2.p
  have hbl1 := (hans.resolve_left fun h ↦ hne h.1).2
  generalize g1 60 = p at hne hq2 hbl1
  have hwd : ∀ {o : Nat} {v : BitVec 64}, WordAt d0 (c.l + BitVec.ofNat 64 o) 8 v.toNat → word d0 (c.l + BitVec.ofNat 64 o) = v := fun h ↦
    word_ghost (fun i hi ↦ known_of (ProverAsm.Commit.X64.Keep.word_wordAt h.1) hi) h
  have gA24 : gA 24 = c.ps := by rw [← hgA]; exact hwd (o := 608) (hd0 ▸ h.psPtr)
  have H : HypS c x1 x.bl d0 w row rp wp p gA := ⟨hbl1, h.rowB, hd0 ▸ h.rowIs, h.wReg, h.wNw, h.wIs, by rw [← hgA]; rfl, by rw [← hgA]; exact hwd (o := 480) (hd0 ▸ h.rowPtr)⟩
  have hsub : ∀ b ∈ x.bl, b ∈ x1.bl := fun b hb ↦ by rw [hbl1]; exact List.mem_cons_of_mem _ hb
  have hpM : (p, 153600) ∈ x1.bl := by rw [hbl1]; exact List.mem_cons_self ..
  have A3 : Pl k c c8277 x1 [] (Tabs x.bl d0 w row p 0) (QI gA p 0) _ s2 :=
    Pl.fact (A2.facts (P' := fun g d ↦ St c x1 [] (Same x.bl d0) d ∧ QI gA p 0 g) ⟨A2.p.1, hq2⟩) (Tabs.dep hsub hpM (by decide)) ⟨A2.p.1.fact, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  refine (entries hp he H 1599 (i := 0) rfl A3).bind fun s3 ⟨g3, A4⟩ ↦ ?_
  -- The tables' `Vec`, the challenges' buffer.
  refine Goes.bind (N := fun s4 ↦ ∃ g4, Pl k c c8352 x1 [] (Tabs x.bl d0 w row p 1600) (fun g ↦ (∀ j, low0 j → j ≠ 39 → g j = gA j) ∧ g 60 = p ∧ g 39 = 1600#64) g4 s4)
    (Goes.of (A4.walk hp w8349 ⟨trivial, trivial⟩ ⟨fun s4 ⟨hm, _, hpc⟩ ↦ .done _ ⟨_, Pl.next (B := c8352) (lim := l8349) he A4 hm hpc (by decide) k8352 ?_⟩, trivial⟩)) fun s4 ⟨g4, A5⟩ ↦ ?_
  · have vl : ∀ j, j ≠ 39 → gOf σ8352 (c8349.envAt k g3 s3.data) j = g3 j := fun j a ↦ gOf_ne fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact a
    exact ⟨fun j hj h39 ↦ (vl j h39).trans (A4.p.2.1 j hj), (vl 60 (by decide)).trans A4.p.2.2, rfl⟩
  refine (stepMalloc (n := 264) (r := 59) hp he hmal hSi A5 o8352 w8352 rfl rdi_8352 (by decide) fun g' hg ↦
    ⟨fun j hj h39 ↦ (hg j (by unfold low0 at hj; omega) (by unfold low0 at hj; omega)).trans (A5.p.2.1 j hj h39), (hg 60 (by decide) (by decide)).trans A5.p.2.2.1, (hg 39 (by decide) (by decide)).trans A5.p.2.2.2⟩).bind
    fun s5 ⟨x5, g5, A6, ⟨z1, z2, _⟩, _, hans5⟩ ↦ ?_
  obtain ⟨hl5, h60, h39⟩ := A6.p.2
  refine (stepTest (r := 59) (i := 8354) (B := c8373) (Q' := fun g ↦ g5 59 ≠ 0 ∧ QS gA p (g5 59) g) hp he A6 w8355 call_8354 rfl rfl ref_8355 (by decide) k8373 (hans5.imp (fun h ↦ ⟨h.1, h.2.1⟩) And.left) fun hne ↦ ⟨hne, ?_⟩).mono fun s6 A7 ↦ ?_
  · have vl : ∀ j, j ≠ 30 → j ≠ 40 → j ≠ 41 → j ≠ 42 → j ≠ 54 → j ≠ 58 → j ≠ 61 → gOf σ8373 (c8355.envAt k g5 s5.data) j = g5 j := fun j a1 a2 a3 a4 a5 a6 a7 ↦ gOf_ne fun q hq ↦ by
      simp only [σ8373, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    exact ⟨fun j ⟨hj, b1, b2, b3, b4, b5⟩ ↦ (vl j b1 b3 b4 b5 (by unfold low0 at hj; omega) (by unfold low0 at hj; omega) (by unfold low0 at hj; omega)).trans (hl5 j hj b2),
      (vl 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h39, rfl, rfl, rfl, h60, rfl, rfl⟩
  obtain ⟨hS, hne5, Q⟩ := A7.p
  have hbl5 := (hans5.resolve_left fun h ↦ hne5 h.1).2
  rw [hbl1] at hbl5
  generalize g5 59 = q at hne5 Q hbl5
  generalize gOf σ8373 (c8355.envAt k g5 s5.data) = g at A7 Q hS
  have el : ∀ j, low1 j → g j = gA j := Q.low
  have hT := hS.fact
  refine ⟨g, ⟨(el 24 (by unfold low1 low0; decide)).trans gA24, Q.g40, ?_⟩, fun i hi a1 a2 a3 a4 a5 ↦ ?_, { x5 with bl := (p, 153600) :: (q, 264) :: x.bl }, g, A7.facts ⟨⟨?_, hS.df, hS.saved, z1.trans y1, z2.trans y2,
    fun _ _ ↦ rfl, Q.g58, ?_, ?_, ?_, ⟨Q.g42, Nat.zero_le _⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun b hb q hq ↦ hT.1 b hb q hq⟩, ?_, ?_⟩⟩
  · show (⟨g 124, g 125, g 126⟩ : ProverAsm.FieldE.F192) = _
    rw [el 124 (by unfold low1 low0; decide), el 125 (by unfold low1 low0; decide), el 126 (by unfold low1 low0; decide), ← hgA]
    rfl
  · refine (el (20 + i) (by unfold low1 low0; omega)).trans ?_
    rw [← hgA]
    unfold g0
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 20 + i - 20 = i by omega]
  · have R : LRun c x5.lines ((q, 264) :: (p, 153600) :: x.bl) x5.sp x5.pf x5.pv x5.σ s6.data := hbl5 ▸ hS.run
    exact R.perm (List.Perm.swap ..)
  · show (tab0 w row).size ≤ (g 39).toNat ∧ _
    have e := size_tab0 w row
    generalize (tab0 w row).size = z at e ⊢
    subst e
    simp only [Q.g39]
    decide
  · show _ = tabB g :: (g 41, 264) :: x.bl
    unfold tabB
    rw [Q.g39, Q.g54, Q.g41]; rfl
  · intro i hi
    have hi : i < 1600 := Nat.lt_of_lt_of_eq hi (size_tab0 w row)
    rw [Q.g54]
    show EntryAt _ _ ((tab0 w row).getD i zeroEntry)
    rw [get_tab0 w row hi]
    exact hT.2 i hi
  · exact Q.g61.trans (congrArg (BitVec.ofNat 64) (size_tab0 w row)).symm
  · exact Q.g39.trans (congrArg (BitVec.ofNat 64) (size_tab0 w row)).symm

section
variable {rt : Runtime} {Sf : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {rw' : BitVec 64} {y : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState}

/-- The blocks that the rounds do not touch. -/
@[expose] def rowBl (a : LayerArgs) (P : Ptrs3) (r : BitVec 64) : List Region := P.blocks a.claim.point.length ++ [(r, 38400)]

/-- **`RowCut` gives what the start needs.** -/
theorem row_in {m : MachineData} (he : LEntry (a.call rt Sf m0)) (hw : a.claim.weights.length = 1600) (H : RowCut rt Sf a d m0 lines P rw' y sp pf pv σ m) :
    RowIn (a.call rt Sf m0) ⟨lines, rowBl a P rw', sp, pf, pv, σ⟩ (fun j ↦ a.claim.weights.getD j 0) (fun j ↦ y.row.getD j 0) (kappaOf y.s) rw' a.wb.1 m := by
  have hwa := fun i (hi : i < 1600) ↦ ToRound.LRun.weightAt he (LRun.entry he) (i := i) (by show i < a.claim.weights.length; omega)
  have hle : 24 * a.claim.weights.length ≤ 24 * a.wb.2 := (hwa 0 (by decide)).2.2
  have hb : vecBlock a.wb ∈ claimBlocks a.pb a.wb := by
    unfold claimBlocks
    rw [ite_eq_right (show ¬a.wb.2 = 0 by omega)]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  have hnw : a.wb.1.toNat + 24 * a.wb.2 ≤ 2 ^ 64 := ToRound.KeptB.ok he (LRun.entry he) (hwa 0 (by decide)).2.1
  have kp := H.kappa
  refine ⟨H.body.rsp.trans (lf_eq (a.call rt Sf m0) 0), H.body.rbp, H.r12, H.body.df, H.body.saved, H.body.run, ToRound.lw_of (c := a.call rt Sf m0) H.words0.nWeights, ToRound.lw_of (c := a.call rt Sf m0) H.words0.weights,
    ToRound.lw_of (c := a.call rt Sf m0) H.rowPtr, ToRound.lw_of (c := a.call rt Sf m0) H.words0.ps, ⟨?_, ToRound.lw_of (c := a.call rt Sf m0) kp.2⟩, List.mem_append_right _ (List.mem_singleton_self _), H.rowIs, fun q hq ↦ ⟨_, hb, ?_⟩, ?_, fun i hi ↦ (hwa i hi).1⟩
  · have h := kp.1
    rw [show lf m0 1648 = _ from lf_eq (a.call rt Sf m0) 1648, show lf m0 1840 = _ from lf_eq (a.call rt Sf m0) 1840, show lf m0 1664 = _ from lf_eq (a.call rt Sf m0) 1664] at h
    exact h
  · exact Nat.lt_of_lt_of_le hq (show 38400 ≤ 24 * a.wb.2 by omega)
  · show a.wb.1.toNat + 38400 ≤ _
    omega

omit [Host] in
/-- The sum of the instance weights, as the model has it. -/
theorem kappa_mu (s : LeanVM.Parameters.E) : kappaOf s = LeanVM.Protocol.Verifier.sumE (muAt s) := congrArg LeanVM.Protocol.Verifier.sumE (muAt_eq s).symm

/-- **From the last row to the end of the eleven rounds** (8263 to 9317): one entry of the tables is left, and the script that is left gives the layer's. -/
theorem to_end {Sg Sa : Nat} (hp : Placed code k) (he : LEntry (a.call rt Sf m0)) (hC : Callees (a.call rt Sf m0) S Sg Sa) (hw : a.claim.weights.length = 1600) (hgr : a.sponge.ground = none) (hlen : pf.length < 2 ^ 60)
    (H : RowCut rt Sf a d m0 lines P rw' y sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 8263)) :
    Goes k s0 (fun st' ↦ ∃ gS v, GS (a.call rt Sf m0) ⟨rowBl a P rw', st.data.dmem, gS, kappaOf y.s⟩ ∧ KeptG (a.call rt Sf m0) st.data.dmem gS ∧ v.n = 11 ∧
      ModAt y.s y.rs pf.length (drive (LeanVM.Prover.KeccakGkr.layerProve a.word (packLog a.steps) d a.claim) a.sponge a.proof) v ∧
      RAt k (a.call rt Sf m0) ⟨rowBl a P rw', st.data.dmem, gS, kappaOf y.s⟩ v c9317 (QHead v) st') st := by
  refine (start hp he hC.mal hC.hS (row_in he hw H) hpc).bind fun s1 ⟨gS, hG, hK, hA⟩ ↦ ?_
  refine (Round.rounds hp he hC hG (kappa_mu y.s) hlen 11 (v := v0 _ _ sp pf) rfl ⟨size_tab0 _ _, rfl, Nat.zero_le _, ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.at_ground H.drive hgr, rfl, (drive_rest H.drive).symm⟩ (.inl ⟨show (0 : Nat) ≠ 11 by decide, hA⟩)).mono fun s2 ⟨v, h1, h2, h3⟩ ↦
    ⟨gS, v, hG, hK, h1, h2, h3⟩

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start.start
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start.to_end
