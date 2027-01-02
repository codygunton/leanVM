module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.EndValue
import ProverAsm.Heavy

/-!
# The end of the position rounds as the last stretch reads it (x86-64)

`end_in`: the state after the eleven rounds (`to_end`, 9317) is the one that the rest of the function starts from (`EndIn`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Layer (LocalEntry zeroEntry)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.Rows (layerCode lf LayerArgs)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Round (RK RV RS GS RAt QHead c9317 tabB)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Start (KeptG rowBl)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Pair (keepO)
open ToRound

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {rt : Runtime} {Sf : Nat} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {rw' : BitVec 64} {y : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr}
  {σ : RtState} {st0 st : MachineState} {gS : Nat → BitVec 64} {κ : LeanVM.Parameters.E} {v : RV}

omit [Host] in
theorem chk9317 : Rows.fr0 c9317 = true ∧ c9317.regs.contains (.rsp, .ptr 0 16) = true := by decide +kernel

/-- **From the end of the rounds.** -/
theorem end_in (H : RowCut rt Sf a d m0 lines P rw' y sp pf pv σ st0.data) (hG : GS (a.call rt Sf m0) ⟨rowBl a P rw', st0.data.dmem, gS, κ⟩) (hK : KeptG (a.call rt Sf m0) st0.data.dmem gS)
    (hsz : v.t.size = 1) (hcs : v.cs.length = 11) (A : RAt k (a.call rt Sf m0) ⟨rowBl a P rw', st0.data.dmem, gS, κ⟩ v c9317 (QHead v) st) :
    ∃ T Q, EndIn k (a.call rt Sf m0) P rw' T Q y.s a.claim.point.length y.rs.length (v.t.getD 0 zeroEntry) v.cs (rowBl a P rw') st0.data.dmem v.sp v.pf st := by
  obtain ⟨x, g, hA⟩ := A
  obtain ⟨R, q1, q2⟩ := hA.p
  rw [hsz] at q1 q2
  have hbp : reg st.data .rbp = rspOf m0 - 8#64 := (hA.m.regs .rbp (.var 7) (by decide +kernel)).trans (Rows.fixed_rbp hA.fixed)
  have hsp : rspOf st.data = lf m0 0 := (Rows.Round.TAt.ptr0 hA chk9317.1 hA.m (r := .rsp) (o := 16) (by decide +kernel)).trans (lf_eq (a.call rt Sf m0) 0).symm
  have hw : ∀ {o j : Nat}, (⟨0, o + 16, 8, .var j⟩ : Write) ∈ c9317.words → FW m0 st.data o (g j).toNat := fun {o j} h ↦ by
    show WordAt _ (lf m0 o) _ _
    rw [show lf m0 o = _ from lf_eq (a.call rt Sf m0) o]
    refine Rows.words_of fun i hi ↦ ?_
    have := hA.m.known _ h i hi
    rw [show (c9317.envAt k g st.data).base 0 = (a.call rt Sf m0).l from Env.base_eq (Rows.reg0 hA.fixed chk9317.1)] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact this
  -- A kept word.
  have kp : ∀ i < 33, i ≠ 10 → i ≠ 19 → i ≠ 20 → i ≠ 21 → i ≠ 22 → ∀ {o n : Nat}, keepO.getD i 0 = o → (⟨0, o + 16, 8, .var (20 + i)⟩ : Write) ∈ c9317.words → FW m0 st0.data o n → FW m0 st.data o n := by
    intro i hi a1 a2 a3 a4 a5 o n ho hm h0
    have h0' : WordAt st0.data.dmem ((a.call rt Sf m0).l + BitVec.ofNat 64 (o + 16)) 8 n := lw_of (c := a.call rt Sf m0) h0
    have e : (g (20 + i)).toNat = n := by
      rw [R.low (20 + i) (by unfold Rows.Round.stab; omega)]
      show (gS (20 + i)).toNat = n
      rw [hK i hi a1 a2 a3 a4 a5, ho]
      have hlt : n < 2 ^ 64 := by rw [← h0'.2]; exact ProverX64V3Clmul.KeccakGkr.Skip.wordOf_lt8 _ _
      have hv : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      have h1 : WordAt st0.data.dmem ((a.call rt Sf m0).l + BitVec.ofNat 64 (o + 16)) 8 (BitVec.ofNat 64 n).toNat := by rw [hv]; exact h0'
      rw [Rows.word_ghost (fun i hi ↦ Rows.known_of (ProverAsm.Commit.X64.Keep.word_wordAt h1.1) hi) h1, hv]
    rw [← e]
    exact hw hm
  have g40 : g 40 = 11#64 := (R.low 40 (by unfold Rows.Round.stab; decide)).trans hG.chal
  have g24 : g 24 = (a.call rt Sf m0).ps := (R.low 24 (by unfold Rows.Round.stab; decide)).trans hG.ps
  have g42 : g 42 = 11#64 := by rw [R.num.1, hcs]
  have r12 : reg st.data .r12 = g 61 := hA.m.regs .r12 (.var 61) (by decide +kernel)
  have r13 : reg st.data .r13 = g 54 := hA.m.regs .r13 (.var 54) (by decide +kernel)
  have r15 : reg st.data .r15 = g 24 := hA.m.regs .r15 (.var 24) (by decide +kernel)
  have W0 := H.words0; have W3 := H.words3; have W4 := H.words4
  obtain ⟨s0, s1, s2⟩ := W3.s
  rw [_root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.lf8] at s1
  have hbl : x.bl = bE (g 54) (g 41) (rowBl a P rw') := by
    rw [R.bl]
    unfold tabB
    rw [q2]; rfl
  refine ⟨g 54, g 41, ⟨x.lines, x.pv, x.σ, ⟨⟨hsp.trans (lf_eq (a.call rt Sf m0) 0), hbp, R.df, R.saved, by rw [← hbl, ← R.sp, ← R.pf]; exact R.run⟩, hA.pc⟩⟩, r12.trans q1, r13, r15.trans g24, ⟨fun p hp ↦ ?_, fun i hi ↦ R.chal i (by rw [hcs]; exact hi), fun q ⟨b, hb, hq⟩ ↦ R.kept b hb q hq⟩, ?_⟩
  · have sp : ∀ {o j n : Nat}, (⟨0, o + 16, 8, .var j⟩ : Write) ∈ c9317.words → (g j).toNat = n → FW m0 st.data o n := fun h e ↦ e ▸ hw h
    simp only [twL, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · exact kp 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W3.packW
    · exact kp 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W3.sumsCap
    · exact kp 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W3.polys
    · exact kp 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) H.rowPtr
    · exact kp 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W0.perPack
    · exact kp 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W4.bound.1
    · exact kp 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W4.bound.2
    · exact kp 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W4.sums
    · exact kp 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) s2
    · exact kp 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W0.roundsCap
    · exact kp 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W0.rounds
    · exact kp 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W4.eval.1
    · exact kp 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W4.eval.2
    · exact kp 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W4.split.1
    · exact kp 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W4.split.2
    · exact kp 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W4.consts.1
    · exact kp 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W4.consts.2
    · exact sp (j := 39) (by decide +kernel) (by rw [q2]; rfl)
    · exact sp (j := 54) (by decide +kernel) rfl
    · exact sp (j := 40) (by decide +kernel) (by rw [g40]; rfl)
    · exact sp (j := 41) (by decide +kernel) rfl
    · exact sp (j := 42) (by decide +kernel) (by rw [g42]; rfl)
    · exact kp 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) s0
    · exact kp 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) s1
    · exact kp 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W3.pointCap
    · exact kp 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W3.point
    · exact kp 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W3.nRs
    · exact kp 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W3.basis.1
    · exact kp 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W3.basis.2
    · exact kp 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W3.toField.1
    · exact kp 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W3.toField.2
    · exact kp 32 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide +kernel) W0.out
  · have := R.tab 0 (by rw [hsz]; decide)
    rwa [show g 54 + BitVec.ofNat 64 (96 * 0) = g 54 from BitVec.add_zero _] at this

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Finish.end_in
