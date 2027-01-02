module

public import ProverAsm.Whir.Rec.Rounds.Start
public import ProverAsm.Whir.Rec.Rounds.Send
public import ProverAsm.Whir.Rec.Rounds.FoldLast
import ProverAsm.Whir.Rec.Rounds.Push
public import ProverAsm.Whir.Rec.Rounds.Finish
import ProverAsm.Whir.Rec.Rounds.Sizes
import ProverAsm.Heavy

/-!
# The rounds of a later level (x86-64)

`rounds_later`: in a level `i ≥ 1`, from its start (directive 2246, `AtLevel`) each run comes to directive 2456 (`AtCommit`), with the model's state after the level's four rounds, or the process ends at a
refused allocation of the body or of a function that it calls.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Transcript (Holds)
open ProverAsm.Model.Whir.Recursive (LevelState levelAt roundsAt)
open ProverAsm.Statement.TranscriptTier (DuplexSpec addScalarStack)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The rounds of level `i` are done** (directive 2456), in the model's state after them. -/
def RoundsDone [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData) (i : Nat) (level : Whir.Level)
    (before : LevelState) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 2456) ∧ ∃ σ' own s, roundsAt keccakF1600 a.levels (recStart a W) i = some s ∧ AtCommit rt S σ T pool wp tb cell sc a m0 σ' own i level before s st.data

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {own mid KB : List (BitVec 64 × Nat)} {rb : BitVec 64} {k kl i j : Nat} {before : LevelState} {level : Whir.Level} {s0 st : MachineState}

/-- **One round.** -/
theorem round_one (hp : Placed recCode k) (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb) (hlsb : ProverX64V3Clmul.Whir.FoldLsbFn.FoldLsbSpec kl rt Sr cell tb sc.off)
    (hadd : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec) (hfree : FreeSpec rt Sr) (hSa : addScalarStack Sr + (recFrame + 8) ≤ S) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu)
    (hmu : 4 ≤ before.mu) (hmu' : before.mu ≤ 31) (hg0 : before.ps.fs.ground = none) (hlen : before.ps.proof.length + 200 < 2 ^ 61) (hpsw : FrWord m0 7824 a.ps.toNat mA) (hj : j < 4)
    (h : RoundAt rt S σ T pool wp tb cell sc a m0 mA mid rb before j st.data) (hpc : st.pc = Host.addrOf (k + 2303)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + if j < 3 then 2303 else 2431) ∧ RoundAt rt S σ T pool wp tb cell sc a m0 mA mid rb before (j + 1) st'.data ∧ Reaches s0 st') ∨
      StageStop (recStage k) s0 st') st := by
  refine (eventually_reaches (round_send hp hadd hdup hSa hE hI htb hps hws hmu hj hg0 hlen hpsw h hpc hr)).bind fun st1 ⟨h1, r1⟩ ↦ h1.elim (fun ⟨p1, d1⟩ ↦ ?_) fun h1 ↦ .done _ (.inr h1)
  have hr1 := hr.trans r1
  have hF : Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2420) ∧ FoldedAt rt S σ T pool wp tb cell sc a m0 mA mid rb before j st'.data) ∨ StageStop (recStage k) s0 st') st1 := by
    by_cases hj3 : j < 3
    · exact fold_mid hp hfold hfree hSr0 hE hI htb hps hws hmu hmu' hj3 d1 p1 hr1
    · obtain rfl : j = 3 := by omega
      exact fold_last hp hlsb hfree hSr0 hE hI htb hps hws hmu hmu' d1 p1 hr1
  refine (eventually_reaches hF).bind fun st2 ⟨h2, r2⟩ ↦ h2.elim (fun ⟨p2, d2⟩ ↦ ?_) fun h2 ↦ .done _ (.inr h2)
  exact round_push hp (by omega) hE hI htb hps hws hmu hj d2 p2 (hr1.trans r2) fun st3 p3 d3 r3 ↦ .done _ (.inl ⟨p3, d3, r3⟩)

/-- **All rounds** from round `j` on. -/
theorem round_all (hp : Placed recCode k) (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb) (hlsb : ProverX64V3Clmul.Whir.FoldLsbFn.FoldLsbSpec kl rt Sr cell tb sc.off)
    (hadd : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec) (hfree : FreeSpec rt Sr) (hSa : addScalarStack Sr + (recFrame + 8) ≤ S) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu)
    (hmu : 4 ≤ before.mu) (hmu' : before.mu ≤ 31) (hg0 : before.ps.fs.ground = none) (hlen : before.ps.proof.length + 200 < 2 ^ 61) (hpsw : FrWord m0 7824 a.ps.toNat mA) :
    ∀ (d j : Nat) (st : MachineState), j + d = 3 → RoundAt rt S σ T pool wp tb cell sc a m0 mA mid rb before j st.data → st.pc = Host.addrOf (k + 2303) → Reaches s0 st →
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2431) ∧ RoundAt rt S σ T pool wp tb cell sc a m0 mA mid rb before 4 st'.data ∧ Reaches s0 st') ∨ StageStop (recStage k) s0 st') st
  | 0, j, st, hd, h, hpc, hr => by
    obtain rfl : j = 3 := by omega
    have h1 := round_one hp hfold hlsb hadd hdup hfree hSa hSr0 hE hI htb hps hws hmu hmu' hg0 hlen hpsw (j := 3) (by decide) h hpc hr
    rw [ite_eq_right (show ¬ 3 < 3 by decide)] at h1
    exact h1
  | d + 1, j, st, hd, h, hpc, hr => by
    refine (round_one hp hfold hlsb hadd hdup hfree hSa hSr0 hE hI htb hps hws hmu hmu' hg0 hlen hpsw (by omega) h hpc hr).bind fun st1 h1 ↦ h1.elim (fun ⟨p1, d1, r1⟩ ↦ ?_) fun h1 ↦ .done _ (.inr h1)
    rw [ite_eq_left (by omega)] at p1
    exact round_all hp hfold hlsb hadd hdup hfree hSa hSr0 hE hI htb hps hws hmu hmu' hg0 hlen hpsw d (j + 1) st1 (by omega) d1 p1 r1

/-- **The cut from the state after the last round.** -/
theorem commit_of {m : MachineData} (hi : i ≠ 0) (h : AtLevel rt S σ T pool wp tb cell sc a m0 σ' own i level before mA)
    (hop : RecOpened a m0 own i level before (2 ^ (before.mu - level.fold + level.logInvRate)) mA) (hf4 : level.fold = 4) (hrate : 0 < level.logInvRate) (hps : before.p.size = 2 ^ before.mu)
    (hws : before.w.size = 2 ^ before.mu) (hmu : 4 ≤ before.mu) (hKB : KB.map (·.1) = openedBufs a m0 i mA) (hstay : Stays own KB (openedBufs a m0 i mA)) {w48 : BitVec 64} (hw48 : w48.toNat = i)
    (he : EndAt rt S σ T pool wp tb cell sc a m0 mA KB rb (roundIter keccakF1600 before 4) (2 ^ (before.mu - 4)) m) (h9 : reg m .r9 = w48) :
    ∃ σ2 own2, AtCommit rt S σ T pool wp tb cell sc a m0 σ2 own2 i level before (roundIter keccakF1600 before 4) m := by
  obtain ⟨σ2, lines, pb, sp, pp, pw, np, nw, hnw, hk, hf, hs, hh, hst, hT, hrs, h15, h13, h728, h2056, h2048, h48⟩ := he
  obtain ⟨g1, g2, g3, g4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := 4) hmu
  set s := roundIter keccakF1600 before 4 with hs'
  set own2 := [(pp, np), (pw, nw), (rb, 96)] ++ (KB ++ pb.blocks) with hown2
  have hn0 : 0 < 2 ^ (before.mu - 4) := Nat.two_pow_pos _
  have hopb : ∀ m, openedBufs a m0 i m = laterBufs m0 1680 m := fun m ↦ by unfold openedBufs; rw [ite_eq_right hi]
  have e1 : openedBufs a m0 i m = KB.map (·.1) := by rw [hopb, laterBufs_same hf (o := 1680) (by decide) (by decide), ← hopb, hKB]
  have hsub : ∀ b ∈ KB, b ∈ own2 := fun b hb ↦ by simp [hown2, hb]
  obtain ⟨cw, hcw0, hcw⟩ := hT.wc
  have e496 : frBuf m0 496 504 m = [pp] := by
    unfold frBuf
    rw [show fr m0 504 = off (fr m0 496) 8 from fr_off 496 8]
    exact bufAt_vec (by rw [Array.length_toList, g2]; exact hn0) hT.poly.1
  have e688 : frBuf m0 688 696 m = [rb] := by
    unfold frBuf
    rw [show fr m0 696 = off (fr m0 688) 8 from fr_off 688 8]
    exact bufAt_vec (by rw [g4]; decide) hrs.1
  have e184 : frBuf m0 184 464 m = [pw] := by
    unfold frBuf bufAt
    rw [hcw.2, ite_eq_right (show ¬ cw.toNat = 0 from fun h0 ↦ hcw0 (BitVec.eq_of_toNat_eq h0)), hT.wp.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have elev : levelBufs m0 m ++ openedBufs a m0 i m = ((pw, nw) :: (pp, np) :: (rb, 96) :: KB).map (·.1) := by
    unfold levelBufs
    rw [e184, e496, e688, e1]
    rfl
  have hperm : ((pw, nw) :: (pp, np) :: (rb, 96) :: (KB ++ pb.blocks)).Perm own2 := List.Perm.swap _ _ _
  have hndB := hperm.nodup_iff.mpr (own_nodup hk.own hk.la)
  have hnames := map_nodup hk.own hk.la (fun b hb ↦ hperm.mem_iff.mp hb) hndB
  have hkf := fixed_keep hf h.base.fixed (hk.rsp.trans h.base.kept.choose_spec.rsp.symm) (by decide) (by decide)
  refine ⟨σ2, own2, ?_, ?_, h15.trans (by rw [g1]), by rw [h9]; exact hw48, h2056, h2048, h728, h13, by rw [← hw48, ← h9]; exact h48⟩
  · exact
      { kept := ⟨lines, hk⟩
        fixed := hkf
        inTask := hf.frWord h.base.inTask (by decide) (by decide)
        transcript := ⟨sp, pb, hh, hst, fun b hb ↦ by simp [hown2, hb], by rw [elev, ← List.map_append]; exact hnames, fun q hq ↦ by
          rw [elev] at hq
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
          refine ⟨b.2, hperm.mem_iff.mp ?_⟩
          simp only [List.mem_cons] at hb ⊢
          rcases hb with hb | hb | hb | hb
          · exact .inl hb
          · exact .inr (.inl hb)
          · exact .inr (.inr (.inl hb))
          · exact .inr (.inr (.inr (List.mem_append_left _ hb)))⟩
        tables := ⟨⟨pp, hT.poly, .inr ⟨(pp, np), by simp [hown2], rfl, by rw [Array.length_toList, g2]; exact hnw.1⟩⟩, ⟨rb, hrs, .inr ⟨(rb, 96), by simp [hown2], rfl, by rw [g4]⟩⟩, pw, hT.wp, hT.weight,
          .inr ⟨(pw, nw), by simp [hown2], rfl, by rw [g3]; exact hnw.2⟩⟩
        capW := ⟨cw.toNat, fun h0 ↦ hcw0 (BitVec.eq_of_toNat_eq h0), hcw⟩
        none := fun h0 ↦ absurd h0 hi }
  · have := opened_keep hf hs hsub hop hi (by omega) (by decide) (by decide) (by rw [← hopb]; exact hstay)
    rw [g1, ← hf4]
    exact this

/-- **The rounds of a later level.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem rounds_later (hp : Placed recCode k) (hround : ProverX64V3Clmul.Whir.Rounds.RoundSpec rt Sr cell tb) (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb)
    (hlsb : ProverX64V3Clmul.Whir.FoldLsbFn.FoldLsbSpec kl rt Sr cell tb sc.off) (hadd : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec) (halloc : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr)
    (hSa : addScalarStack Sr + (recFrame + 8) ≤ S) (hSr0 : Sr + (recFrame + 16) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hi : i ≠ 0) (hv : a.levels[i]? = some level) (hbf : levelAt keccakF1600 a.levels (recStart a W) i = some before) (h : AtLevel rt S σ T pool wp tb cell sc a m0 σ' own i level before st.data)
    (hpc : st.pc = Host.addrOf (k + 2246)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ RoundsDone k rt S σ T pool wp tb cell sc a W m0 i level before st' ∨ StageStop (recStage k) s0 st') st := by
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  obtain ⟨hps, hws, hmu5, hmu', hf4, hlen⟩ := level_start (start := recStart a W) hl (by show (stackTableA a.μ a.stack.toArray).size = _; rw [stackTableA, Array.size_ofFn]; rfl) hE.weight.1 hi hv hbf
  have hmu : 4 ≤ before.mu := by omega
  have hlen : before.ps.proof.length ≤ a.proof.length + 10000 := hlen
  have hfew := hE.few.2.1
  have hg0 := levelAt_ground hi hbf
  have hrate := (ProverAsm.Model.Whir.Recursive.level_ok hl (by omega) hv).2.1
  have hfx := h.base.fixed
  obtain ⟨lines0, hk0⟩ := h.base.kept
  have fx : ∀ {o v : Nat}, (o, v) ∈ recFixed a → FrWord m0 o v st.data := fun hm ↦ by
    have hw := hfx.words _ hm
    rw [hk0.rsp] at hw
    exact hw
  have hpsw : FrWord m0 7824 a.ps.toNat st.data := fx (by simp [recFixed])
  have fa : ∀ o ∈ fixedOffs.take 20, ∃ v, (o, v) ∈ recFixed a := fun o ho ↦ by
    simp only [fixedOffs, List.cons_append, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨_, List.mem_append_left _ (by repeat first | exact List.mem_cons_self | apply List.mem_cons_of_mem)⟩
  have fb : ∀ o ∈ fixedOffs.take 20, ∃ w : BitVec 64, FrWord m0 o w.toNat st.data := fun o ho ↦ by
    obtain ⟨v, hm⟩ := fa o ho
    obtain ⟨w, hw⟩ := word_bv (fx hm)
    exact ⟨w, by rw [hw]; exact fx hm⟩
  obtain ⟨w728, e728⟩ := fb 728 (by decide)
  obtain ⟨w2048, e2048⟩ := fb 2048 (by decide)
  obtain ⟨w2056, e2056⟩ := fb 2056 (by decide)
  obtain ⟨w48, e48⟩ := word_bv h.index
  refine (eventually_reaches (rounds_start hp hround halloc hSr0 hE hI htb hps hws hmu hmu' hv hf4 h hpc hr)).bind fun st1 ⟨h1, r1⟩ ↦ h1.elim (fun h1 ↦ ?_) fun h1 ↦ .done _ (.inr h1)
  obtain ⟨p1, rb, Rold, KB, co, rp, d1, hco, hrp, hold, hKB, hstay⟩ := h1
  refine (round_all hp hfold hlsb hadd hdup hfree hSa hSr0 hE hI htb hps hws hmu hmu' hg0 (by omega) hpsw 3 0 st1 rfl d1 p1 (hr.trans r1)).bind fun st2 h2 ↦ h2.elim (fun ⟨p2, d2, r2⟩ ↦ ?_) fun h2 ↦ .done _ (.inr h2)
  refine (rounds_finish hp hfree (by omega) hE hI htb hps hws hmu hco hrp hold (w728 := w728) (w2056 := w2056) (w2048 := w2048) (w48 := w48) e728 e2056 e2048 (by rw [e48]; exact h.index) d2 p2 r2).bind fun st3 ⟨p3, d3, h9, _⟩ ↦ .done _ (.inl ?_)
  obtain ⟨σ3, own3, hc⟩ := commit_of hi h h.opened hf4 hrate hps hws hmu hKB hstay e48 d3 h9
  refine ⟨p3, σ3, own3, _, ?_, hc⟩
  rw [roundsAt, hbf, Option.bind_some, hv, Option.bind_some, hf4]
  exact rounds_eq hps hws hmu

end

#guard_axioms rounds_later

end ProverAsm.Whir.Rec.Rounds
