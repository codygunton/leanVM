module

public import ProverAsm.Whir.Rec.Rounds.Fold
import ProverAsm.Heavy

/-!
# The end of a level's rounds (x86-64)

`rounds_finish`: after the last round (directive 2431) the code frees the challenges of the level before, if there is a buffer, and puts the level's own in their place (directive 2456).
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Transcript (Holds)
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the whole stretch writes. -/
def wroteL : List (Nat × Nat) := (688, 712) :: wroteR

/-- **The level's rounds are done** (directive 2456): the blocks `KB` of the opened commitment are as at the level's start `mA`. -/
def EndAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mA : MachineData) (KB : List (BitVec 64 × Nat)) (rb : BitVec 64)
    (s : LevelState) (n : Nat) (m : MachineData) : Prop :=
  ∃ σ' lines pb sp pp pw np nw, (24 * n ≤ np ∧ 24 * n ≤ nw) ∧ CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines ([(pp, np), (pw, nw), (rb, 96)] ++ (KB ++ pb.blocks)) m ∧
    FrSame m0 recFrame (recFrame + 8 + 8) wroteL mA.dmem m.dmem ∧ OwnSame KB mA.dmem m.dmem ∧ Holds s.ps.fs sp ∧ ProverStateAt m.dmem a.ps sp s.ps.proof s.ps.openings pb ∧ Tabs m0 n pp pw s.p s.w m ∧
    VecEAt m.dmem (fr m0 688) rb s.rs ∧ (reg m .r15).toNat = n ∧ reg m .r13 = 1 ∧ FrWord m0 728 (reg m .r12).toNat m ∧ FrWord m0 2056 (reg m .rdx).toNat m ∧ FrWord m0 2048 (reg m .rcx).toNat m ∧
    FrWord m0 48 (reg m .r9).toNat m

end

public section

theorem oneG : OneRegion atG recFrame 8 := ⟨rfl, rfl, rfl, ⟨[3136, 688], rfl, by decide⟩, rfl, rfl, by decide⟩

variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {KB Rold : List (BitVec 64 × Nat)} {rb : BitVec 64} {k : Nat} {before : LevelState} {s0 st : MachineState}

/-- **The end of a level's rounds.** `Rold` is the buffer of the old challenges, where there is one. -/
theorem rounds_finish (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu) (hmu : 4 ≤ before.mu) {co rp : BitVec 64} (hco : FrWord m0 688 co.toNat mA) (hrp : FrWord m0 696 rp.toNat mA)
    (hold : co = 0 ∧ Rold = [] ∨ co ≠ 0 ∧ ∃ nr, Rold = [(rp, nr)]) {w728 w2056 w2048 w48 : BitVec 64} (h1 : FrWord m0 728 w728.toNat mA) (h2 : FrWord m0 2056 w2056.toNat mA) (h3 : FrWord m0 2048 w2048.toNat mA)
    (h4 : FrWord m0 48 w48.toNat mA) (h : RoundAt rt S σ T pool wp tb cell sc a m0 mA (Rold ++ KB) rb before 4 st.data) (hpc : st.pc = Host.addrOf (k + 2431)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2456) ∧
      EndAt rt S σ T pool wp tb cell sc a m0 mA KB rb (roundIter keccakF1600 before 4) (2 ^ (before.mu - 4)) st'.data ∧ reg st'.data .r9 = w48 ∧ Reaches s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨σ1, lines, pb, sp, pp, pw, np, nw, hnw, hB, hT, -, -, -, h14⟩ := h
  obtain ⟨-, -, -, f4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := 4) hmu
  set s := roundIter keccakF1600 before 4 with hs
  set n := 2 ^ (before.mu - 4) with hn
  obtain ⟨cap, d1, d2, d3, d4, d5, c0, c8, c16⟩ := vec_words hB.rs.1.1
  have hnd := own_nodup hB.kept.own hB.kept.la
  have e688 := hB.frame.frWord hco (by decide) (by decide)
  have e696 := hB.frame.frWord hrp (by decide) (by decide)
  have hrbE := hB.rs.1.2
  -- From the state after the `free`, if any, to the end.
  have rest : ∀ st2 σ2, st2.pc = Host.addrOf (k + 2441) →
      CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines ([(pp, np), (pw, nw), (rb, 96)] ++ (KB ++ pb.blocks)) st2.data →
      FrSame m0 recFrame (recFrame + 8 + 8) (frOf limE) st.data.dmem st2.data.dmem → OwnSame ((a.ps, proverStateBytes) :: ([(pp, np), (pw, nw), (rb, 96)] ++ (KB ++ pb.blocks))) st.data.dmem st2.data.dmem →
      (reg st2.data .r14).toNat = n → WordAt st2.data.dmem (fr m0 3136) 8 (BitVec.ofNat 64 cap).toNat → WordAt st2.data.dmem (fr m0 3144) 8 rb.toNat →
      WordAt st2.data.dmem (fr m0 3152) 8 (BitVec.ofNat 64 s.rs.length).toNat → Reaches s0 st2 →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 2456) ∧ EndAt rt S σ T pool wp tb cell sc a m0 mA KB rb s n st'.data ∧ reg st'.data .r9 = w48 ∧ Reaches s0 st') st2 := by
    intro st2 σ2 hpc2 hk2 hf2 hs2 h142 v0 v8 v16 hr2
    have hs2' := hs2.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
    have hT2 := hT.move hf2 (by decide) hs2' hnw (by simp) (by simp)
    have hf02 := hB.frame.trans hf2
    let g := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg st2.data .r14, BitVec.ofNat 64 cap, rb, BitVec.ofNat 64 s.rs.length, w728, w2056, w2048, w48]
    have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
    obtain ⟨okG1, okG⟩ := wG_ok
    have x1 : FrWord m0 728 w728.toNat st2.data := hf02.word (by decide) (by decide) h1
    have x2 : FrWord m0 2056 w2056.toNat st2.data := hf02.word (by decide) (by decide) h2
    have x3 : FrWord m0 2048 w2048.toNat st2.data := hf02.word (by decide) (by decide) h3
    have x4 : FrWord m0 48 w48.toNat st2.data := hf02.word (by decide) (by decide) h4
    refine frame_walk H hAr hk2 hS8 hp wG oneG hg hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
    · simp only [atG, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · refine hk2.rsp.trans ((ptr_slot oneG hg 0).trans ?_).symm
        simp [slot]
      · rfl
    · simp only [atG, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [v0, v8, v16, x1, x2, x3, x4]
    obtain ⟨hk3, hf3, hx3⟩ := frame_leaf (f' := recFrame) (o := 8) H hAr hk2 (by omega) hS8 oneG hg hl3 (rgv (al okG 0 rfl)) (by omega) okG1 (by decide)
    have hs3 := ownSame_off hx3 (off_stack H hk2)
    have hs3' := hs3.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
    have hreg := fun {r : Reg64} {v : NativeRustcX64.Sym} (i : Nat) (h : _) ↦ leaf_reg (r := r) (v := v) hl3 (rgv (al okG i h))
    have fr3 := fun {o : Nat} {v : NativeRustcX64.Sym} (h : hasWord atG wG.S0 0 (o + 8) v = true) ↦ leaf_fr oneG hg hl3 h
    have hs23 := hs2.trans hs3
    have hs23' := hs23.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
    refine .done _ ⟨hl3.2.2, ⟨σ2, lines, pb, sp, pp, pw, np, nw, hnw, hk3, (hf02.trans hf3).mono (by decide), hB.os.sub (fun b hb ↦ List.mem_append_right _ hb) |>.trans (hs23'.sub fun b hb ↦ by simp [hb]), hB.holds,
      Eqs.proverState (own := pb.blocks) (Eqs.ofOwn hs23 (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) (hs23'.sub fun b hb ↦ by simp [hb]) (fun _ h ↦ h) hB.state,
      hT2.move hf3 (by decide) hs3' hnw (by simp) (by simp), ⟨vec_of (fr3 (o := 688) (al okG 7 rfl)) (fr3 (o := 696) (al okG 8 rfl)) (fr3 (o := 704) (al okG 9 rfl)) d1 d2 d3 d4,
        (Eqs.ofOwn hs23' (.inr ⟨(rb, 96), by simp, rfl, by show 24 * s.rs.length ≤ 96; omega⟩)).es hrbE⟩, by rw [hreg 1 rfl]; exact h142, hreg 5 rfl, ?_, ?_, ?_, ?_⟩, hreg 6 rfl, hr3⟩
    · rw [hreg 2 rfl]; exact hf3.frWord x1 (by decide) (by decide)
    · rw [hreg 3 rfl]; exact hf3.frWord x2 (by decide) (by decide)
    · rw [hreg 4 rfl]; exact hf3.frWord x3 (by decide) (by decide)
    · rw [hreg 6 rfl]; exact hf3.frWord x4 (by decide) (by decide)
  have okE := wE_ok.1
  have okE0 := List.all_eq_true.mp okE (wE.S0, 8) List.mem_cons_self
  have okE1 := List.all_eq_true.mp okE (wE.S1, 0) (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [Bool.and_eq_true] at okE0 okE1
  have hwords : ∀ w ∈ [(136, NativeRustcX64.Sym.var 20), (144, .var 21), (152, .var 22), (688, .var 23), (696, .var 24)], WordAt st.data.dmem (slot m0 recFrame w.1) 8
      (w.2.eval (atE.envAt k (gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) (gotAddr "free" :: [0, BitVec.ofNat 64 cap, rb, BitVec.ofNat 64 s.rs.length, co, rp])) st.data)).toNat := fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [c0, c8, c16, e688, e696]
  rcases hold with ⟨h0, hR⟩ | ⟨h0, nr, hR⟩
  · subst hR
    refine walk_skip hp hS8 H hAr hB.kept rfl rfl rfl rfl [3136] rfl (by decide) (ws := [(136, .var 20), (144, .var 21), (152, .var 22), (688, .var 23), (696, .var 24)]) rfl (rgs := []) rfl wE rfl
      (vs := [0, BitVec.ofNat 64 cap, rb, BitVec.ofNat 64 s.rs.length, co, rp]) hpc hr (fun p hp' ↦ absurd hp' List.not_mem_nil) hwords h0 okE0.1 (by decide) (rgv (al okE0.2 0 rfl)) fun st2 hpc2 hk2 hf2 hs2 hrg2 hwd2 hr2 ↦ ?_
    exact rest st2 σ1 hpc2 hk2 hf2 hs2 (by rw [hrg2 .r14 _ (rgv (al okE0.2 1 rfl))]; exact h14) (hwd2 3136 _ (al okE0.2 2 rfl) (by decide)) (hwd2 3144 _ (al okE0.2 3 rfl) (by decide)) (hwd2 3152 _ (al okE0.2 4 rfl) (by decide)) hr2
  · subst hR
    have t := take_out (X := [(pp, np), (pw, nw), (rb, 96)]) (b := (rp, nr)) (Y := KB ++ pb.blocks) hnd
    refine walk_free hp hfree hSr H hAr hB.kept rfl rfl rfl rfl [3136] rfl (by decide) (ws := [(136, .var 20), (144, .var 21), (152, .var 22), (688, .var 23), (696, .var 24)]) rfl (rgs := []) rfl wE rfl
      (vs := [0, BitVec.ofNat 64 cap, rb, BitVec.ofNat 64 s.rs.length, co, rp]) hpc hr (fun p hp' ↦ absurd hp' List.not_mem_nil) hwords h0 okE1.1 (by decide) (rgv (al okE1.2 0 rfl)) (rgv wE_ok.2) (p := rp) (n := nr) (by simp) rfl
      t.1 t.2 fun st2 σ2 hpc2 hk2 hf2 hs2 hrg2 hwd2 hr2 ↦ ?_
    exact rest st2 σ2 hpc2 hk2 hf2 hs2 (by rw [hrg2 .r14 _ rfl (rgv (al okE1.2 1 rfl))]; exact h14) (hwd2 3136 _ (al okE1.2 2 rfl) (by decide)) (hwd2 3144 _ (al okE1.2 3 rfl) (by decide)) (hwd2 3152 _ (al okE1.2 4 rfl) (by decide)) hr2

end

#guard_axioms rounds_finish

end ProverAsm.Whir.Rec.Rounds
