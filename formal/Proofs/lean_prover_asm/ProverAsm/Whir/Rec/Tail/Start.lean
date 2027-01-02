module

public import ProverAsm.Whir.Rec.Tail.Turn
import ProverAsm.Whir.Rec.Tail.Walks
import all ProverAsm.Whir.Rec.Tail.Walks
import ProverAsm.Whir.Rec.Rounds.Start
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The last level's sumcheck starts (x86-64)

`tail_start`: from directive 7730 to the first round (7954): the first round's message is computed, R14 counts the rounds.
-/

namespace ProverAsm.Whir.Rec.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Whir.Rec.Rounds
open ProverAsm.Model.Transcript (ProverState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

public section

/-- The number of rounds, as the code computes it from a power of two. -/
theorem lz_small : ∀ j : Fin 32, j.val ≠ 0 →
    let x := BinOp.apply .xor .W32 (UnOp.apply .clz .W64 (BitVec.ofNat 64 (2 ^ j.val))) (BitVec.ofNat 64 63)
    BinOp.apply .add .W32 (BinOp.apply .add .W32 (BitVec.ofNat 64 0) x) (if CmpOp.apply .ult .W32 x (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = BitVec.ofNat 64 j.val ∧
      CmpOp.apply .eq .W32 (UnOp.apply .clz .W64 (BitVec.ofNat 64 (2 ^ j.val))) (BitVec.ofNat 64 63) = false := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {X : List (BitVec 64 × Nat)} {k : Nat} {ps : ProverState} {pb : PsBufs} {sp : Sponge} {st s0 : MachineState} {R : MachineState → Prop}

/-- **The first round's message.** -/
theorem tail_start (hp : Placed recCode k) (hround : ProverX64V3Clmul.Whir.Rounds.RoundSpec rt Sr cell tb) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) {pp pw cp cw : BitVec 64} {np nw mu : Nat} {p w : Array E} (h0 : 0 < mu) (h31 : mu < 32)
    (h : Way rt S σ T pool wp tb cell sc a m0 st.data X recFrame [(pp, np), (pw, nw)] ps σ1 lines pb sp st.data) (hT : p.size = 2 ^ mu ∧ w.size = 2 ^ mu) (hroom : 24 * 2 ^ mu ≤ np ∧ 24 * 2 ^ mu ≤ nw)
    (hpoly : EsAt st.data.dmem pp p.toList) (hweight : EsAt st.data.dmem pw w.toList) (w496 : FrWord m0 496 cp.toNat st.data) (hcp : cp ≠ 0) (w504 : FrWord m0 504 pp.toNat st.data) (w512 : FrWord m0 512 (2 ^ mu) st.data)
    (w464 : FrWord m0 464 pw.toNat st.data) (w184 : FrWord m0 184 cw.toNat st.data) (hcw : cw ≠ 0) (w88 : FrWord m0 88 (2 ^ mu) st.data) (hpc : st.pc = Host.addrOf (k + 7730)) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st', Ready rt S σ T pool wp tb cell sc a m0 st.data X ps p w (2 ^ mu) mu st'.data → st'.pc = Host.addrOf (k + 7954) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  set rest := X ++ pb.blocks with hrest
  have hpow : 2 ^ mu < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) h31
  have hn0 : 0 < 2 ^ mu := Nat.two_pow_pos _
  obtain ⟨n, hn⟩ : ∃ n, n = 2 ^ mu := ⟨_, rfl⟩
  have heven : n % 2 = 0 := by obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h0); rw [hn, he, Nat.pow_succ]; exact Nat.mul_mod_left _ _
  rw [← hn] at hpow hn0 hT hroom w512 w88
  have hn64 : (BitVec.ofNat 64 n).toNat = n := nat64 (by omega)
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, cp, pp, BitVec.ofNat 64 n, pw, cw, BitVec.ofNat 64 n]
  have hA : WideAt m0 recFrame [] atA g := rfl
  refine seg_walk H hS8 hp h.kept wA hA none_extra hpc (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 r1 ↦ ?_, trivial⟩
  · simp only [atA, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨rfl, .inl ⟨rfl, by decide, w496⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, w504⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, word_nat w512⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, w464⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, w184⟩⟩,
      ⟨rfl, .inl ⟨rfl, by decide, word_nat w88⟩⟩]
  · exfalso
    have hz : BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = 0 := (test_zero hl1.2.1.1).mpr rfl
    rw [Weights.and_same] at hz
    have := congrArg BitVec.toNat hz
    rw [hn64] at this
    exact absurd this (Nat.ne_of_gt hn0)
  have okA : writesWithin wA.S1 [(0, 0, 8), (0, 24, 32), (0, 1512, 1520), (0, 1544, 1552)] = true ∧ hasWord atA wA.S1 0 (16 + 8) (.var 19) = true := by decide +kernel
  obtain ⟨M1, fw1, rg1, rp1⟩ := seg_leaf (own1 := [(pp, np), (pw, nw)] ++ rest) H hAr hS8 h.kept hA none_extra (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) okA.1 (frame_lim (by decide))
  have hW1 := h.step M1 (fun b hb ↦ List.mem_append_right _ hb) (by decide)
  have mp : (pp, np) ∈ [(pp, np), (pw, nw)] ++ rest := by simp
  have mw : (pw, nw) ∈ [(pp, np), (pw, nw)] ++ rest := by simp
  have hpl : p.toList.length = n := by rw [Array.length_toList, hT.1]
  have hwl : w.toList.length = n := by rw [Array.length_toList, hT.2]
  have hpoly1 := (Eqs.ofOwn M1.same (.inr ⟨(pp, np), mp, rfl, by rw [hpl]; exact hroom.1⟩)).es hpoly
  have hweight1 := (Eqs.ofOwn M1.same (.inr ⟨(pw, nw), mw, rfl, by rw [hwl]; exact hroom.2⟩)).es hweight
  have hnd0 := own_nodup h.kept.own h.kept.la
  have hne : pp ≠ pw := fun he ↦ (List.nodup_cons.mp hnd0).1 (own_inj h.kept.own h.kept.la mp mw he ▸ List.mem_cons_self)
  have hdi : reg st1.data .rdi = fr m0 1168 := rp1 .rdi (o := 1168) rfl
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 n := rg1 .rdx (v := .var 21) rfl
  have h8 : reg st1.data .r8 = BitVec.ofNat 64 n := rg1 .r8 (v := .var 24) rfl
  refine call_step (hround σ1 T pool wp { sc with lines := lines } p.toList w.toList htb) hl1.2.2.1
    (round_pre hE hI htb M1.kept hSr0 hdi (rg1 .rsi (v := .var 20) rfl) (by rw [hdx, hpl]; exact hn64) (rg1 .rcx (v := .var 22) rfl) (by rw [h8, hpl]; exact hn64) (hwl.trans hpl.symm) (by rw [hpl]; exact hn0) (by rw [hpl]; exact heven)
      hpoly1 hweight1 ⟨np, by rw [hpl]; exact hroom.1, mp⟩ ⟨nw, by rw [hpl]; exact hroom.2, mw⟩ hne) r1 (fun st2 p2 hsp2 hq2 r2 ↦ ?_) fun st' h1 h2 ↦ stop _ (rec_sub callee_round r1 hl1.2.2.1 h1 h2)
  rw [hl1.2.2.2] at p2
  obtain ⟨σ2, lines2, hk2, hf2, hs2, hmsg, hsv2⟩ := round_back H hAr M1.kept hSr hsp2 hdi hq2
  rw [Array.toArray_toList, Array.toArray_toList, ProverAsm.Model.Whir.Recursive.roundMsgLsb_eq] at hmsg
  have M2 := mid_of (own1 := [(pp, np), (pw, nw)] ++ rest) hk2 hf2 hs2 (fun _ h ↦ h) fun _ h ↦ h
  have hW2 := hW1.step M2 (fun b hb ↦ List.mem_append_right _ hb) (by decide)
  have M12 := M1.trans_keep M2
  -- To the loop.
  let g3 := gv st2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, BitVec.ofNat 64 n, pw, cw]
  have hA3 : WideAt m0 recFrame [] atB g3 := rfl
  obtain ⟨c1, c2⟩ := lz_small ⟨mu, h31⟩ (Nat.ne_of_gt h0)
  simp only [← hn] at c1 c2
  refine seg_walk H hS8 hp hW2.kept wB hA3 none_extra p2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial⟩ r2 ⟨fun st3 hl3 r3 ↦ ?_, fun st3 hl3 _ ↦ ?_, trivial⟩
  · simp only [atB, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    exacts [.inl rfl, .inr (.inr ((hsv2 .r15 rfl).trans (rg1 .r15 (v := .var 21) rfl)))]
  · simp only [atB, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    exacts [⟨rfl, .inl ⟨rfl, by decide, M12.word w464 (by decide) (by decide)⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, M12.word w184 (by decide) (by decide)⟩⟩]
  swap
  · have hc : (!(CmpOp.apply .eq .W32 (UnOp.apply .clz .W64 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 63))) = false := hl3.2.1.1
    rw [c2] at hc
    exact Bool.noConfusion hc
  have okB : writesWithin wB.S0 [(0, 16, 24), (0, 128, 144)] = true ∧ hasWord atB wB.S0 0 (8 + 8) (.var 21) = true := by decide +kernel
  obtain ⟨M3, fw3, rg3, -⟩ := seg_leaf (own1 := [(pp, np), (pw, nw)] ++ rest) H hAr hS8 hW2.kept hA3 none_extra (fun _ h ↦ h) hl3 (f' := recFrame) (o := 8) rfl (by omega) okB.1 (frame_lim (by decide))
  have hW3 := hW2.step M3 (fun b hb ↦ List.mem_append_right _ hb) (by decide)
  have M13 := M12.trans_keep M3
  have M23 := M2.trans_keep M3
  have hpoly3 := (Eqs.ofOwn M13.same (.inr ⟨(pp, np), mp, rfl, by rw [hpl]; exact hroom.1⟩)).es hpoly
  have hweight3 := (Eqs.ofOwn M13.same (.inr ⟨(pw, nw), mw, rfl, by rw [hwl]; exact hroom.2⟩)).es hweight
  rw [← hn] at cont
  refine cont st3 ⟨σ2, lines2, pb, sp, pp, pw, np, nw, cp, cw, hW3, ⟨hT, hroom, hpoly3, hweight3, (M3.frame.fr (o := 1168) (n := 48) (by decide) (by decide)).es hmsg⟩, ?_, rg3 .rbx (v := .var 20) rfl, rg3 .r15 (v := .var 19) rfl,
    M13.word w88 (by decide) (by decide), M23.word (fw1 okA.2) (by decide) (by decide), hcp, fw3 okB.2, hcw, (rg3 .r14 (v := _) rfl).trans c1⟩ hl3.2.2 r3
  exact (rg3 .r12 (v := .reg .r12) rfl).trans ((hsv2 .r12 rfl).trans (rg1 .r12 (v := .var 20) rfl))

end

#guard_axioms tail_start

end

end ProverAsm.Whir.Rec.Tail
