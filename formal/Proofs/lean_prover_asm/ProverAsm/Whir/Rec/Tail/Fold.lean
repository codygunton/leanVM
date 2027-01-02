module

public import ProverAsm.Whir.Rec.Tail.Send
public import ProverAsm.Whir.Rec.Rounds.Fold
import ProverAsm.Whir.Rec.Tail.Walks
import all ProverAsm.Whir.Rec.Tail.Walks
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Mle.Eval
import ProverAsm.Heavy

/-!
# The last level's sumcheck: the folds where more than two scalars are left (x86-64)

- `FoldedAt`: the state at directive 8168: the two new tables, and the old weight, which is still held.
- `way_free`: a walk that ends at a `free` of one of the tables' blocks, and the call.
- `tail_fold`: from the drawn challenge (directive 7991) to 8168, by `fold_and_msg_lsb`.
-/

namespace ProverAsm.Whir.Rec.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Whir.Rec.Rounds
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Model.Whir.Recursive (foldAndMsgLsb foldAndMsgLsb_eq msgSum)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- What the folds of a round write in the frame. -/
def wroteF : List (Nat × Nat) := [(48, 64), (88, 112), (224, 240), (560, 576), (1168, 1216), (3136, 3232)]

section
variable [Kraken.Labels]

/-- **The two tables** `p` and `w` of `n` scalars at `pp` and `pw`, in blocks of `np` and `nw` bytes, and the next message. -/
structure Tables (m0 : MachineData) (p w : Array E) (n : Nat) (pp pw : BitVec 64) (np nw : Nat) (m : MachineData) : Prop where
  sizes : p.size = n ∧ w.size = n
  room : 24 * n ≤ np ∧ 24 * n ≤ nw
  poly : EsAt m.dmem pp p.toList
  weight : EsAt m.dmem pw w.toList
  msg : EsAt m.dmem (fr m0 1168) [(msgSum p w).u0, (msgSum p w).u2]

/-- **Both tables are folded** (directive 8168), to `n` scalars. If a round is still to come (`live`), they are `p` and `w`. `pw`, `cw`: the old weight and its capacity; `r14`: the rounds left. -/
def FoldedAt (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mA : MachineData) (X : List (BitVec 64 × Nat)) (ps : ProverState)
    (live : Prop) (p w : Array E) (n : Nat) (pw : BitVec 64) (nw : Nat) (cw r14 : BitVec 64) (m : MachineData) : Prop :=
  ∃ σ' lines pb sp pf pg nf ng, ∃ cf cg : BitVec 64, Way rt S σ T pool wp tb cell sc a m0 mA X recFrame [(pw, nw), (pf, nf), (pg, ng)] ps σ' lines pb sp m ∧ (live → Tables m0 p w n pf pg nf ng m) ∧
    reg m .r13 = pg ∧ reg m .rbp = cg ∧ cg ≠ 0 ∧ FrWord m0 96 pf.toNat m ∧ FrWord m0 48 cf.toNat m ∧ cf ≠ 0 ∧ reg m .r15 = BitVec.ofNat 64 n ∧ FrWord m0 88 n m ∧
      reg m .rbx = pw ∧ FrWord m0 8 cw.toNat m ∧ reg m .r14 = r14

end

end

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {X P P' : List (BitVec 64 × Nat)} {k : Nat} {ps : ProverState} {pb : PsBufs} {sp : Sponge} {st st' s0 : MachineState} {R : MachineState → Prop} {L : List (Nat × Nat)}

/-- The tables' blocks in another order. -/
theorem Way.perm {f : Nat} {m : MachineData} (h : Way rt S σ T pool wp tb cell sc a m0 mA X f P ps σ1 lines pb sp m) (hp : P.Perm P') : Way rt S σ T pool wp tb cell sc a m0 mA X f P' ps σ1 lines pb sp m :=
  have hq := hp.append_right (X ++ pb.blocks)
  ⟨kept_sub h.kept (fun _ hb ↦ hq.mem_iff.mpr hb) (hq.nodup_iff.mp (own_nodup h.kept.own h.kept.la)), h.frame, h.os, h.holds, h.state⟩

/-- **The call of `free` at the end of a walk** from `st` to `st'`, with the block `b`. -/
theorem way_free (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0) (hAr : Args σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 8) (hSr : Sr + (recFrame + 8) ≤ S)
    {b : BitVec 64 × Nat} (h : Way rt S σ T pool wp tb cell sc a m0 mA X recFrame (b :: P) ps σ1 lines pb sp st.data)
    (M : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem (P ++ (X ++ pb.blocks)) (recFrame + 8) σ1 lines (b :: P ++ (X ++ pb.blocks)) L st'.data) (hL : within L wroteT = true)
    (hdi : reg st'.data .rdi = b.1) (hpc : st'.pc = Kraken.label! "free") (hr : Reaches s0 st')
    (cont : ∀ u σ', Way rt S σ T pool wp tb cell sc a m0 mA X recFrame P ps σ' lines pb sp u.data →
      Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem (P ++ (X ++ pb.blocks)) recFrame σ' lines (P ++ (X ++ pb.blocks)) L u.data →
      Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st'.data.dmem (P ++ (X ++ pb.blocks)) recFrame σ' lines (P ++ (X ++ pb.blocks)) [] u.data → u.pc = retOf st'.data →
      (∀ r, calleeSaved r = true → reg u.data r = reg st'.data r) → Reaches s0 u → Eventually (step1 Host.exe) R u) : Eventually (step1 Host.exe) R st' :=
  free_mid hfree H hAr hSr ((Mid.start M.kept).less fun b hb ↦ List.mem_cons_of_mem _ hb) (fun _ h ↦ h) hdi hpc hr fun u σ' N p' s' r' ↦ by
    have M' := M.trans_keep N
    rw [List.append_nil] at M'
    exact cont u σ' (h.step M' (fun b hb ↦ List.mem_append_right _ hb) hL) M' N p' s' r'

theorem frame_lim {lim : List (Nat × Nat × Nat)} (h : (lim.all fun p ↦ p.1 == 0 && Nat.ble (p.2.2 + 40) recFrame) = true) {es o o' : List (BitVec 64 × Nat)} (p : Nat × Nat × Nat) (hp : p ∈ lim) : (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨
    ∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∃ c ∈ o, c ∉ o' ∧ ∀ q, InRange r.1 r.2 q → InRange c.1 c.2 q := by
  have := List.all_eq_true.mp h _ hp
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
  exact .inl this

theorem ult_nat {a b : BitVec 64} (h : CmpOp.apply .ult .W64 a b = true) : a.toNat < b.toNat := by simpa [CmpOp.apply, low_W64, BitVec.ult] using h

theorem test_zero {x : BitVec 64} {c : Bool} (h : CmpOp.apply .eq .W64 x (BitVec.ofNat 64 0) = c) : x = 0 ↔ c = true := is_eq h

/-- **The folds of a round after which another one comes.** -/
theorem tail_fold (hp : Placed recCode k) (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb) (hfree : FreeSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) {pp pw cp cw : BitVec 64} {np nw n e : Nat} {p w : Array E} {r : E} (he : n = 2 ^ (e + 2)) (hn : n < 2 ^ 63)
    (h : Way rt S σ T pool wp tb cell sc a m0 mA X recFrame [(pp, np), (pw, nw)] ps σ1 lines pb sp st.data) (hT : p.size = n ∧ w.size = n) (hroom : 24 * n ≤ np ∧ 24 * n ≤ nw) (hpoly : EsAt st.data.dmem pp p.toList)
    (hweight : EsAt st.data.dmem pw w.toList) (hch : BytesAt st.data.dmem (fr m0 288) r.toBytes) (r12 : reg st.data .r12 = pp) (r15 : reg st.data .r15 = BitVec.ofNat 64 n) (rbx : reg st.data .rbx = pw)
    (w88 : FrWord m0 88 n st.data) (w16 : FrWord m0 16 cp.toNat st.data) (hcp : cp ≠ 0) (w8 : FrWord m0 8 cw.toNat st.data) (hpc : st.pc = Host.addrOf (k + 7991)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st', FoldedAt rt S σ T pool wp tb cell sc a m0 mA X ps True (foldPairsA r p) (foldPairsA r w) (2 ^ (e + 1)) pw nw cw (reg st.data .r14) st'.data → FrSame m0 recFrame frN wroteF st.data.dmem st'.data.dmem →
      st'.pc = Host.addrOf (k + 8168) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hn4 : 4 ≤ n := by rw [he, Nat.pow_succ, Nat.pow_succ]; have := Nat.two_pow_pos e; omega
  have hhalf : n / 2 = 2 ^ (e + 1) := by rw [he, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  set rest := X ++ pb.blocks with hrest
  -- The walk to the call.
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, pp, BitVec.ofNat 64 n, pw, BitVec.ofNat 64 n]
  have hA : WideAt m0 recFrame [] atF g := rfl
  refine seg_walk H hS8 hp h.kept wF hA none_extra hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨?_, ?_, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atF, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inr r12), .inr (.inr r15), .inr (.inr rbx)]
  · obtain rfl := List.mem_singleton.mp hw'
    exact ⟨rfl, .inl ⟨rfl, by decide, word_nat w88⟩⟩
  · trivial
  · rfl
  · -- Two scalars or fewer.
    exfalso
    have hc : (CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2) || CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2)) = true := hl1.2.1.1
    rcases Bool.or_eq_true_iff.mp hc with h | h
    · have := ult_nat h
      rw [nat64 (by omega), nat64 (by decide)] at this
      omega
    · have := congrArg BitVec.toNat ((is_eq h).mpr rfl)
      rw [nat64 (by omega), nat64 (by decide)] at this
      omega
  have hrg1 : (reg st1.data .rdi = fr m0 3136 ∧ reg st1.data .r9 = fr m0 288) ∧ reg st1.data .rsi = pp ∧ reg st1.data .rdx = BitVec.ofNat 64 n ∧ reg st1.data .rcx = pw ∧ reg st1.data .r8 = BitVec.ofNat 64 n := by
    obtain ⟨-, -, rg, rq⟩ := seg_leaf (own1 := [(pp, np), (pw, nw)] ++ rest) H hAr hS8 h.kept hA none_extra (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (frame_lim (by decide))
    exact ⟨⟨rq .rdi (o := 3136) rfl, rq .r9 (o := 288) rfl⟩, rg .rsi (v := .var 19) rfl, rg .rdx (v := .var 20) rfl, rg .rcx (v := .var 21) rfl, rg .r8 (v := .var 22) rfl⟩
  obtain ⟨M1, -, rg1, -⟩ := seg_leaf (own1 := [(pp, np), (pw, nw)] ++ rest) H hAr hS8 h.kept hA none_extra (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (frame_lim (by decide))
  obtain ⟨⟨hdi, h9⟩, hsi, hdx, hcx, h8⟩ := hrg1
  have hW1 := h.step M1 (fun b hb ↦ List.mem_append_right _ hb) (by decide)
  have mp : (pp, np) ∈ [(pp, np), (pw, nw)] ++ rest := by simp
  have mw : (pw, nw) ∈ [(pp, np), (pw, nw)] ++ rest := by simp
  have hpl : p.toList.length = n := by rw [Array.length_toList, hT.1]
  have hwl : w.toList.length = n := by rw [Array.length_toList, hT.2]
  have hpoly1 := (Eqs.ofOwn M1.same (.inr ⟨(pp, np), mp, rfl, by rw [hpl]; exact hroom.1⟩)).es hpoly
  have hweight1 := (Eqs.ofOwn M1.same (.inr ⟨(pw, nw), mw, rfl, by rw [hwl]; exact hroom.2⟩)).es hweight
  have hch1 := (M1.frame.fr (o := 288) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch
  have hnd0 := own_nodup h.kept.own h.kept.la
  have hne : pp ≠ pw := fun he ↦ (List.nodup_cons.mp hnd0).1 (own_inj h.kept.own h.kept.la mp mw he ▸ List.mem_cons_self)
  have hw24 : NoWrap (fr m0 288) 24 := (fr_lent H M1.kept hSr (o := 288) (n := 24) (by decide)).1
  have hn64 : (BitVec.ofNat 64 n).toNat = n := nat64 (by omega)
  refine call_step (hfold σ1 T pool wp { sc with lines := lines } p.toList w.toList r htb) hl1.2.2.1
    (fold_pre hE hI htb M1.kept hSr0 hdi hsi (by rw [hdx, hpl]; exact hn64) hcx (by rw [h8, hpl]; exact hn64) h9 (hwl.trans hpl.symm) ⟨e + 1, by rw [hpl, he]⟩ hpoly1 hweight1
      ⟨hw24, by simpa using hch1⟩ ⟨np, by rw [hpl]; exact hroom.1, mp⟩ ⟨nw, by rw [hpl]; exact hroom.2, mw⟩ hne) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st' h1 h2 ↦ stop _ (rec_sub callees_folds.1 hr1 hl1.2.2.1 h1 h2)
  rw [hl1.2.2.2] at hpc2
  -- `fold_and_msg_lsb` returned.
  obtain ⟨σ2, lines2, pf, pg, hk2, hf2, hs2, hv1, hu1, hv2, hu2, hmsg, hsv2⟩ := fold_back H hAr M1.kept hSr hsp2 hdi hq2
  have hval : foldAndMsgLsb p.toList.toArray w.toList.toArray r = (foldPairsA r p, foldPairsA r w, msgSum (foldPairsA r p) (foldPairsA r w)) := by rw [Array.toArray_toList, Array.toArray_toList, foldAndMsgLsb_eq]
  rw [hval] at hk2 hv1 hu1 hv2 hu2 hmsg
  have g2 : (foldPairsA r p).size = 2 ^ (e + 1) := by rw [ProverAsm.Mle.foldPairsA_size, hT.1, hhalf]
  have g3 : (foldPairsA r w).size = 2 ^ (e + 1) := by rw [ProverAsm.Mle.foldPairsA_size, hT.2, hhalf]
  simp only [g2, g3] at hk2 hu1 hu2
  set n' := 2 ^ (e + 1) with hn'
  have hn'0 : 0 < n' := Nat.two_pow_pos _
  have hnn : n = 2 * n' := by rw [he, hn', Nat.pow_succ 2 (e + 1), Nat.mul_comm]
  have hW2 := hW1.step (P' := [(pf, 24 * n'), (pg, 24 * n'), (pp, np), (pw, nw)]) (mid_of (own1 := [(pp, np), (pw, nw)] ++ rest) hk2 hf2 hs2 (fun _ h ↦ h) fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
    (fun b hb ↦ List.mem_append_right _ hb) (by decide)
  have hW2 := hW2.perm (List.perm_append_comm (l₁ := [(pf, 24 * n'), (pg, 24 * n')]) (l₂ := [(pp, np), (pw, nw)]))
  obtain ⟨c1, a1, a2, a3, a4, a5, p0, p8, p16⟩ := Rounds.vec_words hv1.1
  obtain ⟨c2, b1, b2, b3, b4, b5, q0, q8, q16⟩ := Rounds.vec_words hv2.1
  rw [Array.length_toList, g2] at a2 p16
  rw [Array.length_toList, g3] at b2 q16
  obtain ⟨u0, u1, u2, u3, u4, u5, wu0, wu1, wu2, wu3, wu4, wu5, hmcopy⟩ := es2_words m0 hmsg
  rw [← fr_off] at wu1 wu2 wu3 wu4 wu5
  have f16 : FrWord m0 16 cp.toNat st2.data := hf2.frWord (M1.word w16 (by decide) (by decide)) (by decide) (by decide)
  have f8 : FrWord m0 8 cw.toNat st2.data := hf2.frWord (M1.word w8 (by decide) (by decide)) (by decide) (by decide)
  have x12 : reg st2.data .r12 = pp := (hsv2 .r12 rfl).trans ((rg1 .r12 (v := .var 19) rfl))
  have xbx : reg st2.data .rbx = pw := (hsv2 .rbx rfl).trans ((rg1 .rbx (v := .var 21) rfl))
  have x14 : reg st2.data .r14 = reg st.data .r14 := (hsv2 .r14 rfl).trans ((rg1 .r14 (v := .reg .r14) rfl))
  -- To the `free` of the old polynomial.
  obtain ⟨hEx, hgw⟩ := got_region H hW2.kept (l := "free") (by decide)
  let g2' := gv st2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "free", pp, BitVec.ofNat 64 c1, pf, BitVec.ofNat 64 n', BitVec.ofNat 64 c2, pg, BitVec.ofNat 64 n', u0, u1, u2, u3, u4, u5, cp]
  have hA2 : WideAt m0 recFrame [(gotAddr "free", 8)] atG g2' := rfl
  refine seg_walk H hS8 hp hW2.kept wG hA2 hEx hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [atG, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    exacts [.inl rfl, .inr (.inr x12)]
  · simp only [atG, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨rfl, .inl ⟨rfl, by decide, p0⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, p8⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, p16⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, q0⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, q8⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, q16⟩⟩,
      ⟨rfl, .inl ⟨rfl, by decide, wu0⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, wu1⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, wu2⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, wu3⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, wu4⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, wu5⟩⟩,
      ⟨rfl, .inl ⟨rfl, by decide, f16⟩⟩, ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw⟩⟩]
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · exact absurd ((test_zero hl3.2.1.1).mpr rfl) hcp
  have okG : writesWithin wG.S1 [(0, 0, 8), (0, 56, 64), (0, 104, 112), (0, 96, 104), (0, 1176, 1224)] = true ∧ hasWord atG wG.S1 0 (48 + 8) (.var 20) = true ∧ hasWord atG wG.S1 0 (96 + 8) (.var 21) = true ∧
      hasWord atG wG.S1 0 (88 + 8) (.var 25) = true ∧ hasWord atG wG.S1 0 (1168 + 8) (.var 26) = true ∧ hasWord atG wG.S1 0 (1176 + 8) (.var 27) = true ∧ hasWord atG wG.S1 0 (1184 + 8) (.var 28) = true ∧
      hasWord atG wG.S1 0 (1192 + 8) (.var 29) = true ∧ hasWord atG wG.S1 0 (1200 + 8) (.var 30) = true ∧ hasWord atG wG.S1 0 (1208 + 8) (.var 31) = true := by decide +kernel
  obtain ⟨M3, fw3, rg3, -⟩ := seg_leaf (own1 := [(pw, nw), (pf, 24 * n'), (pg, 24 * n')] ++ rest) H hAr hS8 hW2.kept hA2 hEx (fun b hb ↦ List.mem_cons_of_mem _ hb) hl3 (f' := recFrame + 8) (o := 0) rfl (by omega) okG.1 (frame_lim (by decide))
  refine way_free hfree H hAr hSr hW2 M3 (by decide) (rg3 .rdi (v := .var 19) rfl) hl3.2.2.1 hr3 fun st4 σ4 hW4 M4 N4 hpc4 hsv4 hr4 ↦ ?_
  rw [hl3.2.2.2] at hpc4
  have mg3 : EsAt st3.data.dmem (fr m0 1168) _ := (hmcopy _ _ (fr_lent H M1.kept hSr (o := 1168) (n := 48) (by decide)).1 (fw3 okG.2.2.2.2.1) (by rw [← fr_off]; exact fw3 (o := 1176) okG.2.2.2.2.2.1) (by rw [← fr_off]; exact fw3 (o := 1184) okG.2.2.2.2.2.2.1)
    (by rw [← fr_off]; exact fw3 (o := 1192) okG.2.2.2.2.2.2.2.1) (by rw [← fr_off]; exact fw3 (o := 1200) okG.2.2.2.2.2.2.2.2.1) (by rw [← fr_off]; exact fw3 (o := 1208) okG.2.2.2.2.2.2.2.2.2)).1
  let g5 := gv st4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA5 : WideAt m0 recFrame [] (atN 8020 0) g5 := rfl
  refine seg_walk H hS8 hp hW4.kept wG2 hA5 none_extra hpc4 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial⟩ hr4 ⟨fun st5 hl5 hr5 ↦ ?_, trivial⟩
  obtain ⟨M5, -, rg5, -⟩ := seg_leaf (own1 := [(pw, nw), (pf, 24 * n'), (pg, 24 * n')] ++ rest) H hAr hS8 hW4.kept hA5 none_extra (fun _ h ↦ h) hl5 (f' := recFrame) (o := 8) rfl (by omega) (lim := []) (by decide +kernel) (frame_lim (by decide))
  have hW5 := hW4.step M5 (fun b hb ↦ List.mem_append_right _ hb) (by decide)
  have k5 : ∀ {o : Nat} {v : Nat}, FrWord m0 o v st3.data → o + 8 ≤ frN → FrWord m0 o v st5.data := fun hw ho ↦ M5.word (N4.word hw rfl ho) rfl ho
  have r5 : ∀ {r : Reg64} {v : Sym}, calleeSaved r = true → wG.S1.reg r = some v → wG2.S0.reg r = some (.reg r) → reg st5.data r = v.eval (atG.envAt k g2' st2.data) := fun hc h3 h5 ↦
    (rg5 _ h5).trans ((hsv4 _ hc).trans (rg3 _ h3))
  have nz : ∀ {c : Nat}, c < 2 ^ 63 → n' ≤ c → BitVec.ofNat 64 c ≠ 0 := fun h1 h2 h0 ↦ by
    have := congrArg BitVec.toNat h0
    rw [nat64 (by omega)] at this
    have : _ = 0 := this
    omega
  have same25 : OwnSame [(pf, 24 * n'), (pg, 24 * n')] st2.data.dmem st5.data.dmem := (M4.same.sub fun b hb ↦ List.mem_append_left _ (List.mem_cons_of_mem _ hb)).trans (M5.same.sub fun b hb ↦ List.mem_append_left _ (List.mem_cons_of_mem _ hb))
  refine cont st5 ⟨σ4, lines2, pb, sp, pf, pg, _, _, BitVec.ofNat 64 c1, BitVec.ofNat 64 c2, hW5, fun _ ↦ ⟨⟨g2, g3⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩, ?_, ?_, ?_⟩, r5 rfl (v := .var 24) rfl rfl, r5 rfl (v := .var 23) rfl rfl, nz b1 b2, k5 (fw3 okG.2.2.1) (by decide), k5 (fw3 okG.2.1) (by decide), nz a1 a2,
    r5 rfl (v := .var 22) rfl rfl, ?_, (r5 rfl (v := .reg .rbx) rfl rfl).trans xbx, k5 (M3.word f8 (by decide) (by decide)) (by decide), (r5 rfl (v := .reg .r14) rfl rfl).trans x14⟩ ?_ hl5.2.2 hr5
  · exact (Eqs.ofOwn same25 (.inr ⟨_, List.mem_cons_self, rfl, by rw [Array.length_toList, g2]⟩)).es hv1.2
  · exact (Eqs.ofOwn same25 (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, by rw [Array.length_toList, g3]⟩)).es hv2.2
  · exact (M5.frame.fr (o := 1168) (n := 48) (by decide) (by decide)).es ((N4.frame.fr (o := 1168) (n := 48) (by decide) (by decide)).es mg3)
  · have := k5 (fw3 okG.2.2.2.1) (by decide)
    rwa [show (Sym.eval (atG.envAt k g2' st2.data) (.var 25)).toNat = n' from nat64 (by omega)] at this
  · exact ((((M1.frame.trans hf2).trans M4.frame).trans M5.frame)).mono (by decide)

end

#guard_axioms tail_fold

end

end ProverAsm.Whir.Rec.Tail
