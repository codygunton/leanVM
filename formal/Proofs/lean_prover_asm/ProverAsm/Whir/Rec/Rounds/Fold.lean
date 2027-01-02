module

public import ProverAsm.Whir.Rec.Rounds.State
public import ProverAsm.Whir.Rec.Rounds.Back
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Whir.Rec.Rounds.FreeWalk
import ProverAsm.Model.Whir.Recursive.Equiv
import ProverAsm.Transcript.X64Tier.Common
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# A round of a level: the folds (x86-64)

`fold_mid`: in a round that is not the last, from the drawn challenge (directive 2377) each run comes to directive 2420 with both tables folded at it, the next round's message, and the old tables free.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.OpenLater
open ProverAsm.Model.Whir.Recursive (LevelState msgSum foldAndMsgLsb foldAndMsgLsb_eq)
open ProverAsm.Model.Transcript (Holds ProverState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The challenge of round `j`. -/
def roundR (before : LevelState) (j : Nat) : E :=
  let s := roundIter keccakF1600 before j
  (((s.ps.addScalar keccakF1600 (msgSum s.p s.w).u0).addScalar keccakF1600 (msgSum s.p s.w).u2).sample keccakF1600).1

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mA : MachineData) (mid : List (BitVec 64 × Nat)) (rb : BitVec 64)
  (before : LevelState) (j : Nat) (m : MachineData)

/-- **Round `j` has its challenge** (directive 2377). -/
def DrawnAt : Prop :=
  ∃ σ' lines pb sp pp pw np nw, let s := roundIter keccakF1600 before j; let n := 2 ^ (before.mu - j)
    (24 * n ≤ np ∧ 24 * n ≤ nw) ∧ RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb recFrame [(pp, np), (pw, nw)] (roundIter keccakF1600 before (j + 1)).ps (j + 1) s.rs σ' lines pb sp m ∧ Tabs m0 n pp pw s.p s.w m ∧
      BytesAt m.dmem (fr m0 752) (roundR before j).toBytes ∧ reg m .r13 = fr m0 3136 ∧ (reg m .r14).toNat = n

/-- **Round `j` has folded its tables** (directive 2420): the folded weight and its capacity are in RBP and R13. -/
def FoldedAt : Prop :=
  ∃ σ' lines pb sp pp pw, let s := roundIter keccakF1600 before (j + 1); let n := 2 ^ (before.mu - (j + 1))
    RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb recFrame [(pp, 24 * n), (pw, 24 * n)] s.ps (j + 1) (roundIter keccakF1600 before j).rs σ' lines pb sp m ∧
      VecEAt m.dmem (fr m0 496) pp s.p.toList ∧ EsAt m.dmem pw s.w.toList ∧ reg m .rbp = pw ∧ reg m .r13 ≠ 0 ∧ (reg m .r14).toNat = n ∧ BytesAt m.dmem (fr m0 752) (roundR before j).toBytes ∧
      (j + 1 < 4 → MsgAt m0 1168 s m)

end

end

/-! ## The templates -/

public section

theorem oneD (c : Nat) : OneRegion (atD c) recFrame 8 := ⟨rfl, rfl, rfl, ⟨[1504, 752, 3136], rfl, by decide⟩, rfl, rfl, fun w hw ↦ by
  simp only [atD, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, Nat.le_add_left _ _⟩⟩

theorem wD_run : ∀ c, 1 ≤ c → c ≤ 3 → run recCode jt cuts (atD c).i (atD c).S = some [⟨[], wD c, .call "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir16fold_and_msg_lsb" 2392⟩]
  | 1, _, _ => wD1
  | 2, _, _ => wD2
  | 3, _, _ => wD3
  | 0, h, _ => absurd h (by decide)
  | c + 4, _, h => absurd h (by omega)

theorem callees_folds : "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir16fold_and_msg_lsb" ∈ recCallees ∧ "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir8fold_lsb" ∈ recCallees :=
  ⟨callee_of_site 2391 (by decide +kernel) (by decide +kernel), callee_of_site 2347 (by decide +kernel) (by decide +kernel)⟩

theorem al {L : List Bool} (h : L.all id = true) (i : Nat) {b : Bool} (hi : L[i]? = some b) : b = true := List.all_eq_true.mp h b (List.mem_of_getElem? hi)

theorem rgv {S : SState} {r : Reg64} {v : NativeRustcX64.Sym} (h : rg S r v = true) : S.reg r = some v := by simpa [rg] using h

/-- Two scalars are six words, and a copy of the words is a copy of the scalars. -/
theorem es2_words [Kraken.Labels] (m0 : MachineData) {d : DataMem} {x : BitVec 64} {u v : E} (h : EsAt d x [u, v]) : ∃ w0 w1 w2 w3 w4 w5 : BitVec 64, WordAt d x 8 w0.toNat ∧ WordAt d (off x 8) 8 w1.toNat ∧ WordAt d (off x 16) 8 w2.toNat ∧
    WordAt d (off x 24) 8 w3.toNat ∧ WordAt d (off x 32) 8 w4.toNat ∧ WordAt d (off x 40) 8 w5.toNat ∧ ∀ d' y, NoWrap y 48 → WordAt d' y 8 w0.toNat → WordAt d' (off y 8) 8 w1.toNat → WordAt d' (off y 16) 8 w2.toNat →
      WordAt d' (off y 24) 8 w3.toNat → WordAt d' (off y 32) 8 w4.toNat → WordAt d' (off y 40) 8 w5.toNat → EsAt d' y [u, v] ∧ BytesAt d' y u.toBytes ∧ BytesAt d' (off y 24) v.toBytes := by
  have hlu : u.toBytes.length = 24 := NativeProver.Transcript.length_toBytes u
  have hlv : v.toBytes.length = 24 := NativeProver.Transcript.length_toBytes v
  have hb : BytesAt d x (u.toBytes ++ v.toBytes) := by simpa using h.2
  have hu : BytesAt d x u.toBytes := fun i hi ↦ by
    have := hb i (by rw [List.length_append]; omega)
    rwa [List.getElem_append_left hi] at this
  have hv : BytesAt d (off x 24) v.toBytes := by
    have := ProverAsm.Transcript.X64Tier.BytesAt.drop hb 24
    rwa [List.drop_left' hlu] at this
  have oo : ∀ (z : BitVec 64) (p q : Nat), off (off z p) q = off z (p + q) := fun z p q ↦ by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨w0, w1, w2, a0, a1, a2, hc1⟩ := e_words m0 hu
  obtain ⟨w3, w4, w5, a3, a4, a5, hc2⟩ := e_words m0 hv
  rw [oo] at a4 a5
  refine ⟨w0, w1, w2, w3, w4, w5, a0, a1, a2, a3, a4, a5, fun d' y hw b0 b1 b2 b3 b4 b5 ↦ ?_⟩
  have h1 := hc1 d' y b0 b1 b2
  have h2 := hc2 d' (off y 24) b3 (by rw [oo]; exact b4) (by rw [oo]; exact b5)
  refine ⟨⟨hw, ?_⟩, h1, h2⟩
  simpa using ProverAsm.Transcript.X64Tier.BytesAt.append h1 (by rw [hlu]; exact h2)

/-- One block taken out of a list of different ones. -/
theorem take_out {α : Type} {X Y : List α} {b : α} (h : (X ++ b :: Y).Nodup) : (∀ c ∈ X ++ Y, c ∈ X ++ b :: Y ∧ c ≠ b) ∧ (X ++ Y).Nodup := by
  have h' := List.nodup_middle.mp h
  obtain ⟨h1, h2⟩ := List.nodup_cons.mp h'
  exact ⟨fun c hc ↦ ⟨by rcases List.mem_append.mp hc with hc | hc <;> simp [hc], fun e ↦ h1 (e ▸ hc)⟩, h2⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {mid : List (BitVec 64 × Nat)} {rb : BitVec 64} {k j : Nat} {before : LevelState} {s0 st : MachineState}

/-- **The folds of a round that is not the last.** -/
theorem fold_mid (hp : Placed recCode k) (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb) (hfree : FreeSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu)
    (hmu : 4 ≤ before.mu) (hmu' : before.mu ≤ 31) (hj : j < 3) (h : DrawnAt rt S σ T pool wp tb cell sc a m0 mA mid rb before j st.data) (hpc : st.pc = Host.addrOf (k + 2377)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2420) ∧ FoldedAt rt S σ T pool wp tb cell sc a m0 mA mid rb before j st'.data) ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨σ1, lines, pb, sp, pp, pw, np, nw, hnw, hB, hT, hch, h13, h14⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := j) (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := j + 1) (by omega)
  set s := roundIter keccakF1600 before j with hs
  set s' := roundIter keccakF1600 before (j + 1) with hs'
  set n := 2 ^ (before.mu - j) with hn
  set n' := 2 ^ (before.mu - (j + 1)) with hn'
  have hnn : n = 2 * n' := by rw [hn, hn', show before.mu - j = before.mu - (j + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hn0 : 0 < n' := Nat.two_pow_pos _
  have hnl : n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  set r := roundR before j with hrdef
  have hsp : s'.p = foldPairsA r s.p := rfl
  have hsw : s'.w = foldPairsA r s.w := rfl
  set rest := (rb, 96) :: (mid ++ pb.blocks) with hrest
  have hrs4 : s.rs.length ≤ 4 := by rw [f4]; omega
  -- The walk to the call.
  obtain ⟨cap, hc63, hcl, hpp0, hpp8, hcU, c0, c8, c16⟩ := vec_words hT.poly.1
  obtain ⟨e0, e1, e2, we0, we1, we2, hcopy⟩ := e_words m0 hch
  rw [← fr_off] at we1 we2
  have hplen : s.p.toList.length = n := by rw [Array.length_toList, f2]
  have hwlen : s.w.toList.length = n := by rw [Array.length_toList, f3]
  let g := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg st.data .r14, pp, BitVec.ofNat 64 s.p.toList.length, pw, e0, e1, e2]
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have okD := List.all_eq_true.mp wD_ok (j + 1) (by simp; omega)
  rw [Bool.and_eq_true] at okD
  obtain ⟨okw, okD⟩ := okD
  refine frame_walk H hAr hB.kept hS8 hp (wD_run (j + 1) (by omega) (by omega)) (oneD (j + 1)) hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨?_, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atD, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · refine hB.kept.rsp.trans ((ptr_slot (oneD (j + 1)) hg 0).trans ?_).symm
      simp [slot]
    · exact hB.r12
    · exact hB.r15
    · exact h13.trans (ptr_slot (oneD (j + 1)) hg 3136).symm
    · rfl
  · simp only [atD, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c8
    · exact c16
    · exact hT.wp
    · exact we0
    · exact we1
    · exact we2
  · have e : (atD (j + 1)).ret = 2392 := ite_eq_left (by omega)
    show _ = (Host.addrOf (k + 2392)).toBitVec
    rw [← e]
    rfl
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hB.kept (by omega) hS8 (oneD (j + 1)) hg hl1 (rgv (al okD 0 rfl)) (by omega) okw (by decide)
  have hs1 := ownSame_off hx1 (off_stack H hB.kept)
  have hs1' := hs1.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hB1 := hB.move hk1 hf1 (by decide) hs1 (fun b hb ↦ List.mem_append_right _ hb) ((leaf_reg hl1 (rgv (al okD 8 rfl))).trans hB.r12.symm) ((leaf_reg hl1 (rgv (al okD 9 rfl))).trans hB.r15.symm) hrs4
  have hT1 := hT.move hf1 (by decide) hs1' hnw (by simp) (by simp)
  have hreg := fun {r : Reg64} {v : NativeRustcX64.Sym} (i : Nat) (h : _) ↦ leaf_reg (r := r) (v := v) hl1 (rgv (al okD i h))
  have fr1 := fun {o : Nat} {v : NativeRustcX64.Sym} (h : hasWord (atD (j + 1)) (wD (j + 1)) 0 (o + 8) v = true) ↦ leaf_fr (oneD (j + 1)) hg hl1 h
  have hr1504 : BytesAt st1.data.dmem (fr m0 1504) r.toBytes := hcopy _ _ (fr1 (o := 1504) (al okD 10 rfl)) (by rw [← fr_off]; exact fr1 (o := 1512) (al okD 11 rfl)) (by rw [← fr_off]; exact fr1 (o := 1520) (al okD 12 rfl))
  have hch1 : BytesAt st1.data.dmem (fr m0 752) r.toBytes := (hf1.fr (o := 752) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch
  have hnd0 := own_nodup hB.kept.own hB.kept.la
  have hne : pp ≠ pw := fun he ↦ by
    have := own_inj hB.kept.own hB.kept.la (b := (pp, np)) (b' := (pw, nw)) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) he
    exact (List.nodup_cons.mp hnd0).1 (this ▸ List.mem_cons_self)
  have hlt : n < 2 ^ 64 := by omega
  have hw24 : NoWrap (fr m0 1504) 24 := (fr_lent H hk1 hSr (o := 1504) (n := 24) (by decide)).1
  have hrdi : reg st1.data .rdi = fr m0 3136 := (hreg 1 rfl).trans (ptr_slot (oneD (j + 1)) hg 3136)
  refine call_step (hfold σ1 T pool wp { sc with lines := lines } s.p.toList s.w.toList r htb) hl1.2.2.1
    (fold_pre hE hI htb hk1 hSr0 hrdi (hreg 2 rfl) (by rw [hreg 3 rfl]; exact toNat64 (by rw [hplen]; exact hlt)) (hreg 4 rfl)
      (by rw [hreg 5 rfl, hplen]; exact h14) ((hreg 6 rfl).trans (ptr_slot (oneD (j + 1)) hg 1504)) (hwlen.trans hplen.symm) ⟨before.mu - (j + 1), by rw [hplen, hn]; congr 1; omega⟩ hT1.poly.2 hT1.weight
      ⟨hw24, by simpa using hr1504⟩ ⟨np, by rw [hplen]; exact hnw.1, List.mem_cons_self⟩ ⟨nw, by rw [hplen]; exact hnw.2, List.mem_cons_of_mem _ List.mem_cons_self⟩ hne) hr1
    (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_) fun st' h1 h2 ↦ .inr (rec_sub callees_folds.1 hr1 hl1.2.2.1 h1 h2)
  rw [hl1.2.2.2] at hpc2
  -- `fold_and_msg_lsb` returned.
  obtain ⟨σ2, lines2, pf, pg, hk2, hf2, hs2, hv1, hu1, hv2, hu2, hmsg, hsv2⟩ := fold_back H hAr hk1 hSr hsp2 hrdi hq2
  have hval : foldAndMsgLsb s.p.toList.toArray s.w.toList.toArray r = (s'.p, s'.w, msgSum s'.p s'.w) := by rw [Array.toArray_toList, Array.toArray_toList, foldAndMsgLsb_eq, hsp, hsw]
  rw [hval] at hk2 hv1 hu1 hv2 hu2 hmsg
  simp only [g2, g3] at hk2 hu1 hu2
  have hs2' := hs2.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hB2 := hB1.move (P' := [(pf, 24 * n'), (pg, 24 * n'), (pp, np), (pw, nw)]) hk2 hf2 (by decide) hs2 (fun b hb ↦ List.mem_append_right _ hb) (hsv2 .r12 rfl) (hsv2 .r15 rfl) hrs4
  have hch2 := (hf2.fr (o := 752) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch1
  have hcap2 : FrWord m0 496 (BitVec.ofNat 64 cap).toNat st2.data := hf2.frWord (hf1.frWord c0 (by decide) (by decide)) (by decide) (by decide)
  have hwp2 : FrWord m0 464 pw.toNat st2.data := hf2.frWord (hf1.frWord hT.wp (by decide) (by decide)) (by decide) (by decide)
  obtain ⟨cw, hcw0, hcw⟩ := hT.wc
  have hwc2 : FrWord m0 184 cw.toNat st2.data := hf2.frWord (hf1.frWord hcw (by decide) (by decide)) (by decide) (by decide)
  obtain ⟨cp', a1, a2, a3, a4, a5, p0, p8, p16⟩ := vec_words hv1.1
  obtain ⟨cq', b1, b2, b3, b4, b5, q0, q8, q16⟩ := vec_words hv2.1
  obtain ⟨u0, u1, u2, u3, u4, u5, wu0, wu1, wu2, wu3, wu4, wu5, hmcopy⟩ := es2_words m0 hmsg
  rw [← fr_off] at wu1 wu2 wu3 wu4 wu5
  have hbx2 : reg st2.data .rbx = pp := (hsv2 .rbx rfl).trans (hreg 7 rfl)
  -- To the first `free`.
  set N1 := (pf, 24 * n') with hN1
  set N2 := (pg, 24 * n') with hN2
  set B1 := (pp, np) with hB1'
  set B2 := (pw, nw) with hB2'
  have hnd2 : ([N1, N2] ++ B1 :: (B2 :: rest)).Nodup := own_nodup hk2.own hk2.la
  have t1 := take_out hnd2
  have t2 := take_out (X := [N1, N2]) (b := B2) (Y := rest) t1.2
  obtain ⟨okF1, okF⟩ := wF_ok
  refine walk_free hp hfree hSr H hAr hB2.kept rfl rfl rfl rfl [1504] rfl (by decide)
    (ws := [(3136, .var 20), (3144, .var 21), (3152, .var 22), (3160, .var 23), (3168, .var 24), (3176, .var 25), (3184, .var 26), (3192, .var 27), (3200, .var 28), (3208, .var 29), (3216, .var 30), (3224, .var 31),
      (496, .var 32)]) rfl rfl wF rfl
    (vs := [pp, BitVec.ofNat 64 cp', pf, BitVec.ofNat 64 s'.p.toList.length, BitVec.ofNat 64 cq', pg, BitVec.ofNat 64 s'.w.toList.length, u0, u1, u2, u3, u4, u5, BitVec.ofNat 64 cap]) hpc2 hr2 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ?_
    okF1 (by decide) (rgv (al okF 0 rfl)) (rgv (al okF 1 rfl)) (p := pp) (n := np) (by simp [hB1']) rfl t1.1 t1.2 fun st4 σ4 hpc4 hk4 hf4 hs4 hrg4 hwd4 hr4 ↦ ?_
  · obtain rfl := List.mem_singleton.mp hp'
    exact hbx2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [p0, p8, p16, q0, q8, q16, wu0, wu1, wu2, wu3, wu4, wu5, hcap2]
  · show BitVec.ofNat 64 cap ≠ 0
    intro h0
    have := congrArg BitVec.toNat h0
    rw [toNat64 (by omega)] at this
    have : cap = 0 := this
    omega
  have hB4 := hB2.move (P' := [N1, N2, B2]) hk4 hf4 (by decide) hs4 (fun b hb ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hb)) (hrg4 .r12 _ rfl (rgv (al okF 2 rfl))) (hrg4 .r15 _ rfl (rgv (al okF 3 rfl))) hrs4
  have hs4' := hs4.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hwp4 := hf4.frWord hwp2 (by decide) (by decide)
  have hwc4 := hf4.frWord hwc2 (by decide) (by decide)
  have hch4 := (hf4.fr (o := 752) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch2
  have hp4 := (Eqs.ofOwn hs4' (.inr ⟨N1, by simp, rfl, by rw [Array.length_toList, g2]⟩)).es hv1.2
  have hw4 := (Eqs.ofOwn hs4' (.inr ⟨N2, by simp, rfl, by rw [Array.length_toList, g3]⟩)).es hv2.2
  have hmsg4 : MsgAt m0 1168 s' st4.data := (hmcopy _ _ (fr_lent H hk1 hSr (o := 1168) (n := 48) (by decide)).1 (hwd4 1168 _ (al okF 10 rfl) (by decide)) (by rw [← fr_off]; exact hwd4 1176 _ (al okF 11 rfl) (by decide))
    (by rw [← fr_off]; exact hwd4 1184 _ (al okF 12 rfl) (by decide)) (by rw [← fr_off]; exact hwd4 1192 _ (al okF 13 rfl) (by decide)) (by rw [← fr_off]; exact hwd4 1200 _ (al okF 14 rfl) (by decide))
    (by rw [← fr_off]; exact hwd4 1208 _ (al okF 15 rfl) (by decide))).1
  -- The second `free`.
  obtain ⟨okP1, okP⟩ := wP_ok
  refine walk_free hp hfree hSr H hAr hB4.kept rfl rfl rfl rfl [496, 1504] rfl (by decide) (ws := [(1504, .var 20), (1512, .var 21), (1520, .var 22), (184, .var 23), (464, .var 24)]) rfl (rgs := []) rfl wP rfl
    (vs := [0, BitVec.ofNat 64 cp', pf, BitVec.ofNat 64 s'.p.toList.length, cw, pw]) hpc4 hr4 (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun w hw ↦ ?_) hcw0
    okP1 (by decide) (rgv (al okP 0 rfl)) (rgv (al okP 1 rfl)) (p := pw) (n := nw) (by simp [hB2']) rfl t2.1 t2.2 fun st5 σ5 hpc5 hk5 hf5 hs5 hrg5 hwd5 hr5 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [hwd4 1504 _ (al okF 7 rfl) (by decide), hwd4 1512 _ (al okF 8 rfl) (by decide), hwd4 1520 _ (al okF 9 rfl) (by decide), hwc4, hwp4]
  have hB5 := hB4.move (P' := [N1, N2]) hk5 hf5 (by decide) hs5 (fun b hb ↦ List.mem_append_right _ hb) (hrg5 .r12 _ rfl (rgv (al okP 2 rfl))) (hrg5 .r15 _ rfl (rgv (al okP 3 rfl))) hrs4
  have hs5' := hs5.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  refine .done _ (.inl ⟨hpc5, σ5, lines2, pb, sp, pf, pg, hB5, ⟨vec_of (hwd5 496 _ (al okP 7 rfl) (by decide)) (hwd5 504 _ (al okP 8 rfl) (by decide)) (hwd5 512 _ (al okP 9 rfl) (by decide)) a1 a2 a3 a4, ?_⟩, ?_, ?_, ?_, ?_, ?_, fun _ ↦ ?_⟩)
  · exact (Eqs.ofOwn hs5' (.inr ⟨N1, by simp, rfl, by rw [Array.length_toList, g2]⟩)).es hp4
  · exact (Eqs.ofOwn hs5' (.inr ⟨N2, by simp, rfl, by rw [Array.length_toList, g3]⟩)).es hw4
  · exact (hrg5 .rbp _ rfl (rgv (al okP 5 rfl))).trans (hrg4 .rbp _ rfl (rgv (al okF 5 rfl)))
  · rw [(hrg5 .r13 _ rfl (rgv (al okP 4 rfl))).trans (hrg4 .r13 _ rfl (rgv (al okF 4 rfl)))]
    show BitVec.ofNat 64 cq' ≠ 0
    intro h0
    have := congrArg BitVec.toNat h0
    rw [toNat64 (by omega)] at this
    have : cq' = 0 := this
    rw [Array.length_toList, g3] at b2
    omega
  · rw [(hrg5 .r14 _ rfl (rgv (al okP 6 rfl))).trans (hrg4 .r14 _ rfl (rgv (al okF 6 rfl)))]
    show (BitVec.ofNat 64 s'.w.toList.length).toNat = n'
    rw [Array.length_toList, g3]
    exact toNat64 (by omega)
  · exact (hf5.fr (o := 752) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch4
  · exact (hf5.fr (o := 1168) (n := 48) (by decide) (by decide)).es hmsg4

end

end

#guard_axioms fold_mid

end ProverAsm.Whir.Rec.Rounds
