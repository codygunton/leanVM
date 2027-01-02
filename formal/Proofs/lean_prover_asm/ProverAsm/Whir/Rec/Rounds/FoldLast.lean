module

public import ProverAsm.Whir.Rec.Rounds.Fold
public import ProverAsm.Whir.Rec.Rounds.Back
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Whir.Rec.Rounds.FreeWalk
import ProverAsm.Transcript.X64Tier.Common
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# The last round of a level: the folds (x86-64)

`fold_last`: from the drawn challenge (directive 2377) each run comes to directive 2420 with both tables folded at it by two calls of `fold_lsb`, and the old tables free.
-/

namespace ProverAsm.Whir.Rec.Rounds

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.OpenLater
open ProverAsm.Model.Whir.Recursive (LevelState msgSum foldLsb foldLsb_eq)
open ProverAsm.Model.Transcript (Holds ProverState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)

set_option linter.unusedSectionVars false

theorem oneD4 : OneRegion (atD 4) recFrame 8 := oneD 4
theorem oneX : OneRegion atX recFrame 8 := ⟨rfl, rfl, rfl, ⟨[752, 3136], rfl, by decide⟩, rfl, rfl, by decide⟩

@[expose] public section

/-- **The last round has both folded tables** (directive 2357), the old ones still held. -/
def TwoAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mA : MachineData) (mid : List (BitVec 64 × Nat)) (rb : BitVec 64)
    (before : LevelState) (m : MachineData) : Prop :=
  ∃ σ' lines pb sp pf pg pp pw np nw, let s := roundIter keccakF1600 before 3; let s' := roundIter keccakF1600 before (3 + 1); let n := 2 ^ (before.mu - 3); let n' := 2 ^ (before.mu - (3 + 1))
    (24 * n ≤ np ∧ 24 * n ≤ nw) ∧ RoundBase rt S σ T pool wp tb cell sc a m0 mA mid rb recFrame [(pg, 24 * n'), (pf, 24 * n'), (pp, np), (pw, nw)] s'.ps (3 + 1) s.rs σ' lines pb sp m ∧ Tabs m0 n pp pw s.p s.w m ∧
      VecEAt m.dmem (fr m0 1504) pf s'.p.toList ∧ VecEAt m.dmem (fr m0 288) pg s'.w.toList ∧ reg m .rbx = pp ∧ BytesAt m.dmem (fr m0 752) (roundR before 3).toBytes

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {mid : List (BitVec 64 × Nat)} {rb : BitVec 64} {k kl : Nat} {before : LevelState} {s0 st : MachineState}

/-- **The two calls of `fold_lsb`.** -/
theorem lsb_two (hp : Placed recCode k) (hlsb : ProverX64V3Clmul.Whir.FoldLsbFn.FoldLsbSpec kl rt Sr cell tb sc.off) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu)
    (hmu : 4 ≤ before.mu) (hmu' : before.mu ≤ 31) (h : DrawnAt rt S σ T pool wp tb cell sc a m0 mA mid rb before 3 st.data) (hpc : st.pc = Host.addrOf (k + 2377)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2357) ∧ TwoAt rt S σ T pool wp tb cell sc a m0 mA mid rb before st'.data) ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨σ1, lines, pb, sp, pp, pw, np, nw, hnw, hB, hT, hch, h13, h14⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := 3) (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := 3 + 1) (by omega)
  set s := roundIter keccakF1600 before 3 with hs
  set s' := roundIter keccakF1600 before (3 + 1) with hs'
  set n := 2 ^ (before.mu - 3) with hn
  set n' := 2 ^ (before.mu - (3 + 1)) with hn'
  have hnn : n = 2 * n' := by rw [hn, hn', show before.mu - 3 = before.mu - (3 + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hn0 : 0 < n' := Nat.two_pow_pos _
  have hnl : n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  have hhalf : n / 2 = n' := by omega
  set r := roundR before 3 with hrdef
  have hsp : s'.p = foldPairsA r s.p := rfl
  have hsw : s'.w = foldPairsA r s.w := rfl
  set rest := (rb, 96) :: (mid ++ pb.blocks) with hrest
  have hrs4 : s.rs.length ≤ 4 := by rw [f4]; decide
  -- The walk to the first call.
  obtain ⟨cap, hc63, hcl, hpp0, hpp8, hcU, c0, c8, c16⟩ := vec_words hT.poly.1
  obtain ⟨e0, e1, e2, we0, we1, we2, hcopy⟩ := e_words m0 hch
  rw [← fr_off] at we1 we2
  have hplen : s.p.toList.length = n := by rw [Array.length_toList, f2]
  have hwlen : s.w.toList.length = n := by rw [Array.length_toList, f3]
  let g := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg st.data .r14, pp, BitVec.ofNat 64 s.p.toList.length, pw, e0, e1, e2]
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  obtain ⟨okw, okD⟩ := wD4_ok
  refine frame_walk H hAr hB.kept hS8 hp wD4 oneD4 hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨rfl, trivial⟩ hr ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atD, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · refine hB.kept.rsp.trans ((ptr_slot oneD4 hg 0).trans ?_).symm
      simp [slot]
    · exact hB.r12
    · exact hB.r15
    · exact h13.trans (ptr_slot oneD4 hg 3136).symm
    · rfl
  · simp only [atD, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [c8, c16, hT.wp, we0, we1, we2]
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hB.kept (by omega) hS8 oneD4 hg hl1 (rgv (al okD 0 rfl)) (by omega) okw (by decide)
  have hs1 := ownSame_off hx1 (off_stack H hB.kept)
  have hs1' := hs1.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hB1 := hB.move hk1 hf1 (by decide) hs1 (fun b hb ↦ List.mem_append_right _ hb) ((leaf_reg hl1 (rgv (al okD 6 rfl))).trans hB.r12.symm) ((leaf_reg hl1 (rgv (al okD 7 rfl))).trans hB.r15.symm) hrs4
  have hT1 := hT.move hf1 (by decide) hs1' hnw (by simp) (by simp)
  have hreg := fun {r : Reg64} {v : NativeRustcX64.Sym} (i : Nat) (h : _) ↦ leaf_reg (r := r) (v := v) hl1 (rgv (al okD i h))
  have fr1 := fun {o : Nat} {v : NativeRustcX64.Sym} (h : hasWord (atD 4) wD4.S0 0 (o + 8) v = true) ↦ leaf_fr oneD4 hg hl1 h
  have hr3136 : BytesAt st1.data.dmem (fr m0 3136) r.toBytes := hcopy _ _ (fr1 (o := 3136) (al okD 10 rfl)) (by rw [← fr_off]; exact fr1 (o := 3144) (al okD 11 rfl)) (by rw [← fr_off]; exact fr1 (o := 3152) (al okD 12 rfl))
  have hch1 : BytesAt st1.data.dmem (fr m0 752) r.toBytes := (hf1.fr (o := 752) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch
  have hlt : n < 2 ^ 64 := by omega
  have hrdi : reg st1.data .rdi = fr m0 1504 := (hreg 1 rfl).trans (ptr_slot oneD4 hg 1504)
  refine call_step (hlsb.orAbort (σ := σ1) (T := T) (pool := pool) (wp := wp) (sc := { sc with lines := lines }) (xs := s.p.toList) (r := r) htb rfl) hl1.2.2.1
    (lsb_pre hE hI htb hk1 hSr0 (o := 1504) (by decide) hrdi (hreg 2 rfl) (by rw [hreg 3 rfl]; exact toNat64 (by rw [hplen]; exact hlt)) ((hreg 4 rfl).trans (ptr_slot oneD4 hg 3136)) hT1.poly.2 hr3136
      (by rw [hplen]; omega) ⟨np, by rw [hplen]; exact hnw.1, List.mem_cons_self⟩) hr1
    (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_) fun st' h1 h2 ↦ .inr (rec_sub callees_folds.2 hr1 hl1.2.2.1 h1 h2)
  rw [hl1.2.2.2] at hpc2
  obtain ⟨σ2, lines2, pf, hk2, hno2, hf2, hs2, hv1, hu1, hsv2⟩ := lsb_back H hAr hk1 hSr hsp2 (o := 1504) (by decide) hrdi (by rw [hplen, hhalf]; exact hn0) hq2
  rw [hplen, hhalf] at hk2 hno2 hu1
  rw [Array.toArray_toList, foldLsb_eq, ← hsp] at hv1
  have hs2' := hs2.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hB2 := hB1.move (P' := [(pf, 24 * n'), (pp, np), (pw, nw)]) hk2 hf2 (by decide) hs2 (fun b hb ↦ List.mem_append_right _ hb) (hsv2 .r12 rfl) (hsv2 .r15 rfl) hrs4
  have hT2 := hT1.move hf2 (by decide) hs2' hnw (by simp) (by simp)
  have hch2 := (hf2.fr (o := 752) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch1
  obtain ⟨z0, z1, z2, wz0, wz1, wz2, hzcopy⟩ := e_words m0 hch2
  rw [← fr_off] at wz1 wz2
  -- The walk to the second call.
  let gX := gh (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg st.data .r14, z0, z1, z2, pw]
  have hgX : gX 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  obtain ⟨okX1, okX⟩ := wX_ok
  refine frame_walk H hAr hB2.kept hS8 hp wX oneX hgX hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨rfl, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [atX, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · refine hB2.kept.rsp.trans ((ptr_slot oneX hgX 0).trans ?_).symm
      simp [slot]
    · exact ((hsv2 .r13 rfl).trans ((hreg 8 rfl).trans (ptr_slot oneD4 hg 3136))).trans (ptr_slot oneX hgX 3136).symm
    · exact (hsv2 .r14 rfl).trans (hreg 9 rfl)
  · simp only [atX, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [wz0, wz1, wz2, hT2.wp]
  obtain ⟨hk3, hf3, hx3⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hB2.kept (by omega) hS8 oneX hgX hl3 (rgv (al okX 0 rfl)) (by omega) okX1 (by decide)
  have hs3 := ownSame_off hx3 (off_stack H hB2.kept)
  have hs3' := hs3.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hreg3 := fun {r : Reg64} {v : NativeRustcX64.Sym} (i : Nat) (h : _) ↦ leaf_reg (r := r) (v := v) hl3 (rgv (al okX i h))
  have fr3 := fun {o : Nat} {v : NativeRustcX64.Sym} (h : hasWord atX wX.S0 0 (o + 8) v = true) ↦ leaf_fr oneX hgX hl3 h
  have hB3 := hB2.move (P' := [(pf, 24 * n'), (pp, np), (pw, nw)]) hk3 hf3 (by decide) hs3 (fun b hb ↦ List.mem_append_right _ hb) (hreg3 6 rfl) (hreg3 7 rfl) hrs4
  have hT3 := hT2.move hf3 (by decide) hs3' hnw (by simp) (by simp)
  have hr3136' : BytesAt st3.data.dmem (fr m0 3136) r.toBytes := hzcopy _ _ (fr3 (o := 3136) (al okX 8 rfl)) (by rw [← fr_off]; exact fr3 (o := 3144) (al okX 9 rfl)) (by rw [← fr_off]; exact fr3 (o := 3152) (al okX 10 rfl))
  have hv3 : VecEAt st3.data.dmem (fr m0 1504) pf s'.p.toList := ⟨(hf3.fr (o := 1504) (n := 24) (by decide) (by decide)).vec hv1.1,
    (Eqs.ofOwn hs3' (.inr ⟨(pf, 24 * n'), by simp, rfl, by rw [Array.length_toList, g2]⟩)).es hv1.2⟩
  have hch3 := (hf3.fr (o := 752) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch2
  have hrdi3 : reg st3.data .rdi = fr m0 288 := (hreg3 1 rfl).trans (ptr_slot oneX hgX 288)
  refine call_step (hlsb.orAbort (σ := σ2) (T := T) (pool := pool) (wp := wp) (sc := { sc with lines := lines2 }) (xs := s.w.toList) (r := r) htb rfl) hl3.2.2.1
    (lsb_pre hE hI htb hk3 hSr0 (o := 288) (by decide) hrdi3 (hreg3 2 rfl) (by rw [hreg3 3 rfl, hwlen]; exact h14) ((hreg3 4 rfl).trans (ptr_slot oneX hgX 3136)) hT3.weight hr3136'
      (by rw [hwlen]; omega) ⟨nw, by rw [hwlen]; exact hnw.2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩) hr3
    (fun st4 hpc4 hsp4 hq4 hr4 ↦ ?_) fun st' h1 h2 ↦ .inr (rec_sub callees_folds.2 hr3 hl3.2.2.1 h1 h2)
  rw [hl3.2.2.2] at hpc4
  obtain ⟨σ4, lines4, pg, hk4, hno4, hf4, hs4, hv2, hu2, hsv4⟩ := lsb_back H hAr hk3 hSr hsp4 (o := 288) (by decide) hrdi3 (by rw [hwlen, hhalf]; exact hn0) hq4
  rw [hwlen, hhalf] at hk4 hno4 hu2
  rw [Array.toArray_toList, foldLsb_eq, ← hsw] at hv2
  have hs4' := hs4.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hB4 := hB3.move (P' := [(pg, 24 * n'), (pf, 24 * n'), (pp, np), (pw, nw)]) hk4 hf4 (by decide) hs4 (fun b hb ↦ List.mem_append_right _ hb) (hsv4 .r12 rfl) (hsv4 .r15 rfl) hrs4
  have hT4 := hT3.move hf4 (by decide) hs4' hnw (by simp) (by simp)
  have hv4 : VecEAt st4.data.dmem (fr m0 1504) pf s'.p.toList := ⟨(hf4.fr (o := 1504) (n := 24) (by decide) (by decide)).vec hv3.1,
    (Eqs.ofOwn hs4' (.inr ⟨(pf, 24 * n'), by simp, rfl, by rw [Array.length_toList, g2]⟩)).es hv3.2⟩
  have hch4 := (hf4.fr (o := 752) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch3
  refine .done _ (.inl ⟨hpc4, σ4, lines4, pb, sp, pf, pg, pp, pw, np, nw, hnw, hB4, hT4, hv4, hv2, (hsv4 .rbx rfl).trans ((hreg3 5 rfl).trans ((hsv2 .rbx rfl).trans (hreg 5 rfl))), hch4⟩)

/-- **The two `free`s.** -/
theorem free_two (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu)
    (hmu : 4 ≤ before.mu) (hmu' : before.mu ≤ 31) (h : TwoAt rt S σ T pool wp tb cell sc a m0 mA mid rb before st.data) (hpc : st.pc = Host.addrOf (k + 2357)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2420) ∧ FoldedAt rt S σ T pool wp tb cell sc a m0 mA mid rb before 3 st'.data) ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨σ4, lines, pb, sp, pf, pg, pp, pw, np, nw, hnw, hB4, hT4, hv4, hv2, hbx4, hch4⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := 3) (by omega)
  obtain ⟨g1, g2, g3, g4⟩ := roundIter_facts (π := keccakF1600) hps hws (j := 3 + 1) (by omega)
  set s := roundIter keccakF1600 before 3 with hs
  set s' := roundIter keccakF1600 before (3 + 1) with hs'
  set n := 2 ^ (before.mu - 3) with hn
  set n' := 2 ^ (before.mu - (3 + 1)) with hn'
  have hnn : n = 2 * n' := by rw [hn, hn', show before.mu - 3 = before.mu - (3 + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hn0 : 0 < n' := Nat.two_pow_pos _
  have hnl : n ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
  set rest := (rb, 96) :: (mid ++ pb.blocks) with hrest
  have hrs4 : s.rs.length ≤ 4 := by rw [f4]; decide
  obtain ⟨cp', a1, a2, a3, a4, a5, p0, p8, p16⟩ := vec_words hv4.1
  obtain ⟨cq', b1, b2, b3, b4, b5, q0, q8, q16⟩ := vec_words hv2.1
  obtain ⟨cap4, d1, d2, d3, d4, d5, r0, r8, r16⟩ := vec_words hT4.poly.1
  obtain ⟨cw, hcw0, hcw⟩ := hT4.wc
  -- The first `free`.
  have hnd4 : ([(pg, 24 * n'), (pf, 24 * n')] ++ (pp, np) :: ((pw, nw) :: rest)).Nodup := own_nodup hB4.kept.own hB4.kept.la
  have t1 := take_out hnd4
  have t2 := take_out (X := [(pg, 24 * n'), (pf, 24 * n')]) (b := (pw, nw)) (Y := rest) t1.2
  have nz : ∀ {c : Nat}, c < 2 ^ 63 → 0 < c → BitVec.ofNat 64 c ≠ 0 := fun {c} h1 h2 h0 ↦ by
    have := congrArg BitVec.toNat h0
    rw [toNat64 (by omega)] at this
    have : c = 0 := this
    omega
  rw [Array.length_toList, f2] at d2
  rw [Array.length_toList, g3] at b2
  obtain ⟨okY1, okY⟩ := wY_ok
  refine walk_free hp hfree hSr H hAr hB4.kept rfl rfl rfl rfl [400] rfl (by decide)
    (ws := [(1504, .var 20), (1512, .var 21), (1520, .var 22), (288, .var 23), (296, .var 24), (304, .var 25), (496, .var 26)]) rfl rfl wY rfl
    (vs := [pp, BitVec.ofNat 64 cp', pf, BitVec.ofNat 64 s'.p.toList.length, BitVec.ofNat 64 cq', pg, BitVec.ofNat 64 s'.w.toList.length, BitVec.ofNat 64 cap4]) hpc hr (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (nz d1 (by omega))
    okY1 (by decide) (rgv (al okY 0 rfl)) (rgv (al okY 1 rfl)) (p := pp) (n := np) (by simp) rfl t1.1 t1.2 fun st5 σ5 hpc5 hk5 hf5 hs5 hrg5 hwd5 hr5 ↦ ?_
  · obtain rfl := List.mem_singleton.mp hp'
    exact hbx4
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [p0, p8, p16, q0, q8, q16, r0]
  have hB5 := hB4.move (P' := [(pg, 24 * n'), (pf, 24 * n'), (pw, nw)]) hk5 hf5 (by decide) hs5 (fun b hb ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hb)) (hrg5 .r12 _ rfl (rgv (al okY 2 rfl))) (hrg5 .r15 _ rfl (rgv (al okY 3 rfl))) hrs4
  have hs5' := hs5.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hwp5 := hf5.frWord hT4.wp (by decide) (by decide)
  have hwc5 := hf5.frWord hcw (by decide) (by decide)
  have hch5 := (hf5.fr (o := 752) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch4
  have hp5 := (Eqs.ofOwn hs5' (.inr ⟨(pf, 24 * n'), by simp, rfl, by rw [Array.length_toList, g2]⟩)).es hv4.2
  have hw5 := (Eqs.ofOwn hs5' (.inr ⟨(pg, 24 * n'), by simp, rfl, by rw [Array.length_toList, g3]⟩)).es hv2.2
  -- The second `free`.
  obtain ⟨okZ1, okZ⟩ := wZ_ok
  refine walk_free hp hfree hSr H hAr hB5.kept rfl rfl rfl rfl [496, 400] rfl (by decide) (ws := [(400, .var 20), (408, .var 21), (416, .var 22), (184, .var 23), (464, .var 24)]) rfl (rgs := []) rfl wZ rfl
    (vs := [0, BitVec.ofNat 64 cp', pf, BitVec.ofNat 64 s'.p.toList.length, cw, pw]) hpc5 hr5 (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun w hw ↦ ?_) hcw0
    okZ1 (by decide) (rgv (al okZ 0 rfl)) (rgv (al okZ 1 rfl)) (p := pw) (n := nw) (by simp) rfl t2.1 t2.2 fun st6 σ6 hpc6 hk6 hf6 hs6 hrg6 hwd6 hr6 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [hwd5 400 _ (al okY 7 rfl) (by decide), hwd5 408 _ (al okY 8 rfl) (by decide), hwd5 416 _ (al okY 9 rfl) (by decide), hwc5, hwp5]
  have hnd6 : ((pg, 24 * n') :: (pf, 24 * n') :: rest).Nodup := own_nodup hk6.own hk6.la
  have hsw6 := List.Perm.swap (pg, 24 * n') (pf, 24 * n') rest
  have hk6' := kept_sub (own' := [(pf, 24 * n'), (pg, 24 * n')] ++ rest) hk6 (fun b hb ↦ hsw6.mem_iff.mp hb) (hsw6.nodup_iff.mpr hnd6)
  have hB6 := hB5.move (P' := [(pf, 24 * n'), (pg, 24 * n')]) hk6' hf6 (by decide) hs6 (fun b hb ↦ List.mem_append_right _ hb) (hrg6 .r12 _ rfl (rgv (al okZ 2 rfl))) (hrg6 .r15 _ rfl (rgv (al okZ 3 rfl))) hrs4
  have hs6' := hs6.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  refine .done _ (.inl ⟨hpc6, σ6, lines, pb, sp, pf, pg, hB6, ⟨vec_of (hwd6 496 _ (al okZ 7 rfl) (by decide)) (hwd6 504 _ (al okZ 8 rfl) (by decide)) (hwd6 512 _ (al okZ 9 rfl) (by decide)) a1 a2 a3 a4, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    fun h ↦ absurd h (by decide)⟩)
  · exact (Eqs.ofOwn hs6' (.inr ⟨(pf, 24 * n'), by simp, rfl, by rw [Array.length_toList, g2]⟩)).es hp5
  · exact (Eqs.ofOwn hs6' (.inr ⟨(pg, 24 * n'), by simp, rfl, by rw [Array.length_toList, g3]⟩)).es hw5
  · exact (hrg6 .rbp _ rfl (rgv (al okZ 5 rfl))).trans (hrg5 .rbp _ rfl (rgv (al okY 5 rfl)))
  · rw [(hrg6 .r13 _ rfl (rgv (al okZ 4 rfl))).trans (hrg5 .r13 _ rfl (rgv (al okY 4 rfl)))]
    exact nz b1 (by omega)
  · rw [(hrg6 .r14 _ rfl (rgv (al okZ 6 rfl))).trans (hrg5 .r14 _ rfl (rgv (al okY 6 rfl)))]
    show (BitVec.ofNat 64 s'.w.toList.length).toNat = n'
    rw [Array.length_toList, g3]
    exact toNat64 (by omega)
  · exact (hf6.fr (o := 752) (n := 24) (by decide) (by decide)).bytes (by rw [NativeProver.Transcript.length_toBytes]) hch5

/-- **The folds of the last round.** -/
theorem fold_last (hp : Placed recCode k) (hlsb : ProverX64V3Clmul.Whir.FoldLsbFn.FoldLsbSpec kl rt Sr cell tb sc.off) (hfree : FreeSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hps : before.p.size = 2 ^ before.mu) (hws : before.w.size = 2 ^ before.mu)
    (hmu : 4 ≤ before.mu) (hmu' : before.mu ≤ 31) (h : DrawnAt rt S σ T pool wp tb cell sc a m0 mA mid rb before 3 st.data) (hpc : st.pc = Host.addrOf (k + 2377)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 2420) ∧ FoldedAt rt S σ T pool wp tb cell sc a m0 mA mid rb before 3 st'.data) ∨ StageStop (recStage k) s0 st') st :=
  (eventually_reaches (lsb_two hp hlsb hSr0 hE hI htb hps hws hmu hmu' h hpc hr)).bind fun _ ⟨h1, hr1⟩ ↦ h1.elim (fun h1 ↦ free_two hp hfree hSr0 hE hI htb hps hws hmu hmu' h1.2 h1.1 (hr.trans hr1)) fun h1 ↦ .done _ (.inr h1)

end

#guard_axioms fold_last

end ProverAsm.Whir.Rec.Rounds
