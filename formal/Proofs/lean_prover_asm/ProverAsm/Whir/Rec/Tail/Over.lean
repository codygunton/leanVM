module

public import ProverAsm.Whir.Rec.Tail.Start
public import ProverAsm.Whir.Rec.Tail.Model
public import ProverAsm.Whir.Rec.Last.Opened
public import ProverAsm.Whir.Rec.Return.NoNonce
import ProverAsm.Whir.Rec.Tail.Walks
import all ProverAsm.Whir.Rec.Tail.Walks
import all ProverAsm.Whir.Rec.Return.Walks
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Whir.Rec.Commit.SlotsBlock
import ProverAsm.Heavy

/-!
# The recursive prover returns (x86-64)

- `tail_over`: from the end of the last level's sumcheck (directive 8187) to the return: the last folds, the opened rows, the queries, then what the return of `Return/` frees.
- `last_return`: from the last level's opening (directive 7730) to the return, with 0 in AL and the model's last transcript (`finalAt`).
-/

namespace ProverAsm.Whir.Rec.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Whir.Rec.Rounds ProverAsm.Whir.Rec.Return
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Statement.TranscriptTier (DuplexSpec addScalarStack)
open ProverAsm.Model.Whir.Recursive (LevelState levelAt lastOpened finalAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA m : MachineData} {lines : Nat → BitVec 64 × Nat} {Bo Bz Bm Bw Br Bx K : List (BitVec 64 × Nat)} {k kd t1 t2 i : Nat} {level : Whir.Level} {before : LevelState} {ps ps' : ProverState} {st s0 : MachineState}

omit [Host] in
private theorem word_lt [Kraken.Labels] {o v : Nat} (h : FrWord m0 o v m) : v < 2 ^ 64 := h.2 ▸ wordOf_lt _ _

omit [Host] in
/-- The names of a commitment's buffers stand through the sumcheck. -/
theorem names_far [Kraken.Labels] {c : ComFrees} (hc : c = comL ∨ c = comZ) {t : Nat} {ns : List (BitVec 64)} (h : ComNames c m0 t ns mA) (hf : FrSame m0 recFrame frN wroteT mA.dmem m.dmem) : ComNames c m0 t ns m := by
  have e : ∀ {c p : Nat}, clear wroteT c = true → clear wroteT p = true → c + 8 ≤ frN → p + 8 ≤ frN → frBuf m0 c p m = frBuf m0 c p mA := fun h0 h0' h1 h2 ↦ frBuf_same hf h0 h0' h1 h2
  rcases hc with rfl | rfl <;> refine h.imp_left fun h ↦ ⟨h.1, h.2.trans ?_⟩
  · simp only [comL]
    rw [e (by decide) (by decide) (by decide) (by decide), e (by decide) (by decide) (by decide) (by decide), e (by decide) (by decide) (by decide) (by decide), e (by decide) (by decide) (by decide) (by decide)]
  · simp only [comZ]
    rw [e (by decide) (by decide) (by decide) (by decide), e (by decide) (by decide) (by decide) (by decide), e (by decide) (by decide) (by decide) (by decide), e (by decide) (by decide) (by decide) (by decide)]

/-- **From the end of the sumcheck to the return.** `Bq`, `Bp`: the blocks of the queries and of the opened rows. -/
theorem tail_over (hp : Placed recCode k) (hpd : Placed spanCode kd) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hS40 : 40 + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) {Bq Bp : List (BitVec 64 × Nat)} (hT : Tail a m0 ps 1 t1 t2 Bo Bz Bm Bw Br K mA)
    (hq : Bq.map (·.1) = frBuf m0 136 144 mA) (hrw : Bp.map (·.1) = frBuf m0 40 176 mA) (w400 : FrWord m0 400 2 mA) (h : SumEnd rt S σ T pool wp tb cell sc a m0 mA (Bp ++ (Bq ++ (Bo ++ (Bz ++ (Bm ++ Br))))) ps' st.data)
    (hpc : st.pc = Host.addrOf (k + 8187)) : Eventually (step1 Host.exe) (RecReturned rt S σ T pool wp tb cell sc a m0 ps' 0) st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨σ1, lines, pb, sp, pf, pg, nf, ng, n, cf, cg, hW, r13, rbp, hcg, w96, w48, hcf, w88, hn0⟩ := h
  have hr : Reaches st st := .refl st
  -- The last weight is freed.
  obtain ⟨hE1, hgw1⟩ := got_region H hW.kept (l := "free") (by decide)
  have hn64 := w88.1
  let g1 := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "free", pg, cg, BitVec.ofNat 64 n]
  have hA1 : WideAt m0 recFrame [(gotAddr "free", 8)] atK g1 := rfl
  refine seg_walk H hS8 hp hW.kept wK hA1 hE1 hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 _ ↦ ?_, fun st1 hl1 r1 ↦ ?_, trivial⟩
  · simp only [atK, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inr r13), .inr (.inr rbp)]
  · simp only [atK, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    exacts [⟨rfl, .inl ⟨rfl, by decide, word_nat w88⟩⟩, ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw1⟩⟩]
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · exfalso
    have hz : BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = 0 := (test_zero hl1.2.1.1).mpr rfl
    rw [Weights.and_same] at hz
    have := congrArg BitVec.toNat hz
    rw [nat64 (word_lt w88)] at this
    exact absurd this (Nat.ne_of_gt hn0)
  · have hz : BinOp.apply .and .W64 cg cg = 0 := (test_zero hl1.2.1.1).mpr rfl
    rw [Weights.and_same] at hz
    exact absurd hz hcg
  obtain ⟨M1, -, rg1, -⟩ := seg_leaf (own1 := [(pf, nf)] ++ ((Bp ++ (Bq ++ (Bo ++ (Bz ++ (Bm ++ Br))))) ++ pb.blocks)) H hAr hS8 hW.kept hA1 hE1 (fun b hb ↦ List.mem_cons_of_mem _ hb) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega)
    (lim := [(0, 0, 8)]) (by decide +kernel) (frame_lim (by decide))
  refine way_free hfree H hAr hSr hW M1 (by decide) (rg1 .rdi (v := .var 19) rfl) hl1.2.2.1 r1 fun st2 σ2 hW2 M2 _ p2 _ r2 ↦ ?_
  rw [hl1.2.2.2] at p2
  -- The last polynomial, the rows, the queries.
  have b1 : [(pf, nf)].map (·.1) = frBuf m0 48 96 st2.data := by
    have h1 := M2.word w48 (by decide) (by decide)
    have h2 := M2.word w96 (by decide) (by decide)
    unfold frBuf bufAt
    rw [h1.2, h2.2, ite_eq_right (fun h : cf.toNat = 0 ↦ hcf (BitVec.eq_of_toNat_eq h)), BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have far : ∀ {c p : Nat}, clear wroteT c = true → clear wroteT p = true → c + 8 ≤ frN → p + 8 ≤ frN → frBuf m0 c p st2.data = frBuf m0 c p mA := fun h0 h0' h1 h2 ↦ frBuf_same hW2.frame h0 h0' h1 h2
  have m2 := Mid.start hW2.kept
  rw [List.append_assoc Bp] at m2
  refine free_one (B := [(pf, nf)]) hp hfree H hAr hSr (x := (8195, 48, 96, 8200)) (by decide) (m2.less (own2 := (Bq ++ (Bo ++ (Bz ++ (Bm ++ Br)))) ++ pb.blocks) fun b hb ↦ by simp only [List.mem_append] at hb ⊢; tauto)
    (fun b hb ↦ List.mem_append_right _ hb) b1 p2 r2 fun st3 σ3 M3 p3 _ r3 ↦ ?_
  refine free_one (B := Bp) hp hfree H hAr hSr (x := (8200, 40, 176, 8205)) (by decide) M3 (fun _ h ↦ h) (hrw.trans (far (by decide) (by decide) (by decide) (by decide)).symm) p3 r3 fun st4 σ4 M4 p4 _ r4 ↦ ?_
  rw [List.append_assoc] at M4
  refine free_one (B := Bq) hp hfree H hAr hSr (x := (8205, 136, 144, 8210)) (by decide) (M4.less (own2 := (Bo ++ (Bz ++ (Bm ++ Br))) ++ pb.blocks) fun b hb ↦ List.mem_append_right _ hb) (fun _ h ↦ h)
    (hq.trans (far (by decide) (by decide) (by decide) (by decide)).symm) p4 r4 fun st5 σ5 M5 p5 _ r5 ↦ ?_
  have e : (Bo ++ (Bz ++ (Bm ++ Br))) ++ pb.blocks = tailOwn Bo Bz Bm [] Br pb.blocks := by simp only [tailOwn, List.append_assoc, List.nil_append]
  rw [e] at M5
  have hf := hW2.frame
  have hT2 : Tail a m0 ps' 0 t1 t2 Bo Bz Bm [] Br pb.blocks st2.data := ⟨hf.frWord hT.tag1 (by decide) (by decide), hf.frWord hT.tag2 (by decide) (by decide), names_far (.inl rfl) hT.opened hf, names_far (.inr rfl) hT.stack hf,
    hT.msg.trans (far (by decide) (by decide) (by decide) (by decide)).symm, .inr ⟨rfl, rfl⟩, hT.rs.trans (far (by decide) (by decide) (by decide) (by decide)).symm, ⟨sp, pb, hW2.holds, hW2.state, fun _ h ↦ h⟩⟩
  have hsub : ∀ b ∈ pb.blocks, b ∈ tailOwn Bo Bz Bm [] Br pb.blocks := fun b hb ↦ by simp [tailOwn, hb]
  have hT5 := hT2.move (M5.less hsub)
  have w5 := M5.word (hf.frWord w400 (by decide) (by decide)) (by decide) (by decide)
  refine span_drop hp hpd H hAr hS40 M5.kept w5 (z := true) p5 r5 fun st6 M6 p6 b6 _ ↦ ?_
  exact tail_return hp hfree H hAr hSr M6.kept (hT5.move (M6.less hsub)) (by rw [b6]; rfl) p6

/-- **From the last level's opening to the return.** -/
theorem last_return (hp : Placed recCode k) (hpd : Placed spanCode kd) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hadd : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec) (hround : ProverX64V3Clmul.Whir.Rounds.RoundSpec rt Sr cell tb)
    (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb) (hSr0 : Sr + (recFrame + 16) ≤ S) (hSa : addScalarStack Sr + (recFrame + 8) ≤ S) (hS40 : 40 + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hv : a.levels[i]? = some level) (hbf : levelAt keccakF1600 a.levels (recStart a W) i = some before)
    (h : Last.LastOpened k rt S σ T pool wp tb cell sc a W m0 i level before st) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ ps', finalAt keccakF1600 a.levels (recStart a W) = some ps' ∧ RecReturned rt S σ T pool wp tb cell sc a m0 ps' 0 st') ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have H := home_of hE hI htb
  obtain ⟨hpc, w400, σ1, own, s, qs, t, hlo, -, hL⟩ := h
  have hi : i ≠ 0 := Nat.ne_of_gt hL.pos
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := lastOpened_facts (start := recStart a W) hE.pre.2.2.2.2.2.2.2.1 (by show (stackTableA a.μ a.stack.toArray).size = _; rw [stackTableA, Array.size_ofFn]; rfl) hE.weight.1 hi hv hbf hlo
  have hfew := hE.few.2.1
  have hb := hL.base
  rw [List.append_assoc] at hb
  obtain ⟨t1, t2, Bo, Bz, Bm, Bw, Br, Bx, lines, sp, pb, ex, hk, hT, hh, hst, hin⟩ := base_parts hE hb hL.opened
  obtain ⟨Bq, Bp, rfl, hq, hrw⟩ := List.map_eq_append_iff.mp ex
  -- The two tables' blocks.
  obtain ⟨⟨pp, ⟨hpv, hpe⟩, hph⟩, -, pw, w464, hwe, hwh⟩ := hb.tables
  obtain ⟨cw, hcw, w184⟩ := hb.capW
  obtain ⟨cp, c1, c2, c3, c4, w496u, w496, w504, w512⟩ := Rounds.vec_words hpv
  rw [Array.length_toList, z1] at c2 w512 hph
  rw [z2] at hwh
  have hmu : 2 ^ s.mu < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmu0 : 0 < 2 ^ s.mu := Nat.two_pow_pos _
  have b1 : frBuf m0 184 464 st.data = [pw] := by
    unfold frBuf bufAt
    rw [w184.2, w464.2, ite_eq_right hcw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have b2 : frBuf m0 496 504 st.data = [pp] := by
    unfold frBuf
    rw [fr_off 496 8, bufAt_vec (by rw [Array.length_toList, z1]; exact hmu0) hpv]
  have ew : Bw.map (·.1) = [pw, pp] := by
    rcases hT.tables with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h, b1, b2]; rfl
    · exact absurd h (by decide)
  obtain ⟨⟨pw', nw⟩, B1, rfl, h1, h2⟩ := List.map_eq_cons_iff.mp ew
  obtain ⟨⟨pp', np⟩, B2, rfl, h3, h4⟩ := List.map_eq_cons_iff.mp h2
  obtain rfl : pw' = pw := h1
  obtain rfl : pp' = pp := h3
  obtain rfl := List.map_eq_nil_iff.mp h4
  obtain ⟨lines0, hk0⟩ := hb.kept
  have held : ∀ {q : BitVec 64} {n0 n1 : Nat}, (q, n0) ∈ own → Held own q n1 → 0 < n1 → n1 ≤ n0 := fun {q n0 n1} h1 h2 h0 ↦ by
    obtain ⟨b, hb1, hb2, hb3⟩ := h2.resolve_left (Nat.ne_of_gt h0)
    have := own_inj hk0.own hk0.la hb1 h1 hb2
    rw [this] at hb3
    exact hb3
  have rp : 24 * 2 ^ s.mu ≤ np := held (hin _ (by simp)) hph (by omega)
  have rw' : 24 * 2 ^ s.mu ≤ nw := held (hin _ (by simp)) hwh (by omega)
  -- The blocks in the sumcheck's order.
  let X := Bp ++ (Bq ++ (Bo ++ (Bz ++ (Bm ++ Br))))
  have hperm : ((Bq ++ Bp) ++ tailOwn Bo Bz Bm [(pw', nw), (pp', np)] Br pb.blocks).Perm ([(pp', np), (pw', nw)] ++ (X ++ pb.blocks)) :=
    List.perm_iff_count.mpr fun x ↦ by simp only [X, tailOwn, List.count_append, List.count_cons, List.count_nil]; omega
  have hk1 := kept_sub hk (fun b hb ↦ hperm.symm.subset hb) ((List.Perm.nodup_iff hperm).mp (own_nodup hk.own hk.la))
  have hW : Way rt S σ T pool wp tb cell sc a m0 st.data X recFrame [(pp', np), (pw', nw)] s.ps σ1 lines pb sp st.data := ⟨hk1, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, hh, hst⟩
  have h7824 : FrWord m0 7824 a.ps.toNat st.data := by
    have := hb.fixed.words (7824, a.ps.toNat) (by simp [recFixed])
    rwa [hb.fixed.rsp] at this
  have hcp : BitVec.ofNat 64 cp ≠ 0 := fun h ↦ by
    have := congrArg BitVec.toNat h
    rw [nat64 (by omega)] at this
    have : cp = 0 := this
    omega
  have hcw' : BitVec.ofNat 64 cw ≠ 0 := fun h ↦ by
    have := congrArg BitVec.toNat h
    rw [nat64 (word_lt w184)] at this
    exact hcw this
  have hrows : Bp.map (·.1) = frBuf m0 40 176 st.data := by
    rw [hrw]
    unfold frBuf bufAt
    rw [hL.rowsCap.2, hL.rowsPtr.2]
  refine tail_start hp hround hSr0 hE hI htb z3 (by omega) hW ⟨z1, z2⟩ ⟨rp, rw'⟩ hpe hwe w496 hcp w504 (word_nat' w512 (by omega)) w464 (word_nat w184) hcw' hL.sizeAt hpc hr (fun st' h ↦ .inr h) fun st1 h1 p1 r1 ↦ ?_
  have hlen : s.ps.proof.length + 48 * s.mu < 2 ^ 61 := by
    have : (recStart a W).ps.proof.length = a.proof.length := rfl
    omega
  refine tail_loop hp hpd hmal hfree hadd hdup hfold hSr0 hSa hS40 hE hI htb h7824 (fun st' h ↦ .inr h) (s.mu - 1) (s := { s with rs := [] }) (by show s.mu = _; omega) (by show s.mu < 32; omega) z5 hlen h1 p1 r1 fun st2 h2 p2 _ ↦ ?_
  exact (tail_over hp hpd hfree (by omega) hS40 hE hI htb hT hq hrows w400 h2 p2).mono fun st' h ↦ .inl ⟨_, finalAt_eq hL.last hlo z1 z2, h⟩

end

#guard_axioms tail_over
#guard_axioms last_return

end

end ProverAsm.Whir.Rec.Tail
