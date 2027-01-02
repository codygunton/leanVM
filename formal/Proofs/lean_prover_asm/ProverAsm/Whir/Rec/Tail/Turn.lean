module

public import ProverAsm.Whir.Rec.Tail.Send
public import ProverAsm.Whir.Rec.Tail.FoldOne
import ProverAsm.Whir.Rec.Tail.Walks
import all ProverAsm.Whir.Rec.Tail.Walks
import ProverAsm.Whir.Rec.Weights.FoldRow
import ProverAsm.Whir.Rec.Rounds.Sizes
import all ProverAsm.Whir.Rec.Rounds.Model
import ProverAsm.Whir.Rec.Grind.Ground
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The last level's sumcheck: one round, and all of them (x86-64)

`tail_turn`: one round from directive 7954 to the next one's start there, or to the end of the sumcheck (8187). `tail_loop`: all the rounds.
-/

namespace ProverAsm.Whir.Rec.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Whir.Rec.Rounds
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Statement.TranscriptTier (DuplexSpec addScalarStack)
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Kraken.Labels]

/-- **A round of the last level starts** (directive 7954), `j` rounds left with it: the two tables of `n` scalars at R12 and RBX, their capacities at 16 and 8. -/
def Ready (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mA : MachineData) (X : List (BitVec 64 × Nat)) (ps : ProverState)
    (p w : Array E) (n j : Nat) (m : MachineData) : Prop :=
  ∃ σ' lines pb sp pp pw np nw, ∃ cp cw : BitVec 64, Way rt S σ T pool wp tb cell sc a m0 mA X recFrame [(pp, np), (pw, nw)] ps σ' lines pb sp m ∧ Tables m0 p w n pp pw np nw m ∧
    reg m .r12 = pp ∧ reg m .rbx = pw ∧ reg m .r15 = BitVec.ofNat 64 n ∧ FrWord m0 88 n m ∧ FrWord m0 16 cp.toNat m ∧ cp ≠ 0 ∧ FrWord m0 8 cw.toNat m ∧ cw ≠ 0 ∧ reg m .r14 = BitVec.ofNat 64 j

/-- **The last level's sumcheck is over** (directive 8187): the two blocks of the last folds are still held, the weight's at R13, the polynomial's at 96. -/
def SumEnd (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 mA : MachineData) (X : List (BitVec 64 × Nat)) (ps : ProverState)
    (m : MachineData) : Prop :=
  ∃ σ' lines pb sp pf pg nf ng n, ∃ cf cg : BitVec 64, Way rt S σ T pool wp tb cell sc a m0 mA X recFrame [(pg, ng), (pf, nf)] ps σ' lines pb sp m ∧
    reg m .r13 = pg ∧ reg m .rbp = cg ∧ cg ≠ 0 ∧ FrWord m0 96 pf.toNat m ∧ FrWord m0 48 cf.toNat m ∧ cf ≠ 0 ∧ FrWord m0 88 n m ∧ 0 < n

end

end

public section

theorem dec_small : ∀ j : Fin 32, j.val ≠ 0 → BinOp.apply .sub .W32 (BitVec.ofNat 64 j.val) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j.val - 1) ∧
    (CmpOp.apply .eq .W32 (BitVec.ofNat 64 (j.val - 1)) (BitVec.ofNat 64 0) = true ↔ j.val = 1) := by decide

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {X P own : List (BitVec 64 × Nat)} {k kd : Nat} {ps : ProverState} {pb : PsBufs} {sp : Sponge} {st s0 : MachineState} {R : MachineState → Prop}

/-- **From the folds to the next round**: the old weight's block is freed, the round's span is dropped, one round less is left. -/
theorem tail_next (hp : Placed recCode k) (hpd : Placed spanCode kd) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hS40 : 40 + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) {pw cw : BitVec 64} {nw n j : Nat} {p w : Array E} {live : Prop} (hlive : 1 < j → live)
    (hn0 : 0 < n) (hn : n < 2 ^ 63) (hj0 : 0 < j) (hj : j < 32) (h : FoldedAt rt S σ T pool wp tb cell sc a m0 mA X ps live p w n pw nw cw (BitVec.ofNat 64 j) st.data) (hcw : cw ≠ 0) (w960 : FrWord m0 960 2 st.data)
    (hpc : st.pc = Host.addrOf (k + 8168)) (hr : Reaches s0 st)
    (next : ∀ st', 1 < j → Ready rt S σ T pool wp tb cell sc a m0 mA X ps p w n (j - 1) st'.data → st'.pc = Host.addrOf (k + 7954) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (over : ∀ st', j = 1 → SumEnd rt S σ T pool wp tb cell sc a m0 mA X ps st'.data → st'.pc = Host.addrOf (k + 8187) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨σ1, lines, pb, sp, pf, pg, nf, ng, cf, cg, hW, hT, r13, rbp, hcg, w96, w48, hcf, r15, w88, rbx, w8, r14⟩ := h
  set rest := X ++ pb.blocks with hrest
  -- The old weight is freed.
  obtain ⟨hE1, hgw1⟩ := got_region H hW.kept (l := "free") (by decide)
  let g1 := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gotAddr "free", pw, cw]
  have hA1 : WideAt m0 recFrame [(gotAddr "free", 8)] atH g1 := rfl
  refine seg_walk H hS8 hp hW.kept wH hA1 hE1 hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, rfl, trivial⟩ hr ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 r1 ↦ ?_, trivial⟩
  · simp only [atH, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    exacts [.inl rfl, .inr (.inr rbx)]
  · simp only [atH, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    exacts [⟨rfl, .inl ⟨rfl, by decide, w8⟩⟩, ⟨rfl, .inr ⟨0, _, rfl, rfl, hgw1⟩⟩]
  · obtain rfl := List.mem_singleton.mp hp'
    exact ⟨0, _, rfl, rfl, rfl⟩
  · exact absurd ((test_zero hl1.2.1.1).mpr rfl) hcw
  obtain ⟨M1, -, rg1, -⟩ := seg_leaf (own1 := [(pf, nf), (pg, ng)] ++ rest) H hAr hS8 hW.kept hA1 hE1 (fun b hb ↦ List.mem_cons_of_mem _ hb) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (frame_lim (by decide))
  refine way_free hfree H hAr hSr hW M1 (by decide) (rg1 .rdi (v := .var 19) rfl) hl1.2.2.1 r1 fun st2 σ2 hW2 M2 _ p2 hsv2 r2 ↦ ?_
  rw [hl1.2.2.2] at p2
  -- The span is dropped.
  let g3 := gv st2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA3 : WideAt m0 recFrame [] (atN 8174 8178) g3 := rfl
  refine seg_walk H hS8 hp hW2.kept wI hA3 none_extra p2 (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ r2 ⟨fun st3 hl3 r3 ↦ ?_, trivial⟩
  obtain ⟨M3, -, rg3, rp3⟩ := seg_leaf (own1 := [(pf, nf), (pg, ng)] ++ rest) H hAr hS8 hW2.kept hA3 none_extra (fun _ h ↦ h) hl3 (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) (frame_lim (by decide))
  have M3 := M2.trans_keep M3
  refine span_call hpd H hAr hS40 (o := 960) (by decide) M3 (rp3 .rdi (o := 960) rfl) (M3.word w960 (by decide) (by decide)) hl3.2.2.1 r3 fun st4 M4 p4 hsv4 r4 ↦ ?_
  rw [hl3.2.2.2] at p4
  have keep : ∀ {r : Reg64}, calleeSaved r = true → wH.S1.reg r = some (.reg r) → wI.S0.reg r = some (.reg r) → reg st4.data r = reg st.data r := fun hc h1 h3 ↦
    (hsv4 _ hc).trans ((rg3 _ h3).trans ((hsv2 _ hc).trans (rg1 _ h1)))
  have y13 : reg st4.data .r13 = pg := (keep rfl rfl rfl).trans r13
  have ybp : reg st4.data .rbp = cg := (keep rfl rfl rfl).trans rbp
  have y14 : reg st4.data .r14 = BitVec.ofNat 64 j := (keep rfl rfl rfl).trans r14
  have y15 : reg st4.data .r15 = BitVec.ofNat 64 n := (keep rfl rfl rfl).trans r15
  -- One round less.
  let g5 := gv st4.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [0, pg, cg, BitVec.ofNat 64 j, BitVec.ofNat 64 n, pf, cf]
  have hA5 : WideAt m0 recFrame [] atJ g5 := rfl
  obtain ⟨d1, d2⟩ := dec_small ⟨j, hj⟩ (by show j ≠ 0; omega)
  have eqb : ∀ {b : Bool}, (!(CmpOp.apply .eq .W32 (BinOp.apply .sub .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = b → (j = 1 ↔ b = false) := fun {b} hb ↦ by
    rw [d1] at hb
    rw [← hb, Bool.not_eq_false']
    exact d2.symm
  have ends : ∀ {lf : Leaf} {st5 : MachineState}, lf.Holds (atJ.envAt k g5 st4.data) k st5 → lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)) → writesWithin lf.S [(0, 16, 32)] = true →
      hasWord atJ lf.S 0 (8 + 8) (.var 20) = true → hasWord atJ lf.S 0 (16 + 8) (.var 24) = true → lf.S.reg .r12 = some (.var 23) → lf.S.reg .rbx = some (.var 19) → lf.S.reg .r15 = some (.var 22) →
      lf.S.reg .r14 = some (.bin .sub .W32 (.var 21) (.lit 1)) → lf.S.reg .r13 = some (.var 19) → lf.S.reg .rbp = some (.var 20) →
      (1 < j → Ready rt S σ T pool wp tb cell sc a m0 mA X ps p w n (j - 1) st5.data) ∧ SumEnd rt S σ T pool wp tb cell sc a m0 mA X ps st5.data := by
    intro lf st5 hl5 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    obtain ⟨M5, fw5, rg5, -⟩ := seg_leaf (own1 := [(pf, nf), (pg, ng)] ++ rest) H hAr hS8 M4.kept hA5 none_extra (fun _ h ↦ h) hl5 (f' := recFrame) (o := 8) a1 (by omega) a2 (frame_lim (by decide))
    have M5 := (M4.trans_keep M5).norm (L' := [(8, 24)]) (by decide)
    have hW5 := hW.step (P' := [(pf, nf), (pg, ng)]) M5 (fun b hb ↦ List.mem_append_right _ hb) (by decide)
    refine ⟨fun h1 ↦ ?_, σ2, lines, pb, sp, pf, pg, nf, ng, n, cf, cg, hW5.perm (List.Perm.swap _ _ _), rg5 _ a9, rg5 _ a10, hcg, M5.word w96 (by decide) (by decide), M5.word w48 (by decide) (by decide), hcf, M5.word w88 (by decide) (by decide), hn0⟩
    have hT := hT (hlive h1)
    have sm : ∀ b ∈ [(pf, nf), (pg, ng)], b ∈ [(pf, nf), (pg, ng)] ++ rest := fun b hb ↦ List.mem_append_left _ hb
    exact ⟨σ2, lines, pb, sp, pf, pg, nf, ng, cf, cg, hW5, ⟨hT.sizes, hT.room, (Eqs.ofOwn M5.same (.inr ⟨_, sm _ List.mem_cons_self, rfl, by rw [Array.length_toList, hT.sizes.1]; exact hT.room.1⟩)).es hT.poly,
      (Eqs.ofOwn M5.same (.inr ⟨_, sm _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, by rw [Array.length_toList, hT.sizes.2]; exact hT.room.2⟩)).es hT.weight, (M5.frame.fr (o := 1168) (n := 48) (by decide) (by decide)).es hT.msg⟩,
      rg5 _ a5, rg5 _ a6, rg5 _ a7, M5.word w88 (by decide) (by decide), fw5 (o := 16) a4, hcf, fw5 (o := 8) a3, hcg, (rg5 _ a8).trans d1⟩
  refine seg_walk H hS8 hp M4.kept wJ hA5 none_extra p4 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨trivial, trivial, trivial, trivial⟩ r4 ⟨fun st5 hl5 r5 ↦ ?_, fun st5 hl5 _ ↦ ?_, fun st5 hl5 r5 ↦ ?_, trivial⟩
  · simp only [atJ, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr (.inr y13), .inr (.inr ybp), .inr (.inr y14), .inr (.inr y15)]
  · simp only [atJ, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    exacts [⟨rfl, .inl ⟨rfl, by decide, M4.word w96 (by decide) (by decide)⟩⟩, ⟨rfl, .inl ⟨rfl, by decide, M4.word w48 (by decide) (by decide)⟩⟩]
  · have h1 : 1 < j := by
      have := eqb hl5.2.1.1
      have : j ≠ 1 := fun h ↦ Bool.noConfusion (this.mp h)
      omega
    exact next st5 h1 ((ends hl5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl rfl).1 h1) hl5.2.2 r5
  · exfalso
    have h0 : BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) = 0 := (test_zero hl5.2.1.1).mpr rfl
    rw [Weights.and_same] at h0
    have := congrArg BitVec.toNat h0
    rw [nat64 (by omega)] at this
    exact absurd this (Nat.ne_of_gt hn0)
  · exact over st5 ((eqb hl5.2.1.2.1).mpr rfl) (ends hl5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl rfl).2 hl5.2.2 r5

/-- **One round of the last level.** -/
theorem tail_turn (hp : Placed recCode k) (hpd : Placed spanCode kd) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hadd : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec) (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb)
    (hSr0 : Sr + (recFrame + 16) ≤ S) (hSa : addScalarStack Sr + (recFrame + 8) ≤ S) (hS40 : 40 + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    {s : LevelState} (h0 : 0 < s.mu) (h31 : s.mu < 32) (hg : s.ps.fs.ground = none) (hlen : s.ps.proof.length + 24 < 2 ^ 61) (h7824 : FrWord m0 7824 a.ps.toNat st.data)
    (h : Ready rt S σ T pool wp tb cell sc a m0 mA X s.ps s.p s.w (2 ^ s.mu) s.mu st.data) (hpc : st.pc = Host.addrOf (k + 7954)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (next : ∀ st', 1 < s.mu → Ready rt S σ T pool wp tb cell sc a m0 mA X (roundStep keccakF1600 s).ps (roundStep keccakF1600 s).p (roundStep keccakF1600 s).w (2 ^ (s.mu - 1)) (s.mu - 1) st'.data → st'.pc = Host.addrOf (k + 7954) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (over : ∀ st', s.mu = 1 → SumEnd rt S σ T pool wp tb cell sc a m0 mA X (roundStep keccakF1600 s).ps st'.data → st'.pc = Host.addrOf (k + 8187) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  obtain ⟨σ1, lines, pb, sp, pp, pw, np, nw, cp, cw, hW, hT, r12, rbx, r15, w88, w16, hcp, w8, hcw, r14⟩ := h
  have hpow : 2 ^ s.mu < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) h31
  refine tail_send hp hadd hdup hSa hE hI htb hW hg hlen h7824 hT.msg hpc hr stop fun st1 σ2 pb1 sp1 hW1 hf1 hs1 hch w960 p1 rg1 r1 ↦ ?_
  have mp : (pp, np) ∈ [(pp, np), (pw, nw)] ++ X := List.mem_append_left _ List.mem_cons_self
  have mw : (pw, nw) ∈ [(pp, np), (pw, nw)] ++ X := List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hpoly := (Eqs.ofOwn hs1 (.inr ⟨_, mp, rfl, by rw [Array.length_toList, hT.sizes.1]; exact hT.room.1⟩)).es hT.poly
  have hweight := (Eqs.ofOwn hs1 (.inr ⟨_, mw, rfl, by rw [Array.length_toList, hT.sizes.2]; exact hT.room.2⟩)).es hT.weight
  have x12 := (rg1 .r12 (by simp)).trans r12
  have x15 := (rg1 .r15 (by simp)).trans r15
  have xbx := (rg1 .rbx (by simp)).trans rbx
  have x14 := (rg1 .r14 (by simp)).trans r14
  have z88 := hf1.frWord w88 (by decide) (by decide)
  have z16 := hf1.frWord w16 (by decide) (by decide)
  have z8 := hf1.frWord w8 (by decide) (by decide)
  by_cases h1 : s.mu = 1
  · have hn2 : 2 ^ s.mu = 2 := by rw [h1]; rfl
    rw [hn2] at x15 z88 hT
    refine tail_fold_one hp hmal hfree hSr hE hI htb (p := #[]) (w := #[]) (live := False) id hW1 ⟨hT.room.1, hT.room.2⟩ x12 x15 xbx z88 z16 hcp z8 p1 r1 stop fun st2 hF hf2 p2 r2 ↦ ?_
    rw [x14] at hF
    exact tail_next hp hpd hfree hSr hS40 hE hI htb (by omega) (by decide) (by decide) h0 h31 hF hcw (hf2.frWord w960 (by decide) (by decide)) p2 r2 (fun _ h ↦ absurd h1 (Nat.ne_of_gt h)) over
  · obtain ⟨e, he⟩ : ∃ e, s.mu = e + 2 := ⟨s.mu - 2, by omega⟩
    refine tail_fold hp hfold hfree hSr0 hE hI htb (e := e) (by rw [he]) (by omega) hW1 hT.sizes hT.room hpoly hweight hch x12 x15 xbx z88 z16 hcp z8 p1 r1 stop fun st2 hF hf2 p2 r2 ↦ ?_
    rw [x14, show e + 1 = s.mu - 1 by omega] at hF
    exact tail_next hp hpd hfree hSr hS40 hE hI htb (fun _ ↦ trivial) (Nat.two_pow_pos _) (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ 1)) (by omega)) h0 h31 hF hcw (hf2.frWord w960 (by decide) (by decide)) p2 r2
      next (fun _ h ↦ absurd h h1)

theorem step_ground (s : LevelState) : (roundStep keccakF1600 s).ps.fs.ground = none := Grind.sample_ground _

theorem step_proof (s : LevelState) : (roundStep keccakF1600 s).ps.proof.length = s.ps.proof.length + 48 := roundIter_proof (π := keccakF1600) (s := s) 1

theorem ready_word {p w : Array E} {n j : Nat} {m : MachineData} (h : Ready rt S σ T pool wp tb cell sc a m0 mA X ps p w n j m) (h7824 : FrWord m0 7824 a.ps.toNat mA) : FrWord m0 7824 a.ps.toNat m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hW, -⟩ := h
  exact hW.frame.frWord h7824 (by decide) (by decide)

/-- **All the rounds of the last level.** -/
theorem tail_loop (hp : Placed recCode k) (hpd : Placed spanCode kd) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hadd : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec) (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb)
    (hSr0 : Sr + (recFrame + 16) ≤ S) (hSa : addScalarStack Sr + (recFrame + 8) ≤ S) (hS40 : 40 + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h7824 : FrWord m0 7824 a.ps.toNat mA) (stop : ∀ st', StageStop (recStage k) s0 st' → R st') :
    ∀ (n : Nat) {s : LevelState} {st : MachineState}, s.mu = n + 1 → s.mu < 32 → s.ps.fs.ground = none → s.ps.proof.length + 48 * s.mu < 2 ^ 61 → Ready rt S σ T pool wp tb cell sc a m0 mA X s.ps s.p s.w (2 ^ s.mu) s.mu st.data →
      st.pc = Host.addrOf (k + 7954) → Reaches s0 st →
      (∀ st', SumEnd rt S σ T pool wp tb cell sc a m0 mA X (roundFrom keccakF1600 s s.mu).ps st'.data → st'.pc = Host.addrOf (k + 8187) → Reaches s0 st' → Eventually (step1 Host.exe) R st') → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero =>
    intro s st e h31 hg hlen h hpc hr over
    refine tail_turn hp hpd hmal hfree hadd hdup hfold hSr0 hSa hS40 hE hI htb (by omega) h31 hg (by omega) (ready_word h h7824) h hpc hr stop (fun _ h1 ↦ absurd e (Nat.ne_of_gt h1)) fun st' h1 hE' ↦ ?_
    rw [h1] at over
    exact over st' hE'
  | succ n ih =>
    intro s st e h31 hg hlen h hpc hr over
    refine tail_turn hp hpd hmal hfree hadd hdup hfold hSr0 hSa hS40 hE hI htb (by omega) h31 hg (by omega) (ready_word h h7824) h hpc hr stop (fun st' _ hR p' r' ↦ ?_) fun _ h1 ↦ by omega
    have hl : (roundStep keccakF1600 s).ps.proof.length = s.ps.proof.length + 48 := step_proof s
    refine ih (s := roundStep keccakF1600 s) (by show s.mu - 1 = _; omega) (by show s.mu - 1 < 32; omega) (step_ground s) (by rw [hl]; show _ + 48 * (s.mu - 1) < _; omega) hR p' r' ?_
    have e : roundFrom keccakF1600 (roundStep keccakF1600 s) (roundStep keccakF1600 s).mu = roundFrom keccakF1600 s s.mu := by
      rw [roundFrom_step]
      exact congrArg (roundFrom keccakF1600 s) (show s.mu - 1 + 1 = s.mu by omega)
    rw [e]
    exact over

end

#guard_axioms tail_loop

end

end ProverAsm.Whir.Rec.Tail
