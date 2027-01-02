module

public import ProverAsm.Whir.Rec.Weights.States
public import ProverAsm.Whir.Rec.Weights.FoldSum
public import ProverAsm.Model.Whir.Recursive.LevelAt
public import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Whir.Rec.Grind.Levels
import ProverAsm.Heavy

/-!
# The folded rows: the sizes of a level, and the state when its rows are folded

- `opened_sizes`: what the model and the ladder give of a level's state after its openings.
- `folded_of`: the clauses of `AtFolded` from those of `AtOpened` and the words that the stretch wrote.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Model.Whir.Recursive (LevelState openedAt levelAt queriesAt play)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The sizes of a level that is not the last**, after its openings. -/
structure LevelSizes (s : LevelState) (level next : Whir.Level) (qs : List Nat) : Prop where
  mu : 0 < s.mu ∧ s.mu < 31
  rate : 1 ≤ level.logInvRate ∧ level.logInvRate ≤ 24
  fold : 0 < level.fold ∧ level.fold < 31
  next : 1 ≤ next.logInvRate ∧ next.logInvRate ≤ 24 ∧ next.fold = 4
  queries : 0 < qs.length ∧ qs.length ≤ 1000
  rs : s.rs.length = level.fold

/-- The ranges of the frame that the stretch writes. -/
def wroteF : List (Nat × Nat) := [(16, 24), (40, 56), (80, 88), (96, 104), (120, 136), (168, 184), (192, 208), (1504, 1512), (1536, 1544), (2864, 2880), (3136, 3176)]

end

public section

section
variable {π : KeccakState → KeccakState} {levels : List Whir.Level} {start s s' : LevelState} {z : List E} {qs : List Nat} {lam : E} {level next : Whir.Level}

/-- A level's rounds draw as many challenges as it folds. -/
theorem rounds_rs {k : Nat} (h : s.rounds π k = some s') : s'.rs.length = k := by
  obtain ⟨r, h', rfl⟩ := Option.map_eq_some_iff.mp h
  rcases (ProverAsm.Model.Whir.Recursive.lock_rounds k 0 (s.w, s.p)).run (π := π) (γ := Unit) (δ := Unit) (fun _ ↦ .ret ()) (fun _ ↦ .ret ()) s.ps [] with ⟨h1, -⟩ | ⟨a, b, ps', h1, h2, -⟩
  · rw [h1] at h'
    cases h'
  · rw [h1] at h'
    cases h'
    exact h2.2

/-- **The sizes after a level's openings.** -/
theorem opened_sizes {ρ i : Nat} (hl : Whir.ladder start.mu ρ = some levels) (hv : levels[i]? = some level) (hnx : levels[i + 1]? = some next) (h : openedAt π levels start i = some (s, z, qs, lam)) :
    LevelSizes s level next qs := by
  obtain ⟨⟨s1, z1, qs1, lam1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s2, h2, h⟩ := Option.map_eq_some_iff.mp h
  have hq : qs1 = qs := congrArg (·.2.2.1) h
  obtain rfl : s2 = s := congrArg (·.1) h
  subst hq
  obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.mp h2
  have h1' := h1
  obtain ⟨⟨s3, z3⟩, h3, h1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨level', h4, h1⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨q, -, h1⟩ := Option.map_eq_some_iff.mp h1
  have e1 : { s3 with ps := q.2 } = s1 := congrArg (·.1) h1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ProverAsm.Whir.Rec.Grind.commitAt_sizes h3 hl hv
  have h3' := h3
  obtain ⟨s4, h5, h3⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨-, -, b1, -⟩ := ProverAsm.Whir.Rec.Grind.roundsAt_sizes h5 hl hv
  have b2 := ProverAsm.Whir.Rec.Grind.roundsAt_mu h5
  obtain ⟨n', -, h3⟩ := Option.bind_eq_some_iff.mp h3
  have e3 : s3.rs = s4.rs := by
    obtain ⟨r, -, hx⟩ := Option.map_eq_some_iff.mp h3
    exact (congrArg (·.1.rs) hx).symm
  obtain ⟨b3, -, -, -⟩ := ProverAsm.Model.Whir.Recursive.commit_facts h3
  obtain ⟨s5, h6, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨level'', h7, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain rfl : level = level'' := Option.some.inj (hv.symm.trans h7)
  obtain ⟨c1, -, c3, -, -⟩ := ProverAsm.Model.Whir.Recursive.level_ok hl (by omega) hnx
  have c2 := (ProverAsm.Model.Whir.Recursive.level_ok hl (by omega) hnx).2.2.1
  obtain ⟨d1, -, -, d2⟩ := ProverAsm.Model.Whir.Recursive.queriesAt_facts h6 hv h1'
  have hmu : s1.mu = s3.mu := by rw [← e1]
  have d2 := d2 (by omega) (by omega)
  have hb := ProverAsm.Model.Whir.Recursive.rounds_facts h5
  have hlt := (ProverAsm.Model.Whir.Recursive.ladder_range hl).1
  have hle := (ProverAsm.Whir.Rec.Grind.levelAt_mu i s5 h6)
  refine ⟨⟨by show 0 < s1.mu; omega, by show s1.mu < 31; omega⟩, ⟨a5, a6⟩, ⟨b1, by omega⟩, ⟨(ProverAsm.Model.Whir.Recursive.level_ok hl (by omega) hnx).2.1, c2, c1⟩, ⟨Nat.lt_of_lt_of_eq a3 d2.symm, Nat.le_trans (Nat.le_of_eq d2) a4⟩, ?_⟩
  show s1.rs.length = _
  rw [← e1]
  show s3.rs.length = _
  rw [e3]
  exact rounds_rs h5

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {rows : List E}

/-- **The state when the rows are folded.** -/
theorem folded_of (h : AtOpened rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam rows m) (Z : LevelSizes s level next qs)
    (hi0 : i ≠ 0 → 0 < before.mu - level.fold + level.logInvRate) {v : BitVec 64} {n : Nat} (hvn : (v, n) ∉ own)
    (hM : Way rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own recFrame σ'' lines' ((v, n) :: own) wroteF m') (G : SumRegs m0 (2 ^ (s.mu + level.logInvRate)) qs.length m')
    (hps : OwnSame [(a.ps, proverStateBytes)] m.dmem m'.dmem)
    (w40 : FrWord m0 40 (wordOf m.dmem (fr m0 2160) 8) m') (w80 : FrWord m0 80 qs.length m') (w176 : FrWord m0 176 v.toNat m') (w192 : FrWord m0 192 (reg m .r13).toNat m') (w168 : FrWord m0 168 qs.length m')
    (w200 : FrWord m0 200 (wordOf m.dmem (fr m0 1864) 8) m') (w1504 : FrWord m0 1504 2 m') (w1536 : FrWord m0 1536 0 m') :
    AtFolded rt S σ T pool wp tb cell sc a m0 σ'' ((v, n) :: own) i level next before s z qs lam m' := by
  have hf := hM.frame
  have hs := hM.same
  have hsub := hM.sub
  have hst : ∀ ps, Stays own own ps := fun _ _ hb _ ↦ hb
  obtain ⟨lines1, hk1⟩ := h.base.kept
  have hk := hM.kept
  have hrsp : rspOf m' = rspOf m := hk.rsp.trans hk1.rsp.symm
  obtain ⟨sp, pb, h1, h2, h3, h4, h5⟩ := h.base.transcript
  have hpw : 2 ^ (s.mu + level.logInvRate) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := Z.mu; have := Z.rate; omega)
  have e0 : levelBufs m0 m' = levelBufs m0 m := levelBufs_same hf (by decide) (by decide)
  have e1 : laterBufs m0 1680 m' = laterBufs m0 1680 m := laterBufs_same hf (by decide) (by decide)
  have e2 : freshBufs m0 m' = freshBufs m0 m := by
    unfold freshBufs
    rw [frBuf_same hf (c := 2104) (p := 2112) (by decide) (by decide) (by decide) (by decide), laterBufs_same hf (o := 2688) (by decide) (by decide)]
  have e3 : queryBufs m0 m' = queryBufs m0 m := by
    unfold queryBufs
    rw [frBuf_same hf (c := 1856) (p := 1864) (by decide) (by decide) (by decide) (by decide), frBuf_same hf (c := 2152) (p := 2160) (by decide) (by decide) (by decide) (by decide)]
  have e4 : foldedBufs m0 m' = [v] ++ (if reg m .r13 = 0 then [] else [BitVec.ofNat 64 (wordOf m.dmem (fr m0 224) 8)]) := by
    unfold foldedBufs frBuf bufAt
    rw [w80.2, w176.2, w192.2, ite_eq_right (by have := Z.queries; omega), (hf.fr (o := 224) (n := 8) (by decide) (by decide)).word, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    congr 1
    by_cases h0 : reg m .r13 = 0
    · rw [ite_eq_left h0, h0]
      rfl
    · rw [ite_eq_right h0, ite_eq_right fun hx : (reg m .r13).toNat = 0 ↦ h0 (BitVec.eq_of_toNat_eq hx)]
  set X := (if i = 0 then [] else laterBufs m0 1680 m) ++ freshBufs m0 m ++ queryBufs m0 m with hX
  set Y := (if reg m .r13 = 0 then [] else [BitVec.ofNat 64 (wordOf m.dmem (fr m0 224) 8)]) with hY
  have hbufs : weightBufs m0 i m' ++ [] = X ++ ([v] ++ Y) := by
    unfold weightBufs
    rw [e1, e2, e3, e4, List.append_nil]
  have hv0 : ∀ q n', (q, n') ∈ own → q ≠ v := fun q n' hq he ↦ hvn (own_inj hk.own hk.la (List.mem_cons_of_mem _ hq) List.mem_cons_self he ▸ hq)
  have hopp := fun hi ↦ opened_keep hf hs hsub (h.opened hi) hi (hi0 hi) (by decide) (by decide) (hst _)
  have hN' : 0 < s.mu - next.fold + next.logInvRate := by have := Z.next; omega
  refine ⟨⟨⟨⟨_, hk⟩, fixed_keep hf h.base.fixed hrsp (by decide) (by decide), hf.frWord h.base.inTask (by decide) (by decide),
      ⟨sp, pb, h1, ?_, fun b hb ↦ hsub b (h3 b hb), ?_, fun q hq ↦ ?_⟩, tables_keep hf hs hsub h.base.tables h.base.capW (by decide) (by decide) (hst _),
      h.base.capW.imp fun c hc ↦ ⟨hc.1, hf.frWord hc.2 (by decide) (by decide)⟩, fun h0 ↦ hf.frWord (h.base.none h0) (by decide) (by decide)⟩, hopp, sizes_keep hf h.sizes (by decide) (by decide),
      queried_keep hf hs hsub h.queried hN' (by decide) (by decide) (hst _), ⟨hf.frWord h.freshRows.1 (by decide) (by decide), hf.frWord h.freshRows.2 (by decide) (by decide)⟩,
      ⟨hf.frWord h.noMsg.1 (by decide) (by decide), hf.frWord h.noMsg.2.1 (by decide) (by decide), hf.frWord h.noMsg.2.2 (by decide) (by decide)⟩, ⟨w1504, w1536⟩⟩,
    by rw [G.r10]; exact nat64 hpw, by rw [G.r14]; exact nat64 (by have := Z.queries; omega), G.r12, G.r13, G.rdi, w168, ?_, ?_⟩
  · exact Eqs.proverState (Eqs.ofOwn hps (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) hs h3 h2
  · have h4 : (levelBufs m0 m ++ (X ++ Y) ++ pb.blocks.map (·.1)).Nodup := h4
    have h5 : ∀ q ∈ levelBufs m0 m ++ (X ++ Y), ∃ n, (q, n) ∈ own := h5
    have hpv : ∀ q ∈ pb.blocks.map (·.1), q ≠ v := fun q hq ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      exact hv0 _ b.2 (h3 b hb)
    have hbv : ∀ q ∈ levelBufs m0 m ++ (X ++ Y), q ≠ v := fun q hq ↦ (h5 q hq).elim fun n' h ↦ hv0 q n' h
    rw [e0, hbufs]
    clear_value X Y
    have hp : (levelBufs m0 m ++ (X ++ ([v] ++ Y)) ++ pb.blocks.map (·.1)).Perm (v :: (levelBufs m0 m ++ (X ++ Y) ++ pb.blocks.map (·.1))) := by
      rw [List.singleton_append, ← List.append_assoc, ← List.append_assoc, List.append_assoc (levelBufs m0 m ++ X), List.append_assoc (levelBufs m0 m ++ X)]
      exact List.perm_middle
    refine hp.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hx ↦ ?_, h4⟩)
    exact (List.mem_append.mp hx).elim (fun hx ↦ hbv v hx rfl) fun hx ↦ hpv v hx rfl
  · have h5 : ∀ q ∈ levelBufs m0 m ++ (X ++ Y), ∃ n, (q, n) ∈ own := h5
    rw [e0, hbufs] at hq
    clear_value X Y
    have hq : q = v ∨ q ∈ levelBufs m0 m ++ (X ++ Y) := by
      simp only [List.mem_append, List.mem_singleton] at hq ⊢
      grind
    rcases hq with rfl | hq
    · exact ⟨n, List.mem_cons_self⟩
    · obtain ⟨n', h⟩ := h5 q hq
      exact ⟨n', List.mem_cons_of_mem _ h⟩
  · rw [(hf.fr (o := 1864) (n := 8) (by decide) (by decide)).word]
    exact w200
  · rw [(hf.fr (o := 2160) (n := 8) (by decide) (by decide)).word]
    exact w40

end

#guard_axioms opened_sizes
#guard_axioms folded_of

end

end ProverAsm.Whir.Rec.Weights
