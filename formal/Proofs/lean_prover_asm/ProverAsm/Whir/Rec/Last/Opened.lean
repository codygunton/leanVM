module

public import ProverAsm.Whir.Rec.Last.OpenWalks
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Whir.Rec.Kit.FrameWalk
public import ProverAsm.Whir.Rec.OpenLater.Pre
public import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Whir.Rec.OpenLater.Stretch
import ProverAsm.Whir.Rec.OpenLater.Assemble
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Heavy

/-!
# The last level's openings (x86-64)

`last_opened`: from the return of the query sampler in the last level (directive 7712, `AtLastQueried`) each run comes to directive 7730 (`AtLastOpened`), with the opening of the level's tree at the queries in the
transcript, or the process ends at a refused allocation inside `LigeroWitness::open` or `ProverState::add_merkle_opening`.
-/

namespace ProverAsm.Whir.Rec.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.OpenLater
open ProverAsm.Model.Whir.Recursive (LevelState levelAt roundsAt lastSent lastQueries lastOpened play ligeroCommitExt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverX64V3Clmul.Whir.Open (LigeroOpenSpec AddOpeningSpec)
open ProverAsm.Model.Transcript (Holds)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The last level's openings are done**: the machine is at directive 7730, in the model's state after them. The rows are the opened leaves of the level's tree, as scalars. -/
def LastOpened [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData) (i : Nat)
    (level : Whir.Level) (before : LevelState) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 7730) ∧ FrWord m0 400 2 st.data ∧ ∃ σ' own s qs t, lastOpened keccakF1600 a.levels (recStart a W) i = some (s, qs) ∧ s.cs[i]? = some t ∧
    AtLastOpened rt S σ T pool wp tb cell sc a m0 σ' own i level before s qs (qs.flatMap fun q ↦ extRow (t.1.word q)) st.data

end

/-! ## The model -/

section
variable {π : KeccakState → KeccakState} {levels : List Whir.Level} {start before s : LevelState} {l : Nat} {level : Whir.Level} {qs : List Nat}

/-- **The state at the last level's queries.** -/
theorem lastQueries_facts (h : levelAt π levels start l = some before) (hv : levels[l]? = some level) (hq : lastQueries π levels start l = some (s, qs)) :
    s.mu = before.mu - level.fold ∧ s.cs = before.cs ∧ (∀ q ∈ qs, q < 2 ^ (s.mu + level.logInvRate)) ∧ (1 ≤ s.mu + level.logInvRate → s.mu + level.logInvRate ≤ 192 → qs.length = level.queries) ∧
      s.ps.openings.length = start.ps.openings.length + l := by
  obtain ⟨s2, h2, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain ⟨level', h3, hq⟩ := Option.bind_eq_some_iff.mp hq
  obtain rfl : level = level' := Option.some.inj (hv.symm.trans h3)
  obtain ⟨⟨qs', ps⟩, h4, hq⟩ := Option.map_eq_some_iff.mp hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
  obtain ⟨s1, h5, h2⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨r, h6, rfl⟩ := Option.map_eq_some_iff.mp h2
  obtain ⟨s0, h7, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain rfl : before = s0 := Option.some.inj (h.symm.trans h7)
  obtain ⟨level'', h8, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain rfl : level = level'' := Option.some.inj (hv.symm.trans h8)
  obtain ⟨a1, a2⟩ := ProverAsm.Model.Whir.Recursive.rounds_facts h5
  have o1 := ProverAsm.Model.Whir.Recursive.play_openings _ _ _ h4
  have o2 := ProverAsm.Model.Whir.Recursive.play_openings _ _ _ h6
  obtain ⟨ps1, -, h4⟩ := Option.bind_eq_some_iff.mp (show ((r.2.grind π Whir.queryGrindingBits).bind fun ps1 ↦ play π (Script.follow (sampleQueries (s1.mu + level.logInvRate) level.queries)) ps1) = some (qs', ps) from h4)
  obtain ⟨q1, q2⟩ := ProverAsm.Model.Whir.Recursive.play_queriesAux _ _ _ _ _ _ h4
  refine ⟨a1, a2, q1, fun a b ↦ q2 a b (Nat.le_refl _), ?_⟩
  rw [← ProverAsm.Model.Whir.Recursive.levelAt_openings _ _ h, ← ProverAsm.Model.Whir.Recursive.rounds_openings h5]
  exact congrArg List.length (o1.trans o2)

end

/-! ## The state after the calls -/

def wroteO : List (Nat × Nat) := [(40, 48), (176, 184), (752, 776), (3136, 3184)]

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 σ5 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs}
  {m0 m m5 : MachineData} {lines5 : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {i : Nat} {level : Whir.Level} {before s : LevelState} {qs : List Nat}

/-- **The state at directive 7730.** -/
theorem last_opened_of {sp : Sponge} {pb : PsBufs} {bytes : List UInt8} {opening rows : BitVec 64} {capO capR : Nat} {v : BitVec 64 × Nat} {xs : List E}
    (h : AtLastQueried rt S σ T pool wp tb cell sc a m0 σ1 own i level before s qs m)
    (hps : Holds s.ps.fs sp) (hpb : ∀ b ∈ pb.blocks, b ∈ own) (hnames : (levelBufs m0 m ++ (openedBufs a m0 i m ++ frBuf m0 136 144 m) ++ pb.blocks.map (·.1)).Nodup)
    (hheld : ∀ q ∈ levelBufs m0 m ++ (openedBufs a m0 i m ++ frBuf m0 136 144 m), ∃ n, (q, n) ∈ own) (hpv : 0 < pb.openings.2) (hN : 0 < before.mu - level.fold + level.logInvRate)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ5 lines5
      ((v.1, 24 * v.2) :: ((rows, 24 * capR) :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb) m5)
    (hf : FrSame m0 recFrame (recFrame + 8 + 8) wroteO m.dmem m5.dmem) (hs : OwnSame (own.filter fun x ↦ x ≠ vecBlock pb) m.dmem m5.dmem)
    (hr : (rows, 24 * capR) ∉ own) (ho : (opening, capO) ∉ own) (hro : (rows, 24 * capR) ≠ (opening, capO)) (hv : v = pb.openings ∨ (v.1, 24 * v.2) ∉ (rows, 24 * capR) :: (opening, capO) :: own)
    (hst : ProverStateAt m5.dmem a.ps sp s.ps.proof (s.ps.openings ++ [bytes]) ⟨pb.proof, v, pb.each ++ [(opening, capO)]⟩)
    (hxs : VecEAt m5.dmem (fr m0 3136) rows xs) (hx0 : 0 < xs.length) (hxc : xs.length ≤ capR) (hcr : UsizeAt m5.dmem (fr m0 3136) capR) (h40 : FrWord m0 40 capR m5) (h176 : FrWord m0 176 rows.toNat m5) :
    AtLastOpened rt S σ T pool wp tb cell sc a m0 σ5 ((v.1, 24 * v.2) :: ((rows, 24 * capR) :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb) i level before
      { s with ps := s.ps.addMerkleOpening bytes } qs xs m5 := by
  have hi : i ≠ 0 := Nat.ne_of_gt h.pos
  set own5 := (v.1, 24 * v.2) :: ((rows, 24 * capR) :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb with hown5
  obtain ⟨lines1, hk1⟩ := h.base.kept
  have hspl : pb.blocks = [pb.proof].filter (fun r ↦ 0 < r.2) ++ vecBlock pb :: pb.each.filter fun r ↦ 0 < r.2 := blocks_split hpv
  have hvb : vecBlock pb ∈ pb.blocks := by rw [hspl]; simp
  have hvo := hpb _ hvb
  have hsub : ∀ b ∈ own.filter (fun x ↦ x ≠ vecBlock pb), b ∈ own5 := fun b hb ↦ by
    have := List.mem_filter.mp hb
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.1), this.2⟩)
  have hstay : Stays own (own.filter fun x ↦ x ≠ vecBlock pb) (levelBufs m0 m ++ (openedBufs a m0 i m ++ frBuf m0 136 144 m)) := fun b hb hp ↦ by
    refine List.mem_filter.mpr ⟨hb, decide_eq_true fun he ↦ ?_⟩
    exact (List.nodup_append.mp hnames).2.2 _ hp _ (List.mem_map.mpr ⟨_, hvb, rfl⟩) (by rw [he])
  have hop : openedBufs a m0 i m = laterBufs m0 1680 m := by unfold openedBufs; rw [ite_eq_right hi]
  have hop5 : openedBufs a m0 i m5 = laterBufs m0 1680 m5 := by unfold openedBufs; rw [ite_eq_right hi]
  have hrsp : rspOf m5 = rspOf m := hk.rsp.trans hk1.rsp.symm
  have e0 := levelBufs_same hf (by decide) (by decide)
  have e1 := laterBufs_same hf (o := 1680) (by decide) (by decide)
  have e2 := frBuf_same hf (c := 136) (p := 144) (by decide) (by decide) (by decide) (by decide)
  have e3 : frBuf m0 3136 3144 m5 = [rows] := by
    unfold frBuf
    rw [show fr m0 3144 = off (fr m0 3136) 8 from fr_off 3136 8]
    exact bufAt_vec hx0 hxs.1
  have mem5 : ∀ b ∈ own, b ≠ vecBlock pb → b ∈ own5 := fun b hb hn ↦ hsub b (List.mem_filter.mpr ⟨hb, decide_eq_true hn⟩)
  have hr5 : (rows, 24 * capR) ∈ own5 := List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true fun he ↦ hr (he ▸ hvo)⟩)
  have ho5 : (opening, capO) ∈ own5 := List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true fun he ↦ ho (he ▸ hvo)⟩)
  have hvl : 0 < v.2 := by
    have := hst.2.2.2.2.2.1
    rw [List.length_append, List.length_singleton] at this
    have : s.ps.openings.length + 1 ≤ v.2 := this
    omega
  have hocap : 0 < capO := (hk.la.2.2 _ (hk.own.live _ ho5)).2.2.2.2.1
  have hnew : (⟨pb.proof, v, pb.each ++ [(opening, capO)]⟩ : PsBufs).blocks = [pb.proof].filter (fun r ↦ 0 < r.2) ++ (v.1, 24 * v.2) :: (pb.each.filter (fun r ↦ 0 < r.2) ++ [(opening, capO)]) := by
    rw [blocks_split hvl, List.filter_append, List.filter_cons_of_pos (a := (opening, capO)) (by exact decide_eq_true hocap), List.filter_nil]
  obtain ⟨B, hB1, hB2⟩ := exists_blocks hheld
  rw [← hB1, ← List.map_append, hspl] at hnames
  have hBn := List.Nodup.of_map _ hnames
  have hBB : ∀ b ∈ B ++ ([pb.proof].filter (fun r ↦ 0 < r.2) ++ vecBlock pb :: pb.each.filter fun r ↦ 0 < r.2), b ∈ own := fun b hb ↦
    (List.mem_append.mp hb).elim (hB2 b) fun hb ↦ hpb b (hspl ▸ hb)
  have hfin := names_nodup (v := (v.1, 24 * v.2)) hBn hBB hr ho hro (by
    rcases hv with hv | hv
    · exact .inl (by rw [hv])
    · simp only [List.mem_cons, not_or] at hv
      exact .inr ⟨hv.2.2, hv.1, hv.2.1⟩)
  have hall : ∀ b ∈ B ++ [(rows, 24 * capR)] ++ ([pb.proof].filter (fun r ↦ 0 < r.2) ++ (v.1, 24 * v.2) :: (pb.each.filter (fun r ↦ 0 < r.2) ++ [(opening, capO)])), b ∈ own5 := by
    have hd := List.nodup_append.mp hBn
    have hd2 := List.nodup_append.mp hd.2.1
    intro b hb
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (hb | rfl) | hb | rfl | hb | rfl
    · exact mem5 b (hB2 b hb) fun he ↦ hd.2.2 b hb _ (by simp) he
    · exact hr5
    · exact mem5 b (hBB b (by simp only [List.mem_append]; exact .inr (.inl hb))) fun he ↦ hd2.2.2 b hb _ List.mem_cons_self he
    · exact List.mem_cons_self
    · exact mem5 b (hBB b (by simp only [List.mem_append, List.mem_cons]; exact .inr (.inr (.inr hb)))) fun he ↦ (List.nodup_cons.mp hd2.2.1).1 (he ▸ hb)
    · exact ho5
  have hfinal := map_nodup hk.own hk.la hall hfin
  rw [List.map_append, List.map_append, hB1, ← hnew, List.map_singleton] at hfinal
  have hbufs : openedBufs a m0 i m5 ++ frBuf m0 136 144 m5 ++ frBuf m0 3136 3144 m5 = openedBufs a m0 i m ++ frBuf m0 136 144 m ++ [rows] := by rw [hop5, hop, e1, e2, e3]
  have hcw := ProverAsm.Bus.X64.wordAt_of_usizeAt hcr
  obtain ⟨-, -, c8, -⟩ := hxs.1
  rw [← fr_off] at c8
  have hpw := ProverAsm.Bus.X64.wordAt_of_usizeAt c8
  exact
    { base :=
        { kept := ⟨_, hk⟩
          fixed := fixed_keep hf h.base.fixed hrsp (by decide) (by decide)
          inTask := hf.frWord h.base.inTask (by decide) (by decide)
          transcript := by
            refine ⟨sp, _, hps, hst, fun b hb ↦ hall b (List.mem_append_right _ (hnew ▸ hb)), ?_, fun q hq ↦ ?_⟩
            · rw [hbufs, e0, ← List.append_assoc]
              exact hfinal
            · rw [hbufs, e0, ← List.append_assoc, ← hB1, show [rows] = [(rows, 24 * capR)].map (·.1) from rfl, ← List.map_append] at hq
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
              exact ⟨b.2, hall b (List.mem_append_left _ hb)⟩
          tables := tables_keep hf hs hsub h.base.tables h.base.capW (by decide) (by decide) (hstay.sub fun p hp ↦ List.mem_append_left _ hp)
          capW := h.base.capW.imp fun c hc ↦ ⟨hc.1, hf.frWord hc.2 (by decide) (by decide)⟩
          none := fun h0 ↦ absurd h0 hi }
      opened := opened_keep hf hs hsub h.opened hi hN (by decide) (by decide) (hstay.sub fun p hp ↦ by rw [hop]; simp [hp])
      pos := h.pos
      last := h.last
      sizeAt := hf.frWord h.sizeAt (by decide) (by decide)
      queries := queries_keep hf hs hsub h.queries (by decide) (by decide) (hstay.sub fun p hp ↦ by simp [show p ∈ frBuf m0 136 144 m from hp])
      rowsAt := ⟨rows, hxs, .inr ⟨_, hr5, rfl, Nat.mul_le_mul_left _ hxc⟩⟩
      rowsCap := by rw [show wordOf m5.dmem (fr m0 3136) 8 = capR from hcw.2]; exact h40
      rowsPtr := by rw [show wordOf m5.dmem (fr m0 3144) 8 = rows.toNat from hpw.2]; exact h176 }

end

/-! ## The stretch -/

theorem oneO : OneRegion atO recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩
theorem oneP : OneRegion atP recFrame 8 := ⟨rfl, rfl, rfl, ⟨[752], rfl, by decide⟩, rfl, rfl, by decide⟩

theorem last_callees : "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whirNtB2_13LigeroWitness4open" ∈ recCallees ∧
    "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState18add_merkle_opening" ∈ recCallees :=
  ⟨callee_of_site 7718 (by decide +kernel) (by decide +kernel), callee_of_site 7729 (by decide +kernel) (by decide +kernel)⟩

/-- The values of a template's variables. -/
def gO (b : BitVec 64) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 := if j = 17 then b else vs.getD (j - 18) 0

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k i : Nat} {level : Whir.Level} {before s : LevelState} {qs : List Nat} {s0 st : MachineState}

/-- **The openings of the last level.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem last_opened (hp : Placed recCode k) (hopen : LigeroOpenSpec rt Sr cell tb sc.off) (hadd : AddOpeningSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hv : a.levels[i]? = some level) (hbf : levelAt keccakF1600 a.levels (recStart a W) i = some before)
    (hqs : lastQueries keccakF1600 a.levels (recStart a W) i = some (s, qs)) (h : AtLastQueried rt S σ T pool wp tb cell sc a m0 σ1 own i level before s qs st.data)
    (w400 : FrWord m0 400 2 st.data) (hpc : st.pc = Host.addrOf (k + 7712)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ LastOpened k rt S σ T pool wp tb cell sc a W m0 i level before st' ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hi : i ≠ 0 := Nat.ne_of_gt h.pos
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  -- The level's sizes.
  obtain ⟨f4, r1, r2, q1, q2⟩ := ProverAsm.Model.Whir.Recursive.level_ok hl (by omega) hv
  have hμ := (ProverAsm.Model.Whir.Recursive.ladder_range hl).1
  have hcs : (recStart a W).cs.length = 1 := rfl
  obtain ⟨hlen, hmu⟩ := ProverAsm.Model.Whir.Recursive.levelAt_facts hcs i before hbf
  have hmu : before.mu ≤ a.μ := hmu
  obtain ⟨hsmu, hscs, hqr, hql, hops⟩ := lastQueries_facts hbf hv hqs
  have hql := hql (by omega) (by omega)
  have htree := ProverAsm.Model.Whir.Recursive.tree_at hcs (by omega) hbf hv
  have hst : s.cs[i]? = some (before.tree keccakF1600 level, 3 * 2 ^ level.fold) := by rw [hscs]; exact htree
  have hops : s.ps.openings.length = a.openings.length + i := hops
  have hlevels : i < a.levels.length := (List.getElem?_eq_some_iff.mp hv).1
  have hll : a.levels.length ≤ 64 := ProverAsm.Model.Whir.Recursive.ladder_length hl
  have hfew := hE.few.1
  -- The state at the cut.
  obtain ⟨lines1, hk0⟩ := h.base.kept
  obtain ⟨sp, pb, hsp, hps, hpb, hnames, hheld⟩ := h.base.transcript
  have hh := h.opened.held
  unfold OpenedHeld at hh
  rw [ite_eq_right hi] at hh
  obtain ⟨b, hcom⟩ := hh
  obtain ⟨qp, ⟨hqv, hqu⟩, hqh⟩ := h.queries
  have htag : wordOf st.data.dmem (fr m0 1680) 8 < 2 := hcom.1.1
  have hrows := h.opened.rows hi
  have hS8 : recFrame + 8 ≤ S := by omega
  have toNat64 : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  have wa : ∀ {d : DataMem} {x : BitVec 64} {n : Nat}, UsizeAt d x n → WordAt d x 8 (BitVec.ofNat 64 n).toNat := fun hu ↦ by rw [toNat64 hu.1]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt hu
  have hqv' := hqv
  obtain ⟨-, -, q8, q16, -⟩ := hqv'
  rw [← fr_off] at q8 q16
  -- The walk to the call of `open`.
  let g := gO (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg st.data .r14, reg st.data .rbx, qp, BitVec.ofNat 64 qs.length]
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  refine frame_walk H hAr hk0 hS8 hp wO oneO hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, rfl, trivial⟩ hr ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atO, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · refine hk0.rsp.trans ((ptr_slot oneO hg 0).trans ?_).symm
      simp [slot]
    · rfl
    · rfl
  · simp only [atO, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt q8
    · exact wa q16
  · -- The panic: the tag is no all-ones word.
    exfalso
    have hc := hl1.2.1.1
    have e : reg st.data .r14 = BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 1680) 8) := by rw [h.tag.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e : (atO.envAt k g st.data).vars 18 = BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 1680) 8) := e
    have h01 : wordOf st.data.dmem (fr m0 1680) 8 = 0 ∨ wordOf st.data.dmem (fr m0 1680) 8 = 1 := by omega
    simp only [SBool.eval, Sym.eval, e] at hc
    rcases h01 with h01 | h01 <;> rw [h01] at hc <;> revert hc <;> decide
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := wO_ok
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk0 (by omega) hS8 oneO hg hl1 o2 (by omega) o1 (by decide)
  have hoff : ∀ x ∈ own, ∀ q, InRange x.1 x.2 q → ¬ scratchRet m0 S q := fun x hx q hq ↦ hk0.own_stk H hx hq
  have hpsoff : ∀ x ∈ (a.ps, proverStateBytes) :: own, ∀ q, InRange x.1 x.2 q → ¬ scratchRet m0 S q := fun x hx q hq ↦ (List.mem_cons.mp hx).elim
    (fun e ↦ fun hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, e ▸ hq⟩) fun hx ↦ hoff x hx q hq
  have hs1 : OwnSame ((a.ps, proverStateBytes) :: own) st.data.dmem st1.data.dmem := ownSame_off hx1 hpsoff
  have hs1' : OwnSame own st.data.dmem st1.data.dmem := hs1.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hqbuf : frBuf m0 136 144 st.data = [qp] := by
    unfold frBuf
    rw [show fr m0 144 = off (fr m0 136) 8 from fr_off 136 8]
    exact bufAt_vec (by omega) hqv
  have hqal : qp.toNat % 8 = 0 := hqv.choose_spec.2.2.2.2.2.2
  have hnd : (laterBufs m0 1680 st.data ++ [qp]).Nodup := by
    refine List.Nodup.sublist ?_ (List.nodup_append.mp hnames).1
    refine List.Sublist.trans ?_ (List.sublist_append_right (levelBufs m0 st.data) _)
    unfold openedBufs
    rw [ite_eq_right hi, hqbuf]
  have e1680 := laterBufs_same hf1 (o := 1680) (by decide) (by decide)
  have hN : 0 < before.mu - level.fold + level.logInvRate := by omega
  have hsplb : 0 < pb.openings.2 := by
    have : s.ps.openings.length ≤ pb.openings.2 := hps.2.2.2.2.2.1
    omega
  refine call_step_or (hopen σ1 T pool wp { sc with lines := lines1 } (openArgs m0 b before.p (before.mu - level.fold) level qp qs) htb rfl) hl1.2.2.1
    (open_pre hE hI htb hk1 hSr0 ((leaf_reg hl1 o3).trans (ptr_slot oneO hg 3136)) ((leaf_reg hl1 o4).trans (ptr_slot oneO hg 1680)) (leaf_reg hl1 o5) ?_
      (commitment_keep hf1 hs1' (fun _ h ↦ h) hcom hN (by decide) (by decide) fun _ h _ ↦ h) (hf1.frWord hrows.2 (by decide) (by decide)) ((Eqs.ofOwn hs1' hqh).usizes hqu)
      (.of hqh hqal (by omega)) (by rw [e1680]; exact hnd) f4 hN (by omega) (by omega) (hsmu ▸ hqr)) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st' h1 h2 ↦ .inr (rec_memory last_callees.1 7718 (by decide +kernel) (by decide +kernel) hr1 hl1.2.2.1 h1 h2)
  · rw [leaf_reg hl1 o6]
    exact toNat64 (by omega)
  -- `open` returned.
  obtain ⟨σ2, lines2, rows, capR, opening, capO, hk2, hf2, hs2, hrowsV, hcapR, hopV, hsv2⟩ := open_back H hAr hk1 hSr ((leaf_reg hl1 o3).trans (ptr_slot oneO hg 3136)) hsp2 hq2
  rw [hl1.2.2.2] at hpc2
  set xs := qs.flatMap fun q ↦ extRow (ligeroCommitExt before.p (before.mu - level.fold) level.fold level.logInvRate q) with hxs
  set bytes := (Id.run (buildTreeM (m := Id) keccakF1600 (before.mu - level.fold + level.logInvRate)
    (ligeroCommitExt before.p (before.mu - level.fold) level.fold level.logInvRate))).openingBytes ProverX64V3Clmul.Whir.Open.rowWords qs with hbytes
  have hrowsV : VecEAt st2.data.dmem (fr m0 3136) rows xs := hrowsV
  have hopV : VecBytesAt st2.data.dmem (fr m0 3160) opening capO bytes := hopV
  have hxl : xs.length = 2 ^ level.fold * qs.length := rows_length _ _ _ _ _
  have hrowsV0 := hrowsV
  obtain ⟨⟨capR', c0, c8, c16, hle, hc63, -, hal⟩, hxE⟩ := hrowsV
  have hcc : capR' = capR := (usize_word c0).symm.trans (usize_word hcapR)
  subst hcc
  obtain ⟨b0, b8, b16, hb1, hb2, hb3, hb4, hb5⟩ := hopV
  rw [← fr_off] at c8 c16 b8 b16
  -- The walk to the call of `add_merkle_opening`.
  have hbx2 : reg st2.data .rbx = a.ps := (hsv2 .rbx rfl).trans ((leaf_reg hl1 o7).trans h.rbx)
  let g2 := gO (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [a.ps, BitVec.ofNat 64 capR', rows, BitVec.ofNat 64 capO, opening, BitVec.ofNat 64 bytes.length]
  have hg2 : g2 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  refine frame_walk H hAr hk2 hS8 hp wP oneP hg2 hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨rfl, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [atP, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · refine hk2.rsp.trans ((ptr_slot oneP hg2 0).trans ?_).symm
      simp [slot]
    · exact hbx2
  · simp only [atP, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact wa c0
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt c8
    · exact wa b0
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt b8
    · exact wa b16
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := wP_ok
  obtain ⟨hk3, hf3, hx3⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk2 (by omega) hS8 oneP hg2 hl3 p2 (by omega) p1 (by decide)
  have hoff2 : ∀ x ∈ (a.ps, proverStateBytes) :: (rows, 24 * capR') :: (opening, capO) :: own, ∀ q, InRange x.1 x.2 q → ¬ scratchRet m0 S q := fun x hx q hq ↦ (List.mem_cons.mp hx).elim
    (fun e ↦ fun hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, e ▸ hq⟩) fun hx ↦ hk2.own_stk H hx hq
  have hs3 := ownSame_off hx3 hoff2
  have hs03 : OwnSame ((a.ps, proverStateBytes) :: own) st.data.dmem st3.data.dmem := (hs1.trans hs2).trans (hs3.sub fun x hx ↦ by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
  have hps3 : ProverStateAt st3.data.dmem a.ps sp s.ps.proof s.ps.openings pb :=
    Eqs.proverState (own := own) (Eqs.ofOwn hs03 (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) (hs03.sub fun _ hx ↦ List.mem_cons_of_mem _ hx) hpb hps
  have hown2 : (opening, capO) ∈ (rows, 24 * capR') :: (opening, capO) :: own := List.mem_cons_of_mem _ List.mem_cons_self
  have hnd2 := own_nodup hk2.own hk2.la
  have hrn : (rows, 24 * capR') ∉ own := fun hx ↦ (List.nodup_cons.mp hnd2).1 (List.mem_cons_of_mem _ hx)
  have hon : (opening, capO) ∉ own := (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1
  have hro : (rows, 24 * capR') ≠ (opening, capO) := fun he ↦ (List.nodup_cons.mp hnd2).1 (he ▸ List.mem_cons_self)
  have rw3 : ∀ {o : Nat} {v : NativeRustcX64.Sym}, hasWord atP wP.S0 0 (o + 8) v = true → WordAt st3.data.dmem (fr m0 o) 8 (v.eval (atP.envAt k g2 st2.data)).toNat := fun hw ↦ leaf_fr oneP hg2 hl3 hw
  have us : ∀ {d : DataMem} {x : BitVec 64} {n : Nat}, n < 2 ^ 64 → WordAt d x 8 (BitVec.ofNat 64 n).toNat → UsizeAt d x n := fun hn hu ↦ by rw [toNat64 hn] at hu; exact ProverAsm.Bus.X64.usizeAt_of_wordAt hu hn
  have hopV3 : VecBytesAt st3.data.dmem (fr m0 752) opening capO bytes := by
    refine ⟨us b0.1 (rw3 p7), ?_, ?_, hb1, hb2, hb3, hb4, (Eqs.ofOwn hs3 (p := opening) (n := capO) (.inr ⟨(opening, capO), List.mem_cons_of_mem _ hown2, rfl, Nat.le_refl _⟩)).bytes hb1 hb5⟩
    · rw [← fr_off]
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt (rw3 p8) (BitVec.isLt _)
    · rw [← fr_off]
      exact us b16.1 (rw3 p9)
  have hdi3 : reg st3.data .rdi = a.ps := leaf_reg hl3 p3
  have hnb : (pb.blocks.map (·.1)).Nodup := (List.nodup_append.mp hnames).2.1
  have hvb : vecBlock pb ∈ pb.blocks := List.mem_filter.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true (by show 0 < 24 * pb.openings.2; omega)⟩
  refine call_step (hadd σ2 sp s.ps.proof s.ps.openings pb opening capO bytes) hl3.2.2.1
    (add_pre (by decide) H hAr hk3 hSr hdi3 ((leaf_reg hl3 p4).trans (ptr_slot oneP hg2 752)) hps3 hopV3 hown2 (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hpb x hx)))
      (fun hx ↦ hon (hpb _ hx)) hnb (by omega)) hr3 (fun st4 hpc4 hsp4 hq4 hr4 ↦ ?_)
    fun st' h1 h2 ↦ .inr (rec_sub last_callees.2 hr3 hl3.2.2.1 h1 h2)
  -- `add_merkle_opening` returned.
  obtain ⟨σ4, v, hk4, hf4, hs4, hps4, hvn, hsv4⟩ := add_back H hAr hk3 hSr hdi3 hsp4 (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hpb _ hvb)))) hq4
  rw [hl3.2.2.2] at hpc4
  have midsub : ∀ x ∈ own.filter (fun x ↦ x ≠ vecBlock pb), x ∈ ((rows, 24 * capR') :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb := fun x hx ↦ by
    have := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.1), this.2⟩
  have hs04 : OwnSame (own.filter fun x ↦ x ≠ vecBlock pb) st.data.dmem st4.data.dmem := (hs03.sub fun x hx ↦ List.mem_cons_of_mem _ (List.mem_filter.mp hx).1).trans (hs4.sub midsub)
  have hf04 : FrSame m0 recFrame (recFrame + 8 + 8) wroteO st.data.dmem st4.data.dmem := (((hf1.trans hf2).trans hf3).trans hf4).mono (by decide)
  have hf24 := hf3.trans hf4
  have hx0 : 0 < xs.length := by rw [hxl]; exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hrow : (rows, 24 * capR') ∈ ((rows, 24 * capR') :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb := List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true fun he ↦ hrn (he ▸ hpb _ hvb)⟩
  have hs24 : OwnSame [(rows, 24 * capR')] st2.data.dmem st4.data.dmem := (hs3.sub fun x hx ↦ by rw [List.mem_singleton.mp hx]; simp).trans (hs4.sub fun x hx ↦ by rw [List.mem_singleton.mp hx]; exact hrow)
  have e3136 := hf24.fr (o := 3136) (n := 24) (by decide) (by decide)
  have hts : (before.tree keccakF1600 level).openingBytes (3 * 2 ^ level.fold) qs = bytes := by rw [hbytes, ProverAsm.Model.Whir.Recursive.ligeroCommitExt_eq, show ProverX64V3Clmul.Whir.Open.rowWords = 3 * 2 ^ level.fold by rw [f4]; rfl]; rfl
  refine .done _ (.inl ⟨hpc4, hf04.frWord w400 (by decide) (by decide), σ4, (v.1, 24 * v.2) :: ((rows, 24 * capR') :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb, { s with ps := s.ps.addMerkleOpening bytes }, qs, (before.tree keccakF1600 level, 3 * 2 ^ level.fold), ?_, hst, ?_⟩)
  · rw [lastOpened, hqs, Option.bind_some]
    show (s.cs[i]?.map _).map _ = _
    rw [hst]
    show some (({ s with ps := s.ps.addMerkleOpening ((before.tree keccakF1600 level).openingBytes (3 * 2 ^ level.fold) qs) } : LevelState), qs) = _
    rw [hts]
  have hxt : xs = qs.flatMap fun q ↦ extRow ((before.tree keccakF1600 level).word q) := by rw [hxs, ProverAsm.Model.Whir.Recursive.ligeroCommitExt_eq]; rfl
  rw [← hxt]
  refine last_opened_of h hsp hpb hnames hheld hsplb hN hk4 hf04 hs04 hrn hon hro (hvn.imp_right fun h ↦ h) hps4 ⟨e3136.vec hrowsV0.1, (Eqs.ofOwn hs24 (.inr ⟨_, List.mem_singleton_self _, rfl, Nat.mul_le_mul_left _ hle⟩)).es hxE⟩ hx0 hle
    ((e3136.mono (by decide)).usize hcapR) ?_ ?_
  · have := rw3 p5
    rw [show (Sym.eval (atP.envAt k g2 st2.data) (.var 19)).toNat = capR' from toNat64 (by omega)] at this
    exact hf4.frWord this (by decide) (by decide)
  · exact hf4.frWord (rw3 p6) (by decide) (by decide)

end

#guard_axioms last_opened

end ProverAsm.Whir.Rec.Last
