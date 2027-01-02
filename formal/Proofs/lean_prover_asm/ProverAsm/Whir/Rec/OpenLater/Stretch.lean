module

public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Whir.Rec.Kit.FrameWalk
public import ProverAsm.Whir.Rec.OpenLater.Pre
public import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Whir.Rec.OpenLater.Walks
import ProverAsm.Whir.Rec.OpenLater.Assemble
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Heavy

/-!
# The openings of a later level (x86-64)

`open_later`: in a level `i ≥ 1` that is not the last, from the return of `powers` (directive 3244, `AtQueried`) each run comes to block `_712` (directive 4367, `AtOpened`), with the opening of the
level's tree at the queries in the transcript and the opened rows as scalars, or the process ends at a refused allocation inside `LigeroWitness::open` or `ProverState::add_merkle_opening`.
-/

namespace ProverAsm.Whir.Rec.OpenLater

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Whir.Recursive (LevelState levelAt queriesAt openedAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverX64V3Clmul.Whir.Open (LigeroOpenSpec AddOpeningSpec)
open ProverX64V3Clmul.Runtime (AllocAbort)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The openings of level `i` are done**: the machine is at block `_712`, in the model's state after the level's openings. The rows are the opened leaves of the level's tree, as scalars. -/
def Opened [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData) (i : Nat)
    (level next : Whir.Level) (before : LevelState) (z : List E) (qs : List Nat) (lam : E) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + 4367) ∧ ∃ σ' own s t rows, openedAt keccakF1600 a.levels (recStart a W) i = some (s, z, qs, lam) ∧ s.cs[i]? = some t ∧
    rows = (qs.flatMap fun q ↦ LeanVM.Protocol.Verifier.extRow (t.1.word q)) ∧ AtOpened rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam rows st.data

end

/-! ## The templates -/

theorem oneQ : OneRegion atQ recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩
theorem oneR : OneRegion atR recFrame 8 := ⟨rfl, rfl, rfl, ⟨[1168], rfl, by decide⟩, rfl, rfl, by decide⟩
theorem oneA : OneRegion atA recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩

/-- The values of a template's variables. -/
def ghosts (b : BitVec 64) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 := if j = 17 then b else vs.getD (j - 18) 0

theorem callees_mem : "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whirNtB2_13LigeroWitness4open" ∈ recCallees ∧
    "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState18add_merkle_opening" ∈ recCallees :=
  ⟨callee_of_site 3318 (by decide +kernel) (by decide +kernel), callee_of_site 3330 (by decide +kernel) (by decide +kernel)⟩

public section

/-- An `Eqs` of two steps. -/
theorem ownSame_refl {own : List (BitVec 64 × Nat)} {d : DataMem} : OwnSame own d d := fun _ _ _ _ ↦ rfl

theorem stays_all {own : List (BitVec 64 × Nat)} {ps : List (BitVec 64)} : Stays own own ps := fun _ h _ ↦ h

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {s0 st : MachineState}

/-- **The openings of a later level.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem open_later (hp : Placed recCode k) (hopen : LigeroOpenSpec rt Sr cell tb sc.off) (hadd : AddOpeningSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hi : i ≠ 0)
    (hv : a.levels[i]? = some level) (hnx : a.levels[i + 1]? = some next) (hbf : levelAt keccakF1600 a.levels (recStart a W) i = some before)
    (hqs : queriesAt keccakF1600 a.levels (recStart a W) i = some (s, z, qs, lam)) (h : AtQueried rt S σ T pool wp tb cell sc a m0 σ1 own i level next before s z qs lam st.data)
    (hpc : st.pc = Host.addrOf (k + 3244)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ Opened k rt S σ T pool wp tb cell sc a W m0 i level next before z qs lam st' ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  -- The level's sizes.
  obtain ⟨f4, r1, r2, q1, q2⟩ := ProverAsm.Model.Whir.Recursive.level_ok hl (by omega) hv
  obtain ⟨-, r3, -, -, -⟩ := ProverAsm.Model.Whir.Recursive.level_ok hl (by omega) hnx
  have hμ := (ProverAsm.Model.Whir.Recursive.ladder_range hl).1
  have hcs : (recStart a W).cs.length = 1 := rfl
  obtain ⟨hlen, hmu⟩ := ProverAsm.Model.Whir.Recursive.levelAt_facts hcs i before hbf
  have hmu : before.mu ≤ a.μ := hmu
  obtain ⟨hsmu, hcsi, hqr, hql⟩ := ProverAsm.Model.Whir.Recursive.queriesAt_facts hbf hv hqs
  have hql := hql (by omega) (by omega)
  have htree := ProverAsm.Model.Whir.Recursive.tree_at hcs (by omega) hbf hv
  have hst : s.cs[i]? = some (before.tree keccakF1600 level, 3 * 2 ^ level.fold) := (hcsi i (by omega)).trans htree
  have hops : s.ps.openings.length = a.openings.length + i := ProverAsm.Model.Whir.Recursive.queriesAt_openings hbf hqs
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
  obtain ⟨qp, ⟨hqv, hqu⟩, hqh⟩ := h.queried.1
  have htag : wordOf st.data.dmem (fr m0 1680) 8 < 2 := hcom.1.1
  have htagW : WordAt st.data.dmem (fr m0 1680) 8 (wordOf st.data.dmem (fr m0 1680) 8) := by
    obtain ⟨-, -, -, deep, maxG, -, -, -, -, hx⟩ := hcom.1.2.1
    rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> exact (usize_word h0).symm ▸ ProverAsm.Bus.X64.wordAt_of_usizeAt h0
  have hrows := h.opened.rows hi
  -- The walk to the call of `open`.
  let g := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [reg st.data .rbp, reg st.data .r13, BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 1680) 8), qp]
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have toNat64 : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  refine frame_walk H hAr hk0 hS8 hp wQ oneQ hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, rfl, trivial⟩ hr ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atQ, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · refine hk0.rsp.trans ((ptr_slot oneQ hg 0).trans ?_).symm
      simp [slot]
    · rfl
    · rfl
    · exact h.r15.trans (ptr_slot oneQ hg 3136).symm
  · simp only [atQ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have := h.opened.tag
      rw [ite_eq_right hi] at this
      exact this
    · show WordAt _ (fr m0 1680) 8 (BitVec.ofNat 64 _).toNat
      rw [toNat64 (by omega)]
      exact htagW
    · obtain ⟨-, -, h8, -⟩ := hqv
      rw [← fr_off] at h8
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt h8
  · -- The panic: the tag is no all-ones word.
    exfalso
    have hc := hl1.2.1.1
    have h01 : wordOf st.data.dmem (fr m0 1680) 8 = 0 ∨ wordOf st.data.dmem (fr m0 1680) 8 = 1 := by omega
    have e : (atQ.envAt k g st.data).vars 20 = BitVec.ofNat 64 (wordOf st.data.dmem (fr m0 1680) 8) := rfl
    simp only [SBool.eval, Sym.eval, e] at hc
    rcases h01 with h01 | h01 <;> rw [h01] at hc <;> revert hc <;> decide
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11⟩ := wQ_ok
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk0 (by omega) hS8 oneQ hg hl1 o2 (by omega) o1 (by decide)
  have hoff : ∀ x ∈ own, ∀ q, InRange x.1 x.2 q → ¬ scratchRet m0 S q := fun x hx q hq ↦ hk0.own_stk H hx hq
  have hpsoff : ∀ x ∈ (a.ps, proverStateBytes) :: own, ∀ q, InRange x.1 x.2 q → ¬ scratchRet m0 S q := fun x hx q hq ↦ (List.mem_cons.mp hx).elim
    (fun e ↦ fun hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, e ▸ hq⟩) fun hx ↦ hoff x hx q hq
  have hs1 : OwnSame ((a.ps, proverStateBytes) :: own) st.data.dmem st1.data.dmem := ownSame_off hx1 hpsoff
  have hs1' : OwnSame own st.data.dmem st1.data.dmem := hs1.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hsub : ∀ b ∈ own, b ∈ own := fun _ h ↦ h
  have hqh' : Held own qp (8 * qs.length) := hqh
  have hqv' := hqv
  have hqbuf : frBuf m0 1856 1864 st.data = [qp] := by
    unfold frBuf
    rw [show fr m0 1864 = off (fr m0 1856) 8 from fr_off 1856 8]
    exact bufAt_vec (by omega) hqv
  have hqal : qp.toNat % 8 = 0 := hqv.choose_spec.2.2.2.2.2.2
  have hnd : (laterBufs m0 1680 st.data ++ [qp]).Nodup := by
    refine List.Nodup.sublist ?_ (List.nodup_append.mp hnames).1
    refine List.Sublist.trans ?_ (List.sublist_append_right (levelBufs m0 st.data) _)
    unfold openedBufs queryBufs
    rw [ite_eq_right hi, hqbuf, List.append_assoc]
    exact (List.Sublist.refl _).append (((List.Sublist.refl [qp]).trans (List.sublist_append_left _ _)).trans (List.sublist_append_right _ _))
  have e1680 := laterBufs_same hf1 (o := 1680) (by decide) (by decide)
  have hN : 0 < before.mu - level.fold + level.logInvRate := by omega
  have hsplb : 0 < pb.openings.2 := by
    have : s.ps.openings.length ≤ pb.openings.2 := hps.2.2.2.2.2.1
    omega
  refine call_step_or (hopen σ1 T pool wp { sc with lines := lines1 } (openArgs m0 b before.p (before.mu - level.fold) level qp qs) htb rfl) hl1.2.2.1
    (open_pre hE hI htb hk1 hSr0 ((leaf_reg hl1 o3).trans (ptr_slot oneQ hg 3136)) ((leaf_reg hl1 o4).trans (ptr_slot oneQ hg 1680)) (leaf_reg hl1 o5) ?_
      (commitment_keep hf1 hs1' hsub hcom hN (by decide) (by decide) stays_all) (hf1.frWord hrows.2 (by decide) (by decide)) ((Eqs.ofOwn hs1' hqh).usizes hqu)
      (.of hqh hqal (by omega)) (by rw [e1680]; exact hnd) f4 hN (by omega) (by omega) (hsmu ▸ hqr)) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st' h1 h2 ↦ .inr (rec_memory callees_mem.1 3318 (by decide +kernel) (by decide +kernel) hr1 hl1.2.2.1 h1 h2)
  · rw [leaf_reg hl1 o6]
    exact h.count
  -- `open` returned.
  obtain ⟨σ2, lines2, rows, capR, opening, capO, hk2, hf2, hs2, hrowsV, hcapR, hopV, hsv2⟩ := open_back H hAr hk1 hSr ((leaf_reg hl1 o3).trans (ptr_slot oneQ hg 3136)) hsp2 hq2
  rw [hl1.2.2.2] at hpc2
  set xs := qs.flatMap fun q ↦ LeanVM.Protocol.Verifier.extRow (ProverAsm.Model.Whir.Recursive.ligeroCommitExt before.p (before.mu - level.fold) level.fold level.logInvRate q) with hxs
  set bytes := (Id.run (buildTreeM (m := Id) keccakF1600 (before.mu - level.fold + level.logInvRate)
    (ProverAsm.Model.Whir.Recursive.ligeroCommitExt before.p (before.mu - level.fold) level.fold level.logInvRate))).openingBytes ProverX64V3Clmul.Whir.Open.rowWords qs with hbytes
  have hrowsV : VecEAt st2.data.dmem (fr m0 3136) rows xs := hrowsV
  have hopV : VecBytesAt st2.data.dmem (fr m0 3160) opening capO bytes := hopV
  have hxl : xs.length = 2 ^ level.fold * qs.length := rows_length _ _ _ _ _
  obtain ⟨⟨capR', c0, c8, c16, hle, hc63, -, hal⟩, hxE⟩ := hrowsV
  have hcc : capR' = capR := (usize_word c0).symm.trans (usize_word hcapR)
  subst hcc
  obtain ⟨b0, b8, b16, hb1, hb2, hb3, hb4, hb5⟩ := hopV
  rw [← fr_off] at c8 c16 b8 b16
  have h7824 : WordAt st2.data.dmem (fr m0 7824) 8 a.ps.toNat := by
    have hw := h.base.fixed.words (7824, a.ps.toNat) (by simp [recFixed])
    rw [hk0.rsp] at hw
    exact hf2.word (by decide) (by decide) (hf1.word (by decide) (by decide) hw)
  -- The walk to the call of `add_merkle_opening`.
  let g2 := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [BitVec.ofNat 64 capR', rows, BitVec.ofNat 64 xs.length, BitVec.ofNat 64 capO, opening, BitVec.ofNat 64 bytes.length, a.ps]
  have hg2 : g2 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have wa : ∀ {d : DataMem} {x : BitVec 64} {n : Nat}, UsizeAt d x n → WordAt d x 8 (BitVec.ofNat 64 n).toNat := fun hu ↦ by rw [toNat64 hu.1]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt hu
  refine frame_walk H hAr hk2 hS8 hp wR oneR hg2 hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨rfl, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [atR, List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    refine hk2.rsp.trans ((ptr_slot oneR hg2 0).trans ?_).symm
    simp [slot]
  · simp only [atR, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wa c0
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt c8
    · exact wa c16
    · exact wa b0
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt b8
    · exact wa b16
    · exact h7824
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12⟩ := wR_ok
  obtain ⟨hk3, hf3, hx3⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk2 (by omega) hS8 oneR hg2 hl3 p2 (by omega) p1 (by decide)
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
  have rw3 : ∀ {o : Nat} {v : NativeRustcX64.Sym}, hasWord atR wR.S0 0 (o + 8) v = true → WordAt st3.data.dmem (fr m0 o) 8 (v.eval (atR.envAt k g2 st2.data)).toNat := fun hw ↦ leaf_fr oneR hg2 hl3 hw
  have us : ∀ {d : DataMem} {x : BitVec 64} {n : Nat}, n < 2 ^ 64 → WordAt d x 8 (BitVec.ofNat 64 n).toNat → UsizeAt d x n := fun hn hu ↦ by rw [toNat64 hn] at hu; exact ProverAsm.Bus.X64.usizeAt_of_wordAt hu hn
  have hopV3 : VecBytesAt st3.data.dmem (fr m0 1168) opening capO bytes := by
    refine ⟨us b0.1 (rw3 p10), ?_, ?_, hb1, hb2, hb3, hb4, (Eqs.ofOwn hs3 (p := opening) (n := capO) (.inr ⟨(opening, capO), List.mem_cons_of_mem _ hown2, rfl, Nat.le_refl _⟩)).bytes hb1 hb5⟩
    · rw [← fr_off]
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt (rw3 p11) (BitVec.isLt _)
    · rw [← fr_off]
      exact us b16.1 (rw3 p12)
  have hdi3 : reg st3.data .rdi = a.ps := leaf_reg hl3 p3
  have hnb : (pb.blocks.map (·.1)).Nodup := (List.nodup_append.mp hnames).2.1
  have hvb : vecBlock pb ∈ pb.blocks := List.mem_filter.mpr ⟨List.mem_cons_of_mem _ List.mem_cons_self, decide_eq_true (by show 0 < 24 * pb.openings.2; omega)⟩
  refine call_step (hadd σ2 sp s.ps.proof s.ps.openings pb opening capO bytes) hl3.2.2.1
    (add_pre (by decide) H hAr hk3 hSr hdi3 ((leaf_reg hl3 p4).trans (ptr_slot oneR hg2 1168)) hps3 hopV3 hown2 (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hpb x hx)))
      (fun hx ↦ hon (hpb _ hx)) hnb (by omega)) hr3 (fun st4 hpc4 hsp4 hq4 hr4 ↦ ?_)
    fun st' h1 h2 ↦ .inr (rec_sub callees_mem.2 hr3 hl3.2.2.1 h1 h2)
  -- `add_merkle_opening` returned.
  obtain ⟨σ4, v, hk4, hf4, hs4, hps4, hvn, hsv4⟩ := add_back H hAr hk3 hSr hdi3 hsp4 (.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hpb _ hvb)))) hq4
  rw [hl3.2.2.2] at hpc4
  have hg4 : ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [] 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  refine frame_walk H hAr hk4 hS8 hp wA oneA hg4 hpc4 (fun p hp' ↦ ?_) (fun w hw ↦ absurd hw List.not_mem_nil) ⟨trivial, trivial⟩ hr4 ⟨fun st5 hl5 hr5 ↦ ?_, trivial⟩
  · simp only [atA, List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    refine hk4.rsp.trans ((ptr_slot oneA hg4 0).trans ?_).symm
    simp [slot]
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := wA_ok
  obtain ⟨hk5, hf5, hx5⟩ := frame_leaf (f' := recFrame) (o := 8) H hAr hk4 (by omega) hS8 oneA hg4 hl5 a2 (by omega) a1 (by decide)
  have hoff4 : ∀ x ∈ (v.1, 24 * v.2) :: ((rows, 24 * capR') :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb, ∀ q, InRange x.1 x.2 q → ¬ scratchRet m0 S q := fun x hx q hq ↦ hk4.own_stk H hx hq
  have hs5 := ownSame_off hx5 hoff4
  have hs35 := hs4.trans (hs5.sub fun x hx ↦ List.mem_cons_of_mem _ hx)
  have midsub : ∀ x ∈ own.filter (fun x ↦ x ≠ vecBlock pb), x ∈ ((rows, 24 * capR') :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb := fun x hx ↦ by
    have := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.1), this.2⟩
  have hs05 : OwnSame (own.filter fun x ↦ x ≠ vecBlock pb) st.data.dmem st5.data.dmem := (hs03.sub fun x hx ↦ List.mem_cons_of_mem _ (List.mem_filter.mp hx).1).trans (hs35.sub midsub)
  have hf05 : FrSame m0 recFrame (recFrame + 8 + 8) wrote st.data.dmem st5.data.dmem := ((((hf1.trans hf2).trans hf3).trans hf4).trans hf5).mono (by decide)
  have hf35 := hf4.trans hf5
  have hps5 : ProverStateAt st5.data.dmem a.ps sp s.ps.proof (s.ps.openings ++ [bytes]) ⟨pb.proof, v, pb.each ++ [(opening, capO)]⟩ := by
    have hpsE : OwnSame [(a.ps, proverStateBytes)] st4.data.dmem st5.data.dmem := ownSame_off hx5 fun x hx q hq hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, List.mem_singleton.mp hx ▸ hq⟩
    refine Eqs.proverState (Eqs.ofOwn hpsE (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) hs5 (fun x hx ↦ ?_) hps4
    have hx := List.mem_filter.mp hx
    have hx0 := of_decide_eq_true hx.2
    have inPb : ∀ {x : BitVec 64 × Nat}, x ∈ pb.proof :: pb.each → 0 < x.2 → x ≠ vecBlock pb → x ∈ (v.1, 24 * v.2) :: ((rows, 24 * capR') :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb :=
      fun {x} hx h0 hne ↦ List.mem_cons_of_mem _ (midsub x (List.mem_filter.mpr ⟨hpb x (List.mem_filter.mpr ⟨(List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx),
        decide_eq_true h0⟩), decide_eq_true hne⟩))
    have hspl := blocks_split (p := pb.proof) (v := pb.openings) (es := pb.each) hsplb
    have hbn : pb.blocks.Nodup := List.Nodup.of_map _ hnb
    rw [show pb.blocks = [pb.proof].filter (fun r ↦ 0 < r.2) ++ vecBlock pb :: pb.each.filter fun r ↦ 0 < r.2 from hspl, List.nodup_append] at hbn
    rcases List.mem_cons.mp hx.1 with rfl | hx1
    · exact inPb List.mem_cons_self hx0 fun he ↦ hbn.2.2 _ (List.mem_filter.mpr ⟨List.mem_singleton.mpr rfl, decide_eq_true hx0⟩) _ List.mem_cons_self he
    · rcases List.mem_cons.mp hx1 with rfl | hx1
      · exact List.mem_cons_self
      · rcases List.mem_append.mp hx1 with hx1 | hx1
        · exact inPb (List.mem_cons_of_mem _ hx1) hx0 fun he ↦ (List.nodup_cons.mp hbn.2.1).1 (he ▸ List.mem_filter.mpr ⟨hx1, decide_eq_true hx0⟩)
        · rw [List.mem_singleton] at hx1
          subst hx1
          exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hown2, decide_eq_true fun he ↦ hon (he ▸ hpb _ hvb)⟩)
  have hxpos : 0 < xs.length := by rw [hxl]; exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  have hxE5 : EsAt st5.data.dmem rows xs := by
    have hm : (rows, 24 * capR') ∈ ((rows, 24 * capR') :: (opening, capO) :: own).filter fun x ↦ x ≠ vecBlock pb := List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true fun he ↦ hrn (he ▸ hpb _ hvb)⟩
    have e1 := (Eqs.ofOwn hs3 (p := rows) (n := 24 * xs.length) (.inr ⟨(rows, 24 * capR'), List.mem_cons_of_mem _ List.mem_cons_self, rfl, Nat.mul_le_mul_left _ hle⟩)).es hxE
    exact (Eqs.ofOwn hs35 (p := rows) (n := 24 * xs.length) (.inr ⟨(rows, 24 * capR'), hm, rfl, Nat.mul_le_mul_left _ hle⟩)).es e1
  have f400 : FrWord m0 400 2 st5.data := hf35.word (by decide) (by decide) (hf3.word (by decide) (by decide) (hf2.word (by decide) (by decide) (leaf_fr oneQ hg hl1 o9)))
  have f432 : FrWord m0 432 0 st5.data := hf35.word (by decide) (by decide) (hf3.word (by decide) (by decide) (hf2.word (by decide) (by decide) (leaf_fr oneQ hg hl1 o10)))
  have f2560 : FrWord m0 2560 (eWord (oodSent s z) 2) st5.data := by
    have hw : WordAt st1.data.dmem (fr m0 2560) 8 (reg st.data .r13).toNat := leaf_fr oneQ hg hl1 o11
    rw [h.value2] at hw
    exact hf35.word (by decide) (by decide) (hf3.word (by decide) (by decide) (hf2.word (by decide) (by decide) hw))
  have r5 : ∀ {r : Reg64}, calleeSaved r = true → wA.S0.reg r = some (.reg r) → reg st5.data r = reg st3.data r := fun hc hw ↦ (leaf_reg hl5 hw).trans (hsv4 _ hc)
  refine .done _ (.inl ⟨hl5.2.2, σ4, _, { s with ps := s.ps.addMerkleOpening bytes }, (before.tree keccakF1600 level, 3 * 2 ^ level.fold), xs, ?_, hst, ?_, opened_of (v := v) h hi hsp hpb hnames hheld hsplb hN
    (by omega) hk5 hf05 hs05 hrn hon hro hvn hps5 hxE5 hxl hxpos hle ⟨by omega, by omega⟩ (hf35.word (by decide) (by decide) (rw3 p9)) f400 f432 f2560 ?_ ?_ ?_ ?_⟩)
  · rw [openedAt, hqs]
    show (s.opened i qs).map _ = _
    unfold LevelState.opened
    rw [hst]
    have : bytes = (before.tree keccakF1600 level).openingBytes (3 * 2 ^ level.fold) qs := by
      have e : ProverX64V3Clmul.Whir.Open.rowWords = 3 * 2 ^ level.fold := by rw [f4]; rfl
      rw [hbytes, e, LevelState.tree, ProverAsm.Model.Whir.Recursive.ligeroCommitExt_eq]
    rw [this]
    rfl
  · rw [hxs, ProverAsm.Model.Whir.Recursive.ligeroCommitExt_eq]
    rfl
  · rw [r5 rfl a3, leaf_reg hl3 p5]
    exact toNat64 c0.1
  · rw [r5 rfl a4, leaf_reg hl3 p6]
    exact toNat64 c16.1
  · rw [r5 rfl a5, leaf_reg hl3 p7]
    exact (hsv2 .r12 rfl).trans ((leaf_reg hl1 o7).trans h.one)
  · rw [r5 rfl a6, leaf_reg hl3 p8]
    exact (hsv2 .r15 rfl).trans ((leaf_reg hl1 o8).trans (ptr_slot oneQ hg 3136))

end

#guard_axioms open_later

end ProverAsm.Whir.Rec.OpenLater
