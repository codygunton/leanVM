module

public import ProverAsm.Whir.Rec.OpenFirst.State
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverAsm.Whir.Rec.Kit.FrameWalk
import ProverAsm.Whir.Rec.OpenFirst.Walks
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Commit.X64.Rows.L0Groups
import ProverAsm.Heavy

/-!
# The openings of level 0: the rows are read (x86-64)

`rows_read`: from the return of `powers` in level `0` (directive 3244, `AtQueried`) each run comes to the return of `rows` (directive 3293, `RowsRead`), or the process ends at a refused allocation inside
`group_positions` or `rows`.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverX64V3Clmul.Whir.Open (GroupPositionsSpec)
open Deployment.C4.Target (L0RowsBacking)

set_option linter.unusedSectionVars false

theorem oneQ : OneRegion atQ recFrame 8 := ⟨rfl, rfl, rfl, ⟨[2912, 2896, 2880], rfl, by decide⟩, rfl, rfl, by decide⟩
theorem oneP : OneRegion atP recFrame 8 := ⟨rfl, rfl, rfl, ⟨[], rfl, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, rfl, by decide⟩

/-- The values of a template's variables. -/
def ghosts (b : BitVec 64) (vs : List (BitVec 64)) (j : Nat) : BitVec 64 := if j = 17 then b else vs.getD (j - 18) 0

theorem callees_mem : "_RNvMs1_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB5_7CutTree15group_positions" ∈ recCallees ∧ rowsLabel ∈ recCallees :=
  ⟨callee_of_site 3282 (by decide +kernel) (by decide +kernel), callee_of_site 3292 (by decide +kernel) (by decide +kernel)⟩

theorem moved_sub : (List.range 20).all (fun i ↦ (moved.getD i (0, 0)) ∈ recWitnessWords) = true := by decide +kernel

theorem moved_all : ∀ o, o % 8 = 0 → o + 8 ≤ 168 → o = 0 ∨ ∃ i < 20, (moved.getD i (0, 0)).2 = o := fun o h1 h2 ↦ by
  have : o = 8 * (o / 8) := by omega
  have h3 : o / 8 < 21 := by omega
  generalize o / 8 = j at this h3
  subst this
  revert j
  decide

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {s0 st : MachineState}

/-- **The rows of the opened groups are read.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem rows_read (hp : Placed recCode k) (hpos : GroupPositionsSpec rt Sr) (hrows : RowsZeroSpec rt Sr cell tb sc.off) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hback : L0RowsBacking m0.dmem a.data T (dom a) a.ρ (rowWordsOf a.nLanes) a.nLanes) (hq0 : qs ≠ []) (hql : qs.length ≤ 1000) (hqs : ∀ q ∈ qs, q < 2 ^ dom a)
    (h : AtQueried rt S σ T pool wp tb cell sc a m0 σ1 own 0 level next before s z qs lam st.data) (hpc : st.pc = Host.addrOf (k + 3244)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 3293) ∧ Reaches s0 st' ∧ ∃ σ' lines qp gp rp gc rc, VecUsizesAt st.data.dmem (fr m0 1856) qp qs ∧
      RowsRead rt S σ T pool wp tb cell sc a m0 st.data own qp qs (eWord (oodSent s z) 2) σ' lines gp rp gc rc st'.data) ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dom_facts hE
  obtain ⟨lines1, hk0⟩ := h.base.kept
  have toNat64 : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  have hlen0 : 0 < qs.length := List.length_pos_of_ne_nil hq0
  obtain ⟨qp, ⟨hqv, hqu⟩, hqh⟩ := h.queried.1
  have hqal : qp.toNat % 8 = 0 := hqv.choose_spec.2.2.2.2.2.2
  have hheld := h.opened.held
  have hob : ∀ b ∈ a.openedBlocks m0.dmem, b ∈ own := by
    have := hheld
    unfold OpenedHeld at this
    rw [ite_eq_left rfl] at this
    exact this.2.2
  obtain ⟨hzb, hzn⟩ := zero_bufs hE hob
  -- The words of the frame.
  let dw : Nat → Nat := fun o ↦ wordOf m0.dmem (off a.data o) 8
  have dlt : ∀ o, dw o < 2 ^ 64 := fun o ↦ ProverAsm.Runtime.wordOf_lt_pow _ _ 8
  have htagW : FrWord m0 72 (dw 0) st.data := by
    have := h.opened.tag
    rw [ite_eq_left rfl] at this
    show FrWord m0 72 (wordOf m0.dmem (off a.data 0) 8) _
    rw [off_zero]
    exact this
  have hwit : ∀ w ∈ recWitnessWords, FrWord m0 w.1 (dw w.2) st.data := fun w hw ↦ by
    have := h.base.fixed.witness w hw
    rw [hk0.rsp] at this
    exact this
  let g := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) ([reg st.data .rbp, reg st.data .r13, qp, BitVec.ofNat 64 (dw 0)] ++ moved.map fun p ↦ BitVec.ofNat 64 (dw p.2))
  have hg : g 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  have gm : ∀ i < 20, g (22 + i) = BitVec.ofNat 64 (dw (moved.getD i (0, 0)).2) := by
    have : ∀ i < 20, g (22 + i) = BitVec.ofNat 64 (dw (moved.getD i (0, 0)).2) := fun i hi ↦ by
      interval_cases i <;> rfl
    exact this
  have hww : ∀ w ∈ atQ.words, w = fw 1864 (.var 20) ∨ w = fw 72 (.var 21) ∨ ∃ i < 20, w = fw (moved.getD i (0, 0)).1 (.var (22 + i)) := by
    intro w hw
    simp only [atQ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw
    · exact .inl hw
    · exact .inr (.inl hw)
    · refine .inr (.inr ?_)
      rcases hw with hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw | hw
      exacts [⟨0, by decide, hw⟩, ⟨1, by decide, hw⟩, ⟨2, by decide, hw⟩, ⟨3, by decide, hw⟩, ⟨4, by decide, hw⟩, ⟨5, by decide, hw⟩, ⟨6, by decide, hw⟩, ⟨7, by decide, hw⟩, ⟨8, by decide, hw⟩, ⟨9, by decide, hw⟩,
        ⟨10, by decide, hw⟩, ⟨11, by decide, hw⟩, ⟨12, by decide, hw⟩, ⟨13, by decide, hw⟩, ⟨14, by decide, hw⟩, ⟨15, by decide, hw⟩, ⟨16, by decide, hw⟩, ⟨17, by decide, hw⟩, ⟨18, by decide, hw⟩, ⟨19, by decide, hw⟩]
  refine frame_walk H hAr hk0 hS8 hp wQ oneQ hg hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨trivial, rfl, trivial⟩ hr ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atQ, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · refine hk0.rsp.trans ((ptr_slot oneQ hg 0).trans ?_).symm
      simp [slot]
    · rfl
    · rfl
    · exact h.rbx.trans (ptr_slot oneQ hg 336).symm
  · rcases hww w hw with rfl | rfl | ⟨i, hi, rfl⟩
    · obtain ⟨-, -, h8, -⟩ := hqv
      rw [← fr_off] at h8
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt h8
    · show ProverAsm.Runtime.WordAt _ (fr m0 72) 8 (BitVec.ofNat 64 (dw 0)).toNat
      rw [toNat64 (dlt 0)]
      exact htagW
    · show ProverAsm.Runtime.WordAt _ (fr m0 _) 8 (g (22 + i)).toNat
      rw [gm i hi, toNat64 (dlt _)]
      have hm := List.all_eq_true.mp moved_sub i (List.mem_range.mpr hi)
      exact hwit _ (of_decide_eq_true hm)
  · -- A tag of all ones would be a later level's.
    exfalso
    have hc := hl1.2.1.1
    have ht : dw 0 = 0 ∨ dw 0 = 1 ∨ dw 0 = 2 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpd, -⟩ := hE.pre
      obtain ⟨⟨-, -, -, _, _, -, -, -, -, hx⟩, -⟩ := hpd
      show wordOf m0.dmem (off a.data 0) 8 = 0 ∨ _
      have e : off a.data 0 = a.data := off_zero _
      simp only [dw, e]
      rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      · exact .inl (usize_word h0)
      · exact .inr (.inl (usize_word h0))
      · exact .inr (.inr (usize_word h0))
    have e : (atQ.envAt k g st.data).vars 21 = BitVec.ofNat 64 (dw 0) := rfl
    simp only [SBool.eval, Sym.eval, e] at hc
    rcases ht with h01 | h01 | h01 <;> rw [h01] at hc <;> revert hc <;> decide
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := wQ_ok
  obtain ⟨hk1, hf1, hx1⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk0 (by omega) hS8 oneQ hg hl1 o2 (by omega) o1 (by decide)
  have hpsoff : ∀ x ∈ (a.ps, proverStateBytes) :: own, ∀ q, InRange x.1 x.2 q → ¬ scratchRet m0 S q := fun x hx q hq ↦ (List.mem_cons.mp hx).elim
    (fun e ↦ fun hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, e ▸ hq⟩) fun hx ↦ hk0.own_stk H hx hq
  have hs1 : OwnSame ((a.ps, proverStateBytes) :: own) st.data.dmem st1.data.dmem := ownSame_off hx1 hpsoff
  have hs1' : OwnSame own st.data.dmem st1.data.dmem := hs1.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have w1 : ∀ {o : Nat} {v : NativeRustcX64.Sym}, hasWord atQ wQ.S1 0 (o + 8) v = true → ProverAsm.Runtime.WordAt st1.data.dmem (fr m0 o) 8 (v.eval (atQ.envAt k g st.data)).toNat := fun hw ↦ leaf_fr oneQ hg hl1 hw
  have o9 := List.all_eq_true.mp o9
  have o10 := List.all_eq_true.mp o10
  -- The `ProverData` in its new place.
  have pw : ∀ o, o % 8 = 0 → o + 8 ≤ 168 → FrWord m0 (1504 + o) (dw o) st1.data := fun o h1 h2 ↦ by
    rcases moved_all o h1 h2 with rfl | ⟨i, hi, rfl⟩
    · have := w1 (o9 (1504, .var 21) (by simp))
      have e : (Sym.eval (atQ.envAt k g st.data) (.var 21)).toNat = dw 0 := toNat64 (dlt 0)
      rw [e] at this
      exact this
    · have := w1 (o := 1504 + (moved.getD i (0, 0)).2) (o10 i (List.mem_range.mpr hi))
      have e : (Sym.eval (atQ.envAt k g st.data) (.var (22 + i))).toNat = dw (moved.getD i (0, 0)).2 := by
        show (g (22 + i)).toNat = _
        rw [gm i hi, toNat64 (dlt _)]
      rw [e] at this
      exact this
  have cutlt : cutOf (dom a) < 64 := by unfold cutOf; split <;> omega
  have hpd0 := hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have tree0 : dw 144 = cutOf (dom a) ∧ dw 152 = 2 ^ dom a ∧ dw 160 = rowWordsOf a.nLanes ∧ dw 136 = (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length := by
    obtain ⟨-, -, ⟨⟨_, -, -, t16, -⟩, -, t24, t32⟩, hrw⟩ := hpd0
    rw [off_off] at t16 t24 t32
    exact ⟨usize_word t24, usize_word t32, usize_word hrw, usize_word t16⟩
  have ga : ∀ i < 20, ∀ o, (moved.getD i (0, 0)).2 = o → (g (22 + i)).toNat = dw o := fun i hi o he ↦ by rw [gm i hi, toNat64 (dlt _), he]
  have hsi1 : (reg st1.data .rsi).toNat = cutOf (dom a) := by rw [leaf_reg hl1 o4]; exact (ga 17 (by decide) 144 rfl).trans tree0.1
  have hqb : BufOk own (qp, 8 * qs.length) := .of hqh hqal (by omega)
  have hqu1 : UsizesAt st1.data.dmem qp qs := (Eqs.ofOwn hs1' hqh).usizes hqu
  let t : ProverAsm.Model.Merkle.CutTree := ⟨2 ^ (a.μ - 6 + a.ρ), cutOf (a.μ - 6 + a.ρ), fun j q ↦ treeNode (a.μ - 6 + a.ρ) (committedWord a.μ a.ρ a.stack) j q⟩
  have hfew : qs.length * 2 ^ t.cut < 2 ^ 51 := by
    have : 2 ^ t.cut ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by show cutOf _ ≤ 4; unfold cutOf; split <;> omega)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hql this) (by decide)
  have hdi1 := (leaf_reg hl1 o3).trans (ptr_slot oneQ hg 336)
  have hdom31 : 2 ^ dom a ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) d2
  refine call_step (hpos σ1 t qs (fun q hq ↦ by have := hqs q hq; omega) hfew) hl1.2.2.1
    (positions_pre H hAr hk1 hSr (o := 336) (by decide) hdi1 hsi1 cutlt (leaf_reg hl1 o5) (by rw [leaf_reg hl1 o6]; exact h.count) hqu1 hqb) hr1 (fun st2 hpc2 hsp2 hq2 hr2 ↦ ?_)
    fun st' h1 h2 ↦ .inr (rec_sub callees_mem.1 hr1 hl1.2.2.1 h1 h2)
  -- `group_positions` returned.
  obtain ⟨σ2, gp, gc, hk2, hf2, hs2, hgv, hgc, hgn, hsv2⟩ := list_back H hAr hk1 hSr (o := 336) (by decide) hdi1 hsp2 hq2
  rw [hl1.2.2.2] at hpc2
  have hgv : VecUsizesAt st2.data.dmem (fr m0 336) gp (leaves a qs) := hgv
  have hs2' : OwnSame own st1.data.dmem st2.data.dmem := hs2.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have hf02 := (hf1.trans hf2).mono (L' := wroteO) (by decide)
  have hm664 : FrWord m0 664 (rowsMsgPtr a m0).toNat st.data ∧ FrWord m0 560 (rowsMsg a m0).length st.data := by
    have hm := h.opened.msg
    by_cases h2 : wordOf m0.dmem a.data 8 = 2
    · rw [ite_eq_left ⟨rfl, h2⟩] at hm
      unfold rowsMsgPtr rowsMsg
      rw [ite_eq_left h2, ite_eq_left h2]
      exact ⟨hm.2.1, hm.2.2⟩
    · rw [ite_eq_right fun hx ↦ h2 hx.2] at hm
      unfold rowsMsgPtr rowsMsg
      rw [ite_eq_right h2, ite_eq_right h2]
      exact ⟨hm.2.1, hm.2.2⟩
  have hm664' : FrWord m0 664 (rowsMsgPtr a m0).toNat st2.data ∧ FrWord m0 560 (rowsMsg a m0).length st2.data :=
    ⟨hf2.frWord (hf1.frWord hm664.1 (by decide) (by decide)) (by decide) (by decide), hf2.frWord (hf1.frWord hm664.2 (by decide) (by decide)) (by decide) (by decide)⟩
  obtain ⟨mp, hmp⟩ : ∃ mp, mp = rowsMsgPtr a m0 := ⟨_, rfl⟩
  have hmp1 : FrWord m0 664 mp.toNat st2.data := by rw [hmp]; exact hm664'.1
  have hmlt : (rowsMsg a m0).length < 2 ^ 64 := hm664.2.2 ▸ ProverAsm.Runtime.wordOf_lt_pow _ _ 8
  obtain ⟨gcap, g0, g8, g16, gle, g63, -, gal⟩ := hgv.1
  have hgcc : gcap = gc := (usize_word g0).symm.trans (usize_word hgc)
  subst hgcc
  rw [← fr_off] at g8 g16
  let g2 := ghosts (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [gp, BitVec.ofNat 64 (leaves a qs).length, mp, BitVec.ofNat 64 (rowsMsg a m0).length]
  have hg2 : g2 17 = rspOf m0 - BitVec.ofNat 64 (recFrame + 8) := rfl
  refine frame_walk H hAr hk2 hS8 hp wP oneP hg2 hpc2 (fun p hp' ↦ ?_) (fun w hw ↦ ?_) ⟨rfl, trivial⟩ hr2 ⟨fun st3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [atP, List.mem_cons, List.not_mem_nil, or_false] at hp'
    subst hp'
    refine hk2.rsp.trans ((ptr_slot oneP hg2 0).trans ?_).symm
    simp [slot]
  · simp only [atP, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ProverAsm.Bus.X64.wordAt_of_usizeAt g8
    · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat
      rw [toNat64 g16.1]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt g16
    · exact hmp1
    · show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 _).toNat
      rw [toNat64 hmlt]
      exact hm664'.2
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := wP_ok
  obtain ⟨hk3, hf3, hx3⟩ := frame_leaf (f' := recFrame + 8) (o := 0) H hAr hk2 (by omega) hS8 oneP hg2 hl3 p2 (by omega) p1 (by decide)
  have hs3 : OwnSame ((a.ps, proverStateBytes) :: (gp, 8 * gcap) :: own) st2.data.dmem st3.data.dmem := ownSame_off hx3 fun x hx q hq ↦ (List.mem_cons.mp hx).elim
    (fun e ↦ fun hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, e ▸ hq⟩) fun hx ↦ hk2.own_stk H hx hq
  have hs03 : OwnSame ((a.ps, proverStateBytes) :: own) st.data.dmem st3.data.dmem := (hs1.trans hs2).trans (hs3.sub fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self)
    fun hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  have hs03' : OwnSame own st.data.dmem st3.data.dmem := hs03.sub fun _ hb ↦ List.mem_cons_of_mem _ hb
  have pw3 : ∀ o, o % 8 = 0 → o + 8 ≤ 168 → FrWord m0 (1504 + o) (dw o) st3.data := fun o h1 h2 ↦ by
    have hc : ∀ {L : List (Nat × Nat)}, clear L 1504 168 = true → clear L (1504 + o) 8 = true := fun hL ↦ List.all_eq_true.mpr fun r hr ↦ by
      have := List.all_eq_true.mp hL r hr
      simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
      omega
    exact hf3.frWord (hf2.frWord (pw o h1 h2) (hc (by decide)) (by omega)) (hc (by decide)) (by omega)
  obtain ⟨hpk, hcb, htag, hst⟩ := packet_at hE hk0 hheld hs03' pw3
  have hleaf0 : 0 < (leaves a qs).length := (Deployment.C4.Target.l0Positions_facts a.μ a.ρ a.stack hq0 hqs).1
  have hgp3 : VecUsizesAt st3.data.dmem (fr m0 336) gp (leaves a qs) := ⟨(hf3.fr (o := 336) (n := 24) (by decide) (by decide)).vec hgv.1,
    (Eqs.ofOwn hs3 (.inr ⟨(gp, 8 * gcap), by simp, rfl, by show 8 * _ ≤ 8 * _; omega⟩)).usizes hgv.2⟩
  have hback3 : L0RowsBacking st3.data.dmem (fr m0 1504) T (dom a) a.ρ (rowWordsOf a.nLanes) a.nLanes := by
    have u : ∀ {o v : Nat}, o % 8 = 0 → o + 8 ≤ 168 → UsizeAt m0.dmem (off a.data o) v → UsizeAt st3.data.dmem (off (fr m0 1504) o) v := fun {o v} h1 h2 hv ↦ by
      have := pw3 o h1 h2
      have e : dw o = v := usize_word hv
      rw [e] at this
      rw [← fr_off]
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt this hv.1
    have u0 : ∀ {v : Nat}, UsizeAt m0.dmem a.data v → UsizeAt st3.data.dmem (fr m0 1504) v := fun {v} hv ↦ by
      have := u (o := 0) (v := v) (by decide) (by decide) (by rw [off_zero]; exact hv)
      rwa [off_zero] at this
    obtain ⟨b1, b2, hb⟩ := hback
    refine ⟨u (by decide) (by decide) b1, u (by decide) (by decide) b2, ?_⟩
    rcases hb with hb | ⟨h0, hb⟩ | ⟨h0, hb, hb'⟩
    · exact .inl (u0 hb)
    · exact .inr (.inl ⟨u0 h0, u (by decide) (by decide) hb⟩)
    · exact .inr (.inr ⟨u0 h0, u (by decide) (by decide) hb, hb'⟩)
  have hgown : (gp, 8 * gcap) ∈ (gp, 8 * gcap) :: own := List.mem_cons_self
  have hgnz : gp ∉ (zeroBufs a m0).map (·.1) := fun hx ↦ by
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hx
    obtain ⟨⟨n, -, hn⟩, -⟩ := hzb r hr
    have := own_inj hk2.own hk2.la (List.mem_cons_of_mem _ hn) hgown (by show r.1 = gp; exact he)
    exact hgn (this ▸ hn)
  have hdi3 := (leaf_reg hl3 p3).trans (ptr_slot oneP hg2 256)
  have hcx3 : reg st3.data .rcx = rowsMsgPtr a m0 := by
    rw [← hmp]
    exact leaf_reg hl3 p6
  have harg3 : ProverAsm.Runtime.WordAt st3.data.dmem (fr m0 0) 8 (leaves a qs).length := by
    have := leaf_fr oneP hg2 hl3 (o := 0) p13
    have e : (Sym.eval (atP.envAt k g2 st2.data) (.var 19)).toNat = (leaves a qs).length := toNat64 g16.1
    rw [e] at this
    exact this
  refine call_step_or (hrows σ2 T pool wp { sc with lines := lines1 } a.dataBufs (fr m0 1504) a.μ a.ρ a.stack (rowsMsg a m0) (leaves a qs) htb rfl) hl3.2.2.1
    (rows_pre hE hI htb hk3 hSr0 hpk hcb htag hst hback3 (fun r hr ↦ let ⟨⟨n, h1, h2⟩, h3⟩ := hzb r hr; ⟨⟨n, h1, List.mem_cons_of_mem _ h2⟩, h3⟩) hzn hq0 hqs hdi3
      ((leaf_reg hl3 p4).trans (ptr_slot oneP hg2 1576)) ((leaf_reg hl3 p5).trans (ptr_slot oneP hg2 1504)) hcx3 (by rw [leaf_reg hl3 p7]; exact toNat64 hmlt) (leaf_reg hl3 p8) harg3 hgp3.2
      ⟨⟨_, by show 8 * _ ≤ 8 * _; omega, hgown⟩, gal, by show 0 < 8 * _; omega⟩ hgnz) hr3 (fun st4 hpc4 hsp4 hq4 hr4 ↦ ?_)
    fun st' h1 h2 ↦ .inr (rec_memory callees_mem.2 3292 (by decide +kernel) (by decide +kernel) hr3 hl3.2.2.1 h1 h2)
  -- `rows` returned.
  obtain ⟨σ4, lines4, rp, rc, hk4, hf4, hs4, hrv, hrc, -, hsv4⟩ := rows_back H hAr hk3 hSr hdi3 hsp4 hq4
  rw [hl3.2.2.2] at hpc4
  have hf14 := (hf2.trans hf3).trans hf4
  have w4 : ∀ {o v : Nat}, FrWord m0 o v st1.data → clear (([(336, 336 + 24)] ++ frOf limP) ++ [(256, 280)]) o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st4.data := fun hw hc ho ↦ hf14.frWord hw hc ho
  have cs : ∀ r, calleeSaved r = true → reg st4.data r = reg st3.data r := hsv4
  refine .done _ (.inl ⟨hpc4, hr4, σ4, lines4, qp, gp, rp, gcap, rc, ⟨hqv, hqu⟩, ?_⟩)
  exact
    { since := ⟨hk4, ((hf1.trans hf14).mono (by decide)), hs03.trans (hs4.sub fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ e ▸ List.mem_cons_self) fun hx ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))⟩
      words :=
        { span := ⟨w4 (w1 (o9 (400, .lit 2) (by simp))) (by decide) (by decide), w4 (w1 (o9 (432, .lit 0) (by simp))) (by decide) (by decide)⟩
          value2 := by
            have := w1 (o9 (2560, .var 19) (by simp))
            have e : (Sym.eval (atQ.envAt k g st.data) (.var 19)).toNat = eWord (oodSent s z) 2 := h.value2
            rw [e] at this
            exact w4 this (by decide) (by decide)
          queries := w4 (w1 (o9 (40, .var 20) (by simp))) (by decide) (by decide)
          nodes := tree0.2.2.2 ▸ w4 (pw 136 (by decide) (by decide)) (by decide) (by decide)
          cut := tree0.1 ▸ w4 (pw 144 (by decide) (by decide)) (by decide) (by decide)
          leaves := tree0.2.1 ▸ w4 (pw 152 (by decide) (by decide)) (by decide) (by decide) }
      word48 := by
        have := w1 (o9 (48, .var 39) (by simp))
        have e : (Sym.eval (atQ.envAt k g st.data) (.var 39)).toNat = cutOf (dom a) := (ga 17 (by decide) 144 rfl).trans tree0.1
        rw [e] at this
        exact w4 this (by decide) (by decide)
      positions := ⟨⟨(hf4.fr (o := 336) (n := 24) (by decide) (by decide)).vec hgp3.1, (Eqs.ofOwn hs4 (.inr ⟨(gp, 8 * gcap), by simp, rfl, by show 8 * _ ≤ 8 * _; omega⟩)).usizes hgp3.2⟩,
        ((hf3.trans hf4).fr (o := 336) (n := 8) (by decide) (by decide)).usize hgc⟩
      rows := ⟨hrv, hrc⟩
      rbp := by
        rw [cs .rbp rfl, leaf_reg hl3 p11]
        show (reg st2.data .rbp).toNat = _
        rw [hsv2 .rbp rfl, leaf_reg hl1 o7]
        exact h.count
      r14 := by
        rw [cs .r14 rfl, leaf_reg hl3 p12]
        show (reg st2.data .r14).toNat = _
        rw [hsv2 .r14 rfl, leaf_reg hl1 o8]
        exact (ga 19 (by decide) 160 rfl).trans tree0.2.2.1
      r15 := by rw [cs .r15 rfl, leaf_reg hl3 p9]; rfl
      r12 := by rw [cs .r12 rfl, leaf_reg hl3 p10]; exact toNat64 g16.1 }

end

#guard_axioms rows_read

end ProverAsm.Whir.Rec.OpenFirst
