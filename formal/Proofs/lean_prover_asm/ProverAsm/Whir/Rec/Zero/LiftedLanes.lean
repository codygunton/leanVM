module

public import ProverAsm.Whir.Rec.Zero.LaneLoop
import all ProverAsm.Whir.Rec.Zero.LaneWalks
public import ProverAsm.Whir.Rec.Zero.LayPatterns
public import ProverAsm.Whir.Rec.Zero.DropBlocks
import ProverAsm.Whir.Rec.Zero.DropKit
import ProverAsm.Whir.Rec.Zero.DropWalks
import ProverAsm.Whir.Rec.Zero.LayArith
import ProverAsm.Whir.Rec.Zero.FoldedJob
public import ProverAsm.Whir.Rec.Commit.EqCall
import ProverAsm.Whir.Rec.Kit.GlueCall
import ProverAsm.Whir.Rec.Kit.ScalarHeld
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Whir.Rec.Weights.FoldPair
import ProverAsm.Whir.Rec.Weights.GlueChunks
import ProverAsm.Whir.Rec.OpenFirst.Mid8
import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# From the lifted weight to the weights of the lanes (x86-64)

`LaneCut`: what holds from the drop of the rings' tables to the job of the folded lanes. `lifted_drop`: from directive 1725 (`AtLifted`) to 1732: the patterns' weights and the rings' tables are freed. `lane_weights`: to directive
1736: `eq_table` of the six challenges.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverX64V3Clmul.DropGlue ProverX64V3Clmul.DropGlue.Fields
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open ProverX64V3Clmul.Mle.EqTab (EqTabPre EqTabPost)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **What the cuts after the rings' tables share**: the lanes after the rounds at word 1168, the lifted weight at `w`; `X` are the cut's other blocks. -/
structure LaneCut [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (pb : PsBufs) (sp : Sponge)
    (threads : Nat) (w : BitVec 64) (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  base : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp (X ++ laneBlocks m0 1168 m) (lanesAfter keccakF1600 a threads 6).2 m
  more : ∀ w ∈ zeroWords2 a tb, FrWord m0 w.1 w.2 m
  lanes : LanesAt a m0 1168 (lanesAfter keccakF1600 a threads 6).1 m
  rs : ∃ p, VecEAt m.dmem (fr m0 688) p (lanesAfter keccakF1600 a threads 6).1.rs ∧ FrWord m0 688 6 m
  lifted : LiftedAt a m0 threads w m

end

public section

theorem app_one2 {α : Type} (x : α) (A B : List α) : x :: (A ++ B) = [x] ++ A ++ B := rfl
theorem app_two {α : Type} (x y : α) (A B : List α) : x :: y :: (A ++ B) = [x, y] ++ A ++ B := rfl
theorem app_three {α : Type} (x y z : α) (A B : List α) : x :: y :: z :: (A ++ B) = [x, y, z] ++ A ++ B := rfl
theorem app_four {α : Type} (x y z t : α) (A B : List α) : x :: y :: z :: t :: (A ++ B) = [x, y, z, t] ++ A ++ B := rfl

section
variable [Host] {rt : Runtime} {S Sr Se Sc : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m m' : MachineData} {lines l2 : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {k threads : Nat} {st s0 : MachineState} {R : MachineState → Prop} {X X' own2 own' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {w g b : BitVec 64}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Cut'" => LaneCut rt S σ T pool wp tb cell sc a m0

theorem lifted_keep {own1 : List (BitVec 64 × Nat)} (h : LiftedAt a m0 threads w m) (Z : ZeroSizes a threads) (hsh : TermsShape a.μ a.B.terms) (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 m.dmem own2 recFrame σ2 l2 own1 L m') (hw : (w, 24 * 2 ^ a.laneVars) ∈ own2)
    (hc : (clear L 464 && clear L 88) = true) : LiftedAt a m0 threads w m' := by
  simp only [Bool.and_eq_true] at hc
  have hl : 24 * (a.B.terms.lift (lastRow a threads)).toList.length ≤ 24 * 2 ^ a.laneVars := by
    rw [Array.length_toList, size_lift _ _ (by rw [hsh.low, Z.terms.1]; exact Z.mu.1), Z.terms.1]
  exact ⟨⟨hM.word h.ptr.1 hc.1 (by decide), h.ptr.2⟩, hM.word h.size hc.2 (by decide), (Eqs.ofOwn hM.same (.inr ⟨_, hw, rfl, hl⟩)).es h.values⟩

/-- **From a cut to the next.** -/
theorem LaneCut.keep (h : Cut' σ' lines pb sp threads w X m) (Z : ZeroSizes a threads) (hsh : TermsShape a.μ a.B.terms) (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m')
    (how : own' = X' ++ laneBlocks m0 1168 m ++ (stayBlocks a m0.dmem ++ pb.blocks)) (h2 : ∀ b ∈ laneBlocks m0 1168 m ++ (stayBlocks a m0.dmem ++ pb.blocks), b ∈ own2) (hw : (w, 24 * 2 ^ a.laneVars) ∈ own2)
    (hc : liftClear 1168 L = true) (hc2 : (clear L 464 && clear L 88) = true) : Cut' σ2 l2 pb sp threads w X' m' := by
  obtain ⟨g1, g2⟩ := lanes_keep h.lanes h.rs hM (fun b hb ↦ h2 b (List.mem_append_left _ hb)) hc
  exact ⟨zero_keep h.base hM (by rw [how, lanes_same hM hc]) (fun b hb ↦ h2 b (List.mem_append_right _ hb)) hc, more_keep h.more hM hc, g1, g2, lifted_keep h.lifted Z hsh hM hw hc2⟩

/-- The rings' blocks, as their drop lists them. -/
theorem rings_each (h1520 : FrWord m0 1520 a.B.terms.rings.length m) : ringsBlocks a m0 1504 m = eachBlocks m.dmem (fr m0 1504) 176 (entryBlocks m.dmem) ++ blkAt m.dmem (fr m0 1504) 176 := by
  unfold ringsBlocks eachBlocks
  rw [← fr_off, ← fr_off, h1520.2]

/-- **From directive 1725 to 1732**: the patterns' weights and the rings' tables are freed. -/
theorem lifted_drop (hp : Placed recCode k) (hfree : FreeSpec rt Sr) (hrf : ringFolds.Spec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hsh : TermsShape a.μ a.B.terms) (h : AtLifted rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w g st.data) (hpc : st.pc = Host.addrOf (k + 1725)) (hr : Reaches s0 st)
    (cont : ∀ st' σ2, Cut' σ2 lines pb sp threads w [(w, 24 * 2 ^ a.laneVars)] st'.data → st'.pc = Host.addrOf (k + 1732) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  have hk := h.base.kept
  have hw0 : 0 < a.weights := Nat.mul_pos (Nat.two_pow_pos _) hsh.pats
  obtain ⟨y0, y1, -⟩ := frWords3 h.gs
  have hb1 : blkAt st.data.dmem (fr m0 1680) 24 = [(g, 24 * a.weights)] := by
    unfold blkAt
    rw [y0.2, ite_eq_right (by omega), ← fr_off, y1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨x, hx, -⟩ := id h.rings
  obtain ⟨Rb, eR⟩ : ∃ Rb, Rb = ringsBlocks a m0 1504 st.data := ⟨_, rfl⟩
  obtain ⟨Ab, eA⟩ : ∃ Ab, Ab = laneBlocks m0 1168 st.data := ⟨_, rfl⟩
  obtain ⟨Sb, eS⟩ : ∃ Sb, Sb = stayBlocks a m0.dmem ++ pb.blocks := ⟨_, rfl⟩
  rw [← eR, ← eA, ← eS] at hk
  have hnd : ((w, 24 * 2 ^ a.laneVars) :: (g, 24 * a.weights) :: (Rb ++ (Ab ++ Sb))).Nodup := by rw [← List.append_assoc]; exact own_nodup hk.own hk.la
  obtain ⟨n1, n2⟩ := List.nodup_cons.mp hnd
  obtain ⟨n3, n4⟩ := List.nodup_cons.mp n2
  have hnD : (Rb ++ ((w, 24 * 2 ^ a.laneVars) :: (Ab ++ Sb))).Nodup := (List.perm_middle.nodup_iff).mpr (List.nodup_cons.mpr ⟨fun hx ↦ n1 (List.mem_cons_of_mem _ hx), n4⟩)
  have hown : ∀ b, b ∈ (w, 24 * 2 ^ a.laneVars) :: (g, 24 * a.weights) :: (Rb ++ (Ab ++ Sb)) → b ∈ [(w, 24 * 2 ^ a.laneVars), (g, 24 * a.weights)] ++ Rb ++ Ab ++ Sb := fun b hb ↦ by rw [List.append_assoc ([(w, 24 * 2 ^ a.laneVars), (g, 24 * a.weights)] ++ Rb)]; rw [List.append_assoc]; exact hb
  have hD : ∀ b ∈ Rb ++ ((w, 24 * 2 ^ a.laneVars) :: (Ab ++ Sb)), b ∈ [(w, 24 * 2 ^ a.laneVars), (g, 24 * a.weights)] ++ Rb ++ Ab ++ Sb ∧ b ∉ blkAt st.data.dmem (fr m0 1680) 24 := fun b hb ↦ by
    have hb' := (List.perm_middle.mem_iff).mp hb
    refine ⟨hown b ?_, fun hx ↦ ?_⟩
    · rcases List.mem_cons.mp hb' with e | hb'
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb')
    · rw [hb1, List.mem_singleton] at hx
      subst hx
      rcases List.mem_cons.mp hb' with e | hb'
      · exact n1 (e ▸ List.mem_cons_self)
      · exact n3 hb'
  refine free_optZ hp hfree H hAr hSr (x := (1725, 1680, 1688, 1729)) (by simp [freesZ]) ((Mid.start hk).less (own2 := Rb ++ ((w, 24 * 2 ^ a.laneVars) :: (Ab ++ Sb))) fun b hb ↦ (hD b hb).1) 24 (fun b hb ↦ by rw [hb1, List.mem_singleton] at hb; exact hb ▸ hown _ (List.mem_cons_of_mem _ List.mem_cons_self))
    hD hnD (fun _ hb ↦ hb) hpc hr fun s1 σ1 M1 _ p1 k1 r1 ↦ ?_
  let g1 := gv s1.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] atF0 g1 := rfl
  refine seg_walk H hS hp M1.kept wF0 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil p1 (fun q hq ↦ .inl (List.mem_singleton.mp hq)) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨rfl, trivial⟩ r1 ⟨fun s2 hl r2 ↦ ?_, trivial⟩
  obtain ⟨M2, -, -, q2⟩ := seg_leaf H hAr hS M1.kept hA ProverAsm.Whir.Rec.OpenFirst.extra_nil M1.sub hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have M := M1.trans_keep M2
  have w1520 : FrWord m0 1520 a.B.terms.rings.length s2.data := M.word h.ringsLen (by decide) (by decide)
  have w1504 : FrWord m0 1504 a.B.terms.rings.length s2.data := M.word (frWords2 hx).1 (by decide) (by decide)
  have eR2 : ringsBlocks a m0 1504 s2.data = Rb := by
    rw [eR]
    exact ringsBlocks_same M.frame (by decide) (by decide) hx (M.same.sub fun b hb ↦ List.mem_append_left _ (eR ▸ List.mem_append_right _ hb))
  have hR2 := (rings_each w1520).symm.trans eR2
  have hv : ProverX64V3Clmul.DropGlue.VecOk s2.data.dmem (fr m0 1504) := by
    unfold ProverX64V3Clmul.DropGlue.VecOk ProverAsm.Model.End.fieldOf
    have e0 : fr m0 1504 + BitVec.ofNat 64 (8 * 0) = fr m0 1504 := BitVec.add_zero _
    have e2 : fr m0 1504 + BitVec.ofNat 64 (8 * 2) = fr m0 1520 := (fr_off 1504 16).symm
    rw [e0, e2, w1504.2, w1520.2]
  refine glue_mid (bl := Rb) (own := (w, 24 * 2 ^ a.laneVars) :: (Ab ++ Sb)) (o := 1504) hrf H hAr hSr (M.less (own2 := (w, 24 * 2 ^ a.laneVars) :: (Ab ++ Sb)) fun b hb ↦ List.mem_append_right _ hb) (fun _ hb ↦ hb) (q2 .rdi rfl) (by decide)
    (fn_okAt (R := rFold) rfl rfl hv) ?_ (fun r hr ↦ ?_) hl.2.2.1 r2 fun s3 σ3 M3 p3 _ r3 ↦ ?_
  · rw [folds_free, ← List.map_append, hR2]
  · obtain ⟨b, hb, hw⟩ := fn_within (R := rFold) rfl rfl hv hr
    exact ⟨b, hR2 ▸ List.mem_append_right _ hb, hw⟩
  obtain ⟨g1, g2⟩ := lanes_keep (q := 1168) h.lanes h.rs M3 (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (eA ▸ hb))) (by decide +kernel)
  refine cont s3 σ3 ⟨zero_keep (q := 1168) h.base M3 ?_ (fun b hb ↦ List.mem_cons_of_mem _ (List.mem_append_right _ (eS ▸ hb))) (by decide +kernel), more_keep (q := 1168) h.more M3 (by decide +kernel), g1, g2, lifted_keep h.lifted Z hsh M3 List.mem_cons_self (by decide)⟩ (p3.trans hl.2.2.2) r3
  rw [lanes_same (q := 1168) M3 (by decide +kernel), ← eA, ← eS]
  exact app_one2 _ _ _

/-- **From directive 1732 to 1736**: the weights of the lanes, at `b`, or the end of a refused allocation. -/
theorem lane_weights (hp : Placed recCode k) (hspec : ∀ X S σ lines D r, SpecOrAbort (Kraken.label! eqTableL) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)) (hSe : Se + (recFrame + 8) ≤ S) (hSc : 160 ≤ Sc)
    (hstk : ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor 6 Sc ≤ Se) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hsh : TermsShape a.μ a.B.terms)
    (h : Cut' σ' lines pb sp threads w [(w, 24 * 2 ^ a.laneVars)] st.data) (hpc : st.pc = Host.addrOf (k + 1732)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2 l2 b, Cut' σ2 l2 pb sp threads w [(w, 24 * 2 ^ a.laneVars), (b, 24 * 64)] st'.data → FrWords m0 1680 [64, b.toNat, 64] st'.data → VecEAt st'.data.dmem (fr m0 1680) b (laneWeights a threads).toList →
      st'.pc = Host.addrOf (k + 1736) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hrf' : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have Z := zero_sizes hE threads
  have hk := h.base.kept
  obtain ⟨z, ez⟩ : ∃ z, z = (lanesAfter keccakF1600 a threads 6).1.rs := ⟨_, rfl⟩
  have hz6 : z.length = 6 := ez ▸ Z.rs
  have hrs := h.lanes.rs
  rw [← ez] at hrs
  obtain ⟨p, hv, he⟩ := hrs
  obtain ⟨cap, v0, v8, v16, hcap, hcap63, hp0, hp8⟩ := id hv
  have hbl : blkAt st.data.dmem (fr m0 1376) 24 = [(p, 24 * cap)] := by
    unfold blkAt
    have e0 : wordOf st.data.dmem (fr m0 1376) 8 = cap := usize_word v0
    have e8 : wordOf st.data.dmem (off (fr m0 1376) 8) 8 = p.toNat := usize_word v8
    rw [e0, ite_eq_right (by omega), e8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbo : (p, 24 * cap) ∈ laneBlocks m0 1168 st.data := by
    unfold laneBlocks
    exact List.mem_append_left _ (List.mem_append_right _ (show (p, 24 * cap) ∈ blkAt st.data.dmem (fr m0 1376) 24 by rw [hbl]; exact List.mem_singleton_self _))
  have w1384 : FrWord m0 1384 p.toNat st.data := by
    have h1 := ProverAsm.Bus.X64.wordAt_of_usizeAt v8
    rwa [← fr_off] at h1
  have w1392 : FrWord m0 1392 6 st.data := by
    have h1 := ProverAsm.Bus.X64.wordAt_of_usizeAt v16
    rwa [← fr_off, hz6] at h1
  obtain ⟨O, eO⟩ : ∃ O, O = laneBlocks m0 1168 st.data ++ (stayBlocks a m0.dmem ++ pb.blocks) := ⟨_, rfl⟩
  have hk : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines ((w, 24 * 2 ^ a.laneVars) :: O) st.data := by rw [eO, app_one2]; exact hk
  let g1 := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [p, BitVec.ofNat 64 6]
  have hA : WideAt m0 recFrame [] atF1 g1 := rfl
  refine seg_walk H hS hp hk wF1 hA ProverAsm.Whir.Rec.OpenFirst.extra_nil hpc (fun q hq ↦ .inl (List.mem_singleton.mp hq)) (fun w' hw' ↦ ?_) (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl r1 ↦ ?_, trivial⟩
  · simp only [atF1, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, w1384⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, w1392⟩⟩
  obtain ⟨M1, -, rg, q1⟩ := seg_leaf H hAr hS hk hA ProverAsm.Whir.Rec.OpenFirst.extra_nil (fun _ hb ↦ hb) hl (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) rfl (by omega) (by decide +kernel) fun q hq ↦ .inl (by revert q; decide)
  have hpO : (p, 24 * cap) ∈ (w, 24 * 2 ^ a.laneVars) :: O := List.mem_cons_of_mem _ (eO ▸ List.mem_append_left _ hbo)
  have he1 : EsAt s1.data.dmem p z := (Eqs.ofOwn M1.same (.inr ⟨_, hpO, rfl, Nat.mul_le_mul_left _ hcap⟩)).es he
  have hz1 : ProverX64V3Clmul.Mle.EqEval.EsAt s1.data.dmem p z := fun i hi ↦ eAt_words (es_get he1 (List.getElem?_eq_getElem hi)).1
  refine eqTable_words hE hI htb hspec hSe hSc M1.kept hl.2.2.1 r1 (o := 1680) (by decide) hpO (Nat.mul_le_mul_left _ hcap) (by omega) (by omega) (by rw [hz6]; exact hstk) hz1 (q1 .rdi rfl) (rg .rsi rfl) (by rw [hz6]; exact rg .rdx rfl)
    (fun s2 ha hr2 ↦ stop s2 (rec_sub eqTable_callee r1 hl.2.2.1 hr2 ha)) fun s2 σ2 l2 b hk2 f2 o2 p2 _ hvh hws r2 ↦ ?_
  rw [hz6] at hk2 hws
  obtain ⟨y0, y8, y16⟩ := hws
  have M2 : Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem ((w, 24 * 2 ^ a.laneVars) :: O) recFrame σ2 l2 ((b, 24 * 64) :: (w, 24 * 2 ^ a.laneVars) :: O) (frOf [(0, 0, 8)] ++ [(1680, 1704)]) s2.data :=
    ⟨⟨hk2, M1.frame.trans f2, M1.same.trans (o2.sub fun _ hb ↦ List.mem_cons_of_mem _ hb), fun _ hb ↦ List.mem_cons_of_mem _ hb⟩, fun q hq ↦ (o2 _ List.mem_cons_self q hq).trans (M1.state q hq)⟩
  have M3 := mid_order (own' := (w, 24 * 2 ^ a.laneVars) :: (b, 24 * 64) :: O) M2 (fun c hc ↦ (List.Perm.swap _ _ _).mem_iff.mp hc) ((List.Perm.swap _ _ _).nodup_iff.mp (own_nodup hk2.own hk2.la))
    fun c hc ↦ (List.mem_cons.mp hc).elim (fun e ↦ e ▸ List.mem_cons_self) fun hc ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
  refine cont s2 σ2 l2 b (h.keep Z hsh M3 (by rw [eO]; exact app_two _ _ _ _) (fun c hc ↦ List.mem_cons_of_mem _ (eO ▸ hc)) List.mem_cons_self (by decide +kernel) (by decide)) (words3 y0 y8 y16) ?_ (p2.trans hl.2.2.2) r2
  obtain ⟨b', hv', -⟩ := hvh
  have eb : b' = b := by
    have h1 : wordOf s2.data.dmem (off (fr m0 1680) 8) 8 = b'.toNat := usize_word hv'.1.choose_spec.2.1
    rw [← fr_off, y8.2] at h1
    exact (BitVec.eq_of_toNat_eq h1).symm
  unfold laneWeights
  rw [← ez]
  exact eb ▸ hv'

end

#guard_axioms LaneCut.keep
#guard_axioms lifted_drop
#guard_axioms lane_weights

end

end ProverAsm.Whir.Rec.Zero
