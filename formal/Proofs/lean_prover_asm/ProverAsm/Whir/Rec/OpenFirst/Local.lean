module

public import ProverAsm.Whir.Rec.OpenFirst.LocalLeaves
import ProverAsm.Whir.Rec.OpenFirst.LocalClimb
import ProverAsm.Whir.Rec.OpenFirst.Groups
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.Kit.Realloc
import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Commit.X64.Merkle.EdgeA
import ProverAsm.Commit.X64.Digests
import Elf.X64.Sym.ReplaceLow
import all ProverAsm.Whir.Rec.OpenFirst.GroupWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the local tree of the opened groups (x86-64)

- `local_end`: from directive 3693, where all levels are hashed, the code cuts the last level off (`__rust_realloc`) and comes to directive 3725.
- `refused_exit`: the exit of a refused allocation of the nodes.
- `local_tree`: from directive 3557 (`GroupsAt`) to directive 3725 (`TreeAt`), or to the exit of one of the two refused allocations.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Statement.Transcript (lanesBytes)
open ProverAsm.Statement.Keccak (KeccakFSpec LeafHashSpec HashManySpec leafHashStack hashManyStack)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Merkle (flatStart permuteTimes)
open ProverAsm.Commit.X64.Absorb (LevelAt)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false
set_option maxRecDepth 10000

theorem site_nodes : (3571, some rustAllocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel
theorem site_cut : (3711, some rustReallocLabel) ∈ callsIn recCode 0 recCode.length := by decide +kernel

/-- The code's checks of the size: both flags are clear. -/
theorem or8_zero (x y : BitVec 64) : CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 x 0) (BinOp.apply .merge .W8 y 0)) 0 = true := by
  simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits, setWidth_replaceLow]

theorem msb_zero {n : Nat} (h : n < 2 ^ 63) : (low .W64 (BitVec.ofNat 64 n)).msb = false := by
  show (BitVec.setWidth 64 (BitVec.ofNat 64 n)).msb = false
  rw [BitVec.setWidth_eq, BitVec.msb_eq_decide, decide_eq_false]
  rw [BitVec.toNat_ofNat]
  omega

private theorem zeros_words : ((List.range 25).all fun i ↦ hasWord t72 x72.S3 0 (1168 + 8 * i + 8) (.lit 0)) = true := by decide +kernel

public section

variable [Host] {rt : Runtime} {S Sr Sk : Nat} {σ σ1 σ2 : RtState} {T : Nat} {pool wp' tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mQ mG : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {qs : List Nat} {v2 qc gc rc wc : Nat} {qp gp rp vp wp lp : BitVec 64} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState}

set_option maxHeartbeats 1000000 in
/-- **The last level is cut off.** -/
theorem local_end (hp : Placed recCode k) (hre : RustReallocSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0) (htb : sc.tbs 0 = tb) (hC : OpenCx a m0 mQ own qp qc qs)
    (hG : GroupsAt rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ1 lines gp rp vp wp gc rc wc mG) (h : ClimbAt rt S σ T pool wp' tb cell sc a m0 mG qs (openBs qs wp vp rp gp wc rc gc ++ own) σ2 lines lp 4 st.data)
    (hpc : st.pc = Host.addrOf (k + 3693)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ st'.pc = Host.addrOf (k + 3725) ∧ ∃ σ' lp, TreeAt rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ' lines gp rp vp wp lp gc rc wc st'.data) ∨
      StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨own1, hown1⟩ : ∃ o, o = openBs qs wp vp rp gp wc rc gc ++ own := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (groupsOf a qs).length := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ groups_pos hC.some
  have hg1 : g ≤ 1000 := hg ▸ Nat.le_trans groups_few hC.few
  obtain ⟨n, hnn⟩ : ∃ n, n = (leaves a qs).length := ⟨_, rfl⟩
  have hng : n = 16 * g := by rw [hnn, leaves_length, hG.cut, ← hg]; omega
  have hF : flatStart n 4 = 2 * n - 2 * g := by
    unfold flatStart
    rw [Nat.shiftRight_eq_div_pow]
    omega
  have hst := fun {m : MachineData} {own' : List (BitVec 64 × Nat)} {σ' : RtState} (hM : Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own' mG ((120, 128) :: localL) ((a.ps, proverStateBytes) :: (openBs qs wp vp rp gp wc rc gc ++ own)) recFrame m) ↦
    hG.now hM (by decide) (by decide) (by decide)
  rw [← hown1] at h hst
  obtain ⟨h1, hfresh, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [← hnn] at h1 hfresh h3 h4 h5 h7
  have hsub : ∀ b ∈ (a.ps, proverStateBytes) :: own1, b ∈ (a.ps, proverStateBytes) :: (lp, 32 * (2 * n - 1)) :: own1 := fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have hR : ∀ b ∈ (a.ps, proverStateBytes) :: (lp, 32 * (2 * n - 1)) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ (lp, 32 * (2 * n - 1)) :: own1 := fun b hb ↦ List.mem_cons.mp hb
  have hM0 := Mid.start (L := [(120, 128)]) (R := (a.ps, proverStateBytes) :: (lp, 32 * (2 * n - 1)) :: own1) h1.kept
  let rs : List (BitVec 64) := [BitVec.ofNat 64 (2 * n), BitVec.ofNat 64 4, lp]
  have hA : Mid8At m0 [] t93l (mg m0 st.data [] rs []) := rfl
  let E0 := t93l.envAt k (mg m0 st.data [] rs []) st.data
  have eF : (NativeRustcX64.Sym.bin .sub .W64 (.var 18) (.bin .shr .W64 (.var 18) (.var 19))).eval E0 = BitVec.ofNat 64 (flatStart n 4) := by
    have h16 : 2 * n / 2 ^ 4 = 2 * g := by omega
    refine (nv_sub (a := .var 18) (x := 2 * n) rfl (nv_shrc (x := .var 18) (m := 2 * n) rfl (by omega) (y := .var 19) (c := 4) rfl (by decide)) (by omega)).trans ?_
    rw [h16, hF]
  have g176 := gvw (A := t93l) (es := []) (rs := rs) (ws := []) (d := st.data) (k := k) h4
  have q1 := nv_lt eF g176 (by omega) (by omega)
  have q2 := nv_eq eF g176 (by omega) (by omega)
  have q3 := nv_eq eF (b := .lit 0) (y := 0) rfl (by omega) (by decide)
  refine mid_walk8 H hAr hM0 hS8 hp x93 hA extra_nil .nil hpc (us := [176, 168]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h7, h10, h9, trivial⟩ trivial trivial trivial ⟨trivial, trivial, rfl, trivial, trivial⟩ hr
    ⟨fun st1 hl1 _ ↦ ?_, fun st1 hl1 _ ↦ absurd (isT q3 hl1.2.1.1) (by omega), fun st1 hl1 hr1 ↦ ?_, fun st1 hl1 _ ↦ ?_, trivial⟩
  · exact absurd (isT (nv_not q1) hl1.2.1.1) (by omega)
  · obtain ⟨hM1, -⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8), (0, 128, 136)]) H hAr hM0 hS8 hA extra_nil .nil hR hl1 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩
    have hsi : (reg st1.data .rsi).toNat = 32 * (2 * n - 1) := by rw [leaf_reg hl1 (v := .var 1168) rfl, gvw h5, toNat64 (by omega)]
    have hcx : (reg st1.data .rcx).toNat = 32 * flatStart n 4 := by
      rw [leaf_reg hl1 rfl, nv_shl eF (n := 5) (by decide), toNat64 (by omega)]
      omega
    have w120 : FrWord m0 120 (flatStart n 4) st1.data := by
      have := fr8 hA hl1 (o := 120) (v := .bin .sub .W64 (.var 18) (.bin .shr .W64 (.var 18) (.var 19))) rfl
      rwa [eF, toNat64 (by omega)] at this
    have hret1 : retOf st1.data = Host.addrOf (k + (3711 + 1)) := hl1.2.2.2
    refine realloc_step hre H hAr hM1.kept (by omega) (by decide) hSr hl1.2.2.1 hr1 (leaf_reg hl1 (v := .var 20) rfl) hsi (by rw [leaf_reg hl1 (v := .lit 1) rfl]; exact ⟨0, rfl⟩) hcx (by omega)
      fun st2 σ3 q hpc2 hsp2 hax2 hf2 hs2 hsv2 hcase hr12 hr2 ↦ ?_
    have hpc2' := hpc2
    rw [hret1] at hpc2
    have hA2 : Mid8At m0 [] t12 (mg m0 st2.data [] [q] []) := rfl
    have qz : ∀ {c : Bool}, (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0))).eval (t12.envAt k (mg m0 st2.data [] [q] []) st2.data) = c → (c = true ↔ q ≠ 0) := fun {c} hc ↦ by
      rw [← hc]
      show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 q q) 0) = true ↔ _
      rw [and_same]
      simp [CmpOp.apply, low, Width.bits]
    have f02 := hM1.frame.trans hf2
    have f := fun {o v : Nat} (hw : FrWord m0 o v mG) (hc : clear ((localL ++ ([(120, 128)] ++ []))) o = true) (ho : o + 8 ≤ recFrame + 8 + 8) ↦ (h1.frame.trans f02).frWord hw hc ho
    have hfx : RecFixed a m0 mG := fixed_keep (N := recFrame + 8 + 8) hG.since.frame hC.fixed (hG.since.kept.rsp.trans hC.fixed.rsp.symm) (by decide) (by decide)
    have y7824 : FrWord m0 7824 a.ps.toNat st2.data := f (by
      have := hfx.words (7824, a.ps.toNat) (by simp [recFixed])
      rw [hG.since.kept.rsp] at this
      exact this) (by decide) (by decide)
    have y80 : FrWord m0 80 qs.length st2.data := f hG.stay.count (by decide) (by decide)
    have hN := hC.few
    rcases hcase with ⟨hq0, hk2⟩ | ⟨hq0, hb2, hk2⟩
    · have hM2 := Mid.start (L := [(168, 176)]) (R := (a.ps, proverStateBytes) :: (lp, 32 * (2 * n - 1)) :: own1) hk2
      refine mid_walk8 H hAr hM2 hS8 hp x12 hA2 extra_nil .nil hpc2 (us := [7824, 80, 72]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hax2, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial⟩
        (.refl st2) ⟨fun st3 hl3 _ ↦ absurd hq0 ((qz hl3.2.1.1).mp rfl), fun st3 hl3 hr3 ↦ ?_, trivial⟩
      obtain ⟨hM3, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := [(0, 176, 184)]) H hAr hM2 hS8 hA2 extra_nil .nil hR hl3 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, trivial⟩
      have hM30 := Mid.start (L := []) (R := (a.ps, proverStateBytes) :: (lp, 32 * (2 * n - 1)) :: own1) hM3.kept
      have hA3 : Mid8At m0 [] t57r (mg m0 st3.data [] [] []) := rfl
      refine mid_walk8 H hAr hM30 hS8 hp x57r hA3 extra_nil .nil hl3.2.2 (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl trivial trivial trivial trivial ⟨rfl, trivial⟩ hr3 ⟨fun st4 hl4 hr4 ↦ ?_, trivial⟩
      refine .done _ (.inr (rec_lib (fails := (· = 0)) site_cut rfl hr1 hl1.2.2.1 hret1 hr12 hpc2' hsp2 (hax2.trans hq0) hr4 (.inl ⟨hl4.2.2.1, ?_⟩)))
      rw [leaf_reg hl4 (v := .lit 1) rfl]
      exact (show BitVec.ofNat 64 1 ≠ 0 by decide)
    · have hR2 : ∀ b ∈ (a.ps, proverStateBytes) :: (q, 32 * flatStart n 4) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ (q, 32 * flatStart n 4) :: own1 := fun b hb ↦ List.mem_cons.mp hb
      have hM2 := Mid.start (L := [(168, 176)]) (R := (a.ps, proverStateBytes) :: (q, 32 * flatStart n 4) :: own1) hk2
      refine mid_walk8 H hAr hM2 hS8 hp x12 hA2 extra_nil .nil hpc2 (us := [7824, 80, 72]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hax2, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial⟩
        hr2 ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 _ ↦ absurd ((qz hl3.2.1.1).mpr hq0) (by decide), trivial⟩
      obtain ⟨hM3, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := [(0, 176, 184)]) H hAr hM2 hS8 hA2 extra_nil .nil hR2 hl3 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, trivial⟩
      have hMe : Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ3 lines ((q, 32 * flatStart n 4) :: own1) mG ((120, 128) :: localL) ((a.ps, proverStateBytes) :: own1) recFrame st3.data :=
        ⟨⟨hM3.kept, ((h1.frame.trans f02).trans hM3.frame).mono (by decide), ((h1.same.trans (hM1.same.sub hsub)).trans hs2).trans (hM3.same.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))⟩, hM3.r14.trans ((hsv2 .r14 rfl).trans (hM1.r14.trans h1.r14))⟩
      obtain ⟨s1, s2, s3⟩ := hst hMe
      have hne : cutOf (dom a) ≠ 0 := by rw [hG.cut]; decide
      refine .done _ (.inl ⟨hr3, hl3.2.2, σ3, q, {
        since := ?_
        stay := s1
        groups := s2
        live := s3
        nodesPtr := fr8 hA2 hl3 (o := 168) (v := .var 18) rfl
        nodesLen := by rw [hG.cut, ← hnn]; exact (hf2.trans hM3.frame).frWord w120 (by decide) (by decide)
        nodes := local_at fun l hl ↦ ?_
        rbp := by rw [leaf_reg hl3 (v := .var 1080) rfl, gvw y80, toNat64 (by omega)]
        r15 := by rw [leaf_reg hl3 (v := .var 8824) rfl, gvw y7824, BitVec.ofNat_toNat, BitVec.setWidth_eq] }⟩)
      · rw [localBs, ite_eq_right hne, hG.cut, ← hnn, List.singleton_append]
        refine ⟨by rw [List.cons_append, ← hown1]; exact hMe.kept, (hG.since.frame.trans hMe.frame).mono (by decide), hG.since.same.trans (hMe.same.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self)
          fun hb ↦ List.mem_cons_of_mem _ (by simp [hown1, hb]))⟩
      · rw [hG.cut] at hl
        rw [← hnn]
        have hb : flatStart n l + n / 2 ^ l ≤ flatStart n 4 := climb_before hng (show l ≤ 3 by omega) (by decide)
        refine level_keep (h3 l (by omega)) fun i hi ↦ ?_
        have addr : ∀ (p : BitVec 64) x i, p + BitVec.ofNat 64 x + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (x + i) := fun p x i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [addr, addr]
        have hi' : 32 * flatStart n l + i < 32 * flatStart n 4 := by omega
        have hi2 : 32 * flatStart n l + i < 32 * (2 * n - 1) := by omega
        refine (hM3.same _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (inRange_lt' hi')).trans ?_
        refine Eq.trans ?_ (hM1.same _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (inRange_lt' hi2))
        have hm := (hM1.kept.la.2.2 _ (hM1.kept.own.live (lp, 32 * (2 * n - 1)) List.mem_cons_self)).1 _ hi2
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hm
        have := hb2 (32 * flatStart n l + i) (by rw [NativeRustcX64.bytesOf, List.length_map, List.length_range]; omega)
        rw [this]
        simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, hb, Option.getD_some]
  · exact absurd hl1.2.1.1 (by
      show ¬ ((SBool.cmp .ult .W64 _ _).eval E0 || (SBool.cmp .eq .W64 _ _).eval E0) = false
      rw [q1, decide_eq_true (by omega)]
      simp)

/-- **The exit of a refused allocation** at directive 7783, with the alignment in R12. -/
theorem refused_exit (hp : Placed recCode k) (hS8 : recFrame + 8 ≤ S) {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64} (H : Home rt S σ T pool wp' tb cell sc blocks ps m0) (hAr : Args σ T pool wp' tb cell sc blocks ps m0 8)
    (hk : CallKept rt S σ T pool wp' tb cell sc recFrame blocks ps m0 σ2 lines own st.data) (hpc : st.pc = Host.addrOf (k + 7783)) (h12 : reg st.data .r12 = BitVec.ofNat 64 1) (hr : Reaches s0 st)
    {Q : MachineState → Prop} (cont : ∀ st', RefusedExit st' → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have hM := Mid.start (L := []) (R := []) hk
  have hA : Mid8At m0 [] t83 (mg m0 st.data [] [BitVec.ofNat 64 1] []) := rfl
  refine mid_walk8 H hAr hM hS8 hp x83 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h12, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, trivial⟩
  refine cont st' (.inl ⟨hl.2.2.1, ?_⟩) hr'
  rw [leaf_reg hl (v := .var 18) rfl]
  exact (show BitVec.ofNat 64 1 ≠ 0 by decide)

/-- The quotient by the rate, as the code computes it. -/
theorem div_num {j : Nat} (h1 : 1 ≤ j) (h8 : j ≤ 8) :
    BinOp.apply .shr .W64 (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 17361641481138401521) (BitVec.ofNat 64 (512 - 64 * j))) (BitVec.ofNat 64 7) = BitVec.ofNat 64 ((512 - 64 * j) / 136) := by
  interval_cases j <;> decide +kernel

set_option maxHeartbeats 1000000 in
/-- **The local tree is built.** -/
theorem local_tree (hp : Placed recCode k) (halloc : RustAllocSpec rt Sr) (hre : RustReallocSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (hkf : KeccakFSpec) (hlh : LeafHashSpec rt Sk) (hhm : HashManySpec rt Sk)
    (hSk : leafHashStack Sk + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0) (htb : sc.tbs 0 = tb) (hC : OpenCx a m0 mQ own qp qc qs)
    (hG : GroupsAt rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ1 lines gp rp vp wp gc rc wc st.data) (hpc : st.pc = Host.addrOf (k + 3557)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ st'.pc = Host.addrOf (k + 3725) ∧ ∃ σ' lp, TreeAt rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ' lines gp rp vp wp lp gc rc wc st'.data) ∨
      StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hhmS : hashManyStack Sk + (recFrame + 8) ≤ S := Nat.le_trans (Nat.add_le_add_right (by unfold leafHashStack; omega) _) hSk
  have hkS : KeccakRoom S := Nat.le_trans (Nat.add_le_add_right (by unfold hashManyStack; omega) _) hhmS
  have hSr : Sr + (recFrame + 8) ≤ S := by omega
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dom_facts hE
  obtain ⟨j, hj1, hj8, hj, -⟩ := row_bounds d4 d5
  obtain ⟨z1, z2, z3⟩ := hasher_eq hj hj8
  obtain ⟨own1, hown1⟩ : ∃ o, o = openBs qs wp vp rp gp wc rc gc ++ own := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (groupsOf a qs).length := ⟨_, rfl⟩
  have hg0 : 0 < g := hg ▸ groups_pos hC.some
  have hg1 : g ≤ 1000 := hg ▸ Nat.le_trans groups_few hC.few
  obtain ⟨n, hnn⟩ : ∃ n, n = (leaves a qs).length := ⟨_, rfl⟩
  have hng : n = 16 * g := by rw [hnn, leaves_length, hG.cut, ← hg]; omega
  have hk := hG.since.kept
  have hfx : RecFixed a m0 st.data := fixed_keep (N := recFrame + 8 + 8) hG.since.frame hC.fixed (hk.rsp.trans hC.fixed.rsp.symm) (by decide) (by decide)
  have x2016 : FrWord m0 2016 512 st.data := by
    have := hfx.words (2016, 512) (by simp [recFixed])
    rw [hk.rsp] at this
    exact this
  have x16 : FrWord m0 16 (8 * j) st.data := hj ▸ hG.live.row
  have hcut : FrWord m0 48 4 st.data := hG.cut ▸ hG.groups.cut
  -- The allocation of the nodes.
  have hkk : CallKept rt S σ T pool wp' tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ1 lines own1 st.data := hown1 ▸ hk
  have hR1 : ∀ b ∈ (a.ps, proverStateBytes) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ own1 := fun b hb ↦ List.mem_cons.mp hb
  have hM := Mid.start (L := localL) (R := (a.ps, proverStateBytes) :: own1) hkk
  have hA : Mid8At m0 [] t57 (mg m0 st.data [] [BitVec.ofNat 64 n] []) := rfl
  let E0 := t57.envAt k (mg m0 st.data [] [BitVec.ofNat 64 n] []) st.data
  have rdx0 : reg st.data .rdx = BitVec.ofNat 64 n := BitVec.eq_of_toNat_eq (by rw [hG.rdx, toNat64 (by omega), hnn])
  have r130 : reg st.data .r13 = BitVec.ofNat 64 4 := BitVec.eq_of_toNat_eq (by rw [hG.r13]; rfl)
  have e1 : (NativeRustcX64.Sym.bin .add .W64 (.bin .mul .W64 (.var 18) (.lit 2)) (.lit 18446744073709551615)).eval E0 = BitVec.ofNat 64 (2 * n - 1) := by
    refine (nv_add (nv_mul (a := .var 18) (x := n) rfl 2) (b := .lit 18446744073709551615) rfl).trans ?_
    rw [show n * 2 + 18446744073709551615 = (2 * n - 1) + 2 ^ 64 by omega, BitVec.ofNat_add]
    simp
  have e2 : (NativeRustcX64.Sym.bin .shl .W64 (.bin .add .W64 (.bin .mul .W64 (.var 18) (.lit 2)) (.lit 18446744073709551615)) (.lit 5)).eval E0 = BitVec.ofNat 64 (32 * (2 * n - 1)) :=
    (nv_shl e1 (n := 5) (by decide)).trans (by congr 1; omega)
  have q0 : ∀ {c : Bool} {x : NativeRustcX64.Sym} {y1 y2 : SBool}, y1.eval E0 = false → y2.eval E0 = false →
      (SBool.not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 x (.ite y1 (.lit 1) (.lit 0))) (.bin .merge .W8 (.lit 576460752303423487) (.ite y2 (.lit 1) (.lit 0)))) (.lit 0))).eval E0 = c → c = false := fun {c x y1 y2} h1 h2 hc ↦ by
    rw [← hc]
    show (!CmpOp.apply .eq .W8 (BinOp.apply .or .W8 (BinOp.apply .merge .W8 (x.eval E0) (if y1.eval E0 then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 (BitVec.ofNat 64 576460752303423487) (if y2.eval E0 then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) 0) = false
    rw [h1, h2, ite_eq_right Bool.false_ne_true]
    exact congrArg (!·) (or8_zero _ _)
  have m1 : (SBool.msb .W64 (.bin .and .W64 (.bin .shl .W64 (.bin .add .W64 (.bin .mul .W64 (.var 18) (.lit 2)) (.lit 18446744073709551615)) (.lit 5))
      (.bin .shl .W64 (.bin .add .W64 (.bin .mul .W64 (.var 18) (.lit 2)) (.lit 18446744073709551615)) (.lit 5)))).eval E0 = false := by
    show (low .W64 (NativeRustcX64.Sym.eval E0 _)).msb = false
    rw [nv_self e2]
    exact msb_zero (by omega)
  have m2 : (SBool.and (.not (.cmp .ult .W64 (.bin .add .W64 (.bin .mul .W64 (.var 18) (.lit 2)) (.lit 18446744073709551615)) (.lit 576460752303423487)))
      (.not (.cmp .eq .W64 (.bin .add .W64 (.bin .mul .W64 (.var 18) (.lit 2)) (.lit 18446744073709551615)) (.lit 576460752303423487)))).eval E0 = false := by
    have := nv_not (nv_lt e1 (b := .lit 576460752303423487) rfl (by omega) (by decide))
    show (SBool.eval E0 _ && SBool.eval E0 _) = false
    rw [this, decide_eq_false (by omega)]
    rfl
  refine mid_walk8 H hAr hM hS8 hp x57 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨rdx0, trivial⟩ trivial trivial trivial ⟨trivial, rfl, trivial⟩ hr
    ⟨fun st1 hl1 _ ↦ absurd (q0 m1 m2 hl1.2.1.1) (by decide), fun st1 hl1 hr1 ↦ ?_, trivial⟩
  obtain ⟨hM1, -⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) H hAr hM hS8 hA extra_nil .nil hR1 hl1 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, trivial⟩
  have hk1 := hM1.kept
  have hdiN : (reg st1.data .rdi).toNat = 32 * (2 * n - 1) := by rw [leaf_reg hl1 rfl, e2, toNat64 (by omega)]
  have hsi1 : (reg st1.data .rsi).toNat = 1 := by rw [leaf_reg hl1 (v := .lit 1) rfl]; rfl
  refine lib_step (halloc σ1) hl1.2.2.1 ⟨hk1.rtPre H (by omega) hSr, by rw [hdiN]; omega, by rw [hsi1]; exact ⟨0, rfl⟩, hk1.rule H (by decide) (by omega)⟩ hr1 fun st2 hpc2 hsp2 hq2 hr12 hr2 ↦ ?_
  have hret2 : retOf st1.data = Host.addrOf (k + (3571 + 1)) := hl1.2.2.2
  obtain ⟨⟨σ2, hal⟩, hdf2⟩ := hq2
  rw [hdiN, hsi1] at hal
  obtain ⟨hf2, hs2, hsv2, hcase⟩ := alloc_back H hAr hk1 (by omega) hSr hal hdf2 (ProverAsm.Whir.Rec.OpenLater.rsp_ret hk1.rsp hsp2)
  have hpc2' := hpc2
  rw [hret2] at hpc2
  obtain ⟨lp, hlp⟩ : ∃ lp, lp = reg st2.data .rax := ⟨_, rfl⟩
  rw [← hlp] at hcase
  have hM12 : ∀ {own' : List (BitVec 64 × Nat)}, CallKept rt S σ T pool wp' tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines own' st2.data →
      Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines own' st.data localL ((a.ps, proverStateBytes) :: own1) recFrame st2.data := fun {own'} hk' ↦
    hM1.next (f := recFrame + 8) (L' := []) (R' := (a.ps, proverStateBytes) :: own1) ⟨⟨hk', hf2, hs2⟩, hsv2 .r14 rfl⟩ (by decide) fun _ h ↦ h
  let rs2 : List (BitVec 64) := [lp, BitVec.ofNat 64 (2 * n - 1), BitVec.ofNat 64 (32 * (2 * n - 1)), BitVec.ofNat 64 4, BitVec.ofNat 64 1]
  have hA2 : Mid8At m0 [] t72 (mg m0 st2.data [] rs2 []) := rfl
  let E2 := t72.envAt k (mg m0 st2.data [] rs2 []) st2.data
  have rbp2 : reg st2.data .rbp = BitVec.ofNat 64 (2 * n - 1) := (hsv2 .rbp rfl).trans ((leaf_reg hl1 rfl).trans e1)
  have r152 : reg st2.data .r15 = BitVec.ofNat 64 (32 * (2 * n - 1)) := (hsv2 .r15 rfl).trans ((leaf_reg hl1 rfl).trans e2)
  have r132 : reg st2.data .r13 = BitVec.ofNat 64 4 := (hsv2 .r13 rfl).trans ((leaf_reg hl1 (v := .reg .r13) rfl).trans r130)
  have r122 : reg st2.data .r12 = BitVec.ofNat 64 1 := (hsv2 .r12 rfl).trans (leaf_reg hl1 (v := .lit 1) rfl)
  have qz : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 18) (.var 18)) (.lit 0)).eval E2 = c → (c = true ↔ lp = 0) := fun {c} hc ↦ by
    rw [← hc]
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 lp lp) 0 = true ↔ _
    rw [and_same]
    simp [CmpOp.apply, low, Width.bits]
  rcases hcase with ⟨h0, hk2⟩ | ⟨h0, -, hno, hk2⟩
  · -- The allocation was refused.
    have hM20 := Mid.start (L := localL) (R := (a.ps, proverStateBytes) :: own1) hk2
    refine mid_walk8 H hAr hM20 hS8 hp x72 hA2 extra_nil .nil hpc2 (us := [16, 2016]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hlp.symm, rbp2, r152, r132, r122, trivial⟩ trivial trivial trivial
      ⟨trivial, trivial, trivial, trivial, trivial⟩ (.refl st2) ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 _ ↦ absurd ((qz hl3.2.1.2.1).mpr h0) (by decide), fun st3 hl3 _ ↦ absurd ((qz hl3.2.1.2.2.1).mpr h0) (by decide),
        fun st3 hl3 _ ↦ absurd ((qz hl3.2.1.2.2.1).mpr h0) (by decide), trivial⟩
    obtain ⟨hM3, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr hM20 hS8 hA2 extra_nil .nil hR1 hl3 rfl (by omega) rfl rfl trivial
    have r123 : reg st3.data .r12 = BitVec.ofNat 64 1 := leaf_reg hl3 (v := .var 22) rfl
    refine refused_exit hp hS8 H hAr hM3.kept hl3.2.2 r123 hr3 fun st4 hx hr4 ↦ ?_
    exact .done _ (.inr (rec_lib (fails := (· = 0)) site_nodes rfl hr1 hl1.2.2.1 hret2 hr12 hpc2' hsp2 (hlp ▸ h0) hr4 hx))
  have hM2 := hM12 hk2
  have hno1 : (lp, 32 * (2 * n - 1)) ∉ own1 := hno
  have hM20 := Mid.start (L := [(96, 104), (128, 136), (176, 184), (1168, 1368)]) (R := (a.ps, proverStateBytes) :: own1) hk2
  have hM2e := Mid.start (L := []) (R := (a.ps, proverStateBytes) :: own1) hk2
  have hR2 : ∀ b ∈ (a.ps, proverStateBytes) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ (lp, 32 * (2 * n - 1)) :: own1 := fun b hb ↦ (hR1 b hb).imp_right (List.mem_cons_of_mem _)
  have y16 : FrWord m0 16 (8 * j) st2.data := hM2.frame.frWord x16 (by decide) (by decide)
  have y2016 : FrWord m0 2016 512 st2.data := hM2.frame.frWord x2016 (by decide) (by decide)
  have g16 := gvw (A := t72) (es := []) (rs := rs2) (ws := []) (d := st2.data) (k := k) y16
  have g2016 := gvw (A := t72) (es := []) (rs := rs2) (ws := []) (d := st2.data) (k := k) y2016
  have w8 : (NativeRustcX64.Sym.bin .mul .W64 (.var 1016) (.lit 8)).eval E2 = BitVec.ofNat 64 (64 * j) := (nv_mul g16 8).trans (congrArg _ (show 8 * j * 8 = 64 * j by ring))
  have hsub1 : (NativeRustcX64.Sym.bin .sub .W64 (.var 3016) (.bin .mul .W64 (.var 1016) (.lit 8))).eval E2 = BitVec.ofNat 64 (512 - 64 * j) := nv_sub g2016 w8 (by omega)
  have hzb : (NativeRustcX64.Sym.bin .shr .W64 (.bin .mulhi .W64 (.lit 17361641481138401521) (.bin .sub .W64 (.var 3016) (.bin .mul .W64 (.var 1016) (.lit 8)))) (.lit 7)).eval E2 = BitVec.ofNat 64 (rowHasher a).zeroBlocks := by
    rw [z2, ← div_num hj1 hj8, ← hsub1]
    rfl
  have h8j : (NativeRustcX64.Sym.bin .add .W64 (.bin .mul .W64 (.var 1016) (.lit 8)) (.lit 18446744073709551615)).eval E2 = BitVec.ofNat 64 (64 * j - 1) := by
    refine (nv_add w8 (b := .lit 18446744073709551615) rfl).trans ?_
    rw [show 64 * j + 18446744073709551615 = (64 * j - 1) + 2 ^ 64 by omega, BitVec.ofNat_add]
    simp
  have p1 := nv_not (nv_lt h8j g2016 (by omega) (by decide))
  have p2 := nv_lt hsub1 (b := .lit 136) rfl (by omega) (by decide)
  -- From directive 3606 on.
  have rest : ∀ st4 : MachineState, st4.pc = Host.addrOf (k + 3606) → Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines ((lp, 32 * (2 * n - 1)) :: own1) st.data localL
      ((a.ps, proverStateBytes) :: own1) recFrame st4.data → Reaches s0 st4 → reg st4.data .rbx = lp → reg st4.data .r13 = BitVec.ofNat 64 4 → reg st4.data .r15 = BitVec.ofNat 64 (32 * (2 * n - 1)) →
      FrWord m0 2016 512 st4.data → FrWord m0 96 (rowHasher a).zeroBlocks st4.data → FrWord m0 128 (8 * rowWordsOf a.nLanes) st4.data → FrWord m0 176 (2 * n - 1) st4.data →
      BytesAt st4.data.dmem (fr m0 1168) (lanesBytes (permuteTimes keccakF1600 (rowHasher a).zeroBlocks (Vector.replicate 25 0))) →
      Eventually (step1 Host.exe) (fun st' ↦ (Reaches s0 st' ∧ st'.pc = Host.addrOf (k + 3725) ∧ ∃ σ' lp, TreeAt rt S σ T pool wp' tb cell sc a m0 mQ own qp qs v2 σ' lines gp rp vp wp lp gc rc wc st'.data) ∨
        StageStop (recStage k) s0 st') st4 := by
    intro st4 hpc4 hM4 hr4 b1 b2 b3 b4 b5 b6 b7 b8
    rw [hnn] at hM4 b3 b7 hno1
    rw [hown1] at hM4 hno1
    exact hash_leaves hp hlh hSk hE hI htb hC.some hC.few hG hM4 hno1 hpc4 hr4 b1 b2 b3 b4 b5 b6 b7 b8 fun st5 hpc5 hC5 hr5 ↦
      climb_all hp hhm hhmS hE hI htb (hnn.symm.trans hng) hg0 hg1 hcut (fun st6 hpc6 hC6 hr6 ↦ local_end hp hre hSr0 hE hI htb hC hG hC6 hpc6 hr6) 4 0 rfl (by decide) st5 hC5 hpc5 hr5
  refine mid_walk8 H hAr hM2e hS8 hp x72 hA2 extra_nil .nil hpc2 (us := [16, 2016]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hlp.symm, rbp2, r152, r132, r122, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, trivial, trivial, trivial⟩ hr2 ⟨fun st3 hl3 _ ↦ absurd ((qz hl3.2.1.1).mp rfl) h0, fun st3 hl3 _ ↦ absurd (isT p1 hl3.2.1.1) (by omega), fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hM3, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := [(0, 104, 112), (0, 136, 144), (0, 184, 192), (0, 1176, 1376)]) H hAr hM20 hS8 hA2 extra_nil .nil hR2 hl3 rfl (by omega) (by decide +kernel) rfl
      ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩
    have hM3' := hM2.next hM3 (by decide) fun _ h ↦ h
    have wr : ∀ {o x : Nat} {v : NativeRustcX64.Sym}, FrWord m0 o (v.eval E2).toNat st3.data → v.eval E2 = BitVec.ofNat 64 x → x < 2 ^ 64 → FrWord m0 o x st3.data := fun {o x v} h1 h2 h3 ↦ by
      rwa [h2, toNat64 h3] at h1
    have v96 : FrWord m0 96 (rowHasher a).zeroBlocks st3.data := wr (fr8 hA2 hl3 (o := 96) (v := .bin .shr .W64 (.bin .mulhi .W64 (.lit 17361641481138401521) (.bin .sub .W64 (.var 3016) (.bin .mul .W64 (.var 1016) (.lit 8)))) (.lit 7)) rfl) hzb (by omega)
    have v128 : FrWord m0 128 (8 * rowWordsOf a.nLanes) st3.data := by
      rw [hj, ← Nat.mul_assoc]
      exact wr (fr8 hA2 hl3 (o := 128) (v := .bin .mul .W64 (.var 1016) (.lit 8)) rfl) w8 (by omega)
    have v176 : FrWord m0 176 (2 * n - 1) st3.data := wr (fr8 hA2 hl3 (o := 176) (v := .var 19) rfl) rfl (by omega)
    have v2016 : FrWord m0 2016 512 st3.data := hM3.frame.frWord y2016 (by decide) (by decide)
    have vz : BytesAt st3.data.dmem (fr m0 1168) (lanesBytes (permuteTimes keccakF1600 0 (Vector.replicate 25 0))) := by
      show BytesAt _ _ (lanesBytes (Vector.replicate 25 0))
      rw [ProverAsm.Commit.X64.Merkle.lanesBytes_zero]
      intro i hi
      have hi' : i < 200 := by rwa [List.length_replicate] at hi
      have hw : ProverAsm.Runtime.WordAt st3.data.dmem (fr m0 (1168 + 8 * (i / 8))) 8 0 := by
        have := List.all_eq_true.mp zeros_words (i / 8) (List.mem_range.mpr (by omega))
        exact fr8 hA2 hl3 (o := 1168 + 8 * (i / 8)) (v := .lit 0) this
      have := hw.byte (i := i % 8) (Nat.mod_lt _ (by decide))
      rw [fr_off, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this
      rw [this, List.getElem_replicate]
      simp
    have a3 : reg st3.data .rbx = lp := leaf_reg hl3 (v := .var 18) rfl
    have b3 : reg st3.data .r13 = BitVec.ofNat 64 4 := leaf_reg hl3 (v := .var 21) rfl
    have c3 : reg st3.data .r15 = BitVec.ofNat 64 (32 * (2 * n - 1)) := leaf_reg hl3 (v := .var 20) rfl
  · have hz : (rowHasher a).zeroBlocks = 0 := by
      have := isT p2 hl3.2.1.1
      omega
    exact rest st3 hl3.2.2 hM3' hr3 a3 b3 c3 v2016 v96 v128 v176 (by rw [hz]; exact vz)
  · have hz : 0 < (rowHasher a).zeroBlocks := by
      have := isF p2 hl3.2.1.1
      omega
    refine zero_blocks (mA := st3.data) (R := (a.ps, proverStateBytes) :: own1) hp hkf hkS hE hI htb hR2 (N := (rowHasher a).zeroBlocks) (by omega) (fun st4 hpc4 hM4 hrg hb hr4 ↦ ?_) (rowHasher a).zeroBlocks 0 hz (Nat.zero_add _) st3 hl3.2.2
      (Mid.start hM3.kept) (fun _ _ ↦ rfl) ((leaf_reg hl3 rfl).trans hzb) ((leaf_reg hl3 (v := .ptr 0 1176) rfl).trans (ptr8 hA2 1168)) vz hr3
    have kw : ∀ {o v : Nat}, FrWord m0 o v st3.data → clear [(1168, 1368)] o = true → o + 8 ≤ recFrame + 8 + 8 → FrWord m0 o v st4.data := fun hw hc ho ↦ hM4.frame.frWord hw hc ho
    exact rest st4 hpc4 (hM3'.next hM4 (by decide) fun _ h ↦ h) hr4 ((hrg .rbx (by simp [regs3])).trans a3) ((hrg .r13 (by simp [regs3])).trans b3) ((hrg .r15 (by simp [regs3])).trans c3) (kw v2016 (by decide) (by decide))
      (kw v96 (by decide) (by decide)) (kw v128 (by decide) (by decide)) (kw v176 (by decide) (by decide)) hb


end

#guard_axioms local_end
#guard_axioms local_tree

end ProverAsm.Whir.Rec.OpenFirst
