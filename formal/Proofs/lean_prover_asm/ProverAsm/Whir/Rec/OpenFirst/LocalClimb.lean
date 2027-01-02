module

public import ProverAsm.Whir.Rec.OpenFirst.LocalLeaves
import ProverAsm.Whir.Rec.OpenFirst.Groups
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.Kit.Entry
import ProverAsm.Whir.Rec.Kit.Cuts
import all ProverAsm.Whir.Rec.OpenFirst.GroupWalks
import ProverAsm.Heavy

/-!
# The openings of level 0: the levels of the local tree (x86-64)

- `climb_nums`: the places of the levels in the flat buffer.
- `climb_one`, `climb_all`: the loop at directive 3670 hashes each level into the next one, `cut` times, and comes to directive 3693.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Statement.Keccak (HashManySpec hashManyStack)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Merkle (flatStart)
open ProverAsm.Commit.X64.Absorb (LevelAt)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false
set_option maxRecDepth 10000

public section

/-- **The places of the levels** of a tree of `16 g` leaves. -/
theorem climb_nums {n g t : Nat} (hn : n = 16 * g) (hg : 0 < g) (ht : t < 4) :
    n / 2 ^ t = 2 * (n / 2 ^ (t + 1)) ∧ 0 < n / 2 ^ (t + 1) ∧ n / 2 ^ t ≤ n ∧ flatStart n t = 2 * n - 2 * n / 2 ^ t ∧ 2 * n / 2 ^ t ≤ 2 * n ∧ flatStart n (t + 1) = 2 * n - 2 * n / 2 ^ (t + 1) ∧ 2 * n / 2 ^ (t + 1) ≤ 2 * n ∧
      flatStart n t + n / 2 ^ t = flatStart n (t + 1) ∧ flatStart n (t + 1) + n / 2 ^ (t + 1) ≤ 2 * n - 1 := by
  subst hn
  unfold flatStart
  interval_cases t <;> simp only [Nat.shiftRight_eq_div_pow] <;> norm_num <;> omega

/-- An earlier level ends before a later one starts. -/
theorem climb_before {n g l t : Nat} (hn : n = 16 * g) (hl : l ≤ t) (ht : t < 4) : flatStart n l + n / 2 ^ l ≤ flatStart n (t + 1) := by
  subst hn
  unfold flatStart
  interval_cases t <;> interval_cases l <;> simp only [Nat.shiftRight_eq_div_pow] <;> norm_num <;> omega

/-- A level's nodes in a later memory, at `Y`. -/
theorem level_keep {d d' : DataMem} {s : ProverAsm.Model.Merkle.Builder} {j f m : Nat} {X Y : BitVec 64} (h : LevelAt d s j f m X) (hs : ∀ i < 32 * m, d'.get? (Y + BitVec.ofNat 64 i) = d.get? (X + BitVec.ofNat 64 i)) :
    LevelAt d' s j f m Y := fun i hi ↦ by
  obtain ⟨v, h1, h2⟩ := h i hi
  refine ⟨v, h1, fun u hu ↦ ?_⟩
  have h32 : u < 32 := by rwa [show (LeanVM.Protocol.KeccakHash.digestBytes v).length = 32 from NativeProver.Transcript.length_digestBytes v] at hu
  rw [← h2 u hu, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hs (32 * i + u) (by omega)

section
variable [Host] {rt : Runtime} {S Sk : Nat} {σ σ1 σ2 : RtState} {T : Nat} {pool wp' tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mG : MachineData} {own1 : List (BitVec 64 × Nat)} {k : Nat} {qs : List Nat} {lp : BitVec 64} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState} {Q : MachineState → Prop}

/-- A shift right by a small number. -/
theorem nv_shrc {env : Env} {x y : NativeRustcX64.Sym} {m c : Nat} (hx : x.eval env = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) (hy : y.eval env = BitVec.ofNat 64 c) (hc : c < 64) :
    (NativeRustcX64.Sym.bin .shr .W64 x y).eval env = BitVec.ofNat 64 (m / 2 ^ c) := by
  refine Eq.trans ?_ (nv_shr hx hm (n := c) hc)
  show BinOp.apply .shr .W64 (x.eval env) (y.eval env) = BinOp.apply .shr .W64 (x.eval env) (BitVec.ofNat 64 c)
  rw [hy]

set_option maxHeartbeats 1000000 in
/-- **One level**: from the loop's head with `t` levels done to the test after the next one. -/
theorem climb_one (hp : Placed recCode k) (hhm : HashManySpec rt Sk) (hn : hashManyStack Sk + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0) (htb : sc.tbs 0 = tb) {g : Nat} (hg : (leaves a qs).length = 16 * g) (hg0 : 0 < g) (hg1 : g ≤ 1000)
    (hcut : FrWord m0 48 4 mG) {t : Nat} (ht : t < 4)
    (h : ClimbAt rt S σ T pool wp' tb cell sc a m0 mG qs own1 σ2 lines lp t st.data) (hpc : st.pc = Host.addrOf (k + 3670)) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + if t + 1 = 4 then 3693 else 3670) → ClimbAt rt S σ T pool wp' tb cell sc a m0 mG qs own1 σ2 lines lp (t + 1) st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := Nat.le_trans (Nat.le_add_left _ _) hn
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := dom_facts hE
  obtain ⟨n, hnn⟩ : ∃ n, n = (leaves a qs).length := ⟨_, rfl⟩
  have hng : n = 16 * g := hnn.trans hg
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := climb_nums hng hg0 ht
  obtain ⟨c, hc⟩ : ∃ c, c = n / 2 ^ (t + 1) := ⟨_, rfl⟩
  rw [← hc] at c1 c2 c9
  obtain ⟨h1, hfresh, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  rw [← hnn] at h1 hfresh h3 h4 h5 h6 h7
  rw [c1] at h6
  have hR : ∀ b ∈ (a.ps, proverStateBytes) :: (lp, 32 * (2 * n - 1)) :: own1, b = (a.ps, proverStateBytes) ∨ b ∈ (lp, 32 * (2 * n - 1)) :: own1 := fun b hb ↦ List.mem_cons.mp hb
  have hM0 := Mid.start (L := []) (R := (a.ps, proverStateBytes) :: (lp, 32 * (2 * n - 1)) :: own1) h1.kept
  let rs : List (BitVec 64) := [BitVec.ofNat 64 (2 * c), BitVec.ofNat 64 (2 * n), BitVec.ofNat 64 t, lp]
  have hA : Mid8At m0 [] t70l (mg m0 st.data [] rs []) := rfl
  let E0 := t70l.envAt k (mg m0 st.data [] rs []) st.data
  refine mid_walk8 H hAr hM0 hS8 hp x70 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h6, h7, h8, h9, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ hr
    ⟨fun st1 hl1 hr1 ↦ ?_, trivial⟩
  obtain ⟨hM1, -⟩ := mid_leaf8 (f' := recFrame + 8) (o := 0) (lim := [(0, 0, 8)]) H hAr hM0 hS8 hA extra_nil .nil hR hl1 rfl (by omega) rfl rfl ⟨.inl ⟨rfl, by decide⟩, trivial⟩
  have e20 : (NativeRustcX64.Sym.un .trunc .W32 (.var 20)).eval E0 = BitVec.ofNat 64 t := (nv_trunc (a := .var 20) (x := t) rfl).trans (by rw [Nat.mod_eq_of_lt (by omega)])
  have e21 : (NativeRustcX64.Sym.bin .add .W64 (.var 20) (.lit 1)).eval E0 = BitVec.ofNat 64 (t + 1) := nv_add (a := .var 20) (b := .lit 1) rfl rfl
  have v19 : (NativeRustcX64.Sym.var 19).eval E0 = BitVec.ofNat 64 (2 * n) := rfl
  have place : ∀ {y : NativeRustcX64.Sym} {u : Nat}, y.eval E0 = BitVec.ofNat 64 u → u < 64 → 2 * n / 2 ^ u ≤ 2 * n →
      (NativeRustcX64.Sym.bin .add .W64 (.var 21) (.bin .shl .W64 (.bin .sub .W64 (.var 19) (.bin .shr .W64 (.var 19) y)) (.lit 5))).eval E0 = lp + BitVec.ofNat 64 (32 * (2 * n - 2 * n / 2 ^ u)) := fun {y u} hy hu hle ↦
    ProverAsm.Whir.Rec.OpenFirst.pv_add (a := .var 21) (p := lp) (i := 0) (by rw [BitVec.add_zero]; rfl) (nv_shl (nv_sub v19 (nv_shrc v19 (by omega) hy hu) hle) (n := 5) (by decide)) (by omega)
  have hmul : 2 * c / 2 ^ 1 = c := by omega
  have e18 : (NativeRustcX64.Sym.bin .shr .W64 (.var 18) (.lit 1)).eval E0 = BitVec.ofNat 64 c := (nv_shr (a := .var 18) (x := 2 * c) rfl (by omega) (n := 1) (by decide)).trans (by rw [hmul])
  have b1 : ((lp, 32 * (2 * n - 1)) : BitVec 64 × Nat) ∈ (lp, 32 * (2 * n - 1)) :: own1 := List.mem_cons_self
  refine many_call hE hI htb hM1.kept hhm hn hl1.2.2.1 hr1 b1 (o := 32 * flatStart n t) (o' := 32 * flatStart n (t + 1)) (cnt := c) ((leaf_reg hl1 rfl).trans (by rw [c4]; exact place e20 (by omega) c5))
    (by rw [leaf_reg hl1 rfl, nv_shl (a := .var 18) (x := 2 * c) rfl (n := 5) (by decide), toNat64 (by omega)]; omega) (by rw [leaf_reg hl1 (v := .lit 64) rfl]; rfl) (leaf_reg hl1 (v := .label ProverAsm.Contract.Commit.Merkle.zeroStateTable.1) rfl)
    ((leaf_reg hl1 rfl).trans (by rw [c6]; exact place e21 (by omega) c7)) (by rw [leaf_reg hl1 rfl, nv_shl e18 (n := 5) (by decide), toNat64 (by omega)]; omega) c2 (by omega) (by show _ ≤ 32 * _; omega) (by omega)
    fun st2 hpc2 hk2 hf2 hx2 hsv2 hd2 hr2 ↦ ?_
  have hret1 : retOf st1.data = Host.addrOf (k + 3691) := hl1.2.2.2
  rw [hret1] at hpc2
  have hlw : lp.toNat + 32 * (2 * n - 1) ≤ 2 ^ 64 := (hM1.kept.la.2.2 _ (hM1.kept.own.live _ b1)).2.1
  have hnw : NoWrap (lp + BitVec.ofNat 64 (32 * flatStart n (t + 1))) (32 * c) := (part_ok hM1.kept b1 (o := 32 * flatStart n (t + 1)) (n := 32 * c) (by show _ ≤ 32 * _; omega) (by omega)).2.1
  have en : (lp + BitVec.ofNat 64 (32 * flatStart n (t + 1))).toNat = lp.toNat + 32 * flatStart n (t + 1) := toNat_add_ofNat _ _ (by omega)
  -- What the call wrote is in the new block alone.
  have hlp : ∀ b ∈ (a.ps, proverStateBytes) :: own1, ∀ q, InRange b.1 b.2 q → ¬ InRange (lp + BitVec.ofNat 64 (32 * flatStart n (t + 1))) (32 * c) q := fun b hb q hq hx ↦ by
    have hx' : InRange lp (32 * (2 * n - 1)) q := (inRange_iff (show NoWrap lp _ from hlw)).mpr (by rw [inRange_iff hnw, en] at hx; omega)
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hM1.kept.own_ps H b1 hx' hq
    · exact hfresh (live_eq hM1.kept.la (hM1.kept.own.live _ b1) (hM1.kept.own.live _ (List.mem_cons_of_mem _ hb)) hx' hq ▸ hb)
  have hM2 : Mid rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines ((lp, 32 * (2 * n - 1)) :: own1) st1.data [] ((a.ps, proverStateBytes) :: own1) recFrame st2.data :=
    ⟨⟨hk2, hf2, fun b hb q hq ↦ hx2 b ((List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)) q hq (hlp b hb q hq)⟩, hsv2 .r14 rfl⟩
  have hsub : ∀ b ∈ (a.ps, proverStateBytes) :: own1, b ∈ (a.ps, proverStateBytes) :: (lp, 32 * (2 * n - 1)) :: own1 := fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
  have hM02 := (h1.next hM1 (by decide) hsub).next hM2 (by decide) fun _ h ↦ h
  have same1 : ∀ i < 32 * (2 * n - 1), st1.data.dmem.get? (lp + BitVec.ofNat 64 i) = st.data.dmem.get? (lp + BitVec.ofNat 64 i) := fun i hi ↦ hM1.same _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (inRange_lt' hi)
  have addr : ∀ x i, lp + BitVec.ofNat 64 x + BitVec.ofNat 64 i = lp + BitVec.ofNat 64 (x + i) := fun x i ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have lev2 : ∀ l ≤ t + 1, LevelAt st2.data.dmem (localSt a qs l) l 0 (n / 2 ^ l) (lp + BitVec.ofNat 64 (32 * flatStart n l)) := fun l hl ↦ by
    by_cases he : l = t + 1
    · subst he
      have hlt : LevelAt st1.data.dmem (localSt a qs t) t 0 (n / 2 ^ t) (lp + BitVec.ofNat 64 (32 * flatStart n t)) := level_keep (h3 t (Nat.le_refl _)) fun i hi ↦ by
        rw [addr]
        exact same1 _ (by omega)
      have e64 : 64 * c = 32 * (n / 2 ^ t) := by omega
      have ec : n / 2 ^ t / 2 = c := by omega
      rw [e64] at hd2
      have := next_level (a := a) (qs := qs) (t := t) (d := st1.data.dmem) (d' := st2.data.dmem) d4 d5 (by rw [← hnn]; exact hlt) (by rw [← hnn]; omega) (by rw [← hnn, ec]; exact hd2)
      rwa [← hnn] at this
    · have hl' : l ≤ t := by omega
      have hb := climb_before hng hl' ht
      refine level_keep (h3 l hl') fun i hi ↦ ?_
      rw [addr]
      have hi' : 32 * flatStart n l + i < 32 * (2 * n - 1) := by omega
      refine (hx2 _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (inRange_lt' hi') fun hx ↦ ?_).trans (same1 _ hi')
      rw [inRange_iff hnw, en, toNat_add_ofNat lp (32 * flatStart n l + i) (by omega)] at hx
      omega
  have r122 : reg st2.data .r12 = BitVec.ofNat 64 (t + 1) := (hsv2 .r12 rfl).trans ((leaf_reg hl1 rfl).trans e21)
  have hM20 := Mid.start (L := []) (R := (a.ps, proverStateBytes) :: (lp, 32 * (2 * n - 1)) :: own1) hM2.kept
  have hA2 : Mid8At m0 [] t91 (mg m0 st2.data [] [0, 0, BitVec.ofNat 64 (t + 1)] []) := rfl
  have w48 : FrWord m0 48 4 st2.data := hM02.frame.frWord hcut (by decide) (by decide)
  have q := nv_not (nv_eq (E := t91.envAt k (mg m0 st2.data [] [0, 0, BitVec.ofNat 64 (t + 1)] []) st2.data) (b := .var 20) (y := t + 1) (gvw w48) rfl (by decide) (by omega))
  refine mid_walk8 H hAr hM20 hS8 hp x91 hA2 extra_nil .nil hpc2 (us := [48]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨r122, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr2
    ⟨fun st3 hl3 hr3 ↦ ?_, fun st3 hl3 hr3 ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hM3, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr hM20 hS8 hA2 extra_nil .nil hR hl3 rfl (by omega) rfl rfl trivial
    have f13 := (hM1.frame.trans hf2).trans hM3.frame
    have hC : ClimbAt rt S σ T pool wp' tb cell sc a m0 mG qs own1 σ2 lines lp (t + 1) st3.data := by
      constructor
      · rw [← hnn]
        exact hM02.next hM3 (by decide) hsub
      · rw [← hnn]
        exact hfresh
      · rw [← hnn]
        intro l hl
        refine level_keep (lev2 l hl) fun i hi ↦ ?_
        rw [addr]
        refine hM3.same _ (List.mem_cons_of_mem _ List.mem_cons_self) _ (inRange_lt' ?_)
        rcases Nat.lt_or_ge l (t + 1) with h | h
        · have := climb_before hng (show l ≤ t by omega) ht
          show _ < 32 * _
          omega
        · obtain rfl : l = t + 1 := by omega
          show _ < 32 * _
          omega
      · rw [← hnn]
        exact f13.frWord h4 (by decide) (by decide)
      · rw [← hnn]
        exact f13.frWord h5 (by decide) (by decide)
      · rw [← hnn, ← hc]
        exact (leaf_reg hl3 (v := .reg .rbp) rfl).trans ((hsv2 .rbp rfl).trans ((leaf_reg hl1 rfl).trans e18))
      · rw [← hnn]
        exact (leaf_reg hl3 (v := .reg .r15) rfl).trans ((hsv2 .r15 rfl).trans (leaf_reg hl1 (v := .var 19) rfl))
      · exact leaf_reg hl3 (v := .var 20) rfl
      · exact (leaf_reg hl3 (v := .reg .rbx) rfl).trans ((hsv2 .rbx rfl).trans (leaf_reg hl1 (v := .var 21) rfl))
      · exact (leaf_reg hl3 (v := .reg .r13) rfl).trans ((hsv2 .r13 rfl).trans ((leaf_reg hl1 (v := .reg .r13) rfl).trans h10))
  · have ht4 := isT q hl3.2.1.1
    exact cont st3 (by rw [ite_eq_right fun h ↦ ht4 h.symm]; exact hl3.2.2) hC hr3
  · have ht4 := isF q hl3.2.1.1
    exact cont st3 (by rw [ite_eq_left (Classical.not_not.mp ht4).symm]; exact hl3.2.2) hC hr3

/-- **All levels**: from the first turn of the loop to directive 3693. -/
theorem climb_all (hp : Placed recCode k) (hhm : HashManySpec rt Sk) (hn : hashManyStack Sk + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0) (htb : sc.tbs 0 = tb) {g : Nat} (hg : (leaves a qs).length = 16 * g) (hg0 : 0 < g) (hg1 : g ≤ 1000)
    (hcut : FrWord m0 48 4 mG) (cont : ∀ st', st'.pc = Host.addrOf (k + 3693) → ClimbAt rt S σ T pool wp' tb cell sc a m0 mG qs own1 σ2 lines lp 4 st'.data → Reaches s0 st' → Eventually (step1 Host.exe) Q st') :
    ∀ (c t : Nat) (_ : t + c = 4) (_ : 0 < c) (st : MachineState), ClimbAt rt S σ T pool wp' tb cell sc a m0 mG qs own1 σ2 lines lp t st.data → st.pc = Host.addrOf (k + 3670) → Reaches s0 st → Eventually (step1 Host.exe) Q st := by
  intro c
  induction c with
  | zero => intro t _ h; omega
  | succ c ih =>
    intro t htc _ st h hpc hr
    refine climb_one hp hhm hn hE hI htb hg hg0 hg1 hcut (by omega) h hpc hr fun st' hpc' h' hr' ↦ ?_
    by_cases h4 : t + 1 = 4
    · rw [ite_eq_left h4] at hpc'
      rw [h4] at h'
      exact cont st' hpc' h' hr'
    · rw [ite_eq_right h4] at hpc'
      exact ih (t + 1) (by omega) (by omega) st' h' hpc' hr'

end

end

#guard_axioms climb_all

end ProverAsm.Whir.Rec.OpenFirst
