module

public import ProverAsm.Bus.X64.Balance.Steps.FilledBlock

/-!
# `prove_balance`'s groups: the windows' loop

Window `j` done (1985), `filled` the model's group's first `j + 2` blocks: with `n - j` (1076) below 3 the last
window was `j`, `filled` the model's group (to 1958); else window `j + 1` next (to 1993).

- `e1985_1958`: `filled` done (`Q1958`).
- `e1985_1993`: the next window (`Q1993`), the pair at `group[j + 1]`'s slot.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq cmp_ult)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-- `n - j` read from the group's length: below `2^64`. -/
theorem left_lt {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} (hG : GS' bks L g d w i Ln ns p ks cap xs bs tq)
    (j : Nat) : bs.length - j < 2 ^ 64 := by
  obtain ⟨⟨-, -, -, -, hle, h63, -⟩, hb, -⟩ := hG
  have := hb.1
  omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The last window done** (1985 to 1958): `filled` the model's group. -/
theorem e1985_1958 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1985
      (BaseB rt S σ0 m0 a c1985 (Q1985 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1985 l1985_1958 lf = true)
    {st' : MachineState} (hl : lf.Holds (c1985.envAt k g st.data) k st') (h3 : (g 1076).toNat < 3) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1958 (BaseB rt S σ0 m0 a c1958 (Q1958 bks i))
      (gOf (sigmaOf c1985 c1958 lf.S) (c1985.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1958.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrs rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, hL, hG, h12, hF, h62, hj, h13, h76⟩ := hq
  set g' := gOf (sigmaOf c1985 c1958 lf.S) (c1985.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ gsG' ++ [1012, 1260, 1261, 1262], g' q = g q := keepG hσ _ (by decide)
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ L) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  have hlen : bs.length = j + 2 := by
    rw [h76, toNat_ofNat_lt (left_lt hG j)] at h3
    omega
  have hfo : (filledOf bs).take (j + 2) = filledOf bs := List.take_of_length_le (by rw [filledOf_length]; omega)
  exact ⟨(reg0 (L := L) hrs).1, (reg0 (L := L) hrs).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, hL,
    hG.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (hup fun y hy => by rw [hL]; simp [hy]),
    (hkp 1012 (by simp)).trans h12,
    by
      rw [hkp 1261 (by simp), hkp 1260 (by simp), ← hfo]
      exact hF.keep (fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1)
        (hup fun y hy => by rw [hL]; simp [hy]),
    by rw [hkp 1262 (by simp), h62, hlen]⟩

/-- **The next window** (1985 to 1993): the pair at `group[j + 1]`'s slot. -/
theorem e1985_1993 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1985
      (BaseB rt S σ0 m0 a c1985 (Q1985 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1985 l1985_1993 lf = true)
    {st' : MachineState} (hl : lf.Holds (c1985.envAt k g st.data) k st') (h3 : ¬(g 1076).toNat < 3) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1993 (BaseB rt S σ0 m0 a c1993 (Q1993 bks i (j + 1)))
      (gOf (sigmaOf c1985 c1993 lf.S) (c1985.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1993.rs = rsF ++ [(114, 16)] := rfl
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (List.append_nil _).symm hok
    hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, hL, hG, h12, hF, h62, hj, h13, h76⟩ := hq
  set g' := gOf (sigmaOf c1985 c1993 lf.S) (c1985.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ gsG' ++ [1012, 1013, 1260, 1261, 1262], g' q = g q := keepG hσ _ (by decide)
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ L) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  have hl64 := left_lt hG j
  have hlen : j + 2 < bs.length := by
    rw [h76, toNat_ofNat_lt hl64] at h3
    omega
  have g114 : g' 114 = off (g 1020) (8 * (j + 1)) := by rw [hg', hσ]; exact h13
  -- region 7: `group[j + 1]`'s slot and the next, in the group's buffer
  obtain ⟨⟨L2, hL1, -, -, hle, h63, hnwb, -⟩, hb, -⟩ := id hG
  have hxl := hb.1
  have hb0 : (g 1020, 8 * cap) ∈ L := by rw [hL, hL1]; simp
  unfold NoWrap at hnwb
  have t114 : (g' 114).toNat = (g 1020).toNat + 8 * (j + 1) := by rw [g114]; exact off_toNat (by omega)
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 _ _ _ _ h7 h72 hne hb1 hb2 _ =>
      absurd ((only7 rfl h7 hb1).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, hL,
    GS'.keep hG (fun q hq => hkp q (List.mem_append_left _ hq)) (hup fun y hy => by rw [hL]; simp [hy]),
    (hkp 1012 (by simp)).trans h12, ?_, by rw [hkp 1262 (by simp), h62], by omega,
    by rw [g114, hkp 1020 (by simp [gsG'])], by rw [g114, hkp 1013 (by simp), h13], ?_⟩
  · obtain rfl := only7 rfl h7 hb'
    rw [region7 hrs, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨_, hb0, by dsimp only; rw [t114]; omega, by dsimp only; rw [t114]; omega⟩
  · rw [hkp 1261 (by simp), hkp 1260 (by simp)]
    exact hF.keep (fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1)
      (hup fun y hy => by rw [hL]; simp [hy])
  · rw [hg', hσ]
    show BinOp.apply .add .W64 (g 1076) (BitVec.ofNat 64 18446744073709551615) = _
    rw [add_eq, BitVec.add_comm, h76, m1_add (by omega), Nat.sub_sub]

/-- **Window `j` done** (`c1985`): the last, `filled` done; else the next window. -/
theorem step_c1985 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1985
      (BaseB rt S σ0 m0 a c1985 (Q1985 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1958 (BaseB rt S σ0 m0 a c1958 (Q1958 bks i)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1993
        (BaseB rt S σ0 m0 a c1993 (Q1993 bks i (j + 1))) g st (rtRel σ0.own)) st := by
  have hw := w1985_ok
  rw [w1985] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1985 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1985_1958 h hS hA h1 hl
      (by have c := hl.2.1.1; simp only [SBool.eval, cmp_ult, decide_eq_true_eq] at c; exact c))⟩,
     fun st' hl => .done _ ⟨_, .inr (e1985_1993 h hS hA h2 hl
       (by have c := hl.2.1.1; simp only [SBool.eval, cmp_ult, decide_eq_false_iff_not] at c; exact c))⟩,
     trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
