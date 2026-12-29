module

public import ProverAsm.Bus.X64.Balance.Steps.DeltaWalk

/-!
# `prove_balance`'s groups: window `j`'s block pushed onto `filled`

With window `j`'s delta built (2168), the code pushes `filled`'s next block, the model's `nextOf bs j`: the delta,
when it has fewer terms than `group[j + 1]` (2169 to 1971, through `grow_one` at 2185 when `filled` is full), else a
clone of `group[j + 1]`. `group[j + 1]` is region 7 (and 8) at 2169, `group[j]` region 9.

- `e2168_2169`: the pair's blocks as regions 7 to 9 (`Q2169`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term)
open ProverAsm.Contract.Sort (ElemsAt)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-! ## The model -/

/-- **Window `j`'s delta**: `group[j]`'s delta onto `group[j + 1]`. -/
abbrev deltaOf (bs : List LeafBlock) (j : Nat) : LeafBlock := (bs.getD j default).delta (bs.getD (j + 1) default)

/-- **`filled`'s block of window `j`**: the delta, when it has fewer terms than `group[j + 1]`, else `group[j + 1]`. -/
def nextOf (bs : List LeafBlock) (j : Nat) : LeafBlock :=
  if (deltaOf bs j).terms.size < (bs.getD (j + 1) default).terms.size then deltaOf bs j else bs.getD (j + 1) default

/-- `filled`'s block `j + 1` is window `j`'s. -/
theorem filledOf_getElem? {bs : List LeafBlock} {j : Nat} (hj : j + 1 < bs.length) :
    (filledOf bs)[j + 1]? = some (nextOf bs j) := by
  obtain ⟨b, bs', rfl⟩ : ∃ b bs', bs = b :: bs' := ⟨bs.head (by rintro rfl; simp at hj), bs.tail, by simp⟩
  have hj' : j < bs'.length := by simpa using hj
  have hz : j < ((b :: bs').zip bs').length := by simp; omega
  have hb : j < (b :: bs').length := by simp; omega
  simp only [filledOf, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hz, List.getElem_zip,
    Option.map_some, nextOf, deltaOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb,
    List.getElem?_eq_getElem hj', Option.getD_some]

/-- `filled` past window `j`: the blocks before and window `j`'s. -/
theorem filledOf_take_succ {bs : List LeafBlock} {j : Nat} (hj : j + 1 < bs.length) :
    (filledOf bs).take (j + 2) = (filledOf bs).take (j + 1) ++ [nextOf bs j] := by
  rw [List.take_add_one, filledOf_getElem? hj]
  rfl

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-! ## The pair's blocks -/

/-- **The pair's blocks** (2169): window `j`'s context (`WinC`), its delta's terms (`DeltaT`: buffer in RBX (31),
capacity in R12 (32), their count in R13 (33)); `group[j + 1]` regions 7 and 8 (ghosts 121, 122), `group[j]` region 9
(1029); `group[j + 1]`'s slot at `104(%rsp)` (1013). -/
def Q2169 (bks : List LeafBlock) (i j : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Ld Lf L1, L = Ld ++ Lf ++ L1 ∧ WinC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j ∧
    DeltaT Ld d.dmem (g 31) (g 32).toNat (deltaOf bs j).terms ∧
    g 33 = BitVec.ofNat 64 (deltaOf bs j).terms.size ∧ g 121 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧
    g 122 = g 121 ∧ g 1013 = off (g 1020) (8 * (j + 1))

omit [Host] in
/-- Regions 7 to 9 of a cut with `rsF` then three regions. -/
theorem region789 {B : Cut2} {j7 n7 j8 n8 j9 n9 : Nat} (hrs : B.rs = rsF ++ [(j7, n7), (j8, n8), (j9, n9)])
    (g : Nat → BitVec 64) {r : Nat} {b : BitVec 64} {n : Nat} (h7 : 7 ≤ r) (hb : (B.regions g)[r]? = some (b, n)) :
    (r = 7 ∧ b = g j7 ∧ n = n7) ∨ (r = 8 ∧ b = g j8 ∧ n = n8) ∨ (r = 9 ∧ b = g j9 ∧ n = n9) := by
  rw [Cut.regions_get, hrs, rsF_eq] at hb
  match r, h7 with
  | 7, _ => simp_all
  | 8, _ => simp_all
  | 9, _ => simp_all
  | r + 10, _ => simp at hb

omit [Host] in
/-- The ghosts `l2168_2169` keeps. -/
theorem keep2168 : ((winCG ++ [31, 1013, 1020]).all fun q =>
    !(([(122, .var 32), (121, .load 7 0 8), (32, .var 33), (33, .var 34)] : List (Nat × Sym)).map
      Prod.fst).contains q) = true := by
  decide

/-- **Window `j`'s delta done** (2168 to 2169): `group[j + 1]` regions 7 and 8, `group[j]` region 9. -/
theorem e2168_2169 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2168
      (BaseB rt S σ0 m0 a c2168 (Q2168 bks i j)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2168 (.edge c2169 7 (some [(122, .var 32), (121, .load 7 0 8), (32, .var 33),
      (33, .var 34)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c2168.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2169 (BaseB rt S σ0 m0 a c2169 (Q2169 bks i j))
      (gOf (sigmaOf c2168 c2169 lf.S) (c2168.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c2168.rs = rsF ++ [(120, 8)] := rfl
  have hrs : c2169.rs = rsF ++ [(121, 88), (122, 88), (1029, 88)] := rfl
  refine edge_step h hS hA hrsA rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hW, hD, h34, h32, h120, h13⟩ := hq
  subst hL
  set g' := gOf (sigmaOf c2168 c2169 lf.S) (c2168.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ winCG ++ [31, 1013, 1020], g' q = g q := keepG hσ _ keep2168
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x hx).2.1.2.1
  have hb := hW.1.2.1
  have hj := hW.2.2.2.2.1
  have h29 := hW.2.2.2.2.2.2
  have hel : ElemsAt UsizeAt 8 st.data.dmem (g 1020) xs := by obtain ⟨-, -, -, -, -, -, -, he⟩ := hW.1.1; exact he
  have hxl : bs.length = xs.length := hb.1
  have l0 : (c2168.envAt k g st.data).load 7 0 8 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by
    refine load_usize ?_
    rw [Env.base_eq (region7 hrsA g), h120, off, BitVec.add_zero, getD_lt 0 (by omega)]
    exact hel (j + 1) (by omega)
  have g121 : g' 121 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by rw [hg', hσ]; exact l0
  have g122 : g' 122 = g' 121 := by rw [g121, hg', hσ]; exact h32
  have g1029 : g' 1029 = BitVec.ofNat 64 (xs.getD j 0) := (hkp 1029 (by simp [winCG])).trans h29
  obtain ⟨-, hin0, -, -, -⟩ := hb.2 j (by omega)
  obtain ⟨-, hin1, -, -, -⟩ := hb.2 (j + 1) (by omega)
  have hup : ∀ x ∈ L1, x ∈ Ld ++ Lf ++ L1 := fun x hx => by simp [hx]
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 b n b2 n2 h7 h72 hne hb1 hb2 hro => ?_, fun q hq => ?_,
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl,
    hW.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx]))
      (fun q hq => hk q (inBlk3 (.inr (.inr hq)))) (fun q hq => hk q (inBlk3 (.inr (.inl hq)))),
    ?_, by rw [hg', hσ]; exact h34, g121, g122,
    by rw [hkp 1013 (by simp), hkp 1020 (by simp), h13, h120]⟩
  · rcases region789 hrs g' h7 hb' with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g121]
      obtain ⟨x, hx, h1, h2⟩ := hin1
      exact ⟨x, hup x hx, h1, h2⟩
    · rw [g122, g121]
      obtain ⟨x, hx, h1, h2⟩ := hin1
      exact ⟨x, hup x hx, h1, h2⟩
    · rw [g1029]
      obtain ⟨x, hx, h1, h2⟩ := hin0
      exact ⟨x, hup x hx, h1, h2⟩
  · exfalso
    rcases region789 hrs g' h7 hb1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      rcases region789 hrs g' h72 hb2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [c2169, roF] at hro
  · rw [show c2169.aliases = [(.var 1029, 9, 0)] from rfl, List.mem_singleton] at hq
    subst hq
    show g' 1029 = _
    rw [Env.base_eq (show (c2169.envAt k g' st'.data).regions[9]? = some (g' 1029, 88) by
      show (c2169.regions g')[9]? = _
      rw [Cut.regions_get, hrs, rsF_eq]
      rfl)]
    exact (BitVec.add_zero _).symm
  · rw [hkp 31 (by simp), show g' 32 = g 33 by rw [hg', hσ]; rfl]
    exact hD.keep (fun x hx => hnw x (by simp [hx])) fun q hq => hk q (inBlk3 (.inl hq))

/-- **Window `j`'s delta done** (`c2168`). -/
theorem step_c2168 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2168
      (BaseB rt S σ0 m0 a c2168 (Q2168 bks i j)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2169
        (BaseB rt S σ0 m0 a c2169 (Q2169 bks i j)) g st (rtRel σ0.own)) st := by
  have hw := w2168_ok
  rw [w2168] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2168 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2168_2169 h hS hA h1 hl⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
