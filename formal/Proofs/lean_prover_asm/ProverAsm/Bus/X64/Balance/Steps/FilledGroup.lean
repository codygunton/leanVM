module

public import ProverAsm.Bus.X64.Balance.Steps.FilledLoop
public import ProverAsm.Bus.X64.Balance.Steps.Free

/-!
# `prove_balance`'s groups: shape `i`'s group done

`filled` done (1958), the model's group of shape `i`, the code frees the group's `Vec<&LeafBlock>`'s buffer (1969,
`free_stepB`) and moves `filled` into the groups' buffer, its slot `i` (1798 to 1803): then shape `i + 1`'s group
next (1817), its first block's `malloc(88)` with no blocks (3965), or past the last shape the tasks (2280).

- `e1958_1969`, `e1969_1970`, `e1970_1798`: the group's `Vec<&LeafBlock>` freed (`Q1798`).
- `e1798_1803`: the groups' slot `i` (region 7).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq envAt_vars)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-- **Shape `i`'s group freed, then into the groups' buffer** (1798, also 1970): the groups' context (`GCtx`) of
the blocks `L0`; `filled` (capacity, buffer, length at `272(%rsp)`, ghosts 1034 to 1036) the model's group of the
blocks `bs`, at least one, in the blocks `Lf`. -/
def Q1798 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks bs Lf L0, L = Lf ++ L0 ∧ GCtx bks L0 g d w i Ln ns p ks ∧
    FilledIn Lf d.dmem (g 1035) (g 1034).toNat (filledOf bs) ∧ g 1036 = BitVec.ofNat 64 bs.length ∧ 0 < bs.length ∧
    GLink bks L0 d.dmem (Ln ++ [(g 1006, 24 * w)]) ns p ks i bs

/-- **The group's `Vec<&LeafBlock>`'s buffer freed** (1970): as at 1798. -/
def Q1970 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := (Q1798 bks i)

/-- **`free` of the group's `Vec<&LeafBlock>`'s buffer** (1969): as at 1798, the buffer (RDI, ghost 31) of capacity
`96(%rsp)` (1012) one more block, after `Lf`. -/
def Q1969 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks bs Lf L0, L = Lf ++ (g 31, 8 * (g 1012).toNat) :: L0 ∧ GCtx bks L0 g d w i Ln ns p ks ∧
    FilledIn Lf d.dmem (g 1035) (g 1034).toNat (filledOf bs) ∧ g 1036 = BitVec.ofNat 64 bs.length ∧
    0 < bs.length ∧ (g 31, 8 * (g 1012).toNat) ∉ Lf ∧ GLink bks L0 d.dmem (Ln ++ [(g 1006, 24 * w)]) ns p ks i bs

/-- **The groups' slot `i`** (1803): as at 1798; `filled`'s length in RCX (31), `i` in RDX (32), region 7 (ghost
107) the groups' buffer's slot `i`, at its buffer (40) plus `24 i` (41 times 8). -/
def Q1803 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks bs Lf L0, L = Lf ++ L0 ∧ GCtx bks L0 g d w i Ln ns p ks ∧
    FilledIn Lf d.dmem (g 1035) (g 1034).toNat (filledOf bs) ∧ g 31 = BitVec.ofNat 64 bs.length ∧
    0 < bs.length ∧ g 32 = BitVec.ofNat 64 i ∧ g 40 = g 1006 ∧ g 41 = BitVec.ofNat 64 (3 * i) ∧
    g 107 = off (g 1006) (24 * i) ∧ GLink bks L0 d.dmem (Ln ++ [(g 1006, 24 * w)]) ns p ks i bs

/-- **The model's groups, one more**: shape `i`'s group is `filled` of its blocks sorted by offset. -/
theorem groupsOf_succ (bks : List LeafBlock) {ks : List (Nat × Nat)} {i : Nat} (hi : i < (shapesOf ks).length) :
    groupsOf bks ks (i + 1) = groupsOf bks ks i ++ [filledOf (sortedOf bks ((shapesOf ks).getD i (0, 0)))] := by
  unfold groupsOf
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append, List.map_singleton,
    group_eq, getD_lt (0, 0) hi]
  rfl

/-- The ghosts the groups' context and `filled` read. -/
def doneG : List Nat := gctxG ++ [1034, 1035, 1036]

/-- `filled`'s blocks among more blocks. -/
theorem FilledIn.mono {Lf Lf' : List (BitVec 64 × Nat)} {d : DataMem} {fp : BitVec 64} {fcap : Nat}
    {fs : List LeafBlock} (h : FilledIn Lf d fp fcap fs) (hs : ∀ x ∈ Lf, x ∈ Lf') : FilledIn Lf' d fp fcap fs :=
  ⟨hs _ h.1, h.2.1, fun j hj => by
    obtain ⟨tp, tc, h1, h2, h3, h4⟩ := h.2.2 j hj
    exact ⟨tp, tc, h1, h2, h3, h4.imp_right fun h => ⟨hs _ h.1, h.2⟩⟩⟩

/-- The shapes past the blocks `Lg`: their blocks `T`. -/
theorem ShapesP.tail {L Lg : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w : Nat}
    {p : BitVec 64} {ks : List (Nat × Nat)} (h : ShapesP bks L Lg g d w p ks) :
    ∃ T, L = Lg ++ T ∧ ShapesP bks T [] g d w p ks := by
  obtain ⟨L0, cap, hL, hr⟩ := h
  exact ⟨_, hL, L0, cap, rfl, hr⟩

/-- The shapes of the blocks `T` past more blocks `Lg`. -/
theorem ShapesP.of_tail {L Lg T : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w : Nat}
    {p : BitVec 64} {ks : List (Nat × Nat)} (hL : L = Lg ++ T) (h : ShapesP bks T [] g d w p ks) :
    ShapesP bks L Lg g d w p ks := by
  obtain ⟨L0, cap, hT, hr⟩ := h
  exact ⟨L0, cap, by rw [hL, hT]; rfl, hr⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **`filled` done, the group's `Vec<&LeafBlock>` to free** (1958 to 1969): `filled` into `272(%rsp)`. -/
theorem e1958_1969 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1958 (BaseB rt S σ0 m0 a c1958 (Q1958 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1958 l1958_1969 lf = true)
    {st' : MachineState} (hl : lf.Holds (c1958.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1969 (BaseB rt S σ0 m0 a c1969 (Q1969 bks i))
      (gOf (sigmaOf c1958 c1969 lf.S) (c1958.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1969.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrs rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, hL, ⟨⟨L0, hL1, hC, hx0, hle, h63, -⟩, hb,
    T, hLT, hlb, hns, hbs⟩, h12, hF, h62⟩ := hq
  have hLT0 : L0 = Ln ++ [(g 1006, 24 * w)] ++ T := by
    rw [hL1] at hLT
    simpa using hLT
  set g' := gOf (sigmaOf c1958 c1969 lf.S) (c1958.envAt k g st.data) with hg'
  have hkp : ∀ q ∈ gctxG ++ [1012, 1260, 1261, 1262], g' q = g q := keepG hσ _ (by decide)
  have e12 : (g' 1012).toNat = cap := by rw [hkp 1012 (by simp), h12, toNat_ofNat_lt (by omega)]
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ L) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  have g31 : g' 31 = g 1020 := by rw [hg', hσ]; rfl
  have hpr := hs'.2.2.1.1
  rw [hL, hL1, List.pairwise_append] at hpr
  refine ⟨(reg0 (L := L) hrs).1, (reg0 (L := L) hrs).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, bs, Lf, L0, by rw [hL, hL1, g31, e12],
    hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (hup fun y hy => by rw [hL, hL1]; simp [hy]),
    by
      rw [show g' 1035 = g 1261 by rw [hg', hσ]; rfl, show g' 1034 = g 1260 by rw [hg', hσ]; rfl]
      exact hF.keep (fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1)
        (hup fun y hy => by rw [hL]; simp [hy]),
    by rw [show g' 1036 = g 1262 by rw [hg', hσ]; rfl]; exact h62, by rw [hb.1]; exact hx0, fun hm => ?_,
    T, by rw [hkp 1006 (by simp [gctxG])]; exact hLT0,
    hlb.keep (hup fun y hy => by rw [hL, hL1, hLT0]; simp [hy]), hns, hbs⟩
  have hap := hpr.2.2 _ hm _ List.mem_cons_self
  rw [g31, e12] at hm hap
  unfold Apart at hap
  dsimp only at hap
  omega

/-- **`free` of the group's `Vec<&LeafBlock>`'s buffer** (1969 to 1970). -/
theorem e1969_1970 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1969 (BaseB rt S σ0 m0 a c1969 (Q1969 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1969 l1969_1970 lf = true) {st1 : MachineState}
    (hl : lf.Holds (c1969.envAt k g st.data) k st1) (hstop : lf.stop = .call "free" 1970) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1970
      (BaseB rt S σ0 m0 a c1970 (Q1970 bks i)) g' st2 (rtRel σ0.own)) st1 := by
  have hσ := leafOk_call_sigma rfl hok
  refine free_stepB (x := (g 31, 8 * (g 1012).toNat)) h hSr hfree hA (List.append_nil _).symm rfl hok hl hstop rfl rfl
      rfl
    rfl (List.append_nil _).symm (List.append_nil _).symm rfl (fun σ L hq => ?_)
    (hl.1.regs .rdi _ (leafOk_call_arg hok List.mem_cons_self)) ?_
  · obtain ⟨w, Ln, ns, p, ks, bs, Lf, L0, hL, -⟩ := hq
    rw [hL]
    simp
  intro st2 σ σ' L hq hs2 hkeep
  obtain ⟨w, Ln, ns, p, ks, bs, Lf, L0, hL, hC, hF, h36, hpos, hnm, hlk⟩ := hq
  have he : L.erase (g 31, 8 * (g 1012).toNat) = Lf ++ L0 := by
    rw [hL, List.erase_append_right _ hnm, List.erase_cons_head]
  rw [he] at hs2 hkeep ⊢
  simp only [CallB.ghosts]
  rw [hσ]
  have hg : ∀ q, gC [] [] [] (c1969.envAt k g st.data) st2.data q = g q := fun _ => rfl
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ Lf ++ L0) → ∀ q, InBlk Y q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hkeep q (inBlk_sub hs hq)
  exact ⟨w, Ln, ns, p, ks, bs, Lf, L0, rfl, hC.keep (fun q _ => hg q) (hup fun y hy => by simp [hy]),
    by
      rw [hg 1035, hg 1034]
      exact hF.keep (fun x hx => (hs2.2.2.1.2 x (by simp [hx])).2.1.2.1) (hup fun y hy => by simp [hy]),
    by rw [hg 1036]; exact h36, hpos, by rw [hg 1006]; exact hlk.keep (hup fun y hy => by simp [hy])⟩

/-- **The group's buffer freed** (1970 to 1798). -/
theorem e1970_1798 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1970 (BaseB rt S σ0 m0 a c1970 (Q1970 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1970 l1970_1798 lf = true)
    {st' : MachineState} (hl : lf.Holds (c1970.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1798 (BaseB rt S σ0 m0 a c1798 (Q1798 bks i))
      (gOf (sigmaOf c1970 c1798 lf.S) (c1970.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1798.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrs rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, bs, Lf, L0, hL, hC, hF, h36, hpos, hlk⟩ := hq
  have hkp : ∀ q ∈ doneG, gOf (sigmaOf c1970 c1798 lf.S) (c1970.envAt k g st.data) q = g q := keepG hσ _ (by decide)
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ L) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  exact ⟨(reg0 (L := L) hrs).1, (reg0 (L := L) hrs).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, bs, Lf, L0, hL,
    hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (hup fun y hy => by rw [hL]; simp [hy]),
    by
      rw [hkp 1035 (by simp [doneG]), hkp 1034 (by simp [doneG])]
      exact hF.keep (fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1)
        (hup fun y hy => by rw [hL]; simp [hy]),
    by rw [hkp 1036 (by simp [doneG])]; exact h36, hpos,
    by rw [hkp 1006 (by simp [doneG, gctxG])]; exact hlk.keep (hup fun y hy => by rw [hL]; simp [hy])⟩

/-- **The groups' slot `i`** (1798 to 1803): region 7 at the groups' buffer plus `24 i`. -/
theorem e1798_1803 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1798 (BaseB rt S σ0 m0 a c1798 (Q1798 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1798 l1798_1803 lf = true)
    {st' : MachineState} (hl : lf.Holds (c1798.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1803 (BaseB rt S σ0 m0 a c1803 (Q1803 bks i))
      (gOf (sigmaOf c1798 c1803 lf.S) (c1798.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1803.rs = rsF ++ [(107, 24)] := rfl
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs (by decide) (by decide) (List.append_nil _).symm hok
    hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, bs, Lf, L0, hL, hC, hF, h36, hpos, hlk⟩ := hq
  set env := c1798.envAt k g st.data with henv
  set g' := gOf (sigmaOf c1798 c1803 lf.S) env with hg'
  have hkp : ∀ q ∈ doneG, g' q = g q := keepG hσ _ (by decide)
  have hup : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ L) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q hq => hk q (inBlk_sub hs hq)
  have hC' := hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (hup fun y hy => by rw [hL]; simp [hy])
  have hlk' := hlk.keep (d' := st'.data.dmem) (hup fun y hy => by rw [hL]; simp [hy])
  rw [← hkp 1006 (by simp [doneG, gctxG])] at hlk'
  obtain ⟨hsh, hi, hn, -, hnwb, -, -, -, h18, -⟩ := hC
  obtain ⟨T, hT, hshT⟩ := hsh.tail
  obtain ⟨L00, cap, -, -, h63, hw0, -⟩ := hshT
  have hgb : (g 1006, 24 * w) ∈ L := by rw [hL, hT]; simp
  unfold NoWrap at hnwb
  have hi64 : 3 * i < 2 ^ 64 := by omega
  have g41 : g' 41 = BitVec.ofNat 64 (3 * i) := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (g 1018) (BinOp.apply .mul .W64 (g 1018) (BitVec.ofNat 64 2)) = _
    rw [add_eq, mul_eq, h18, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    omega
  have g40 : g' 40 = g 1006 := by rw [hg', hσ]; rfl
  have g107 : g' 107 = g' 40 + g' 41 * BitVec.ofNat 64 8 := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (g 1006) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 1018)
      (BinOp.apply .mul .W64 (g 1018) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    rw [add_eq, mul_eq]
    rfl
  have o107 : g' 107 = off (g 1006) (24 * i) := by
    rw [g107, g40, g41, off, ← BitVec.ofNat_mul]
    congr 2
    omega
  have t107 : (g' 107).toNat = (g 1006).toNat + 24 * i := by rw [o107]; exact off_toNat (by omega)
  have hin : InL L (g' 107) 24 := ⟨_, hgb, by dsimp only; omega, by dsimp only; omega⟩
  refine ⟨(reg1 hrs hin).1, (reg1 hrs hin).2, fun q hq => ?_, (fun _ hq => by cases hq),
    w, Ln, ns, p, ks, bs, Lf, L0, hL, hC',
    by
      rw [hkp 1035 (by simp [doneG]), hkp 1034 (by simp [doneG])]
      exact hF.keep (fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1)
        (hup fun y hy => by rw [hL]; simp [hy]),
    by rw [show g' 31 = g 1036 by rw [hg', hσ]; rfl]; exact h36, hpos,
    by rw [show g' 32 = g 1018 by rw [hg', hσ]; rfl]; exact h18, by rw [g40, hkp 1006 (by simp [doneG, gctxG])], g41,
    by rw [o107, hkp 1006 (by simp [doneG, gctxG])], hlk'⟩
  rw [show c1803.aliases = [(mkAdd64 (.var 40) (mkBin .mul .W64 (.var 41) (.lit 8)), 7, 0)] from rfl,
    List.mem_singleton] at hq
  subst hq
  simp only [Sym.eval_mkAdd64, Sym.eval_mkBin, Sym.eval, mul_eq]
  rw [Env.base_eq (region7 hrs g'), g107]
  exact (BitVec.add_zero _).symm

/-- **Shape `i`'s group into the groups' buffer, shape `i + 1` next** (1803 to 1817): the groups' context past
`i + 1` groups (`GroupsIn`, `filled`'s blocks among the groups'), shape `i + 1`'s pair read. -/
theorem e1803_1817 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1803 (BaseB rt S σ0 m0 a c1803 (Q1803 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1803 l1803_1817 lf = true)
    {st' : MachineState} (hl : lf.Holds (c1803.envAt k g st.data) k st')
    (hne : BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1) ≠ g 1014) (h83 : g 1083 ≠ 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1817 (BaseB rt S σ0 m0 a c1817 (Q1817 bks (i + 1)))
      (gOf (sigmaOf c1803 c1817 lf.S) (c1803.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hws := leafOk_edge_ws hok
  have hrsA : c1803.rs = rsF ++ [(107, 24)] := rfl
  have hrs : c1817.rs = rsF ++ [(108, 16)] := rfl
  refine edge_step h hS hA hrsA rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  obtain ⟨w, Ln, ns, p, ks, bs, Lf, L0, hL, hC, hF, h31, hpos, h32, -, -, h107, T0, hLT0, hlb, hns,
    hbs⟩ := hq
  obtain ⟨hsh, hi, hn, hgi, hnwb, h8, h43, h42, h18, -⟩ := hC
  obtain ⟨T, hT, hshT⟩ := hsh.tail
  obtain ⟨L00, cap, hT0, -, h63, hw0, -, hwc, hpr, -, h1014, -⟩ := id hshT
  set env := c1803.envAt k g st.data with henv
  set g' := gOf (sigmaOf c1803 c1817 lf.S) env with hg'
  have hB := hs'.2.2.1
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  set gb := (g 1006, 24 * w) with hgbd
  have hLs : L = (Lf ++ Ln ++ [gb]) ++ T := by rw [hL, hT]; simp
  have hlb' : LBsOf T st.data.dmem p ks bks := by
    rw [List.append_cancel_left (hT.symm.trans hLT0)]
    exact hlb
  have hgb : gb ∈ L := by rw [hLs]; simp
  unfold NoWrap at hnwb
  -- `i + 1` below `w`
  have hw64 : w < 2 ^ 64 := by omega
  have hi1 : i + 1 < w := by
    refine Nat.lt_of_le_of_ne hi fun he => hne ?_
    rw [h32, h1014, add_eq, ← BitVec.ofNat_add, he]
  -- the blocks apart from the groups' buffer
  have hpr' := hB.1
  rw [hLs, List.pairwise_append, List.pairwise_append, List.pairwise_append] at hpr'
  have hapg : ∀ x ∈ Lf ++ Ln ++ T, Apart x.1 x.2 gb.1 gb.2 := fun x hx => by
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact hpr'.1.2.2 x (List.mem_append_left _ hx) gb (List.mem_singleton_self _)
    · exact hpr'.1.2.2 x (List.mem_append_right _ hx) gb (List.mem_singleton_self _)
    · exact Apart.symm' (hpr'.2.2 gb (by simp) x hx)
  have t107 : (g 107).toNat = (g 1006).toNat + 24 * i := by rw [h107]; exact off_toNat (by omega)
  have hb7 : (c1803.regions g)[7]? = some (g 107, 24) := region7 hrsA g
  have h7 : (limOf lf.S).all (fun r => r.1 == 0 || (r.1 == 7 && decide (r.2.2 ≤ 24))) = true := by
    rw [show limOf lf.S = lf.S.mem.map (fun w => (w.r, w.off, w.off + w.n)) from rfl, hws]
    decide
  have hkept := fun q hq hout => kept_slotN h hS hA hreg hB hl.1 hw hlim h7 hb7 (q := q) hq hout
  have hsubL : ∀ y ∈ Lf ++ Ln ++ T, y ∈ L := fun y hy => by
    rw [hLs]
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_append_left _ (List.mem_append_left _ hy)
    · exact List.mem_append_right _ hy
  have hkx : ∀ {Y : List (BitVec 64 × Nat)}, (∀ y ∈ Y, y ∈ Lf ++ Ln ++ T) → ∀ q, InBlk Y q →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun hs q ⟨y, hy, h1, h2⟩ => by
    have hap := hapg y (hs y hy)
    unfold Apart at hap
    refine hkept q ⟨y, hsubL y (hs y hy), h1, h2⟩ ?_
    rw [t107]
    dsimp only [gb] at hap
    omega
  -- the ghosts
  have hkp : ∀ q ∈ gctxG ++ [1034, 1035, 1080, 1084], q ≠ 1018 → g' q = g q := fun q hq hq18 => by
    have hne : q ≠ 31 ∧ q ≠ 41 ∧ q ≠ 108 := by
      simp only [gctxG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
      omega
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun x hx he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> dsimp only at he <;> omega) _
  have k1006 := hkp 1006 (by simp [gctxG]) (by decide)
  have g1018 : g' 1018 = BitVec.ofNat 64 (i + 1) := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1) = _
    rw [h32, add_eq, ← BitVec.ofNat_add]
  have h16 : 16 * (i + 1) < 2 ^ 64 := by omega
  have g41 : g' 41 = BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [hg', hσ]
    show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4) = _
    rw [h32, add_eq, ← BitVec.ofNat_add, shl4_ofNat h16]
  have g108 : g' 108 = off (g 1084) (16 * (i + 1)) := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (g 1084) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 4)) = _
    rw [h32, show BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) by
      rw [add_eq, ← BitVec.ofNat_add], slot_eq h16]
  -- the shapes' buffer holds slot `i + 1`
  have hsb : (g 1084, 16 * cap) ∈ L := by rw [hLs, hT0]; simp
  have hsw := hnwL _ hsb
  unfold NoWrap at hsw
  dsimp only at hsw
  have t108 : (g' 108).toNat = (g 1084).toNat + 16 * (i + 1) := by rw [g108]; exact off_toNat (by omega)
  have hin : InL L (g' 108) 16 := ⟨_, hsb, by dsimp only; omega, by dsimp only; omega⟩
  -- the new group's words
  have hwN : ∀ x ∈ lf.S.mem, Newest lf.S.mem x = true := fun x hx => by
    rw [hws] at hx ⊢
    revert x
    decide
  have u : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 24 → ⟨7, o, 8, v⟩ ∈ lf.S.mem →
      UsizeAt st'.data.dmem (off (g 1006) (24 * i + o)) (v.eval env).toNat := fun ho hv => by
    rw [← off_off, ← h107]
    exact usize_w hl.1 hb7 ho (hwN _ hv)
  have hcapw := u (o := 0) (v := .var 1034) (by decide) (by rw [hws]; simp)
  have hptrw := u (o := 8) (v := .var 1035) (by decide) (by rw [hws]; simp)
  have hlenw := u (o := 16) (v := .var 31) (by decide) (by rw [hws]; simp)
  have hbl : bs.length < 2 ^ 64 := by
    have := hF.2.1
    rw [filledOf_length] at this
    have := (g 1034).isLt
    omega
  have ev : ∀ n, env.vars n = g n := fun _ => rfl
  simp only [Sym.eval, ev] at hcapw hptrw hlenw
  rw [h31, toNat_ofNat_lt hbl, ← filledOf_length] at hlenw
  -- the groups past group `i`
  have hgi' := hgi.keep (d' := st'.data.dmem) (fun o ho => hkept _ ⟨gb, hgb, by
      dsimp only [gb]; rw [toNat_add_ofNat _ _ (by omega)]; omega,
      by dsimp only [gb]; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
      (by rw [toNat_add_ofNat _ _ (by omega), t107]; omega))
    (hkx fun y hy => by simp [hy])
  have hF' := (hF.keep (fun x hx => hnwL x (by rw [hL]; simp [hx])) (hkx fun y hy => by simp [hy])).mono
    (Lf' := Lf ++ Ln) fun x hx => List.mem_append_left _ hx
  have hG : GroupsIn st'.data.dmem (g 1006) (Lf ++ Ln) (ns ++ [filledOf bs]) := by
    refine ⟨fun x hx => hnwL x (hsubL x (List.mem_append_left _ hx)), fun j hj => ?_⟩
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_or_ge j ns.length with hj' | hj'
    · rw [List.getElem_append_left hj']
      obtain ⟨c, q, h1, h2, h3, h4, h5⟩ := hgi'.2 j hj'
      exact ⟨c, q, h1, h2, h3, h4, h5.mono fun x hx => List.mem_append_right _ hx⟩
    · obtain rfl : j = ns.length := by omega
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [hn]
      refine ⟨(g 1034).toNat, g 1035, by simpa using hcapw, hptrw, hlenw, by rw [filledOf_length]; exact hpos,
        hF'⟩
  refine ⟨(reg1 hrs hin).1, (reg1 hrs hin).2, fun q hq => ?_, (fun _ hq => by cases hq),
    w, Lf ++ Ln, ns ++ [filledOf bs], p, ks,
    ⟨ShapesP.of_tail (by rw [hLs, k1006]) (hshT.keep (fun q hq => ?_) (hkx fun y hy => by simp [hy])), hi1,
      by rw [List.length_append, hn]; rfl, by rw [k1006]; exact hG, by rw [k1006]; exact hnwb, by rw [k1006]; exact h8,
      by rw [hkp 1143 (by simp [gctxG]) (by decide), k1006]; exact h43,
      by rw [hkp 1142 (by simp [gctxG]) (by decide)]; exact h42, g1018, T,
      by rw [hLs, k1006], hlb'.keep (hkx fun y hy => by simp [hy]),
      by rw [groupsOf_succ bks (by omega), hns, hbs]⟩, g41,
    by rw [g108, hkp 1084 (by simp) (by decide)],
    (show g' 31 = g 1083 by rw [hg', hσ]; rfl).trans (hkp 1083 (by simp [gctxG]) (by decide)).symm,
      by rw [hkp 1083 (by simp [gctxG]) (by decide)]; exact h83⟩
  · rw [show c1817.aliases = [(mkAdd64 (.var 1084) (mkBin .mul .W64 (.var 41) (.lit 1)), 7, 0)] from rfl,
      List.mem_singleton] at hq
    subst hq
    simp only [Sym.eval_mkAdd64, Sym.eval_mkBin, Sym.eval, envAt_vars, mul_eq, BitVec.mul_one]
    rw [Env.base_eq (region7 hrs g'), g108, g41, hkp 1084 (by simp) (by decide), off]
    exact (BitVec.add_zero _).symm

  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hkp 1014 (by simp [gctxG]) (by decide)
    · exact hkp 1023 (by simp [gctxG]) (by decide)
    · exact hkp 1080 (by simp) (by decide)
    · exact hkp 1082 (by simp [gctxG]) (by decide)
    · exact hkp 1083 (by simp [gctxG]) (by decide)
    · exact hkp 1084 (by simp) (by decide)
end

end

end ProverAsm.Bus.X64.Balance.Steps
