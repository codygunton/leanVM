module

public import ProverAsm.Bus.X64.Products.RL.B.Coarsens
public import ProverAsm.Bus.X64.Products.RL.B.Allocs

/-!
# `RL`'s scalar message (part b): the `coarsen`s' walks and loops

From the first `coarsen`'s entry (6399) to the second's exit (6589) with part b's facts and the
loops' (`AtL`, `XL`). Each cut's window lies in a block part b holds (`winIn_co`: by the cut's
region 26, its `Vec` among `bsS`'s, its fit among `fS`'s, the loops' facts). A walk with no call
(`co_win`, `b_winWalk`) or with one (`co_plain`, `b_plainWalkL`) gives each target the loops' facts
by `LI_step` on what `lkS` names (`lk_step`), the measure `M` down along a loop's edge. Every edge
goes down a phase (`ph`) or stays in a loop with `M` down (`ph_edge`), so the walks reach 6589 or
a stop (`co_reach`, `b_coarsens`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open R BIN

@[expose] public section

/-! ### The cuts -/

/-- The `coarsen`s' cuts with a window: the runs read (`b1C`, `b2C`), the `malloc(64)` block (`bkC`),
the pushed slot (`stC`). -/
def coW : List Nat := [6416, 6441, 6433, 6486, 6507, 6532, 6524, 6577]

/-- A walk's targets in the `coarsen`s. -/
def outsC (i : Nat) : List Nat := wOuts i ++ pOuts i

/-- Tree `t`'s cut at a `coarsen`'s directive, among its walks' targets. -/
theorem tgts_co : ∀ t < 3, ∀ n ∈ coC, (tgts t).find? (·.i == n) = some (cutAt t n)
  | 0, _, _, hi | 1, _, _, hi | 2, _, _, hi => by
    simp only [coC, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  | _ + 3, h, _, _ => absurd h (by omega)

theorem cutAt_co {t n : Nat} (ht : t < 3) (hn : n ∈ coC) : (cutAt t n).i = n := by
  simpa using List.find?_some (tgts_co t ht n hn)

theorem coC_ne : ∀ n ∈ coC, n ≠ 6371 := by decide +kernel

theorem walks_coC : ∀ i ∈ winI ++ plI, i ∈ coC ∧ ∀ n ∈ outsC i, n ∈ coC := by decide +kernel

theorem rs_none : ∀ t < 3, ∀ i ∈ coC, i ∉ coW → (cutAt t i).rs.length ≤ 26 := by decide +kernel

theorem rs_win : ∀ t < 3,
    (cutAt t 6416).rs[26]? = some (1113, 16) ∧ (cutAt t 6507).rs[26]? = some (1113, 16) ∧
    (cutAt t 6441).rs[26]? = some (1119, 16) ∧ (cutAt t 6532).rs[26]? = some (1119, 16) ∧
    (cutAt t 6433).rs[26]? = some (1115, 64) ∧ (cutAt t 6524).rs[26]? = some (1115, 64) ∧
    (cutAt t 6486).rs[26]? = some (1125, 16) ∧ (cutAt t 6577).rs[26]? = some (1125, 16) := by decide +kernel

/-- The pushed slot's alias: the `Vec`'s pointer plus `16 ·` its length. -/
def stAl : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 1120) (.bin .shl .W64 (.var 1121) (.lit 4)), 26, 0)]

theorem al_st : ∀ t < 3, (cutAt t 6486).aliases.drop 2 = stAl ∧ (cutAt t 6577).aliases.drop 2 = stAl := by
  decide +kernel

/-- The runs' `Vec` of the first `coarsen`'s source. -/
def rB (t : Nat) : SBlk := vb 16 (1703 + 10 * t) (1704 + 10 * t)

theorem bs_win : ∀ t < 3, rB t ∈ bsS t 6399 ∧ rB t ∈ bsS t 6416 ∧ rB t ∈ bsS t 6441 ∧ R1 ∈ bsS t 6498 ∧
    R1 ∈ bsS t 6507 ∧ R1 ∈ bsS t 6532 ∧ MM ∈ bsS t 6433 ∧ MM ∈ bsS t 6524 ∧ WW ∈ bsS t 6486 ∧
    WW ∈ bsS t 6577 := by decide +kernel

theorem fS_base {t i : Nat} {q : SFit} (h : q ∈ fBase) : q ∈ fS t i := by
  unfold fS
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ h))))

/-- Tree `t`'s runs' fit, at any cut. -/
theorem fs_src {t : Nat} (ht : t < 3) {i : Nat} : lc (1705 + 10 * t) (1703 + 10 * t) ∈ fS t i :=
  fS_base (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr ht, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)

/-- The first `coarsen`'s runs' fit, while part b holds them. -/
theorem fs_r1 {t i : Nat} (h : (bsS t i).contains R1 = true) : lc 1128 1126 ∈ fS t i := by
  unfold fS
  simp only [h, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The push's fit: the `Vec`'s length below its capacity. -/
def lcS : SFit := (.var 1121, .var 1122, true)

theorem fs_st {t i : Nat} (h : [6486, 6577].contains i = true) : lcS ∈ fS t i := by
  unfold fS
  simp only [h, ↓reduceIte]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))

theorem fitG_lcS {g : Nat → BitVec 64} (h : FitG g lcS) : (g 1121).toNat < (g 1122).toNat := h

/-! ### The windows -/

theorem base26 [Host] {k : Nat} {C : Cut2} {u n : Nat} (h : C.rs[26]? = some (u, n)) {g : Nat → BitVec 64}
    {d : MachineData} : (C.envAt k g d).base 26 = g u := by
  unfold Env.base
  show (((C.regions g)[26]?).map (·.1)).getD 0 = _
  rw [Cut.regions_get, h]
  rfl

/-- The source's length bounded by its block's bytes (`LiveMapped`) and its fit. -/
theorem lp_bound {s : Src} {σ : RtState} {dm : DataMem} {bk : BitVec 64 × Nat → Prop} {g : Nat → BitVec 64}
    (hlm : LiveMapped σ dm) (hown : ∀ b ∈ vblk 16 (g s.cp) (g s.pp), b ∈ σ.live ∧ bk b)
    (hfit : (g s.lp).toNat ≤ (g s.cp).toNat) : 16 * (g s.lp).toNat < 2 ^ 63 := by
  by_cases hc : g s.cp = 0
  · rw [hc] at hfit
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    omega
  · have := (hlm _ (hown _ (vblk_mem hc)).1).2.2.2
    dsimp only at this
    omega

section
variable {t i : Nat} {T : Nat} {sc : Scratches} {bk : BitVec 64 × Nat → Prop} {σ : RtState}
  {g : Nat → BitVec 64} {d : MachineData}

theorem xb_own {b : SBlk} (hx : XB t T sc bk i σ g d) (hb : b ∈ bsS t i) :
    ∀ x ∈ blk g b, x ∈ σ.live ∧ bk x :=
  fun x hx' => hx.1.live x (blk_mem hb hx')

/-- **A `coarsen`'s cut's window** in a block part b holds. -/
theorem winIn_co (ht : t < 3) (hi : i ∈ coC) (hnw : ∀ b ∈ σ.live, NoWrap b.1 b.2) (hL : LI t i g)
    (hx : XB t T sc bk i σ g d) : WinIn bk σ g (cutAt t i) := by
  by_cases hw : i ∈ coW
  swap
  · exact winIn_none (rs_none t ht i hi hw)
  have hr := rs_win t ht
  have hb := bs_win t ht
  simp only [coW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2⟩ := LI_6416 hL.1
    exact winIn_run (s := src1 t) hr.1 (xb_own hx hb.2.1) (fitG_lc (hx.2.2 _ (fs_src ht))) hnw (H1.win h1 h2)
  · obtain ⟨he, hp, hne⟩ := LI_6441 hL.1
    exact winIn_run (s := src1 t) hr.2.2.1 (xb_own hx hb.2.2.1) (fitG_lc (hx.2.2 _ (fs_src ht))) hnw
      (Pos.win he hp hne)
  · exact winIn_mm hr.2.2.2.2.1 (xb_own hx hb.2.2.2.2.2.2.1)
  · exact winIn_st hr.2.2.2.2.2.2.1 (xb_own hx hb.2.2.2.2.2.2.2.2.1) (fitG_lcS (hx.2.2 _ (fs_st rfl))) hnw
      (hL.2 (.inl rfl))
  · obtain ⟨h1, h2⟩ := LI_6507 hL.1
    exact winIn_run (s := src2) hr.2.1 (xb_own hx hb.2.2.2.2.1) (fitG_lc (hx.2.2 _ (fs_r1 rfl))) hnw
      (H1.win h1 h2)
  · obtain ⟨he, hp, hne⟩ := LI_6532 hL.1
    exact winIn_run (s := src2) hr.2.2.2.1 (xb_own hx hb.2.2.2.2.2.1) (fitG_lc (hx.2.2 _ (fs_r1 rfl))) hnw
      (Pos.win he hp hne)
  · exact winIn_mm hr.2.2.2.2.2.1 (xb_own hx hb.2.2.2.2.2.2.2.1)
  · exact winIn_st hr.2.2.2.2.2.2.2 (xb_own hx hb.2.2.2.2.2.2.2.2.2) (fitG_lcS (hx.2.2 _ (fs_st rfl))) hnw
      (hL.2 (.inr rfl))

/-- The sources' lengths at the `coarsen`s' entries (`LI_step`'s `hL`). -/
theorem lp_co (ht : t < 3) (hlm : LiveMapped σ d.dmem) (hx : XB t T sc bk i σ g d) :
    (i = 6399 → 16 * (g (src1 t).lp).toNat < 2 ^ 63) ∧ (i = 6498 → 16 * (g src2.lp).toNat < 2 ^ 63) := by
  have hb := bs_win t ht
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
  · exact lp_bound hlm (xb_own hx hb.1) (fitG_lc (hx.2.2 _ (fs_src ht)))
  · exact lp_bound hlm (xb_own hx hb.2.2.2.1) (fitG_lc (hx.2.2 _ (fs_r1 rfl)))

end

/-! ### The loops' facts at a walk's target -/

/-- Each target of a `coarsen`'s walk an exit (6498, 6589) or one `lkS` names. -/
theorem lk_cover : ∀ t < 3, ∀ i ∈ winI ++ plI, ∀ n ∈ outsC i,
    n = 6498 ∨ n = 6589 ∨ (lkS t i).any (·.1 == n) = true := by decide +kernel

theorem plI_noPush : ∀ i ∈ plI, ∀ n ∈ pOuts i, n ≠ 6486 ∧ n ≠ 6577 := by decide +kernel

theorem LI_6498 {t : Nat} {g : Nat → BitVec 64} : LI t 6498 g :=
  ⟨by simp [LIc, LIg, LO], fun h => absurd h (by decide)⟩

theorem LI_6589 {t : Nat} {g : Nat → BitVec 64} : LI t 6589 g :=
  ⟨by simp [LIc, LIg, LO], fun h => absurd h (by decide)⟩

theorem LI_6399 {t : Nat} {g : Nat → BitVec 64} : LI t 6399 g :=
  ⟨by simp [LIc, LIg], fun h => absurd h (by decide)⟩

theorem noLoop_6498 {i : Nat} : ¬isLoop i 6498 := by
  unfold isLoop isLoopG
  split <;> simp [isLoopO, lp2]

theorem noLoop_6589 {i : Nat} : ¬isLoop i 6589 := by
  unfold isLoop isLoopG
  split <;> simp [isLoopO, lp2]

section
variable [Kraken.Labels]

/-- **The loops' facts at a target** `n` of a `coarsen`'s walk from `i`: by `LI_step` on what `lkS`
names, the leaf's ghosts and branch as `lkS` gives (`hlk`), the pushed slot's alias (`hsa`). -/
theorem lk_step {t i n : Nat} (ht : t < 3) (hi : i ∈ winI ++ plI) (hn : n ∈ outsC i) {env : Env}
    {g g' : Nat → BitVec 64} (hv : env.vars = g) {conds : List (SBool × Bool)}
    (hlk : ∀ cs ls, (n, cs, ls) ∈ lkS t i → (∀ c ∈ cs, c ∈ conds) ∧
      ∀ q ∈ ls, g' q.1 = (q.2.getD (.var q.1)).eval env)
    (hc : CondsOk env conds)
    (hb : (i = 6416 ∨ i = 6507 → env.base 26 = g 1113) ∧ (i = 6441 ∨ i = 6532 → env.base 26 = g 1119))
    (hL : (i = 6399 → 16 * (g (src1 t).lp).toNat < 2 ^ 63) ∧ (i = 6498 → 16 * (g src2.lp).toNat < 2 ^ 63))
    (hA : LIc t i g) (hsa : SA n g') :
    LI t n g' ∧ (isLoop i n → M n g' < M i g) := by
  subst hv
  rcases lk_cover t ht i hi n hn with rfl | rfl | hany
  · exact ⟨LI_6498, fun h => absurd h noLoop_6498⟩
  · exact ⟨LI_6589, fun h => absurd h noLoop_6589⟩
  · obtain ⟨⟨n', cs, ls⟩, hm, hn'⟩ := List.any_eq_true.mp hany
    obtain rfl : n' = n := by simpa using hn'
    obtain ⟨hcs, hls⟩ := hlk cs ls hm
    have h := LI_step hm (fun c hc' => mem_of_allOf hc (hcs c hc')) hls hb hL hA
    exact ⟨⟨h.1, hsa⟩, h.2⟩

/-- **The pushed slot's place** (`SA`) from its cut's alias (`stAl`) and window (1125). -/
theorem sa_al [Host] {k : Nat} {C : Cut2} {g' : Nat → BitVec 64} {d : MachineData}
    (hal : ∀ q ∈ C.aliases.drop 2, q.1.eval (C.envAt k g' d) = (C.envAt k g' d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hA : C.aliases.drop 2 = stAl) (hr : C.rs[26]? = some (1125, 16)) : g' 1125 = g' 1120 + (g' 1121 <<< 4) := by
  have h1 : (Sym.bin .add .W64 (.var 1120) (.bin .shl .W64 (.var 1121) (.lit 4))).eval (C.envAt k g' d) =
      (C.envAt k g' d).base 26 + BitVec.ofInt 64 0 := hal _ (by rw [hA]; exact List.mem_singleton_self _)
  rw [base26 hr, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero] at h1
  rw [← h1]
  show BinOp.apply .add .W64 (g' 1120) ((Sym.bin .shl .W64 (.var 1121) (.lit 4)).eval (C.envAt k g' d)) = _
  rw [shl_eval (by decide)]
  simp only [BinOp.apply, low_W64, ext_W64]
  rfl

/-- A ghost a leaf's `σ` gives as `lkOk` names it. -/
theorem gOf_lk {σ : List (Nat × Sym)} {env : Env} {q : Nat × Option Sym} (h : σ.lookup q.1 = q.2) :
    gOf σ env q.1 = (q.2.getD (.var q.1)).eval env := by
  unfold gOf Cfg.sv
  rw [h]

end

/-! ### The walks -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- At tree `t`'s cut at directive `i` with `PR`, part b's facts and the loops', ghosts `g`. -/
abbrev AtL (t k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (i : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t i)
    (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
      (XL t T sc (Blk σ0 m0 T pool wp cell sc a) i) g d) g st

omit [Host] in
theorem p_pl : ∀ t < 3, ∀ i ∈ plI,
    plainOk t (cutAt t i) (tgts t) (pOuts i) (run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S) = true
  | t, ht, i, hi => by
    simp only [plI, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [p6427 t ht, p6453 t ht, p6475 t ht, p6476 t ht, p6518 t ht, p6544 t ht, p6566 t ht, p6567 t ht]

omit [Host] in
/-- A leaf's target among a `plainOk` walk's. -/
theorem plainOk_out {t : Nat} {A : Cut2} {Bs : List Cut2} {outs : List Nat} {lv : List Leaf}
    (h : plainOk t A Bs outs (some lv) = true) {l : Leaf} (hl : l ∈ lv) {B : Cut2} {σ : List (Nat × Sym)}
    {ex : List Nat} (hσ : leafσ t A Bs l = some (B, σ, ex)) : B.i ∈ outs ∧ Bs.find? (·.i == B.i) = some B := by
  have h' := (plainOk_parts h).2.2 l hl
  unfold leafσ at hσ
  split at hσ
  · rename_i n hs
    obtain ⟨Bq, hBq, he⟩ := Option.map_eq_some_iff.mp hσ
    injection he with he
    subst he
    have hi : Bq.i = n := by simpa using List.find?_some hBq
    simp only [plainLeaf, hs, hBq, Bool.and_eq_true, List.contains_iff_mem] at h'
    rw [hi]
    exact ⟨h'.2.1.1.1, hBq⟩
  · rename_i lb n hs
    obtain ⟨Bq, hBq, he⟩ := Option.map_eq_some_iff.mp hσ
    injection he with he
    subst he
    have hi : Bq.i = n := by simpa using List.find?_some hBq
    simp only [plainLeaf, hs, hBq, Bool.and_eq_true, List.contains_iff_mem] at h'
    rw [hi]
    exact ⟨h'.2.1.1.1.1.1.1, hBq⟩
  · cases hσ

/-- **A `coarsen`'s walk with no call** from tree `t`'s cut at `i`: a target with the loops' facts,
`M` down along a loop's edge, or a stop. -/
theorem co_win (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {t i : Nat} (ht : t < 3) (hi : i ∈ winI) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtL t k rt S σ0 T pool wp cell dtpoff sc a m0 i g st) :
    Eventually (step1 Host.exe) (fun s => (∃ n ∈ outsC i, ∃ g', AtL t k rt S σ0 T pool wp cell dtpoff sc a m0 n g' s ∧
      (isLoop i n → M n g' < M i g)) ∨ AtStop s) st := by
  have hi' : i ∈ winI ++ plI := List.mem_append_left _ hi
  obtain ⟨hiC, hoC⟩ := walks_coC i hi'
  have hci : (cutAt t i).i = i := cutAt_co ht hiC
  have hA' : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t i)
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XL t T sc (Blk σ0 m0 T pool wp cell sc a) (cutAt t i).i) g d) g st := by rw [hci]; exact hA
  have hw0 := e_win t ht i hi
  have hv0 := v_win t ht i hi
  have hl0 := l_win t ht i hi
  cases hr : run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S with
  | none => rw [hr] at hw0; cases hw0
  | some lv =>
  rw [hr] at hw0 hv0 hl0
  have hwo : ∀ n, n ∈ wOuts i → n ∈ outsC i := fun n hn => List.mem_append_left _ hn
  /- a leaf's target: one of `wOuts i`, tree `t`'s cut there -/
  have hout : ∀ l ∈ lv, ∀ n B, l.stop = .at n → (tgts t).find? (·.i == n) = some B →
      n ∈ wOuts i ∧ B = cutAt t n ∧ (cutAt t n).i = n := fun l hl n B hs hB => by
    have hn := (winOk_leaf hv0 hl hs hB).1
    have hnC := hoC n (hwo n hn)
    rw [tgts_co t ht n hnC] at hB
    exact ⟨hn, (Option.some.inj hB).symm, cutAt_co ht hnC⟩
  refine (b_winWalk hp hpre hS hA' hr hw0 hv0 (R := fun n g' => isLoop i n → M n g' < M i g)
    (fun σr d hnw hL hx => by rw [hci] at hL hx; exact winIn_co ht hiC hnw hL hx) ?_ ?_).mono fun s h => ?_
  · intro l hl n B hs hB hc hLA σr hlm hx hal
    obtain ⟨hn, rfl, hBi⟩ := hout l hl n B hs hB
    rw [hBi, tB_ne (coC_ne n (hoC n (hwo n hn)))]
    rw [hci] at hLA hx
    refine lk_step ht hi' (hwo n hn) (g := g) rfl (fun cs ls hm => ?_) hc ⟨?_, ?_⟩ (lp_co ht hlm hx) hLA.1 ?_
    · obtain ⟨h1, h2⟩ := lkOk_leaf hl0 hl (leafσ_at hs hB) (by rw [hBi]; exact hm)
      exact ⟨h1, fun q hq => gOf_lk (h2 q hq).1⟩
    · rintro (rfl | rfl)
      exacts [base26 (rs_win t ht).1, base26 (rs_win t ht).2.1]
    · rintro (rfl | rfl)
      exacts [base26 (rs_win t ht).2.2.1, base26 (rs_win t ht).2.2.2.1]
    · rintro (rfl | rfl)
      · exact sa_al (hal st.data) (al_st t ht).1 (rs_win t ht).2.2.2.2.2.2.1
      · exact sa_al (hal st.data) (al_st t ht).2 (rs_win t ht).2.2.2.2.2.2.2
  · intro l hl n B hs hB _ σr d hnw hLB hx
    obtain ⟨hn, rfl, hBi⟩ := hout l hl n B hs hB
    rw [hBi, tB_ne (coC_ne n (hoC n (hwo n hn)))] at hLB hx
    exact winIn_co ht (hoC n (hwo n hn)) hnw hLB hx
  · rcases h with ⟨n, hn, B, hB, g', hB2, hR⟩ | h
    · have hnC := hoC n (hwo n hn)
      rw [tgts_co t ht n hnC] at hB
      cases hB
      rw [cutAt_co ht hnC, tB_ne (coC_ne n hnC)] at hB2
      exact .inl ⟨n, hwo n hn, g', hB2, hR⟩
    · exact .inr h

/-- **A `coarsen`'s walk with a call** (an allocation's) from tree `t`'s cut at `i`: a target with the
loops' facts, `M` down along a loop's edge, or a stop. -/
theorem co_plain (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr) {t i : Nat} (ht : t < 3) (hi : i ∈ plI)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtL t k rt S σ0 T pool wp cell dtpoff sc a m0 i g st) :
    Eventually (step1 Host.exe) (fun s => (∃ n ∈ outsC i, ∃ g', AtL t k rt S σ0 T pool wp cell dtpoff sc a m0 n g' s ∧
      (isLoop i n → M n g' < M i g)) ∨ AtStop s) st := by
  have hi' : i ∈ winI ++ plI := List.mem_append_right _ hi
  obtain ⟨hiC, hoC⟩ := walks_coC i hi'
  have hci : (cutAt t i).i = i := cutAt_co ht hiC
  have hA' : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (cutAt t i)
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a
        (XL t T sc (Blk σ0 m0 T pool wp cell sc a) (cutAt t i).i) g d) g st := by rw [hci]; exact hA
  have hw0 := e_pl t ht i hi
  have hp0 := p_pl t ht i hi
  have hl0 := l_pl t ht i hi
  cases hr : run code jumpTargets (stops t) (cutAt t i).i (cutAt t i).S with
  | none => rw [hr] at hw0; cases hw0
  | some lv =>
  rw [hr] at hw0 hp0 hl0
  have hpo : ∀ n, n ∈ pOuts i → n ∈ outsC i := fun n hn => List.mem_append_right _ hn
  have hn6 : ¬(i = 6416 ∨ i = 6507) ∧ ¬(i = 6441 ∨ i = 6532) := by
    constructor <;> rintro (rfl | rfl) <;> exact absurd hi (by decide)
  refine (b_plainWalkL hp hpre hS hSr hfree hal hmal hral hA' hr hw0 hp0
    (R := fun n g' => isLoop i n → M n g' < M i g) ?_).mono fun s h => ?_
  · intro l hl B σ ex hσ hc hLA σr hlm hx g' hg'
    obtain ⟨hn, -⟩ := plainOk_out hp0 hl hσ
    have hnC := hoC _ (hpo _ hn)
    rw [tB_ne (coC_ne _ hnC)]
    rw [hci] at hLA hx
    have hpu := plI_noPush i hi _ hn
    refine lk_step ht hi' (hpo _ hn) (g := g) rfl (fun cs ls hm => ?_) hc ⟨fun h => absurd h hn6.1, fun h => absurd h hn6.2⟩
      (lp_co ht hlm hx) hLA.1 fun h => (h.elim hpu.1 hpu.2).elim
    obtain ⟨h1, h2⟩ := lkOk_leaf hl0 hl hσ hm
    exact ⟨h1, fun q hq => (hg' q.1 (h2 q hq).2).trans (gOf_lk (h2 q hq).1)⟩
  · rcases h with ⟨n, hn, B, hB, g', hB2, hR⟩ | h
    · have hnC := hoC n (hpo n hn)
      rw [tgts_co t ht n hnC] at hB
      cases hB
      rw [cutAt_co ht hnC, tB_ne (coC_ne n hnC)] at hB2
      exact .inl ⟨n, hpo n hn, g', hB2, hR⟩
    · exact .inr h

/-- **A `coarsen`'s walk** from tree `t`'s cut at `i`. -/
theorem co_step (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr) {t i : Nat} (ht : t < 3) (hi : i ∈ winI ++ plI)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtL t k rt S σ0 T pool wp cell dtpoff sc a m0 i g st) :
    Eventually (step1 Host.exe) (fun s => (∃ n ∈ outsC i, ∃ g', AtL t k rt S σ0 T pool wp cell dtpoff sc a m0 n g' s ∧
      (isLoop i n → M n g' < M i g)) ∨ AtStop s) st := by
  rcases List.mem_append.mp hi with hi | hi
  · exact co_win hp hpre hS ht hi hA
  · exact co_plain hp hpre hS hSr hfree hal hmal hral ht hi hA

/-! ### The loops -/

instance {b i n : Nat} : Decidable (isLoopG b i n) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance {i n : Nat} : Decidable (isLoop i n) := inferInstanceAs (Decidable (if i < 6504 then _ else _))

/-- A `coarsen`'s cut's phase: the walks go down a phase, or stay in a loop. -/
def ph (i : Nat) : Nat :=
  match i with
  | 6399 => 12 | 6413 => 11 | 6416 => 11 | 6427 => 10 | 6431 => 9 | 6433 => 8
  | 6438 => 7 | 6441 => 7 | 6453 => 7 | 6475 => 7 | 6476 => 7 | 6480 => 7 | 6486 => 7
  | 6498 => 6 | 6504 => 5 | 6507 => 5 | 6518 => 4 | 6522 => 3 | 6524 => 2
  | 6529 => 1 | 6532 => 1 | 6544 => 1 | 6566 => 1 | 6567 => 1 | 6571 => 1 | 6577 => 1
  | _ => 0

omit [Host] in
/-- Each edge of the `coarsen`s' walks: to the exit (6589), down a phase, or along a loop. -/
theorem ph_edge : ∀ i ∈ winI ++ plI, ∀ n ∈ outsC i,
    n = 6589 ∨ (n ∈ winI ++ plI ∧ (ph n < ph i ∨ (ph n = ph i ∧ isLoop i n))) := by decide +kernel

/-- **The `coarsen`s' walks reach the second's exit** (6589) from any of their cuts, or a stop: by the
phase, then within a loop by `M`. -/
theorem co_reach (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr) {t : Nat} (ht : t < 3) :
    ∀ p m i (g : Nat → BitVec 64) (st : MachineState), ph i = p → M i g = m → i ∈ winI ++ plI →
      AtL t k rt S σ0 T pool wp cell dtpoff sc a m0 i g st →
      Eventually (step1 Host.exe) (fun s => (∃ g', AtL t k rt S σ0 T pool wp cell dtpoff sc a m0 6589 g' s) ∨
        AtStop s) st := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ihp =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro i g st hp' hm hi hA
  refine (co_step hp hpre hS hSr hfree hal hmal hral ht hi hA).bind fun s h => ?_
  rcases h with ⟨n, hn, g', hB, hlt⟩ | h
  · rcases ph_edge i hi n hn with rfl | ⟨hn', hph | ⟨heq, hl⟩⟩
    · exact .done _ (.inl ⟨g', hB⟩)
    · exact ihp _ (hp' ▸ hph) _ n g' s rfl rfl hn' hB
    · exact ihm _ (hm ▸ hlt hl) n g' s (heq.trans hp') rfl hn' hB
  · exact .done _ (.inr h)

/-- **The two `coarsen`s** of tree `t`: from 6399 with part b's facts to 6589 with them, or a stop. -/
theorem b_coarsens (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) (hal : RustAllocSpec rt Sr)
    (hmal : MallocSpec rt Sr) (hral : RustReallocSpec rt Sr) {t : Nat} (ht : t < 3) {st : MachineState}
    (hA : BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6399) st) :
    Eventually (step1 Host.exe) (fun s => BAt t k rt S σ0 T pool wp cell dtpoff sc a m0 (cutAt t 6589) s ∨
      AtStop s) st := by
  obtain ⟨g, hA⟩ := hA
  have h99 : (cutAt t 6399).i = 6399 := cutAt_co ht (by decide)
  have h89 : (cutAt t 6589).i = 6589 := cutAt_co ht (by decide)
  rw [h99] at hA
  refine (co_reach hp hpre hS hSr hfree hal hmal hral ht _ _ 6399 g st rfl rfl (by decide)
    (hA.mapP fun h => ⟨h.1, h.2.withL LI_6399⟩)).mono fun s h => h.imp (fun ⟨g', h⟩ => ⟨g', ?_⟩) id
  rw [h89]
  exact h.mapP fun h => ⟨h.1, h.2.xlB⟩

end

end

end ProverAsm.Bus.X64.Products.RL.B
