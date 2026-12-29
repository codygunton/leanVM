module

public import ProverAsm.Bus.X64.Balance.Steps.GroupsBuf
public import ProverAsm.Bus.X64.Balance.Groups.Walks

/-!
# `prove_balance`'s groups: the loop's head

With the groups' buffer allocated (1660, `24 w` bytes for the `w` shapes), the code collects a group per shape
(`shapes.iter().map(..).collect()`, directives 1789 to 1810): the groups' `Vec` of capacity `w` (`1136(%rsp)`,
ghost 1142), its buffer at `1144(%rsp)` and `48(%rsp)` (1143, 1006), the shapes done `i` at `144(%rsp)` (1018).
Shape `i`'s group starts with its pair read (1817, `Q1817`), the groups before it in the buffer (`GroupsIn`). With
no blocks the code allocates the group's first block (`malloc(88)` at 3965, `Q3965`) and then stops: a null block
at `handle_alloc_error`, else at `group[0]`'s `panic_bounds_check` (3966). A null groups' buffer stops at
`handle_error` (1758); no shape cannot happen (`ShapesAt`: at least one).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq and_self)
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Contract.Bus.Callees (LeafBlockAt)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-! ## `filled`'s blocks -/

/-- **`filled`'s blocks** `Lf`: its buffer `fp` of capacity `fcap` one of them, holding `fs`; block `j`'s terms at
`tp`, their capacity `tc` its first word, their buffer one of `Lf` apart from `filled`'s unless `tc = 0`. -/
def FilledIn (Lf : List (BitVec 64 × Nat)) (d : DataMem) (fp : BitVec 64) (fcap : Nat) (fs : List LeafBlock) :
    Prop :=
  (fp, 88 * fcap) ∈ Lf ∧ fs.length ≤ fcap ∧
    ∀ j (h : j < fs.length), ∃ tp tc, LeafBlockAt d (off fp (88 * j)) tp fs[j] ∧ UsizeAt d (off fp (88 * j)) tc ∧
      fs[j].terms.size ≤ tc ∧ (tc = 0 ∨ (tp, 48 * tc) ∈ Lf ∧ Apart tp (48 * tc) fp (88 * fcap))

/-- `filled`'s blocks where memory agrees on their bytes. -/
theorem FilledIn.keep {Lf : List (BitVec 64 × Nat)} {d d' : DataMem} {fp : BitVec 64} {fcap : Nat}
    {fs : List LeafBlock} (h : FilledIn Lf d fp fcap fs) (hnw : ∀ x ∈ Lf, NoWrap x.1 x.2)
    (hk : ∀ q, InBlk Lf q → d'.get? q = d.get? q) : FilledIn Lf d' fp fcap fs := by
  obtain ⟨hm, hle, hb⟩ := h
  refine ⟨hm, hle, fun j hj => ?_⟩
  obtain ⟨tp, tc, hlb, hu, hn, htc⟩ := hb j hj
  have hfw := hnw _ hm
  unfold NoWrap at hfw
  dsimp only at hfw
  have hin : InL Lf (off fp (88 * j)) 88 :=
    ⟨_, hm, by dsimp only; rw [off_toNat (by omega)]; omega, by dsimp only; rw [off_toNat (by omega)]; omega⟩
  have ha := hin.agree (by unfold NoWrap; rw [off_toNat (by omega)]; omega) hk
  refine ⟨tp, tc, lb_agree hlb ha ?_, usize_move hu (ha.head (by omega)), hn, htc⟩
  rcases htc with h0 | htm
  · intro o ho
    omega
  · have htw := hnw _ htm.1
    exact (InL.agree ⟨_, htm.1, Nat.le_refl _, by dsimp only; omega⟩
      (by unfold NoWrap at htw ⊢; dsimp only at htw; omega) hk)

/-! ## The groups -/

/-- **The groups built**, `gs.length` of them, in the groups' buffer at `gp`: group `j`'s `Vec<LeafBlock>`
(capacity, buffer, length, 24 bytes), at least one block, its buffer and its blocks' terms' in blocks of `Ln`
(`FilledIn`), holding `gs[j]`; the blocks of `Ln` not wrapping. -/
def GroupsIn (d : DataMem) (gp : BitVec 64) (Ln : List (BitVec 64 × Nat)) (gs : List (List LeafBlock)) : Prop :=
  (∀ x ∈ Ln, NoWrap x.1 x.2) ∧ ∀ j (h : j < gs.length), ∃ (cap : Nat) (ptr : BitVec 64),
    UsizeAt d (off gp (24 * j)) cap ∧ UsizeAt d (off gp (24 * j + 8)) ptr.toNat ∧
    UsizeAt d (off gp (24 * j + 16)) gs[j].length ∧ 0 < gs[j].length ∧ FilledIn Ln d ptr cap gs[j]

/-- **Shape `sh`'s blocks sorted by offset**: the model's group of `sh` before `filled` is built from them. -/
def sortedOf (bks : List LeafBlock) (sh : Nat × Nat) : List LeafBlock :=
  (bks.filter fun b ↦ (b.kappa, b.rows) = sh).mergeSort fun a b ↦ decide (a.offset ≤ b.offset)

/-- **The model's first `i` groups** of the blocks `bks` with `(kappa, rows)` `ks`: the groups of their first `i`
shapes. -/
def groupsOf (bks : List LeafBlock) (ks : List (Nat × Nat)) (i : Nat) : List (List LeafBlock) :=
  ((shapesOf ks).take i).map (Model.Bus.Leaves.group bks)

/-- **The groups' context**, shape `i` next: the shapes of the blocks `ks` at `p` (`ShapesP`) under the groups'
blocks `Ln` and buffer, the groups' buffer (ghost 1006, 1143; 8-aligned, not wrapping) of capacity `w` (1142)
holding the `i` groups before `gs` (`GroupsIn`), the model's first `i` groups of the blocks `bks` past it
(`LBsOf`, `groupsOf`); `i` (1018) below `w`. -/
def GCtx (bks : List LeafBlock) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w i : Nat)
    (Ln : List (BitVec 64 × Nat)) (ns : List (List LeafBlock)) (p : BitVec 64) (ks : List (Nat × Nat)) : Prop :=
  ShapesP bks L (Ln ++ [(g 1006, 24 * w)]) g d w p ks ∧ i < w ∧ ns.length = i ∧ GroupsIn d.dmem (g 1006) Ln ns ∧
    NoWrap (g 1006) (24 * w) ∧ (g 1006).toNat % 8 = 0 ∧ g 1143 = g 1006 ∧ g 1142 = BitVec.ofNat 64 w ∧
    g 1018 = BitVec.ofNat 64 i ∧ ∃ T, L = Ln ++ [(g 1006, 24 * w)] ++ T ∧ LBsOf T d.dmem p ks bks ∧
      ns = groupsOf bks ks i

/-- The ghosts the groups' context reads. -/
def gctxG : List Nat := [1006, 1014, 1018, 1023, 1080, 1082, 1083, 1084, 1142, 1143]

/-- The groups built where their slots' bytes and their blocks' are kept. -/
theorem GroupsIn.keep {d d' : DataMem} {gp : BitVec 64} {Ln : List (BitVec 64 × Nat)} {gs : List (List LeafBlock)}
    (h : GroupsIn d gp Ln gs)
    (hk : ∀ o < 24 * gs.length, d'.get? (gp + BitVec.ofNat 64 o) = d.get? (gp + BitVec.ofNat 64 o))
    (hkn : ∀ q, InBlk Ln q → d'.get? q = d.get? q) : GroupsIn d' gp Ln gs := by
  refine ⟨h.1, fun j hj => ?_⟩
  obtain ⟨cap, ptr, h1, h2, h3, h4, h5⟩ := h.2 j hj
  have hb : ∀ o, o + 8 ≤ 24 * gs.length → ∀ t < 8,
      d'.get? (off gp o + BitVec.ofNat 64 t) = d.get? (off gp o + BitVec.ofNat 64 t) := fun o ho t ht => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hk _ (by omega)
  exact ⟨cap, ptr, UsizeAt.of_eq h1 (hb _ (by omega)), UsizeAt.of_eq h2 (hb _ (by omega)),
    UsizeAt.of_eq h3 (hb _ (by omega)), h4, h5.keep h.1 hkn⟩

/-- **The groups' context** where the blocks' bytes are kept, the ghosts it reads as they were. -/
theorem GCtx.keep {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)}
    (h : GCtx bks L g d w i Ln ns p ks) (hg : ∀ j ∈ gctxG, g' j = g j)
    (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) : GCtx bks L g' d' w i Ln ns p ks := by
  obtain ⟨hsh, hi, hn, hgi, hnw, h8, h43, h42, h18, T, hLT, hlb, hns⟩ := h
  have g1006 := hg 1006 (by decide)
  refine ⟨?_, hi, hn, ?_, by rw [g1006]; exact hnw, by rw [g1006]; exact h8,
    by rw [hg 1143 (by decide), g1006]; exact h43, by rw [hg 1142 (by decide)]; exact h42,
    by rw [hg 1018 (by decide)]; exact h18, T, by rw [g1006]; exact hLT,
    hlb.keep fun q hq => hk q (by rw [hLT]; exact inBlk_sub (fun x hx => by simp [hx]) hq), hns⟩
  · rw [g1006]
    refine hsh.keep (fun j hj => hg j ?_) hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rw [g1006]
    obtain ⟨L0, cap, hL, -⟩ := hsh
    unfold NoWrap at hnw
    exact hgi.keep (fun o ho => hk _ ⟨(g 1006, 24 * w), by rw [hL]; simp,
      by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega,
      by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩)
      fun q ⟨x, hx, h1, h2⟩ => hk q ⟨x, by rw [hL]; simp [hx], h1, h2⟩

/-- The groups' context's blocks: at most `201` (`BlkG`). -/
theorem GCtx.len_le {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)}
    (h : GCtx bks L g d w i Ln ns p ks) : ks.length ≤ 201 := by
  obtain ⟨⟨L0, cap, -, -, -, -, -, -, -, -, -, -, hbg⟩, -⟩ := h
  exact hbg.2.2.2.2

/-- An edge's ghosts that `σl` leaves as they were. -/
theorem gctx_keep [Kraken.Labels] {A B : Cut2} {Sy : SState} {σl : List (Nat × Sym)} (hσ : sigmaOf A B Sy = σl)
    (h : gctxG.all (fun j => sv σl j == .var j) = true) (env : Env) :
    ∀ j ∈ gctxG, gOf (sigmaOf A B Sy) env j = env.vars j := fun j hj => by
  rw [gOf_sv hσ, beq_iff_eq.mp (List.all_eq_true.mp h j hj)]
  rfl

/-- **Shape `i`'s group next** (1817): the groups' context (`GCtx`); region 7 (ghost 108) at shape `i`'s pair, `16 i`
in RCX (41); the blocks' count in RAX (31), not zero. -/
def Q1817 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks, GCtx bks L g d w i Ln ns p ks ∧ g 41 = BitVec.ofNat 64 (16 * i) ∧ g 108 = off (g 1084) (16 * i) ∧
    g 31 = g 1083 ∧ g 1083 ≠ 0

/-- **`malloc(88)`** (3965), a group's first block with no blocks to put in it: the size in RDI (ghost 31). -/
def Q3965 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ _ g _ =>
  g 31 = BitVec.ofNat 64 88

/-- **After `malloc(88)`** (3966): both ways stop. -/
def Q3966 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ _ _ _ => True

/-- A condition `x & x ≠ 0`: `x` is not zero. -/
theorem c_and_ne [Kraken.Labels] {env : Env} {v : Sym} (h : (Sym.bin .and .W64 v v).eval env ≠ (Sym.lit 0).eval env) :
    v.eval env ≠ 0 := by
  have e : (Sym.bin .and .W64 v v).eval env = v.eval env := and_self _
  rw [e] at h
  exact h

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The first shape** (1660 to 1817): the groups' buffer nonnull, the groups' `Vec` empty, shape 0's pair read. -/
theorem e1660_1817 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1660 (BaseB rt S σ0 m0 a c1660 (Q1660 bks)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1660 (.edge c1817 7 (some [(31, .var 1083), (41, .lit 0), (1006, .var 31),
      (1018, .lit 0), (1142, .var 1014), (1143, .var 31), (108, .bin .add .W64 (.var 1084) (.lit 0))])
      (some [⟨0, 152, 8, .lit 0⟩, ⟨0, 1160, 8, .lit 0⟩, ⟨0, 1152, 8, .var 31⟩, ⟨0, 1144, 8, .var 1014⟩,
        ⟨0, 56, 8, .var 31⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1660.envAt k g st.data) k st') (h31 : g 31 ≠ 0) (h83 : g 1083 ≠ 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1817 (BaseB rt S σ0 m0 a c1817 (Q1817 bks 0))
      (gOf (sigmaOf c1660 c1817 lf.S) (c1660.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1660.rs = rsF ++ [] := (List.append_nil _).symm
  have hrs : c1817.rs = rsF ++ [(108, 16)] := rfl
  have hpos : c1817.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1817.rs.length - 7)).all c1817.born.contains = true := by decide
  have hbd : c1817.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [hm]; rfl)
  obtain ⟨w, ⟨p, ks, hsh⟩, hal8, -, -⟩ := hq
  have hgot : got (g 31) (24 * w) = [(g 31, 24 * w)] := by unfold got; split <;> simp_all
  rw [hgot] at hsh
  set g' := gOf (sigmaOf c1660 c1817 lf.S) (c1660.envAt k g st.data) with hg'
  have hsh' := hsh.keep (g' := g') (fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rw [hg', hσ]
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl) hk
  have g1006 : g' 1006 = g 31 := by rw [hg', hσ]; rfl
  have g1084 : g' 1084 = g 1084 := by rw [hg', hσ]; rfl
  have g41 : g' 41 = BitVec.ofNat 64 0 := by rw [hg', hσ]; rfl
  have g108 : g' 108 = g 1084 := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (g 1084) (BitVec.ofNat 64 0) = g 1084
    rw [add_eq]
    exact BitVec.add_zero _
  obtain ⟨L0', cap', hL', -, -, -, -, -, -, -, -, -, hbg'⟩ := id hsh'
  have hlb := hbg'.2.2.1
  obtain ⟨L0, cap, hL, -, h63, -, hw0, hc, -, -, h1014, -⟩ := hsh
  have hnw : NoWrap (g 31) (24 * w) := (hs'.2.2.1.2 (g 31, 24 * w) (by rw [hL]; simp)).2.1.2.1
  refine ⟨fun r b n h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne, fun q hq => ?_, (fun _ hq => by cases hq),
    w, [], [], p, ks, ⟨by rw [g1006, List.nil_append]; exact hsh', hw0, rfl,
      ⟨fun _ hx => (List.not_mem_nil hx).elim, fun j hj => absurd hj (Nat.not_lt_zero _)⟩, by rw [g1006]; exact hnw,
      by rw [g1006]; exact hal8 h31,
      by rw [hg', hσ]; rfl, by rw [hg', hσ]; exact h1014, by rw [hg', hσ]; rfl,
      _, by rw [g1006, List.nil_append]; exact hL', hlb.mono fun x hx => List.mem_cons_of_mem _ hx, rfl⟩, g41,
    by rw [g108, g1084]; simp [off], by rw [hg', hσ]; rfl,
        by rw [show g' 1083 = g 1083 by rw [hg', hσ]; rfl]; exact h83⟩
  · obtain rfl := only7 rfl h7 hb
    rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨(g 1084, 16 * cap), by rw [hL]; simp, by rw [g108], by rw [g108]; dsimp only; omega⟩
  · rw [show c1817.aliases = [(.bin .add .W64 (.var 1084) (.var 41), 7, 0)] from rfl, List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 1084) (g' 41) = (c1817.envAt k g' st'.data).base 7 + BitVec.ofInt 64 0
    rw [Env.base_eq (region7 rfl g'), g108, g1084, g41, add_eq]
    simp

/-- **No blocks for the group** (to 3965): `malloc(88)` for its first block, from a cut `A` with the frame's and the
entry's regions only. -/
theorem e_3965 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {A : Cut2}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} (hrsA : A.rs = rsF ++ [])
    (hlabA : A.labels = labsF) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st (rtRel σ0.own))
    {lf : Leaf} {wl : List Write} (hok : leafOk A (.edge c3965 7 (some [(31, .lit 88)]) (some wl)) lf = true)
    {st' : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c3965 (BaseB rt S σ0 m0 a c3965 Q3965)
      (gOf (sigmaOf A c3965 lf.S) (A.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, -, -⟩ := edge_parts hok
  have hrs : c3965.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c3965.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c3965.rs.length - 7)).all c3965.born.contains = true := by decide
  have hbd : c3965.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L _ _ _ => ?_
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), by rw [hσ]; rfl⟩

/-- **After the groups' `__rust_alloc`** (`c1660`): a stop, no blocks (3965), or the first shape (1817). -/
theorem step_c1660 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1660 (BaseB rt S σ0 m0 a c1660 (Q1660 bks)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c3965 (BaseB rt S σ0 m0 a c3965 Q3965) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1817
        (BaseB rt S σ0 m0 a c1817 (Q1817 bks 0)) g st (rtRel σ0.own)) st := by
  have hw := w1660_ok
  rw [w1660] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, -, h2, h3, h4⟩ := hw
  have h4' := h4
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h4'
  obtain ⟨-, -, -, -, -, -, w, ⟨L0, p, ks, cap, -, -, h63, -, hw0, hc, -, -, h1014, -⟩, -⟩ := hA.p
  have hne : g 1014 ≠ 0 := fun he => by
    have := (ofNat_eq_zero (n := w) (by omega)).mp (h1014.symm.trans he)
    omega
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1660 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => (hne (c_eq_t hl.2.1.1)).elim,
     fun st' hl => .done _ (.inr ⟨_, .inl (e_3965 (A := c1660) h hS (List.append_nil _).symm rfl hA h2 hl)⟩),
     fun st' hl => .done _ (.inr ⟨_, .inr (e1660_1817 h hS hA h3 hl (c_and_ne (c_ne_t hl.2.1.2.2.1))
        (c_and_ne (c_eq_f hl.2.1.1)))⟩),
     fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h4'.2 (by decide) hl.2.2).mono fun _ h => .inl h, trivial⟩

/-- **`malloc(88)`** (3965 to 3966). -/
theorem e3965_3966 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c3965 (BaseB rt S σ0 m0 a c3965 Q3965) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c3965 (.callTo
      { B := c3966, p := 7, res := [(.rax, 31)], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 31)] }) lf = true)
    {st1 : MachineState} (hl : lf.Holds (c3965.envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" 3966) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c3966
      (BaseB rt S σ0 m0 a c3966 Q3966) g' st2 (rtRel σ0.own)) st1 := by
  have h31 : g 31 = BitVec.ofNat 64 88 := by
    obtain ⟨_, _, _, _, _, _, h88⟩ := hA.p
    exact h88
  have hrsA : c3965.rs = rsF ++ [] := (List.append_nil _).symm
  have hrs : c3966.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c3966.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c3966.rs.length - 7)).all c3966.born.contains = true := by decide
  have hbd : c3966.bounds = alignF ++ [] := (List.append_nil _).symm
  have hrdi : (reg st1.data .rdi).toNat = 88 := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 31) (by simp))]
    show (g 31).toNat = 88
    rw [h31]
    rfl
  refine (alloc_stepB h hSr hA hrsA rfl hok hl hstop rfl rfl hrs hpos hborn hbd
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)
    (fun σ => hmal σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; decide, h2⟩) (n := 88) (by decide)
    (al := MallocAligned 88) (fun _ _ hq => by rw [hrdi] at hq; exact hq) ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ σ1 L _ _ _ _ _ _
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), trivial⟩

/-- **`malloc(88)`** (`c3965`): after it, at 3966. -/
theorem step_c3965 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c3965 (BaseB rt S σ0 m0 a c3965 Q3965) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c3966
      (BaseB rt S σ0 m0 a c3966 Q3966) g st (rtRel σ0.own)) st := by
  have hw := w3965_ok
  rw [w3965] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w3965 ⟨rfl, trivial⟩
    ⟨fun st' hl => e3965_3966 h hSr hmal hA h1 hl rfl, trivial⟩

/-- **After `malloc(88)`** (`c3966`): a null block stops at `handle_alloc_error`, else `group[0]` at
`panic_bounds_check`. -/
theorem step_c3966 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c3966 (BaseB rt S σ0 m0 a c3966 Q3966) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) AtStop st := by
  have hw := w3966_ok
  rw [w3966] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h1 h2
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w3966 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => stop_leaf hp hA (by rfl) hl.1 h1.2 (by decide) hl.2.2,
     fun st' hl => stop_leaf hp hA (by rfl) hl.1 h2.2 (by decide) hl.2.2, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
