module

public import ProverAsm.Bus.X64.Products.BL.Drain
public import ProverAsm.Model.Gkr.Products.Levels

/-!
# `gkr::prove_products_with`: `BL`'s dispatch's end (directive 853 on)

At `c853` the dispatch is done, inline (`c723_c853`) or joined (`c790_c853`): `next`'s block holds the
level's products (`X723`). With no tail (the level's length a multiple of four, `rem0`) the walk
goes to `c992`, `layers[level + 2]`'s header (ghost 79, `a992`) to take `next`.

- `ok853`: `c853`'s leaf at `c992`, per tree;
- `a992_eval`, `rem0_eval`: the header's address and the condition;
- `X992`: at `c992`, `X723`, no tail, the header;
- `c853_c992`: the edge, the header a new region in `layers`' block (`R.fresh_born`).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **`c853`'s leaves at `c992`** (`ok853_t`). -/
theorem ok853 : ∀ t < 3, ((run code jumpTargets stops (c853 t).i (c853 t).S).getD []).all (fun l =>
    l.stop != .at 992 || (σOf [] (c853 t) (c992 t) l.S == [(79, a992)] &&
      edgeOk2 [(79, a992)] (c853 t) (c992 t) 25 l.S [(24, 0, 1)] && l.conds == [(rem0, true)])) = true
  | 0, _ => ok853_0
  | 1, _ => ok853_1
  | 2, _ => ok853_2
  | _ + 3, h => absurd h (by omega)

/-- **`layers[level + 2]`'s header** (`a992`), the next level below `64`. -/
theorem a992_eval [Kraken.Labels] (env : Env) (h72 : (env.vars 72).toNat < 64) :
    a992.eval env = off (env.vars 44) (24 * (env.vars 72).toNat) := by
  simp only [a992, x3, Sym.eval, BinOp.apply, low_W64, ext_W64, off]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  rw [Nat.mod_eq_of_lt (a := 2) (by decide), Nat.mod_eq_of_lt (a := 8) (by decide),
    Nat.mod_eq_of_lt (a := (env.vars 72).toNat * 2) (by omega),
    Nat.mod_eq_of_lt (a := (env.vars 72).toNat + (env.vars 72).toNat * 2) (by omega),
    Nat.mod_eq_of_lt (a := ((env.vars 72).toNat + (env.vars 72).toNat * 2) * 8) (by omega),
    Nat.mod_eq_of_lt (a := 24 * (env.vars 72).toNat) (by omega)]
  omega

/-- `a992` reads ghosts 44 and 72 only. -/
theorem a992_congr [Kraken.Labels] {e1 e2 : Env} (h44 : e1.vars 44 = e2.vars 44) (h72 : e1.vars 72 = e2.vars 72) :
    a992.eval e1 = a992.eval e2 := by
  simp only [a992, x3, Sym.eval, h44, h72]

/-- **No tail** (`rem0`): the level's length (62) a multiple of four. -/
theorem rem0_eval [Kraken.Labels] {env : Env} (h : rem0.eval env = true) : (env.vars 62).toNat % 4 = 0 := by
  have e : (env.vars 62 &&& 3#64 = 0#64) ↔ (env.vars 62).toNat % 4 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, show (3#64).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  simp only [rem0, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, BitVec.and_self, beq_iff_eq] at h
  exact e.mp h

/-- **At `c992`** of tree `t`: `X723`, the level's length a multiple of four, `layers[level + 2]`'s
header (ghost 79). -/
def X992 (σ0 : RtState) (m0 : MachineData) (T : Nat) (lines : Nat → BitVec 64 × Nat) (a : ProductsArgs)
    (t : Fin 3) : RtState → (Nat → BitVec 64) → MachineData → Prop :=
  fun σ g d => X723 σ0 m0 T lines a t σ g d ∧ (g 62).toNat % 4 = 0 ∧ g 79 = off (g 44) (24 * (g 72).toNat)

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **`X723` across writes to the stack and off the heap** (`OffHeap`), under ghosts that keep its
(`XN`'s, 85). -/
theorem X723.frameT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {t : Fin 3}
    {σ : RtState} {g g' : Nat → BitVec 64} {d d' : MachineData} (hB : RtB rt S σ0 m0 T pool wp cell sc a t.val σ g d)
    (h : X723 σ0 m0 T sc.lines a t σ g d)
    (hg : ∀ j, (j = 44 ∨ j = 58 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 72 ∨ j = 84 ∨ j = 85 ∨ (∃ t, j = E.blkG t) ∨
      (111 ≤ j ∧ j < 120)) → g' j = g j)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W) (hk : Kept d.dmem d'.dmem)
    (hR : ∀ x, W x → scratchRet m0 S x ∨ OffHeap σ0 m0 T pool wp cell sc a x) :
    X723 σ0 m0 T sc.lines a t σ g' d' := by
  obtain ⟨hxn, h85, cur, hlen, hst, hes⟩ := h
  have hnb := hxn.next
  simp only [NextBlk] at hnb
  have hlt : (LeanVM.Prover.mulPairsA (LeanVM.Prover.mulPairsA cur.toArray)).toList.length ≤
      ((g 62).toNat / 4 + (g 84).toNat + 3) / 4 * 4 := by
    simp only [Array.length_toList, ProverAsm.Model.Gkr.size_mulPairsA, List.size_toArray, hlen]
    omega
  refine ⟨hxn.frameT hpre hB (fun j hj => hg j (by
      rcases hj with h | h | h | h | h | h | h | h | h <;> tauto)) hs hk hR,
    by rw [hg 85 (by simp), hg 62 (by simp), hg 84 (by simp)]; exact h85, cur,
    by rw [hg 62 (by simp)]; exact hlen, by rw [hg 58 (by simp)]; exact hst, ?_⟩
  rw [hg 60 (by simp)]
  refine R.EsAt.keep hes hs fun i hi hw => ?_
  have hy := (hnb.2.1.2.2 i (by omega)).1.imp_right taken_freed
  rcases hR _ hw with hst' | ho
  · exact rtMemT_not_stack hpre hy hst'
  · exact ho.not_heap hy

/-- **`c853 → c992`**, no tail (`rem0`): `layers[level + 2]`'s header (79, `a992`), a new region in
`layers`' block (born: the block was handed out during the call, `R.fresh_born`); the only write
`IN_TASK`'s byte; `X992`. -/
theorem c853_c992 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (t : Fin 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c853 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (X723 σ0 m0 T sc.lines a t) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c853 t.val).i (c853 t.val).S).getD [])
    (hstop : l.stop = .at 992) {st' : MachineState} (hm : Match ((c853 t.val).envAt k g st.data) l.S st'.data)
    (hc : CondsOk ((c853 t.val).envAt k g st.data) l.conds) (hpc : st'.pc = Host.addrOf (k + (c992 t.val).i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c992 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (X992 σ0 m0 T sc.lines a t) g d)
      (gOf [(79, a992)] ((c853 t.val).envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpb := hA.p.2
  have hAs : Std (c853 t.val) := cB_std
  have hBs : Std (c992 t.val) := cB_std
  let env := (c853 t.val).envAt k g st.data
  have hok' := List.all_eq_true.mp (ok853 t.val t.isLt) l hl
  rw [hstop] at hok'
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok'
  obtain ⟨⟨-, hok⟩, hcs⟩ := hok'
  have hkeys : KeepsBase [(79, a992)] = true := by decide
  have hout : ∀ j, j ≠ 79 → gOf [(79, a992)] env j = g j := fun j hj =>
    gOf_out (fun q hq => by rw [List.mem_singleton.mp hq]; exact Ne.symm hj) env
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  /- the leaf writes `IN_TASK`'s byte -/
  have hR : ∀ x, InLim env [(24, 0, 1)] x → scratchRet m0 S x ∨ OffHeap σ0 m0 T pool wp cell sc a x := by
    intro x hx
    obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hx
    obtain rfl := List.mem_singleton.mp hq
    change ((c853 t.val).regions g)[24]? = some (b, sz) at hrb
    have e24 : ((c853 t.val).regions g)[24]? = some (g taskG, 1) := R.cut3_task g
    rw [e24] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    obtain rfl : x = g taskG := BitVec.eq_of_toNat_eq (by simp only at h1 h2; omega)
    rw [hpb.task]
    exact .inr (task_off hpre)
  have hb' : Base m0 (gOf [(79, a992)] env) st'.data := Base.next (fun j hj => gOf_base hkeys hj) hb (hm.df.trans hb.df)
  /- the facts at `c853`: the next level, `layers`' block -/
  obtain ⟨σ, hB, hx⟩ := hpb.rt
  have hxn := hx.1
  have h72 : (g 72).toNat ≤ a.D := hxn.loop.le
  have hD := hpb.D64
  have hrem : (g 62).toNat % 4 = 0 := by
    rw [hcs] at hc
    exact rem0_eval hc.1
  have h79 : gOf [(79, a992)] env 79 = off (g 44) (24 * (g 72).toNat) := a992_eval env (by show (g 72).toNat < 64; omega)
  obtain ⟨hlv44, hnew44, -⟩ := hxn.loop.built
  have hnw44 := hnew44.2.1
  unfold NoWrap at hnw44
  have hhdr : ∀ i < 24, off (g 44) (24 * (g 72).toNat) + BitVec.ofNat 64 i =
      g 44 + BitVec.ofNat 64 (24 * (g 72).toNat + i) := fun i _ => by rw [off, addr_add]
  have ho : (off (g 44) (24 * (g 72).toNat)).toNat = (g 44).toNat + 24 * (g 72).toNat := by
    rw [off, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 24 * (g 72).toNat) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hg : ∀ j, (j = 26 ∨ j = taskG ∨ (∃ t, j = E.blkG t) ∨ (420 ≤ j ∧ j < 427) ∨ (111 ≤ j ∧ j < 120)) →
      gOf [(79, a992)] env j = g j := fun j hj => hout j (by
    rcases hj with rfl | rfl | ⟨t', rfl⟩ | hj | hj <;> first | decide | (fin_cases t' <;> decide) | omega)
  have hdirty : (24, 0, 1) ∈ (c992 t.val).dirty := by simp [c992, cB, cut3, cut2]
  have e25 : ((c992 t.val).regions (gOf [(79, a992)] env))[25]? = some (off (g 44) (24 * (g 72).toNat), 24) := by
    rw [R.regions_some (rfl : (c992 t.val).rs[25]? = some (79, 24)), h79]
  refine pstep hpre hS hAs hBs hA hm hpc hok hkeys (fun q hq => ?_) (fun r hr b n hbr => ?_)
    (fun q hq => ?_) (fun q hq => ?_)
    (hpb.frameT hpre hb' hg hso hk hR fun σ' hB' hx' =>
      ⟨hx'.frameT hpre hB' (fun j hj => hout j (by
        rcases hj with h | h | h | h | h | h | h | h | ⟨t', rfl⟩ | h <;> first | omega | (fin_cases t' <;> decide)))
        hso hk hR, by rw [hout 62 (by decide)]; exact hrem,
        by rw [h79, hout 44 (by decide), hout 72 (by decide)]⟩)
  · obtain rfl : q = (24, 0, 1) := by
      rw [show (c853 t.val).dirty.tail ++ [(24, 0, 1)] = [(24, 0, 1), (24, 0, 1)] from rfl] at hq
      rcases List.mem_cons.mp hq with h | h
      · exact h
      · exact List.mem_singleton.mp h
    exact .inr fun x h => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _) hdirty (hout taskG (by decide)) h)
  · /- the header: a new region in `layers`' block -/
    obtain rfl : r = 25 := by
      have := R.regions_lt hbr
      rw [show (c992 t.val).rs.length = 26 from rfl] at this
      omega
    rw [e25] at hbr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hbr)
    exact R.fresh_born hpre hS hAs hBs (fun r hr => by simp [c853, dispC, cB, cut3, cut2] at hr; omega) hA
      (fun j hj => gOf_base hkeys hj) hb' (R.cut3_task _) (by rw [hout taskG (by decide)]; exact hpb.task)
      (by simp [c992, cB, cut3, cut2, o0, own]) (by decide)
      (fun i hi => by rw [hhdr i hi]; exact hk _ (hnew44.1 _ (by omega)))
      (by unfold NoWrap; rw [ho]; omega)
      (fun i hi => by
        rw [hhdr i hi]
        rcases (hnew44.2.2 (24 * (g 72).toNat + i) (by omega)).1 with (h | h | h) | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (line_blocks h)))
        · exact .inr (.inr (.inl (taken_freed h))))
      fun r2 b2 n2 hne h24 hb2 => absurd (R.regions_lt hb2) (by
        rw [show (c992 t.val).rs.length = 26 from rfl]
        omega)
  · have e : (c992 t.val).aliases.tail = [(a992, 25, 0)] := rfl
    rw [e, List.mem_singleton] at hq
    subst hq
    show a992.eval _ = _
    rw [Env.base_eq e25]
    refine Eq.trans ?_ (BitVec.add_zero _).symm
    rw [← h79]
    have e44 : ((c992 t.val).envAt k (gOf [(79, a992)] env) st'.data).vars 44 = env.vars 44 := hout 44 (by decide)
    have e72 : ((c992 t.val).envAt k (gOf [(79, a992)] env) st'.data).vars 72 = env.vars 72 := hout 72 (by decide)
    exact a992_congr e44 e72
  · exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [c992, cB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)

end

end

end ProverAsm.Bus.X64.Products.BL
