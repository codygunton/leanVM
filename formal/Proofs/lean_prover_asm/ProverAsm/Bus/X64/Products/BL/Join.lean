module

public import ProverAsm.Bus.X64.Products.BL.Wake

/-!
# `gkr::prove_products_with`: `BL`'s join (directives 787, 790 to 853)

After `drain` (`c787`) the pool is still between the publication and the join (`PoolPub` at
`PubOff`). The join (`c790`'s leaf at `c853`) closes `entry`, frees both locks and clears the
payload's first word (`joinLim`, `JoinOff`; `ok790L`'s `wrote` checks): the pool is ready again
(`PoolMid.join`), the workers' array as at the entry.

- `c787_c790`: to the join, no write;
- `c790_c853`: the join, `PB` after it;
- `c723_c853`: the inline path to the dispatch's end, no write.

`c853` has no pool region: the inline path never reads `POOL`, and after the join the `Pool`'s
bytes are `Hp`'s (`PoolMem`), so the join's writes need no region of `c853` (`pool_edge`'s second case).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open ProverX64V3Clmul.Runtime (PubOff JoinOff)

set_option Elab.async false

@[expose] public section

/-- `n` bytes of `x`'s low ones are the word `x`. -/
theorem wordAt_bytes {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (Sym.byteOf x))) (hx : x.toNat < 256 ^ n) :
    WordAt d a n x.toNat := by
  refine wordAt_of_digits hx fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

/-- The join's writes: `entry` and the `Pool`'s words at `JoinOff`. -/
theorem joinLim_ok : ∀ q ∈ joinLim, StackLim q = true ∨
    (q.1 = 25 ∧ q.2.2 ≤ 640 ∧ ∀ i, q.2.1 ≤ i → i < q.2.2 → PubOff i ∨ JoinOff i) := by
  intro q hq
  simp only [joinLim, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals exact .inr ⟨rfl, by decide, fun i h1 h2 => .inr (by dsimp only at h1 h2; unfold JoinOff; omega)⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **To the join** (`c787`'s leaf at `c790`): no write; the cut's facts `Y` (giving `XP`) made
`Y'` (`hY`). -/
theorem c787_c790 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (hpw : Apart pool poolBytes wp (workerBytes * T)) (hpk : ParkerApart pool wp T m0.dmem)
    (t : Fin 3) {Y Y' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hYp : ∀ σ g d, Y σ g d → XP σ0 m0 T sc.lines a t pool σ g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c787 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T dtpoff sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff) Y g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c787 t.val).i (c787 t.val).S).getD [])
    (hstop : l.stop = .at 790) {st' : MachineState} (hm : Match ((c787 t.val).envAt k g st.data) l.S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (c790 t.val).i))
    (hY : ∀ σr, Y σr g st.data → XP σ0 m0 T sc.lines a t pool σr g st'.data → Y' σr g st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c790 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T dtpoff sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff) Y' g d)
      (gOf [] ((c787 t.val).envAt k g st.data)) st' := by
  have hall := okPool t.val t.isLt
  simp only [Bool.and_eq_true] at hall
  have h := List.all_eq_true.mp hall.1.2 l hl
  simp only [ok787L] at h
  rw [hstop] at h
  simp only [bne_self_eq_false, Bool.false_or] at h
  exact pub_edge hpre hS hpw hpk cB_std cB_std rfl rfl rfl rfl (fun g => R.cut3_task g) (fun g => R.cut3_task g)
    hYp hA hm hpc h rfl (fun q hq => by cases hq) (fun _ _ => rfl) (fresh2_none (Nat.le_of_eq rfl))
    (fun q hq => by
      change q ∈ [((.var 69 : Sym), 25, (0 : Int))] at hq
      rw [List.mem_singleton] at hq
      subst hq
      exact alias69 rfl _ _)
    (dispC_noBounds (List.drop_eq_nil_of_le (by simp [cB, cut3, cut2, alignB, constAl, consts_length]))) hY

/-- **The join** (`c790`'s leaf at `c853`): `entry` closed, both locks' futex words and the payload's
first word `0` (`wrote`); the pool ready again (`PoolMid.join`), the array as at the entry; the
cut's facts `Y` (giving `XP`) made `Y'` (`hY`, given the writes' `HeapFree` frame). -/
theorem c790_c853 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (hpw : Apart pool poolBytes wp (workerBytes * T)) (hpk : ParkerApart pool wp T m0.dmem)
    (t : Fin 3) {Y Y' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hYp : ∀ σ g d, Y σ g d → XP σ0 m0 T sc.lines a t pool σ g d) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c790 t.val)
      (fun g d => Base m0 g d ∧ PBP rt S σ0 m0 T dtpoff sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff) Y g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c790 t.val).i (c790 t.val).S).getD [])
    (hstop : l.stop = .at 853) {st' : MachineState} (hm : Match ((c790 t.val).envAt k g st.data) l.S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (c853 t.val).i))
    (hY : ∀ σr, RtBP rt S σ0 m0 T sc a t.val (PoolPub σ0 m0 T pool wp cell sc a PubOff) σr g st.data →
      Y σr g st.data → ∀ {W : BitVec 64 → Prop}, SameOutside st.data.dmem st'.data.dmem W →
      Kept st.data.dmem st'.data.dmem → (∀ x, W x → scratchRet m0 S x ∨ HeapFree σ0 m0 T sc a x) →
      Y' σr g st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c853 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val Y' g d)
      (gOf [] ((c790 t.val).envAt k g st.data)) st' := by
  have hall := okPool t.val t.isLt
  simp only [Bool.and_eq_true] at hall
  have h := List.all_eq_true.mp hall.2 l hl
  simp only [ok790L, Bool.and_eq_true] at h
  have hok := h.2
  rw [hstop] at hok
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨hok, w536⟩, w544⟩, w552⟩ := hok
  let env := (c790 t.val).envAt k g st.data
  obtain ⟨σ, -, hy⟩ := hA.p.2.rt
  have h69 : g 69 = pool := (hYp _ _ _ hy).2
  have hb25 : env.regions[25]? = some (pool, 640) := by
    rw [← h69]; exact pool_region rfl g
  have hw : ∀ {o n : Nat}, o + n ≤ 640 → n ≤ 8 → wrote o0 o n (.lit 0) l.S = true →
      WordAt st'.data.dmem (pool + BitVec.ofNat 64 o) n 0 := fun ho hn hw' => by
    have := wordAt_bytes (n := _) (hm.bytesAt_write hb25 ho (v := .lit 0)
      (ProverX64V3Clmul.Runtime.wroteAt_get hw')) (by
        show (0 : Nat) < 256 ^ _
        exact Nat.pow_pos (by decide))
    exact this
  have hl0 := hw (o := 536) (by decide) (by decide) w536
  have hpl0 := hw (o := 544) (by decide) (by decide) w544
  have hpy0 := hw (o := 552) (by decide) (by decide) w552
  exact pool_edge hpre hS hpw hpk cB_std cB_std rfl rfl (.inr rfl) (fun g => R.cut3_task g) (fun g => R.cut3_task g)
    (X := fun i => PubOff i ∨ JoinOff i) hA h69 hm hpc hok rfl (fun q hq => (joinLim_ok q hq).imp_right .inl)
    (fun _ _ => rfl) (fresh2_none (Nat.le_of_eq rfl)) (fun q hq => by simp [cB, cut3, cut2] at hq)
    (dispC_noBounds (List.drop_eq_nil_of_le (by simp [cB, cut3, cut2, alignB, constAl, consts_length])))
    fun σr hB hy hW hnarr hRF hso hk => ⟨⟨(PoolMid.write hpre hpw (hB.pool.1.mono fun _ h => .inl h) hk hso hW).join
      (fun _ h => h) hl0 hpl0 hpy0, fun q hq => (hso q fun hl => hnarr q hl hq).trans (hB.pool.2 q hq)⟩,
      hY σr hB hy hso hk hRF⟩

omit [Host] in
/-- **The inline path's leaves to `c853`** (`ok723_t`). -/
theorem ok723 : ∀ t < 3, ((run code jumpTargets stops (c723 t).i (c723 t).S).getD []).all (fun l =>
    l.stop != .at 853 || edgeOk2 [] (c723 t) (c853 t) 25 l.S []) = true
  | 0, _ => ok723_0
  | 1, _ => ok723_1
  | 2, _ => ok723_2
  | _ + 3, h => absurd h (by omega)

/-- **The inline path to the end of the dispatch** (`c723`'s leaf at `c853`): no write, no ghost
set; `X723` kept. -/
theorem c723_c853 (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    (t : Fin 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c723 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (X723 σ0 m0 T sc.lines a t) g d) g st)
    {l : Leaf} (hl : l ∈ (run code jumpTargets stops (c723 t.val).i (c723 t.val).S).getD [])
    (hstop : l.stop = .at 853) {st' : MachineState} (hm : Match ((c723 t.val).envAt k g st.data) l.S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (c853 t.val).i)) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) (c853 t.val)
      (fun g d => Base m0 g d ∧ PB rt S σ0 m0 T pool wp cell dtpoff sc a t.val (X723 σ0 m0 T sc.lines a t) g d)
      (gOf [] ((c723 t.val).envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hpb := hA.p.2
  have hAs : Std (c723 t.val) := cB_std
  have hBs : Std (c853 t.val) := cB_std
  let env := (c723 t.val).envAt k g st.data
  have hok := List.all_eq_true.mp (ok723 t.val t.isLt) l hl
  rw [hstop] at hok
  simp only [bne_self_eq_false, Bool.false_or] at hok
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hR : ∀ x, InLim env [] x → scratchRet m0 S x := fun _ h => (not_inLim_nil h).elim
  have hb' : Base m0 (gOf [] env) st'.data := Base.next (fun _ _ => rfl) hb (hm.df.trans hb.df)
  refine pstep hpre hS hAs hBs hA hm hpc hok (by decide) (fun q hq => ?_)
    (fresh2_none (Nat.le_of_eq (rfl : (c853 t.val).rs.length = 25))) (fun q hq => ?_) (fun q hq => ?_)
    (PB.stack hpre hpb hb' (fun _ _ => rfl) hso hk hR fun σ hB ⟨hxn, h85, cur, hlen, hst, hes⟩ =>
      ⟨hxn.stack hpre hB (fun _ _ => rfl) hso hk hR, h85, cur, hlen, hst, R.EsAt.keep hes hso fun _ _ => not_inLim_nil⟩)
  · simp only [show (c723 t.val).dirty.tail = [(24, 0, 1)] from rfl, List.append_nil, List.mem_singleton] at hq
    subst hq
    exact .inr fun x h => .inl (R.task_dirty (R.cut3_task g) (R.cut3_task _)
      (show (24, 0, 1) ∈ [(0, 0, 48), (24, 0, 1)] by simp) rfl h)
  · simp [c853, dispC, cB, cut3, cut2] at hq
  · exact absurd hq (by
      rw [List.drop_eq_nil_of_le (by simp [c853, dispC, cB, cut3, cut2, alignB, constAl, consts_length])]
      exact List.not_mem_nil)

end

end

end ProverAsm.Bus.X64.Products.BL
