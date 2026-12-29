module

public import ProverAsm.Bus.X64.Balance.Steps.FilledGroup
public import ProverAsm.Bus.X64.Balance.Steps.Empty

/-!
# `prove_balance`'s groups: the last group into the groups' buffer, the tasks next

With shape `i`'s group written into the groups' buffer's slot `i` (1803), the next shape either has no blocks (to
`malloc(88)` at 3965, `e1803_3965`), or is shape `i + 1` (`e1803_1817`, in `FilledGroup`), or there is none: `i + 1`
is the shapes' count `w`, and the code builds the tasks iterator at `1392(%rsp)` over the `w` shapes and the `w`
groups and calls its first `next` (2280, `e1803_2280`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.BalanceCallees (TasksIt TasksItAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-- A pair kept by `dedupAdj` is one of its list's. -/
theorem mem_of_mem_dedupAdj {x : Nat × Nat} : ∀ {l : List (Nat × Nat)}, x ∈ Model.Bus.Leaves.dedupAdj l → x ∈ l
  | a :: b :: l, h => by
    unfold Model.Bus.Leaves.dedupAdj at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_dedupAdj h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupAdj h)
  | [], h => by simp [Model.Bus.Leaves.dedupAdj] at h
  | [_], h => by simpa [Model.Bus.Leaves.dedupAdj] using h

/-- A shape of the blocks is one of their `(kappa, rows)`. -/
theorem mem_of_mem_shapesOf {ks : List (Nat × Nat)} {x : Nat × Nat} (h : x ∈ shapesOf ks) : x ∈ ks := by
  unfold shapesOf at h
  exact (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp (mem_of_mem_dedupAdj h))).1

/-- The tasks iterator's words, written at 1803 to 2280 (region 0 at 1400). -/
def tasksItW : List Write :=
  [⟨0, 1400, 8, .var 1084⟩, ⟨0, 1416, 8, .var 1143⟩, ⟨0, 1432, 8, .lit 0⟩, ⟨0, 1440, 8, .var 1014⟩,
    ⟨0, 1448, 8, .lit 0⟩, ⟨0, 1496, 1, .lit 2⟩, ⟨0, 1544, 1, .lit 2⟩]

section
variable [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} {b : BitVec 64} {N : Nat}

/-- **The tasks iterator's words** at region 0's `1400`, from its writes: its shapes' buffer (ghost 1084), groups'
buffer (1143), index `0`, shapes' count (1014), no front and no back iterator. -/
theorem tasks_words (hm : Match env Sy d) (hb : env.regions[0]? = some (b, N)) (hN : 1545 ≤ N)
    (hw : tasksItW.all (Newest Sy.mem) = true) {w : Nat} (h14 : env.vars 1014 = BitVec.ofNat 64 w)
    (hw64 : w < 2 ^ 64) :
    let a := b + BitVec.ofNat 64 1400
    UsizeAt d.dmem a (env.vars 1084).toNat ∧ UsizeAt d.dmem (off a 16) (env.vars 1143).toNat ∧
      UsizeAt d.dmem (off a 32) 0 ∧ UsizeAt d.dmem (off a 40) w ∧ UsizeAt d.dmem (off a 48) 0 ∧
      BytesAt d.dmem (off a 96) [2] ∧ BytesAt d.dmem (off a 144) [2] := by
  intro a
  have hw' := List.all_eq_true.mp hw
  have e : ∀ o, off a o = b + BitVec.ofNat 64 (1400 + o) := fun o => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have u := fun {o : Nat} {v : Sym} (ho : o + 8 ≤ N) (hv : (⟨0, o, 8, v⟩ : Write) ∈ tasksItW) =>
    usize_w hm hb ho (hw' _ hv)
  refine ⟨u (o := 1400) (v := .var 1084) (by omega) (by simp [tasksItW]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact u (o := 1416) (v := .var 1143) (by omega) (by simp [tasksItW])
  · rw [e]; exact u (o := 1432) (v := .lit 0) (by omega) (by simp [tasksItW])
  · rw [e]
    have := u (o := 1440) (v := .var 1014) (by omega) (by simp [tasksItW])
    simp only [Sym.eval, h14, toNat_ofNat_lt hw64] at this
    exact this
  · rw [e]; exact u (o := 1448) (v := .lit 0) (by omega) (by simp [tasksItW])
  · rw [e]; exact byte_w hm hb (by omega) (by decide) (hw' ⟨0, 1496, 1, .lit 2⟩ (by simp [tasksItW]))
  · rw [e]; exact byte_w hm hb (by omega) (by decide) (hw' ⟨0, 1544, 1, .lit 2⟩ (by simp [tasksItW]))

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The next shape without blocks** (1803 to 3965): `malloc(88)` for its group's first block. -/
theorem e1803_3965 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1803 (BaseB rt S σ0 m0 a c1803 (Q1803 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1803 l1803_3965 lf = true)
    {st' : MachineState} (hl : lf.Holds (c1803.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c3965 (BaseB rt S σ0 m0 a c3965 Q3965)
      (gOf (sigmaOf c1803 c3965 lf.S) (c1803.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, -, -⟩ := edge_parts hok
  have hrs : c3965.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl fun σ L _ _ _ => ?_
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), by rw [hσ]; rfl⟩

/-- **The last group written, the tasks next** (1803 to 2280): the tasks iterator at `1392(%rsp)` over the `w`
shapes and the `w` groups, at its first `next`. -/
theorem e1803_2280 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1803 (BaseB rt S σ0 m0 a c1803 (Q1803 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1803 l1803_2280 lf = true)
    {st' : MachineState} (hl : lf.Holds (c1803.envAt k g st.data) k st')
    (heq : BinOp.apply .add .W64 (g 32) (BitVec.ofNat 64 1) = g 1014) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2280 (BaseB rt S σ0 m0 a c2280 (Q2280 bks))
      (gOf (sigmaOf c1803 c2280 lf.S) (c1803.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hws := leafOk_edge_ws hok
  have hrsA : c1803.rs = rsF ++ [(107, 24)] := rfl
  have hrs : c2280.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  obtain ⟨w, Ln, ns, p, ks, bs, Lf, L0, hL, hC, hF, h31, hpos, h32, -, -, h107, T0, hLT0, hlb, hns,
    hbs⟩ := hq
  obtain ⟨hsh, hi, hn, hgi, hnwb, h8, h43, h42, h18, -⟩ := hC
  obtain ⟨T, hT, hshT⟩ := hsh.tail
  obtain ⟨L00, cap, hT0, hblks, h63, hwl, hw0, hwc, hpr, h1080, h1014, h1023, hbg⟩ := id hshT
  set env := c1803.envAt k g st.data with henv
  set g' := gOf (sigmaOf c1803 c2280 lf.S) env with hg'
  have hB := hs'.2.2.1
  have hnwL : ∀ x ∈ L, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  set gb := (g 1006, 24 * w) with hgbd
  have hLs : L = (Lf ++ Ln ++ [gb]) ++ T := by rw [hL, hT]; simp
  have hgb : gb ∈ L := by rw [hLs]; simp
  unfold NoWrap at hnwb
  have hw64 : w < 2 ^ 64 := by omega
  have hiw : i + 1 = w := by
    have := congrArg BitVec.toNat heq
    rw [h32, h1014, add_eq, ← BitVec.ofNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt hw64] at this
    exact this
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
  have hsb : (g 1084, 16 * cap) ∈ L := by rw [hLs, hT0]; simp
  have hsw := hnwL _ hsb
  unfold NoWrap at hsw
  dsimp only at hsw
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
  -- the tasks iterator
  have hb0 := region0 hA (c := c1803) (by rw [hrsA, rsF_eq]; rfl) (d := st.data)
  obtain ⟨u0, u16, u32, u40, u48, b96, b144⟩ := tasks_words hl.1 hb0 (by decide)
    (by rw [hws]; decide) (w := w) h1014 hw64
  have hg33 : g' 33 = (rspOf m0 - BitVec.ofNat 64 fsz) + BitVec.ofNat 64 1400 := by
    rw [hg', hσ]
    show (c1803.envAt k g st.data).base 0 + BitVec.ofInt 64 1400 = _
    rw [Env.base_eq hb0]
    rfl
  have hgl : (ns ++ [filledOf bs]).length = w := by rw [List.length_append, hn]; exact hiw
  have hsp0 : g 1084 ≠ 0 := by
    obtain ⟨-, -, hlivex⟩ := hB.2 _ hsb
    exact (hs'.1.2.1.1.2.2 _ hlivex).2.2.1
  have hshw : ∀ j (hj : j < (shapesOf ks).length),
      UsizeAt st'.data.dmem (off (g 1084) (16 * j)) (shapesOf ks)[j].1 := fun j hj => by
    have hu := (hpr.2 j hj).1
    rw [getD_lt (0, 0) hj] at hu
    refine UsizeAt.of_eq hu fun t ht => hkx (Y := [(g 1084, 16 * cap)]) (fun y hy => by
      rw [List.mem_singleton] at hy
      subst hy
      rw [hT0]
      simp) _ ⟨_, List.mem_singleton_self _, ?_, ?_⟩
    · dsimp only
      rw [toNat_add_ofNat _ _ (by rw [off_toNat (by omega)]; omega), off_toNat (by omega)]
      omega
    · dsimp only
      rw [toNat_add_ofNat _ _ (by rw [off_toNat (by omega)]; omega), off_toNat (by omega)]
      omega
  have hkr : KRAt st'.data.dmem p ks :=
    (Scan.keep (i := 0) ⟨hblks.1, hblks.2.1, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
      (hkx fun y hy => by rw [hT0]; simp [hy])).1
  refine ⟨(reg0 (L := L) hrs).1, (reg0 (L := L) hrs).2, (fun _ hq => by cases hq), (fun _ hq => by cases hq),
    p, ks, ns ++ [filledOf bs], ⟨g 1084, g 1006, 0, none⟩, hkr,
    by
      obtain ⟨x, hx, h1, h2⟩ := hblks.2.1
      exact ⟨x, by rw [hLs, hT0]; simp [hx], h1, h2⟩, ?_,
    fun sh hsh => hbg.2.2.2.1 sh (mem_of_mem_shapesOf hsh),
    .inr ⟨_, hsb, Nat.le_refl _, by dsimp only; rw [hwl]; omega⟩,
    .inr ⟨gb, hgb, Nat.le_refl _, by dsimp only [gb]; rw [hgl]⟩, ?_, ?_⟩
  · rw [hg33]
    refine ⟨u0, by rw [show env.vars 1143 = g 1006 from h43] at u16; exact u16, u32, by rw [hwl]; exact u40, u48,
      Nat.zero_le _, b96, b144, hsp0, by rw [hgl, hwl], hpr.1, by rw [hgl]; exact hnwb, hshw, fun j hj => ?_⟩
    obtain ⟨-, -, -, -, h3, -⟩ := hG.2 j hj
    exact h3
  · rw [← List.append_cancel_left (hT.symm.trans hLT0)] at hlb
    exact (hlb.keep (hkx fun y hy => by simp [hy])).mono fun y hy => by rw [hLs]; simp [hy]
  · rw [hns, hbs, ← groupsOf_succ bks (by omega), hiw, groupsOf, ← hwl, List.take_length]

/-- **The groups' slot `i` written** (`c1803`): the tasks next, a shape without blocks, or shape `i + 1`. -/
theorem step_c1803 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1803
      (BaseB rt S σ0 m0 a c1803 (Q1803 bks i)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2280 (BaseB rt S σ0 m0 a
        c2280 (Q2280 bks)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c3965 (BaseB rt S σ0 m0 a c3965 Q3965) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1817
        (BaseB rt S σ0 m0 a c1817 (Q1817 bks (i + 1))) g st (rtRel σ0.own)) st := by
  have hw := w1803_ok
  rw [w1803] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1803 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1803_2280 h hS hA h1 hl (c_eq_t hl.2.1.1))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inl (e1803_3965 h hS hA h2 hl))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inr (e1803_1817 h hS hA h3 hl (c_eq_f hl.2.1.2.1)
       (c_and_ne (c_eq_f hl.2.1.1))))⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
