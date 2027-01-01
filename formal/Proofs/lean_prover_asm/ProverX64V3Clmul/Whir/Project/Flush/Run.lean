module

public import ProverX64V3Clmul.Whir.Project.Flush.Checks

/-!
# `basis::flush`: the run

`flush_run`: called with one ring by another function of the claim, `flush` adds the pending fold times the mass to the sums, clears the tag and the mass, and returns. It writes nothing else of
the claim's blocks.
-/

namespace ProverX64V3Clmul.Whir.Project.Flush

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project ProverX64V3Clmul.Whir.Project.Walk
open ProverX64V3Clmul.Whir.BasisFlush
open ProverX64V3Clmul.Whir.ChunkWalk (limb limb_zero limb_add apart_of)
open ProverAsm.Field.Lanes (tab0 tab1)

@[expose] public section

/-- **What `flush` is given**: the ring's pending fold at `pf` (its tag `b`, then the elements), the mass at `pm`, the sums at `ps`, in blocks of the claim. -/
structure Arg (new : List (BitVec 64 × Nat)) (pf pm ps : BitVec 64) (b : Bool) (f : Nat → E) (m : E) (s : Nat → E) (d : DataMem) : Prop where
  bf : Bl new pf 1544
  bm : Bl new pm 24
  bs : Bl new ps 1536
  s1 : Apart pf 1544 pm 24
  s2 : Apart pf 1544 ps 1536
  s3 : Apart pm 24 ps 1536
  tag : W8 d pf (if b then 1#64 else 0#64)
  fold : b = true → Els d (pf + 8#64) 64 f
  mass : Els d pm 1 fun _ ↦ m
  sums : Els d ps 64 s

/-- The bytes that it writes. -/
def Wf (pf pm ps : BitVec 64) (q : BitVec 64) : Prop := InRange pf 8 q ∨ InRange pm 24 q ∨ InRange ps 1536 q

/-- **What it leaves.** -/
structure Res (pf pm ps : BitVec 64) (b : Bool) (f : Nat → E) (m : E) (s : Nat → E) (d : DataMem) : Prop where
  tag : W8 d pf 0
  mass : Els d pm 1 fun _ ↦ 0
  sums : Els d ps 64 fun i ↦ s i + if b then f i * m else 0

/-- **The code's constants**, which the claim reads: `memcpy`'s slot and the table of the products. -/
structure Cst [Kraken.Labels] (x : Fx) : Prop where
  got : In x.Rd (gotAddr "memcpy") 8
  gotW : W8 x.m0.dmem (gotAddr "memcpy") (Kraken.label! "memcpy").toBitVec
  tab : In x.Rd (addrOf ".LCPI731_0") 32
  tabA : (addrOf ".LCPI731_0").toNat % 2 ^ 5 = 0
  tabW : ∀ j < 4, W8 x.m0.dmem (addrOf ".LCPI731_0" + BitVec.ofNat 64 (8 * j)) (BitVec.ofNat 64 (if j % 2 = 0 then tab0 else tab1))

/-- The ghosts of the regions. -/
def G [Kraken.Labels] (pf pm ps : BitVec 64) : Nat → BitVec 64
  | 18 => gotAddr "memcpy"
  | 19 => addrOf ".LCPI731_0"
  | 20 => pf
  | 21 => pm
  | 22 => ps
  | _ => 0

/-- The ghosts at each cut. -/
def Gh [Kraken.Labels] (pf pm ps : BitVec 64) (g : Nat → BitVec 64) : Prop := ∀ j, 18 ≤ j → j < 23 → g j = G pf pm ps j

/-- After the copy. -/
structure Q46 [Kraken.Labels] (x : Fx) (new : List (BitVec 64 × Nat)) (pf pm ps : BitVec 64) (f : Nat → E) (m : E) (s : Nat → E) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  gh : Gh pf pm ps g
  tag : W8 d.dmem pf 0
  copy : Els d.dmem (g 17 + 320#64) 64 f
  mass : Els d.dmem pm 1 fun _ ↦ m
  sums : Els d.dmem ps 64 s
  same : Same x new x.m0.dmem d.dmem (Wf pf pm ps)

end

public section

variable [Host] {x : Fx} {k : Nat} {new : List (BitVec 64 × Nat)} {pf pm ps : BitVec 64} {b : Bool} {f s : Nat → E} {m : E}

theorem gh0 : Gh pf pm ps (g0 x (G pf pm ps)) := fun j h1 _ ↦ ite_eq_right (by omega)

/-- **The regions of a cut** are those of the argument. -/
theorem good (hx : Ok x) (hF : x.F = 1904) (hC : Cst x) {d : DataMem} (ha : Arg new pf pm ps b f m s d) {B : Cut2} {W : List Write}
    (hs : Shape { L0 with words := W } [] [] owR B) {g : Nat → BitVec 64} (hg : Gh pf pm ps g) {d' : MachineData} (hp : Hp x new d') : Regs x B new g := by
  have e : ∀ j, 18 ≤ j → j < 23 → g j = G pf pm ps j := hg
  have a1 := ha.s1
  have a2 := ha.s2
  have a3 := ha.s3
  unfold Apart at a1 a2 a3
  refine hs.good hF.symm (by show ∀ o ∈ [24], _; decide) (fun p hp ↦ ?_) hx hp ⟨?_, ?_, trivial⟩ trivial ⟨.inr ?_, .inr ?_, .inr ?_, trivial⟩ ?_ ⟨trivial, trivial, trivial, trivial⟩
  · obtain rfl : p = (2, 5) := List.mem_singleton.mp hp
    exact ⟨by decide, by decide, (19, 32), rfl, by rw [e 19 (by decide) (by decide)]; exact hC.tabA⟩
  · show In x.Rd (g 18) 8; rw [e 18 (by decide) (by decide)]; exact hC.got
  · show In x.Rd (g 19) 32; rw [e 19 (by decide) (by decide)]; exact hC.tab
  · show Bl new (g 20) 8; rw [e 20 (by decide) (by decide)]; exact Bl.sub0 ha.bf (by decide) (by decide)
  · show Bl new (g 21) 24; rw [e 21 (by decide) (by decide)]; exact ha.bm
  · show Bl new (g 22) 1536; rw [e 22 (by decide) (by decide)]; exact ha.bs
  · simp only [owR, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff, implies_true, and_true, List.Pairwise.nil]
    rw [e 20 (by decide) (by decide), e 21 (by decide) (by decide), e 22 (by decide) (by decide)]
    simp only [G, Apart]
    omega

/-- **The entry is at the first cut.** -/
theorem enter (hx : Ok x) (hF : x.F = 1904) (hC : Cst x) (hp : Hp x new x.m0) (ha : Arg new pf pm ps b f m s x.m0.dmem) (h1 : reg x.m0 .rdi = pf) (h2 : reg x.m0 .rsi = 1)
    (h3 : reg x.m0 .rdx = pm) (h4 : reg x.m0 .rcx = 1) (h5 : reg x.m0 .r8 = ps) (h6 : reg x.m0 .r9 = 64) :
    HAt x k c0 new (fun g _ ↦ Gh pf pm ps g) (g0 x (G pf pm ps)) ⟨x.m0, Host.addrOf k⟩ := by
  have hb : ∀ (r : Nat) (p : Nat × Nat), c0.rs[r]? = some p → (c0.envAt k (g0 x (G pf pm ps)) x.m0).base r = g0 x (G pf pm ps) p.1 := fun r p h ↦
    Env.base_eq (show (c0.regions _)[r]? = some (_, p.2) by rw [Cut.regions_get, h]; rfl)
  have zp : ∀ r, Sym.eval (c0.envAt k (g0 x (G pf pm ps)) x.m0) (.ptr r 0) = (c0.envAt k (g0 x (G pf pm ps)) x.m0).base r := fun r ↦ BitVec.add_zero _
  refine .enter hx hp (good hx hF hC ha (L0.cut_shape _ _ _ _ _ _ _ _ _) gh0 hp) rfl rfl (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) gh0
  · rw [hF]
    simp only [c0, Lay.cut, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr (h1.trans ((zp 3).trans (hb 3 (20, 8) rfl)).symm))
    · exact .inr (.inr h2)
    · exact .inr (.inr (h3.trans ((zp 4).trans (hb 4 (21, 24) rfl)).symm))
    · exact .inr (.inr h4)
    · exact .inr (.inr (h5.trans ((zp 5).trans (hb 5 (22, 1536) rfl)).symm))
    · exact .inr (.inr h6)
    all_goals exact .inr (.inl rfl)
  · rw [hF]
    have t : ∀ j < 4, ∀ i < 8, x.m0.dmem.get? ((c0.envAt k (g0 x (G pf pm ps)) x.m0).base 2 + BitVec.ofNat 64 (8 * j + i)) =
        some (byteOf (BitVec.ofNat 64 (if j % 2 = 0 then tab0 else tab1)) i) := fun j hj i hi ↦ by
      rw [hb 2 (19, 32) rfl]; exact (hC.tabW j hj).get hi
    simp only [c0, Lay.cut, L0, baseW, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · refine .inr fun i hi ↦ ?_
      rw [hb 1 (18, 8) rfl, Nat.zero_add]; exact hC.gotW i hi
    · exact .inr (t 0 (by decide))
    · exact .inr (t 1 (by decide))
    · exact .inr (t 2 (by decide))
    · exact .inr (t 3 (by decide))
  · simp only [c0, Lay.cut, L0, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hb 1 (18, 8) rfl
    · exact hb 2 (19, 32) rfl

/-- **`flush`'s run.** -/
theorem flush_run (hx : Ok x) (hF : x.F = 1904) (hC : Cst x) (hS : x.c.rt.budget + 1904 ≤ x.S1) (hp : Placed code k) (hh : Hp x new x.m0) (ha : Arg new pf pm ps b f m s x.m0.dmem)
    (h1 : reg x.m0 .rdi = pf) (h2 : reg x.m0 .rsi = 1) (h3 : reg x.m0 .rdx = pm) (h4 : reg x.m0 .rcx = 1) (h5 : reg x.m0 .r8 = ps) (h6 : reg x.m0 .r9 = 64) :
    Eventually (x.c.tr (new ++ x.old)) (fun st ↦ st.pc = retOf x.m0 ∧ rspOf st.data = rspOf x.m0 + 8#64 ∧ (∀ r, calleeSaved r = true → st.data.regs.get64 r = x.m0.regs.get64 r) ∧
      Hp x new st.data ∧ Same x new x.m0.dmem st.data.dmem (Wf pf pm ps) ∧ Res pf pm ps b f m s st.data.dmem) ⟨x.m0, Host.addrOf k⟩ := by
  have hA := enter (k := k) hx hF hC hh ha h1 h2 h3 h4 h5 h6
  obtain ⟨wf, bf⟩ := Bl.byte hh ha.bf
  obtain ⟨wm, bm⟩ := Bl.byte hh ha.bm
  obtain ⟨ws, bs⟩ := Bl.byte hh ha.bs
  have wf8 : NoWrap pf 8 := by unfold NoWrap at wf ⊢; omega
  have hb : ∀ (A : Cut2) (g : Nat → BitVec 64) (d : MachineData) (r : Nat) (p : Nat × Nat), A.rs[r]? = some p → (A.envAt k g d).regions[r]? = some (g p.1, p.2) := fun A g d r p h ↦ by
    show (A.regions g)[r]? = _; rw [Cut.regions_get, h]; rfl
  have lw : ∀ {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {r lo hi : Nat} {p : Nat × Nat} {q : BitVec 64}, A.rs[r]? = some p → InLim (A.envAt k g d) [(r, lo, hi)] q →
      (g p.1).toNat + lo ≤ q.toNat ∧ q.toNat < (g p.1).toNat + hi := fun {A g d r lo hi p q} hr hq ↦ by
    obtain ⟨t, ht, bb, sz, hh, e1, e2⟩ := hq
    obtain rfl := List.mem_singleton.mp ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((hb A g d r p hr).symm.trans hh))
    exact ⟨e1, e2⟩
  have e20 : g0 x (G pf pm ps) 20 = pf := rfl
  have e21 : g0 x (G pf pm ps) 21 = pm := rfl
  have e22 : g0 x (G pf pm ps) 22 = ps := rfl
  have ef : ∀ q, InRange pf 8 q → InRange pf 1544 q := fun q hq ↦ by rw [inRange_iff wf8] at hq; rw [inRange_iff wf]; omega
  -- the tag's bit
  have hc : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 3 0 1) (.lit 1)) (.lit 0)).eval (c0.envAt k (g0 x (G pf pm ps)) x.m0) = !b := by
    have hl := load1 (env := c0.envAt k (g0 x (G pf pm ps)) x.m0) (r := 3) (o := 0) (b := pf) (Env.base_eq (hb c0 _ x.m0 3 (20, 8) rfl)) (ha.tag 0 (by decide))
    simp only [SBool.eval, Sym.eval] at hl ⊢
    rw [hl]
    cases b <;> decide
  refine hA.walk hx hp w0 ⟨trivial, rfl, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st1 ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · -- no fold is pending
    have hbf : b = false := by have := hc.symm.trans hcd.1; cases b <;> simp_all
    subst hbf
    obtain ⟨r1, r2, r3, r4, r5⟩ := hA.leave hx hm hpc (by rw [hF]; exact x0) (by decide)
    have hW : ∀ q, InLim (c0.envAt k (g0 x (G pf pm ps)) x.m0) [(3, 0, 8), (4, 0, 24)] q → InRange pf 8 q ∨ InRange pm 24 q := fun q hq ↦ by
      rcases inLim_append.mp (show InLim _ ([(3, 0, 8)] ++ [(4, 0, 24)]) q from hq) with hq | hq
      · have := lw (p := (20, 8)) rfl hq
        exact .inl ((inRange_iff wf8).2 this)
      · have := lw (p := (21, 24)) rfl hq
        exact .inr ((inRange_iff wm).2 this)
    have hsm : Same x new x.m0.dmem st'.data.dmem (Wf pf pm ps) := fun q hq hn ↦ r5 q hq fun h ↦ hn ((hW q h).imp_right .inl)
    refine .done _ ⟨r1, r2, r3, r4, hsm, ?_, fun i hi l hl ↦ ?_, fun i hi l hl ↦ ?_⟩
    · have := (wrote8 hm (hb c0 _ x.m0 3 (20, 8) rfl) (by decide) (by decide) al0.1 ok0.1).zero
      rw [z0.1] at this; exact this
    · obtain rfl : i = 0 := by omega
      have := wrote8 hm (hb c0 _ x.m0 4 (21, 24) rfl) (o := 8 * l) (by show 8 * l + 8 ≤ 24; omega) (by omega) al0.2.1 (ok0.2.2 l hl).1
      rw [(z0.2.2 l hl).1] at this
      rw [Nat.mul_zero, Nat.zero_add, limb_zero]; exact this
    · rw [show (fun i ↦ s i + if false = true then f i * m else 0) i = s i by simp]
      refine (ha.sums i hi l hl).same fun t ht ↦ ?_
      rw [shift_add]
      have hr := sub_range ws (o := 24 * i + 8 * l + t) (by omega)
      refine r5 _ (.inr (.inr (bs _ hr))) fun h ↦ (hW _ h).elim (fun h ↦ not_inRange_of_apart wf ws ha.s2 (ef _ h) hr) fun h ↦ not_inRange_of_apart wm ws ha.s3 h hr
  · -- the fold is copied to the frame
    have hbt : b = true := by have := hc.symm.trans hcd.1; cases b <;> simp_all
    subst hbt
    have hfb := hx.fb hA.at2.fixed
    have hrsp := hx.rsp
    have hroom := hx.room
    rw [hF] at hfb hroom
    have e1 : reg st1.data .rdi = g0 x (G pf pm ps) 17 + 320#64 := by
      have := hm.regs .rdi (.ptr 0 320) r46.2.1
      refine this.trans ?_
      show Env.base _ 0 + _ = _
      rw [Env.base_eq (hb c0 _ x.m0 0 (17, 1912) rfl)]; rfl
    have e2 : reg st1.data .rsi = pf + 8#64 := by
      have := hm.regs .rsi (.ptr 3 8) r46.2.2.1
      refine this.trans ?_
      show Env.base _ 3 + _ = _
      rw [Env.base_eq (hb c0 _ x.m0 3 (20, 8) rfl)]; rfl
    have e3 : (reg st1.data .rdx).toNat = 1536 := by
      have := hm.regs .rdx (.lit 1536) r46.2.2.2
      rw [show reg st1.data .rdx = _ from this]; rfl
    have ed : (g0 x (G pf pm ps) 17 + 320#64).toNat = (rspOf x.m0).toNat - 1904 + 320 := by
      rw [show (320#64 : BitVec 64) = BitVec.ofNat 64 320 from rfl, toNat_add_ofNat _ _ (by omega)]; omega
    have es : (pf + 8#64).toNat = pf.toNat + 8 := by
      unfold NoWrap at wf
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by omega)]
    have wd : NoWrap (g0 x (G pf pm ps) 17 + 320#64) 1536 := by unfold NoWrap; omega
    have wsr : NoWrap (pf + 8#64) 1536 := by unfold NoWrap at wf ⊢; omega
    have sb : ∀ q, InRange (pf + 8#64) 1536 q → InRange pf 1544 q ∧ ¬ InRange pf 8 q := fun q hq ↦ by
      rw [inRange_iff wsr, es] at hq
      rw [inRange_iff wf, inRange_iff wf8]; omega
    have db : ∀ q, InRange (g0 x (G pf pm ps) 17 + 320#64) 1536 q → x.Bd q := fun q hq ↦ by
      rw [inRange_iff wd, ed] at hq
      unfold Fx.Bd; rw [hF]; omega
    have nf : ∀ q, InRange pf 1544 q → ¬ scratchRet x.m0 x.S1 q := fun q hq ↦ by
      obtain ⟨c, hc, h⟩ := bf q hq
      exact (hx.blk_off (hh.byte hc h).2).1
    have bdS : ∀ q, x.Bd q → scratchRet x.m0 x.S1 q := fun q hq ↦ (hx.scrR q).2 (by unfold Fx.Bd at hq; rw [hF] at hq; omega)
    have hcp := hA.memcpy hx hm hpc (by rw [hF]; exact hS) r46.1 (B := c46) (σ := []) (res := []) (lim := [(3, 0, 8)]) (clim := [(0, 320, 1856)]) (P' := Q46 x new pf pm ps f m s)
      e1 e2 e3 wd wsr (by decide) (fun q hq ↦ .inl (db q hq)) (fun q hq ↦ .inr (.inr (.inr (bf q (sb q hq).1))))
      (apart_of (by decide) (by decide) fun i hi j hj e ↦ nf _ (sb _ (sub_range wsr hj)).1 (e ▸ bdS _ (db _ (sub_range wd hi)))) rfl (by rw [hF]; exact e46)
      (fun q hq ↦ .inl ⟨_, List.mem_singleton_self _, _, _, hb c0 _ x.m0 0 (17, 1912) rfl, by rw [inRange_iff wd, ed] at hq; simp only; omega⟩)
      (fun g d hQ hp ↦ ⟨good hx hF hC ha (L.cut_shape _ _ _ _ _ _ _ _ _) hQ.gh hp, fun _ h ↦ absurd h List.not_mem_nil⟩) fun d2 hp2 hs2 hl2 hc2 ↦ ?_
    swap
    · -- the facts after the copy
      have hW : ∀ q, InLim (c0.envAt k (g0 x (G pf pm ps)) x.m0) [(3, 0, 8)] q → InRange pf 8 q := fun q hq ↦ (inRange_iff wf8).2 (lw (p := (20, 8)) rfl hq)
      have off : ∀ q, (∃ c ∈ new, InRange c.1 c.2 q) → ¬ InRange (g0 x (G pf pm ps) 17 + 320#64) 1536 q := fun q ⟨c, hc, h⟩ h' ↦ (hx.blk_off (hh.byte hc h).2).1 (bdS _ (db q h'))
      have ht := (wrote8 hm (hb c0 _ x.m0 3 (20, 8) rfl) (by decide) (by decide) al0.2.2 ok0.2.1).zero
      rw [z0.2.1] at ht
      obtain ⟨-, hsl⟩ := hA.leaf hx hm (lim := [(3, 0, 8)]) (by rw [hF]; exact ww46) (by decide)
      have keep : ∀ {q : BitVec 64}, (∃ c ∈ new, InRange c.1 c.2 q) → ¬ InRange pf 8 q → d2.dmem.get? q = x.m0.dmem.get? q := fun hq hn ↦
        hs2 _ (.inr (.inr hq)) fun h ↦ h.elim (fun h ↦ hn (hW _ h)) (off _ hq)
      refine ⟨gh0, ?_, fun i hi l hl t ht ↦ ?_, ha.mass.same fun i hi ↦ ?_, ha.sums.same fun i hi ↦ ?_, fun q hq hn ↦ ?_⟩
      · exact ht.same fun t ht ↦ hl2 _ (.inr (.inr (.inr (bf _ (ef _ (sub_range wf8 ht)))))) (off _ (bf _ (ef _ (sub_range wf8 ht))))
      · rw [shift_add]
        refine (hc2 (24 * i + 8 * l + t) (by omega)).trans ?_
        rw [hsl _ (.inr (.inr (bf _ (sb _ (sub_range wsr (by omega))).1))) fun h ↦ (sb _ (sub_range wsr (by omega))).2 (hW _ h)]
        exact (ha.fold rfl i hi l hl).get ht
      · have hr := sub_range wm hi
        exact keep (bm _ hr) fun h ↦ not_inRange_of_apart wf wm ha.s1 (ef _ h) hr
      · have hr := sub_range ws hi
        exact keep (bs _ hr) fun h ↦ not_inRange_of_apart wf ws ha.s2 (ef _ h) hr
      · refine hs2 q hq fun h ↦ h.elim (fun h ↦ hn (.inl (hW _ h))) fun h ↦ hx.live_off hh hq (bdS _ (db q h))
    refine hcp.bindR fun st2 hB ↦ ?_
    obtain ⟨d2, pc2⟩ := st2
    generalize hg : gC [] [] [] (c0.envAt k (g0 x (G pf pm ps)) x.m0) d2 = g at hB
    have hQ := hB.p
    have g20 : g 20 = pf := hQ.gh 20 (by decide) (by decide)
    have g21 : g 21 = pm := hQ.gh 21 (by decide) (by decide)
    have g22 : g 22 = ps := hQ.gh 22 (by decide) (by decide)
    refine hB.walk hx hp w46 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨r1, r2, r3, r4, r5⟩ := hB.leave hx hm hpc (by rw [hF]; exact x46) (by decide)
    have hW : ∀ q, InLim (c46.envAt k g d2) [(4, 0, 24), (5, 0, 1536)] q → InRange pm 24 q ∨ InRange ps 1536 q := fun q hq ↦ by
      rcases inLim_append.mp (show InLim _ ([(4, 0, 24)] ++ [(5, 0, 1536)]) q from hq) with hq | hq
      · have := lw (p := (21, 24)) rfl hq
        rw [g21] at this
        exact .inl ((inRange_iff wm).2 this)
      · have := lw (p := (22, 1536)) rfl hq
        rw [g22] at this
        exact .inr ((inRange_iff ws).2 this)
    refine .done _ ⟨r1, r2, r3, r4, fun q hq hn ↦ ?_, ?_, fun i hi l hl ↦ ?_, fun i hi l hl ↦ ?_⟩
    · exact (r5 q hq fun h ↦ hn (.inr (hW q h))).trans (hQ.same q hq hn)
    · refine hQ.tag.same fun t ht ↦ ?_
      have hr := ef _ (sub_range wf8 ht)
      exact r5 _ (.inr (.inr (bf _ hr))) fun h ↦ (hW _ h).elim (not_inRange_of_apart wf wm ha.s1 hr) (not_inRange_of_apart wf ws ha.s2 hr)
    · obtain rfl : i = 0 := by omega
      have := wrote8 hm (hb c46 g d2 4 (21, 24) rfl) (o := 8 * l) (by show 8 * l + 8 ≤ 24; omega) (by omega) al46.1 (ok0.2.2 l hl).2
      rw [(z0.2.2 l hl).2, show g (21, 24).1 = pm from g21] at this
      rw [Nat.mul_zero, Nat.zero_add, limb_zero]; exact this
    · have := wrote8 hm (hb c46 g d2 5 (22, 1536) rfl) (o := 24 * i + 8 * l) (by show 24 * i + 8 * l + 8 ≤ 1536; omega) (by omega) al46.2 (ok46 i hi l hl)
      rw [show g (22, 1536).1 = ps from g22, ← nrm_eval 60, acS_eval _ _ _ (sums_ok i hi l hl), redS_eval (R := f i) (D := m) (fun l hl ↦ ?_) (fun l hl ↦ ?_) hl,
        load8 (b := ps) (v := limb (s i) l) (by rw [Env.base_eq (hb c46 g d2 5 (22, 1536) rfl)]; exact g22) (hQ.sums i hi l hl), ← limb_add] at this
      · simpa using this
      · refine load8 (b := g 17) (Env.base_eq (hb c46 g d2 0 (17, 1912) rfl)) ?_
        have := hQ.copy i hi l hl
        rwa [show (320#64 : BitVec 64) = BitVec.ofNat 64 320 from rfl, shift_add] at this
      · refine load8 (b := pm) (by rw [Env.base_eq (hb c46 g d2 4 (21, 24) rfl)]; exact g21) ?_
        have := hQ.mass 0 (by decide) l hl
        rwa [Nat.mul_zero, Nat.zero_add] at this

end

end ProverX64V3Clmul.Whir.Project.Flush

#guard_axioms ProverX64V3Clmul.Whir.Project.Flush.flush_run
