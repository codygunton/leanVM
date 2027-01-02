module

public import ProverX64V3Clmul.Whir.Project.Body.DropChecks

/-!
# The drop of a `Projection`: the run

`drop_go`: called by a function of the claim with a value whose five `Vec`s own the blocks `cs 0` to `cs 4`, the drop frees them, five segment ends, and returns; it writes nothing of the function's
frame but the slot of its return address. `HAt.drop`: the same from a walk's leaf to the next cut.
-/

namespace ProverX64V3Clmul.Whir.Project.Drop

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.BasisProjectionProjection

@[expose] public section

/-- **A value** at `s` in `d`: the capacity and the place of each of its five `Vec`s. -/
structure Val (d : DataMem) (s : BitVec 64) (cp pt : Nat → BitVec 64) : Prop where
  cap : ∀ i < 5, W8 d (s + BitVec.ofNat 64 (24 * i)) (cp i) ∧ cp i ≠ 0
  ptr : ∀ i < 5, W8 d (s + BitVec.ofNat 64 (24 * i + 8)) (pt i)

/-- The blocks that are left after the first `i` are freed. -/
def left (new : List (BitVec 64 × Nat)) (cs : Nat → BitVec 64 × Nat) : Nat → List (BitVec 64 × Nat)
  | 0 => new
  | i + 1 => (left new cs i).erase (cs i)

/-- The ghosts. -/
def G [Kraken.Labels] (s : BitVec 64) (cp pt : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 18 then gotAddr "free" else if j = 19 then s else if j < 25 then pt (j - 20) else cp (j - 25)

/-- The facts at each cut: the ghosts, and the value and the blocks that stay are as at the entry `m`. -/
structure At [Kraken.Labels] (m : MachineData) (s : BitVec 64) (cp pt : Nat → BitVec 64) (kp : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  gh : ∀ j, 18 ≤ j → j < 30 → g j = G s cp pt j
  same : ∀ q, InRange s 120 q ∨ (∃ c ∈ kp, InRange c.1 c.2 q) → d.dmem.get? q = m.dmem.get? q

end

public section

theorem left_sub {new : List (BitVec 64 × Nat)} {cs : Nat → BitVec 64 × Nat} {i j : Nat} (h : i ≤ j) : (left new cs j).Sublist (left new cs i) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | step _ ih => exact List.Sublist.trans List.erase_sublist ih

theorem left_mem {new : List (BitVec 64 × Nat)} {cs : Nat → BitVec 64 × Nat} {c : BitVec 64 × Nat} (hc : c ∈ new) : ∀ i, (∀ j < i, cs j ≠ c) → c ∈ left new cs i
  | 0, _ => hc
  | i + 1, h => (List.mem_erase_of_ne (h i (by omega)).symm).2 (left_mem hc i fun j hj ↦ h j (by omega))

section
variable [Kraken.Labels] {x : Fx} {new kp : List (BitVec 64 × Nat)} {d : MachineData}

theorem Hp.sub (h : Hp x new d) (hk : kp.Sublist new) : Hp x kp d := ⟨h.df, h.stk, h.wr, h.kp, fun c hc ↦ h.blk c (hk.subset hc), h.sep.sublist hk⟩
end

variable [Host] {x : Fx} {k kd : Nat} {m : MachineData} {s : BitVec 64} {cp pt : Nat → BitVec 64} {kp new : List (BitVec 64 × Nat)} {cs : Nat → BitVec 64 × Nat}

/-- The regions of each cut. -/
theorem regs (hx : Ok x) (hF : x.F = 16) (hgot : In x.Rd (gotAddr "free") 8) (hs : In x.Wr s 120) {B : Cut2} {W : List Write} (hB : Walk.Shape { Ld with words := W } [] [] [(19, 120)] B)
    {g : Nat → BitVec 64} (hg : ∀ j, 18 ≤ j → j < 30 → g j = G s cp pt j) {d : MachineData} (hp : Hp x new d) : Regs x B new g := by
  refine hB.regs hF.symm (by show ∀ o ∈ [], _; simp) (by show ∀ o ∈ [], _; simp) hx hp (fun p hp ↦ ?_) (by simp) (fun p hp ↦ .inl ?_) (List.pairwise_singleton _ _) (by simp)
  · obtain rfl := List.mem_singleton.mp (show p ∈ [(18, 8)] from hp)
    show In x.Rd (g 18) 8; rw [hg 18 (by decide) (by decide)]; exact hgot
  · obtain rfl := List.mem_singleton.mp hp
    show In x.Wr (g 19) 120; rw [hg 19 (by decide) (by decide)]; exact hs

/-- **One `Vec`**: its capacity is not zero, so its block is freed. -/
theorem step (hx : Ok x) (hF : x.F = 16) (hS : x.c.rt.budget + 16 ≤ x.S1) (hgot : In x.Rd (gotAddr "free") 8) (hs : In x.Wr s 120) (hp : Placed code kd) {A B : Cut2} {W W' : List Write}
    (hA : Walk.Shape { Ld with words := W } [] [] [(19, 120)] A) (hB : Walk.Shape { Ld with words := W' } [] [] [(19, 120)] B) (haB : B.aliases = []) {i : Nat} (hi : i < 5)
    {S0 S1 : SState} {i0 r : Nat} (hrun : run code jlD cutsD A.i A.S = some [⟨[(.cmp .eq .W64 (.var (25 + i)) (.lit 0), true)], S0, .at i0⟩, ⟨[(.cmp .eq .W64 (.var (25 + i)) (.lit 0), false)], S1, .call "free" r⟩])
    (hr : A.ret = r) (hBr : B.i = r) (hok : callC 16 [] [] A B S1 [] [] = true ∧ S1.reg .rsp = some (.ptr 0 0) ∧ S1.reg .rdi = some (.var (20 + i))) (hc : cs i ∈ new) (hpt : pt i = (cs i).1)
    (hcp : cp i ≠ 0) (hk : kp.Sublist (new.erase (cs i))) {N : Nat} {g : Nat → BitVec 64} {st : MachineState} (h : HAt x kd A new (At m s cp pt kp) g st)
    (hnext : ∀ g' st', HAt x kd B (new.erase (cs i)) (At m s cp pt kp) g' st' → x.c.Go N (new.erase (cs i) ++ x.old) st') : x.c.Go (N + 1) (new ++ x.old) st := by
  have e25 : g (25 + i) = cp i := by rw [h.p.gh _ (by omega) (by omega), G, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have e20 : g (20 + i) = pt i := by rw [h.p.gh _ (by omega) (by omega), G, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have hz : (SBool.cmp .eq .W64 (.var (25 + i)) (.lit 0)).eval (A.envAt kd g st.data) = false := by
    rw [ChunkWalk.ev_eq]; exact decide_eq_false (by show g (25 + i) ≠ 0; rw [e25]; exact hcp)
  refine go_call (h.walk hx hp hrun ⟨trivial, by rw [← hr]; rfl, trivial⟩ ⟨fun st' hl ↦ absurd (hz.symm.trans hl.2.1.1) Bool.false_ne_true, fun st' hl ↦ .done _ (.inr ?_), trivial⟩)
  refine h.free hx hl.1 hl.2.2 (by rw [hF]; exact hS) hok.2.1 hc ((hl.1.regs .rdi _ hok.2.2).trans (e20.trans hpt)) (regs hx hF hgot hs hA h.p.gh (Hp.sub h.hp List.erase_sublist)) hBr
    (σ := []) (res := []) (lim := []) (by rw [hF]; exact hok.1) (P' := At m s cp pt kp) (fun g d hQ hp ↦ ⟨regs hx hF hgot hs hB hQ.gh hp, by rw [AliasOk, haB]; simp⟩) (fun d2 _ hsm _ ↦ ⟨h.p.gh, fun q hq ↦ ?_⟩)
    fun st2 h2 ↦ hnext _ st2 h2
  refine (hsm q ?_ (by rintro ⟨_, h, _⟩; cases h)).trans (h.p.same q hq)
  rcases hq with hq | ⟨c, hc, hq⟩
  · obtain ⟨j, hj, rfl⟩ := addr_of_range ((inRange_iff hs.1).1 hq).1 ((inRange_iff hs.1).1 hq).2
    exact .inr (.inl (hs.2.2 j hj))
  · exact .inr (.inr ⟨c, hk.subset hc, hq⟩)

/-- **The drop's run.** -/
theorem drop_go (hx : Ok x) (hp : Hp x new m) (hr : rspOf m = rspOf x.m0 - BitVec.ofNat 64 x.F) (hS : x.c.rt.budget + 16 + x.F ≤ x.S1) (hpl : Placed code kd)
    (hgot : In x.Rd (gotAddr "free") 8 ∧ W8 m.dmem (gotAddr "free") (Kraken.label! "free").toBitVec) (hrdi : NativeRustcX64.reg m .rdi = s) (hsw : NoWrap s 120) (hsB : ∀ q, InRange s 120 q → x.Bd q)
    (hv : Val m.dmem s cp pt) (hpt : ∀ i < 5, pt i = (cs i).1) (hc : ∀ i < 5, cs i ∈ left new cs i) {N : Nat}
    (hnext : ∀ st', Back x (left new cs 5) (left new cs 5) ⟨m, Host.addrOf kd⟩ st' (InRange (rspOf m) 8) → x.c.Go N (left new cs 5 ++ x.old) st') : x.c.Go (N + 5) (new ++ x.old) ⟨m, Host.addrOf kd⟩ := by
  have hxs : Ok (x.sub m 16 (InRange s 120)) := hx.callSub hp hr (by omega) (by decide) hsB
  have hps : Hp (x.sub m 16 (InRange s 120)) new m := Hp.callSub hx hp hr hsB
  have hSs : (x.sub m 16 (InRange s 120)).c.rt.budget + 16 ≤ (x.sub m 16 (InRange s 120)).S1 := by show x.c.rt.budget + 16 ≤ x.S1 - x.F; omega
  have hsI : In (x.sub m 16 (InRange s 120)).Wr s 120 := ⟨hsw, by decide, fun i hi ↦ inRange_lt hi⟩
  have hg0 : ∀ j, 18 ≤ j → j < 30 → g0 (x.sub m 16 (InRange s 120)) (G s cp pt) j = G s cp pt j := fun j h1 _ ↦ ite_eq_right (by omega)
  have sD : Walk.Shape { Ld with words := Ld.words } [] [] [(19, 120)] d0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have b1 : (d0.envAt kd (g0 (x.sub m 16 (InRange s 120)) (G s cp pt)) m).base 1 = gotAddr "free" := rs_base (p := (18, 8)) rfl
  have b2 : (d0.envAt kd (g0 (x.sub m 16 (InRange s 120)) (G s cp pt)) m).base 2 = s := rs_base (p := (19, 120)) rfl
  have h0 : HAt (x.sub m 16 (InRange s 120)) kd d0 new (At m s cp pt (left new cs 5)) (g0 (x.sub m 16 (InRange s 120)) (G s cp pt)) ⟨m, Host.addrOf kd⟩ := by
    refine .enter hxs hps (regs hxs rfl hgot.1 hsI sD hg0 hps) rfl rfl (fun p hp ↦ ?_) (fun w hw ↦ ?_) (fun p hp ↦ ?_) (fun _ h ↦ absurd h List.not_mem_nil) ⟨hg0, fun _ _ ↦ rfl⟩
    · simp only [d0, Lay.cut, savedR, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact .inl rfl
      · refine .inr (.inr (hrdi.trans ?_))
        show s = (d0.envAt kd _ m).base 2 + BitVec.ofInt 64 0
        rw [b2]; exact (BitVec.add_zero _).symm
      all_goals exact .inr (.inl rfl)
    · rcases List.mem_append.mp (show w ∈ [⟨0, 16, 8, .var 16⟩, ⟨1, 0, 8, .label "free"⟩] ++ (List.range 5).flatMap fun i ↦ [(⟨2, 24 * i, 8, .var (25 + i)⟩ : Write), ⟨2, 24 * i + 8, 8, .var (20 + i)⟩] from hw) with hw | hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · exact .inl rfl
        · refine .inr fun i hi ↦ ?_
          show m.dmem.get? ((d0.envAt kd _ m).base 1 + _) = _
          rw [b1, Nat.zero_add]; exact hgot.2 i hi
      · obtain ⟨i, hi, hw⟩ := List.mem_flatMap.mp hw
        have hi := List.mem_range.mp hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        refine .inr fun u hu ↦ ?_
        rcases hw with rfl | rfl
        · show m.dmem.get? ((d0.envAt kd _ m).base 2 + _) = some (byteOf (g0 (x.sub m 16 (InRange s 120)) (G s cp pt) (25 + i)) u)
          rw [b2, hg0 _ (by omega) (by omega), G, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
          exact (hv.cap i hi).1.get hu
        · show m.dmem.get? ((d0.envAt kd _ m).base 2 + _) = some (byteOf (g0 (x.sub m 16 (InRange s 120)) (G s cp pt) (20 + i)) u)
          rw [b2, hg0 _ (by omega) (by omega), G, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
          exact (hv.ptr i hi).get hu
    · simp only [d0, Lay.cut, Ld, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; exact b1
  have sC : ∀ i r, Walk.Shape { Ld with words := [⟨0, 8, 8, .var 1⟩] ++ Ld.words } [] [] [(19, 120)] (dC i r) := fun i r ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine step (i := 0) (cs := cs) hxs rfl hSs hgot.1 hsI hpl sD (sC 7 12) rfl (by decide) w0 rfl rfl k0 (hc 0 (by decide)) (hpt 0 (by decide)) (hv.cap 0 (by decide)).2 (left_sub (by decide : 1 ≤ 5)) h0 fun g1 st1 h1 ↦ ?_
  refine step (i := 1) (cs := cs) hxs rfl hSs hgot.1 hsI hpl (sC 7 12) (sC 12 17) rfl (by decide) w7 rfl rfl k7 (hc 1 (by decide)) (hpt 1 (by decide)) (hv.cap 1 (by decide)).2 (left_sub (by decide : 2 ≤ 5)) h1 fun g2 st2 h2 ↦ ?_
  refine step (i := 2) (cs := cs) hxs rfl hSs hgot.1 hsI hpl (sC 12 17) (sC 17 22) rfl (by decide) w12 rfl rfl k12 (hc 2 (by decide)) (hpt 2 (by decide)) (hv.cap 2 (by decide)).2 (left_sub (by decide : 3 ≤ 5)) h2 fun g3 st3 h3 ↦ ?_
  refine step (i := 3) (cs := cs) hxs rfl hSs hgot.1 hsI hpl (sC 17 22) (sC 22 0) rfl (by decide) w17 rfl rfl k17 (hc 3 (by decide)) (hpt 3 (by decide)) (hv.cap 3 (by decide)).2 (left_sub (by decide : 4 ≤ 5)) h3 fun g4 st4 h4 ↦ ?_
  have e29 : g4 29 = cp 4 := h4.p.gh 29 (by decide) (by decide)
  have e24 : g4 24 = pt 4 := h4.p.gh 24 (by decide) (by decide)
  have hz : (SBool.cmp .eq .W64 (.var 29) (.lit 0)).eval ((dC 22 0).envAt kd g4 st4.data) = false := by
    rw [ChunkWalk.ev_eq]; exact decide_eq_false (by show g4 29 ≠ 0; rw [e29]; exact (hv.cap 4 (by decide)).2)
  refine go_call (show Eventually (x.c.tr (left new cs 4 ++ x.old)) _ st4 from h4.walk hxs hpl w22 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ absurd (hz.symm.trans hl.2.1.1) Bool.false_ne_true,
    fun st5 hl ↦ .done _ (.inr ?_), trivial⟩)
  obtain ⟨hm, -, hpc⟩ := hl
  have hd : st5.data.dmem = st4.data.dmem := hm.dmem_eq_ro h4.at2.wf k22.2.2.2
  have hsv : ∀ r, calleeSaved r = true → st5.data.regs.get64 r = m.regs.get64 r := fun r h ↦ (hm.regs r _ (k22.2.2.1 r h)).trans (h4.at2.fixed.regs r)
  have hrsp : rspOf st5.data = rspOf m := by
    refine (hm.regs .rsp _ k22.1).trans ?_
    show Env.base _ 0 + _ = _
    rw [rs_base (p := (17, 24)) rfl]; exact h4.at2.fixed.base
  have hret : retOf st5.data = retOf m := by
    have a0 := h0.word (w := ⟨0, 16, 8, .var 16⟩) (List.mem_cons_self ..)
    have a4 := h4.word (w := ⟨0, 16, 8, .var 16⟩) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have eb : ∀ (B : Cut2) (g : Nat → BitVec 64) (d : MachineData), B.rs[0]? = some (17, 24) → Fixed m 16 g → ∀ i, (B.envAt kd g d).base 0 + BitVec.ofNat 64 (16 + i) = rspOf m + BitVec.ofNat 64 i :=
      fun B g d hB hf i ↦ by rw [rs_base hB, ← shift_add]; exact congrArg (· + _) hf.base
    refine LibcWitness.retOf_eq hrsp fun i hi ↦ ?_
    have a0 := a0 i hi
    have a4 := a4 i hi
    rw [eb d0 _ _ rfl h0.at2.fixed] at a0
    rw [eb (dC 22 0) _ _ rfl h4.at2.fixed] at a4
    rw [hd]
    refine a4.trans (Eq.trans ?_ a0.symm)
    show some (byteOf (g4 16) i) = some (byteOf (g0 (x.sub m 16 (InRange s 120)) (G s cp pt) 16) i)
    rw [h4.at2.fixed.ret, h0.at2.fixed.ret]
  have hp4 := h4.hp
  have hq4 : Hp (x.sub m 16 (InRange s 120)) (left new cs 4) st5.data :=
    ⟨hm.df.trans hp4.df, by rw [hd]; exact hp4.stk, by rw [hd]; exact hp4.wr, by rw [hd]; exact hp4.kp, by rw [hd]; exact hp4.blk, hp4.sep⟩
  have hp4x : Hp x (left new cs 4) m := Hp.sub hp (left_sub (Nat.zero_le 4))
  have hE := Eff.callSub hx hp4x hr hsB hq4 hsv (V := fun q ↦ (∃ c ∈ left new cs 4, InRange c.1 c.2 q) ∧ ¬ ∃ c ∈ left new cs 5, InRange c.1 c.2 q)
    fun c hc q hq hn ↦ by rw [hd]; exact h4.p.same q (.inr (Classical.byContradiction fun h ↦ hn ⟨⟨c, hc, hq⟩, h⟩))
  have hr5 : rspOf st5.data = rspOf x.m0 - BitVec.ofNat 64 x.F := hrsp.trans hr
  obtain ⟨c1, c2⟩ := hx.callee hr5 (Sg := x.c.rt.budget) (by omega) hE.hp
  refine .free (S' := x.c.rt.budget) (b := cs 4) ⟨Nat.le_refl _, c1, fun q hq ↦ hx.sub q ((hx.low hr5 (by omega)).2 hq), c2⟩ hpc (List.mem_append_left _ (hc 4 (by decide)))
    ((hm.regs .rdi _ k22.2.1).trans (e24.trans (hpt 4 (by decide)))) fun st6 hb ↦ ?_
  rw [show ((left new cs 3).erase (cs 3) ++ (x.sub m 16 (InRange s 120)).old).erase (cs 4) = left new cs 5 ++ x.old from List.erase_append_left _ (hc 4 (by decide))] at hb ⊢
  have hE2 := Eff.alloc hx hE.hp hr5 (by omega) List.erase_sublist hb
  refine hnext st6 ⟨hE2.pc.trans hret, by rw [hE2.rsp, hrsp], fun r h ↦ (hE2.eff.saved r h).trans (hsv r h), hE2.eff.hp, fun _ h ↦ h, fun q hq hn ↦ (hE2.eff.same q hq id).trans ?_⟩
  by_cases hs1 : InRange s 120 q
  · rw [hd]; exact h4.p.same q (.inl hs1)
  by_cases hk : ∃ c ∈ left new cs 5, InRange c.1 c.2 q
  · rw [hd]; exact h4.p.same q (.inr hk)
  refine hE.same q (hq.imp_right (Or.imp_right (Or.imp_right fun h ↦ absurd h hk))) fun h ↦ ?_
  rcases h with h | h | ⟨⟨c, hc, hq'⟩, -⟩
  · exact hn h
  · exact hs1 h
  · have hoff := hx.blk_off (hp4x.byte hc hq').2
    rcases hq with hq | hq | hq | hq
    exacts [hoff.1 (hx.fr hq), hoff.2.2 hq, hoff.2.1 hq, hk hq]

/-- **The call of the drop** from a walk's leaf, to the next cut. The cut's regions are parts of the blocks that stay. -/
theorem HAt.drop {A B : Cut2} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} (h : HAt x k A new P g st) (hx : Ok x) {S : SState}
    (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st1
      (.call "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basis10ProjectionEBH_" i)) (hrs : S.reg .rsp = some (.ptr 0 0))
    (hp1 : Hp x new st1.data) (hS : x.c.rt.budget + 16 + x.F ≤ x.S1) (hpl : Placed code kd) (hgot : In x.Rd (gotAddr "free") 8 ∧ W8 x.m0.dmem (gotAddr "free") (Kraken.label! "free").toBitVec)
    (hrdi : NativeRustcX64.reg st1.data .rdi = s) (hsw : NoWrap s 120) (hsB : ∀ q, InRange s 120 q → x.Bd q) (hv : Val st1.data.dmem s cp pt) (hpt : ∀ i < 5, pt i = (cs i).1)
    (hc : ∀ i < 5, cs i ∈ left new cs i) (hRk : Regs x A (left new cs 5) g) (hi : B.i = i) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callC x.F σ [] A B S lim [(0, 0, 8)] = true) (hG : Good x k B (left new cs 5) P')
    (hP : ∀ d2 : MachineData, Hp x (left new cs 5) d2 → Left x (left new cs 5) st1.data.dmem d2.dmem (InRange (rspOf st1.data) 8) → P' (gC σ [] [] (A.envAt k g st.data) d2) d2) {N : Nat}
    (hnext : ∀ st', HAt x k B (left new cs 5) P' (gC σ [] [] (A.envAt k g st.data) st'.data) st' → x.c.Go N (left new cs 5 ++ x.old) st') : x.c.Go (N + 5) (new ++ x.old) st1 := by
  have hr := h.rsp hm hrs
  obtain ⟨hpc1, hra⟩ := hpc
  have he : Kraken.Labels.label! "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basis10ProjectionEBH_" = Host.addrOf kd := hpl.label (j := 0) rfl
  have e1 : st1 = ⟨st1.data, Host.addrOf kd⟩ := by obtain ⟨m, pc⟩ := st1; simp only at hpc1; rw [hpc1, he]
  have hrsp := hx.rsp
  have hroom := hx.room
  have hfb := hx.fb h.at2.fixed
  have hr' : (rspOf st1.data).toNat = (rspOf x.m0).toNat - x.F := by rw [hr, ChunkWalk.toNat_sub (by omega)]
  rw [e1]
  refine drop_go hx hp1 hr hS hpl ⟨hgot.1, hgot.2.same fun u hu ↦ hp1.read hx (hgot.1.2.2 u hu)⟩ hrdi hsw hsB hv hpt hc fun st2 hb ↦ hnext st2 ?_
  refine h.retAt hx hm hra hi hok (fun c hc ↦ (left_sub (Nat.zero_le 5)).subset hc) hRk (fun q hq ↦ .inl ?_) (show Back x _ _ st1 st2 _ from ⟨hb.pc, hb.rsp, hb.eff⟩) hG fun hp2 _ hl ↦ hP _ hp2 hl
  have e0 : (A.envAt k g st.data).regions[0]? = some (g 17, x.F + 8) := by show (A.regions g)[0]? = _; rw [Cut.regions_get, h.regs.fr]; rfl
  rw [inRange_iff (by omega)] at hq
  exact ⟨_, List.mem_singleton_self _, _, _, e0, by simp only; omega, by simp only; omega⟩

end

end ProverX64V3Clmul.Whir.Project.Drop

#guard_axioms ProverX64V3Clmul.Whir.Project.Drop.HAt.drop
