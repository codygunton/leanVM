module

public import ProverAsm.Witness.X64.Tramp.Fc.RoundSteps
public meta import ProverAsm.Witness.X64.Tramp.Fc.Walks

/-!
# `from_committed`'s trampoline: a round's end and the round loop

After ι (`c853`), round `r = g 38`, with `depth = g 37`: with `depth = 0` the walk goes on to the
next round (`c725`) or, after round `24`, to the frees (`c27`); else it divides `r` by `depth`
(`div`, 64 or 32 bits, `step_div`), and where a segment starts (`r % depth = 0`, `r < 24`) calls the
`lanes` closure (`c879`), which changes only its stack, before the same edges.

- `end_next`, `end_27`: the edges, from `c853` or `c879`;
- `c853_step`, `c879_step`: a round's end;
- `round_loop`: by induction on the rounds left, from a round's start to the frees, the slot's
  `25` rounds done (`P27`).
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessWitnessClosure0
open ProverAsm.Witness.X64.Lanes (FcLanesSpec FcLanesPre fcLanesTables)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- At the frees (`c27`): the block's facts, the slot's `25` rounds done. -/
def P27 [Kraken.Labels] (x : Ctx) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB x g d ∧ SlotDone x (g 25).toNat 25 d.dmem

/-- The frame ranges a round's end writes: the round's address word and `u` minus it. -/
abbrev endL : List (Nat × Nat × Nat) := [(4, 104, 112), (4, 200, 208)]

/-- A leaf's first condition, `r = 24`. -/
theorem cond24 [Kraken.Labels] {env : Env} {b : Bool} {rest : List (SBool × Bool)}
    (hc : CondsOk env ((SBool.cmp .eq .W64 (.var 38) (.lit 24), b) :: rest)) :
    (env.vars 38 = 24#64 ↔ b = true) := by
  have h : (env.vars 38 == 24#64) = b := hc.1
  rw [← h, beq_iff_eq]

/-- A round below `25` that is not `24` is below `24`. -/
theorem lt24 {r : BitVec 64} (h : r ≠ 24#64) (hle : r.toNat ≤ 24) : r.toNat < 24 := by
  refine Nat.lt_of_le_of_ne hle fun he ↦ h ?_
  apply BitVec.eq_of_toNat_eq
  rw [he]; rfl

/-- The 32-bit division's operands, both below `2^32`, divide as the 64-bit ones. -/
theorem div32_eq {a b : BitVec 64} (h : (a ||| b) >>> 32 = 0#64) :
    udivW .W32 (UnOp.apply .trunc .W32 a) b = udivW .W64 a b ∧
      umodW .W32 (UnOp.apply .trunc .W32 a) b = umodW .W64 a b ∧
      (low .W32 b).toNat = b.toNat := by
  have hs := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow] at hs
  have h2 := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp hs
  have ha : a.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.left_le_or h2
  have hb : b.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt Nat.right_le_or h2
  have la : (low .W32 (UnOp.apply .trunc .W32 a)).toNat = a.toNat := by
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, show Width.W32.bits = 32 from rfl,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt a.isLt]
  have lb : (low .W32 b).toNat = b.toNat := by
    simp only [low, BitVec.toNat_setWidth, show Width.W32.bits = 32 from rfl, Nat.mod_eq_of_lt hb]
  refine ⟨?_, ?_, lb⟩
  · unfold udivW; rw [la, lb, low_W64, low_W64]
  · unfold umodW; rw [la, lb, low_W64, low_W64]

section
variable [Host] {k : Nat} {x : Ctx}

/-- **After ι, facts survive writes on the claim's stack.** -/
theorem P853.frame (hx : Ok x) {g : Nat → BitVec 64} {d d' : MachineData} (h : P853 x g d)
    (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ p, W p → scratchRet x.m0 x.S p) (hdf : d'.df = false) : P853 x g d' := by
  obtain ⟨hB, hG, h46, hst, hsl, h47, h48⟩ := h
  exact ⟨hB.frame hx hk hs hW hdf,
    hG, h46, hst.frame hs (fun p hw hin ↦ hB.notStack hx (b := (g 33, 102400)) (by simp) hin (hW p hw))
      (fun p hw hin ↦ hB.notStack hx (b := (g 34, 102400)) (by simp) hin (hW p hw)),
    hsl.frame hx hB.1.2.1 (by have := hG.2.1; omega) hs fun p hw hin ↦ (hx.mineOff hin).1 (hW p hw),
    h47, h48⟩

/-- **To the next round**: a leaf at `c725` of a round's end's walk, from `c853` or `c879`, with
the round not the last. -/
theorem end_next (hx : Ok x) {A : Cut2} (hAc : A = c853 ∨ A = c879) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hb x) A (P853 x) g st (rtRel x.Oth)) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + c725.i)) (hw : writesWithin S endL = true)
    (he : edgeOkF 18 σNext A c725 9 S endL = true)
    (hcov : (A.dirty ++ endL).all (covered σNext [] A c725) = true) (hr : g 38 ≠ 24#64) :
    ∃ g', At2 k x.m0 48 x.Out (Hb x) c725 (P725 x) g' st1 (rtRel x.Oth) ∧
      (g' 38).toNat = (g 38).toNat + 1 ∧ SameT g g' := by
  have hrs : A.rs.take 9 = rs9 := by rcases hAc with rfl | rfl <;> rfl
  obtain ⟨hB, hG, h46, hst, hsl, -, -⟩ := hA.p
  have hb := hB.1.1
  have f20 := hb.1.1
  have hdf := hB.1.2.2.2.1
  obtain ⟨s35, s36, -⟩ := hB.1.2.2.2.2.1
  obtain ⟨hr1, hr24, h40, h41, h42, h43, h44, h45⟩ := hG
  have hr' := lt24 hr hr24
  let env := A.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := endL) hw
  have hWs : ∀ a, InLim env endL a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limIn (c := A) hrs f20 (by decide) h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hdf1 : st1.data.df = false := hm.df.trans hdf
  have hP1 : P853 x g st1.data := P853.frame hx hA.p hk1 hW hWs hdf1
  obtain ⟨hB1, -, -, hst1, hsl1, -, -⟩ := hP1
  have e : ∀ j < 38, gOf σNext env j = g j := fun j hj ↦ gOf_low (by decide) env hj
  have e38 : gOf σNext env 38 = g 38 + 1#64 := h46
  have t38 : (g 38 + 1#64).toNat = (g 38).toNat + 1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hb' : BaseG x (gOf σNext env) := (PB.congr e hB1).1.1
  have hab := base_aliases_bounds (k := k) (d := st1.data) (B := c725) hx (by rfl) rfl rfl hb'
    fun q hq ↦ by cases hq
  have hsucc := slotRound_succ x (g 25).toNat (g 38).toNat
  rw [← s36] at hsucc
  refine ⟨_, hA.nextF hm hpc (B := c725) (σ := σNext) (p := 9) (lim := endL) he
    (fresh2_none (by decide)) hab.1 hab.2
    (covered_cov (ex := []) (fun _ _ ↦ rfl) hcov (H' := Hb x (gOf σNext env)) fun a h ↦ by
      show x.Exts x.start ((gOf σNext env 25).toNat + 1) a
      rw [e 25 (by decide)]; exact h)
    ⟨PB.congr e hB1, ⟨by rw [e38, t38]; omega, by rw [e38, t38]; omega, ?_, ?_, h42, h43, h44, h45⟩,
      by rw [e38, t38, Nat.add_sub_cancel]; exact hst1, by rw [e38, t38]; exact hsl1⟩,
    by rw [e38, t38], e 25 (by decide), rfl⟩
  · show g 42 + g 40 = 63#64 + slotRound x (gOf σNext env 25).toNat (gOf σNext env 38).toNat
    rw [e 25 (by decide), e38, t38, ← hsucc, h42, h40]
    ac_rfl
  · show g 43 + g 41 = gOf σNext env 34 - slotRound x (gOf σNext env 25).toNat (gOf σNext env 38).toNat
    rw [e 25 (by decide), e 34 (by decide), e38, t38, ← hsucc, h43, h41]
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    ac_rfl

/-- **To the frees**: a leaf at `c27` of a round's end's walk, after the last round. -/
theorem end_27 (hx : Ok x) {A : Cut2} (hAc : A = c853 ∨ A = c879) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hb x) A (P853 x) g st (rtRel x.Oth)) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : st1.pc = Host.addrOf (k + c27.i)) (hw : writesWithin S endL = true)
    (he : edgeOkF 18 [] A c27 9 S endL = true)
    (hcov : (A.dirty ++ endL).all (covered [] [] A c27) = true) (hr : g 38 = 24#64) :
    ∃ g', At2 k x.m0 48 x.Out (Hb x) c27 (P27 x) g' st1 (rtRel x.Oth) ∧ SameT g g' := by
  have hrs : A.rs.take 9 = rs9 := by rcases hAc with rfl | rfl <;> rfl
  have hb := hA.p.1.1.1
  have f20 := hb.1.1
  let env := A.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := endL) hw
  have hWs : ∀ a, InLim env endL a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limIn (c := A) hrs f20 (by decide) h
  have hP1 : P853 x g st1.data :=
    P853.frame hx hA.p (hm.kept_ro hA.wf) hW hWs (hm.df.trans hA.p.1.1.2.2.2.1)
  obtain ⟨hB1, -, -, -, hsl1, -, -⟩ := hP1
  have e : ∀ j < 38, gOf [] env j = g j := fun j hj ↦ gOf_low (by decide) env hj
  have hab := base_aliases_bounds (k := k) (d := st1.data) (B := c27) hx (by rfl) rfl rfl
    (PB.congr e hB1).1.1 fun q hq ↦ by cases hq
  refine ⟨_, hA.nextF hm hpc (B := c27) (σ := []) (p := 9) (lim := endL) he
    (fresh2_none (by decide)) hab.1 hab.2
    (covered_cov (ex := []) (fun _ _ ↦ rfl) hcov (H' := Hb x (gOf [] env)) fun a h ↦ h)
    ⟨PB.congr e hB1, ?_⟩, rfl, rfl⟩
  show SlotDone x (g 25).toNat 25 st1.data.dmem
  have : (g 38).toNat + 1 = 25 := by rw [hr]; rfl
  rwa [this] at hsl1

/-- **A `lanes` call at a segment's start**: from a leaf of a division's walk, the call reaches
`c879`; the closure changes only its stack. -/
theorem end_call (hx : Ok x) (hlanes : FcLanesSpec x.rt x.S') {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 48 x.Out (Hb x) c853 (P853 x) g st (rtRel x.Oth)) {S : SState}
    {st1 : MachineState} (hm : Match (c853.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (c853.envAt k g st.data) k st1
      (.call ProverAsm.Witness.X64.Lanes.fcLanesLabel c879.i))
    (hw : writesWithin S [(4, 0, 8)] = true)
    (hcall : callOk2 [] [] [] c853 c879 9 S [(4, 0, 8)] [] [] = true)
    (hcov : (c853.dirty ++ [(4, 0, 8)] ++ []).all (covered [] (exOf [] []) c853 c879) = true)
    (hrsp : S.reg .rsp = some (.ptr 4 0)) (hrdi : S.reg .rdi = some (.var 33)) :
    Eventually (x.tr (blks g)) (fun st2 ↦
      At2 k x.m0 48 x.Out (Hb x) c879 (P853 x) (gC [] [] [] (c853.envAt k g st.data) st2.data) st2 (rtRel x.Oth))
      st1 := by
  have hP := hA.p
  obtain ⟨hB, -, -, -, -, -, -⟩ := hA.p
  have hb := hB.1.1
  have f20 := hb.1.1
  have hH : ∀ a, Hb x g a → InRange x.ext (extBytes x) a := fun a h ↦ hx.exts_in h
  let env := c853.envAt k g st.data
  have hW := hm.sameOutside_within hA.wf (lim := [(4, 0, 8)]) hw
  have hWs : ∀ a, InLim env [(4, 0, 8)] a → scratchRet x.m0 x.S a :=
    fun a h ↦ hx.limIn (c := c853) (by rfl) f20 (by decide) h
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptOff x.Oth x.m0.dmem st1.data.dmem := (hA.kept.trans hk1).off
  have hdf : st1.data.df = false := hm.df.trans hB.1.2.2.2.1
  have hP1 := hP.frame hx hk1 hW hWs hdf
  have hrsp1 : rspOf st1.data = x.fr - 8#64 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    show env.base 4 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (env := env) (region4At (c := c853) (by rfl)), f20,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hfr := hx.fr_toNat
  have htab := hx.tablesAt hA (by rfl) rfl f20 hH
  have hpre : FcLanesPre x.S' (g 33) st1.data := by
    refine ⟨hm.regs .rdi _ hrdi, hP1.1.2.2.1, hP1.1.2.2.2.1, fun t ht ↦ ?_, fun p hp ↦ ?_,
      (hx.heapCall (st := st1) hrsp1 hk0 hdf).stack, ?_, hdf⟩
    · have hmem : t ∈ fcRdTables := List.mem_append_left _ (List.mem_append_right _ ht)
      obtain ⟨hby, hnw, hal⟩ := htab t hmem
      refine ⟨fun i hi ↦ ?_, hnw, hal⟩
      rw [hW _ fun h ↦ (hx.tabOff _ ⟨t, hmem, Run.inRange_add hi⟩).1 (hWs _ h)]
      exact hby i hi
    · have hs := hx.calleeRet hrsp1 hp
      refine ⟨fun hin ↦ hP1.1.notStack hx (b := (g 33, 102400)) (by simp) hin hs, fun ⟨t, ht, hin⟩ ↦
        (hx.tabOff p ⟨t, List.mem_append_left _ (List.mem_append_right _ ht), hin⟩).1 hs⟩
    · rw [hrsp1, BitVec.toNat_sub, BitVec.toNat_ofNat]
      simp only [Ctx.rsp0] at *
      omega
  refine At2.callR hA hm hpc (B := c879) (hx.lanesRun hlanes hrsp1 (b := (g 33, 102400)) (by simp)) ⟨rfl, hpre⟩ rfl (σ := []) (res := [])
    (resM := []) (p := 9) (lim := [(4, 0, 8)]) (clim := []) (cp := [])
    (Rc := scratch st1.data x.S') hcall fun st2 ⟨hsame, hsv, hdf2⟩ ↦ ?_
  have hs2 : ∀ a, scratch st1.data x.S' a → scratchRet x.m0 x.S a := fun a h ↦
    hx.calleeRet hrsp1 (by simp only [scratch, scratchRet, InRange] at h ⊢; omega)
  refine ⟨⟨hsame.mono fun a h ↦ .inr (.inl h), fun a h ↦ .inl (.inl (hx.callee_out hrsp1 h).2),
      fun r b n hr i hi h ↦ hx.fixed_callee (regions_fixed hx hA rfl rfl hb hr hi) hrsp1 h, Kept.toRel hsv.2,
      hsv.1⟩, (fun c hc ↦ absurd hc List.not_mem_nil), fresh2_none (by decide),
    (base_aliases_bounds (k := k) (d := st2.data) (B := c879) hx (by rfl) rfl rfl hb
      fun q hq ↦ by cases hq).1,
    (base_aliases_bounds (k := k) (d := st2.data) (B := c879) hx (by rfl) rfl rfl hb
      fun q hq ↦ by cases hq).2, fun a h ↦ ?_, hP1.frame hx hsv.2 hsame hs2 hdf2⟩
  rcases h with h | h
  · exact .inl (covered_all (gC_gok _ _ _ _ _) hcov h)
  · exact .inr (.inl h)

/-- What a round's end reaches: the next round's start, the frees, or a stop entry. -/
def EndR [Kraken.Labels] (x : Ctx) (k : Nat) (g : Nat → BitVec 64) (st' : MachineState) : Prop :=
  (∃ g', At2 k x.m0 48 x.Out (Hb x) c725 (P725 x) g' st' (rtRel x.Oth) ∧ (g' 38).toNat = (g 38).toNat + 1 ∧
    SameT g g') ∨ (∃ g', At2 k x.m0 48 x.Out (Hb x) c27 (P27 x) g' st' (rtRel x.Oth) ∧ SameT g g') ∨
    AtStop st'

/-- **After a `lanes` call** (`c879`): on to the next round or the frees. -/
theorem c879_step (hp : Placed code k) (hx : Ok x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hb x) c879 (P853 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g)) (EndR x k g) st := by
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl rfl hA.p.1.1.1 (blks g)) (cuts := cuts) (jt := jumpTable code) w879 ⟨trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inr (.inl (end_27 hx (.inr rfl) hA hm hpc w879_within
      w879_edge27 w879_cov27 ((cond24 hc).mpr rfl)))),
    fun st1 ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (end_next hx (.inr rfl) hA hm hpc w879_within
      w879_edge725 w879_cov725 fun h ↦ absurd ((cond24 hc).mp h) (by decide))), trivial⟩

/-- **A round's end** (`c853`): with `depth = 0` the next round or the frees; else the division
(`step_div`, 64 or 32 bits), then the next round or the frees, or the `lanes` call and `c879`. -/
theorem c853_step (hp : Placed code k) (hx : Ok x) (hlanes : FcLanesSpec x.rt x.S')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 48 x.Out (Hb x) c853 (P853 x) g st (rtRel x.Oth)) :
    Eventually (x.tr (blks g)) (EndR x k g) st := by
  obtain ⟨-, -, -, -, -, h47, h48⟩ := hA.p
  let env := c853.envAt k g st.data
  -- the leaves of a division's walk: the edges, or the `lanes` call
  have l27 : ∀ {S : SState} {b : Bool} {rest : List (SBool × Bool)} {st2 : MachineState},
      writesWithin S endL = true → edgeOkF 18 [] c853 c27 9 S endL = true →
      (c853.dirty ++ endL).all (covered [] [] c853 c27) = true →
      Match env S st2.data → CondsOk env ((SBool.cmp .eq .W64 (.var 38) (.lit 24), b) :: rest) →
      b = true → st2.pc = Host.addrOf (k + 27) → Eventually (x.tr (blks g)) (EndR x k g) st2 :=
    fun hw he hc hm hcs hb hpc ↦ .done _ (.inr (.inl (end_27 hx (.inl rfl) hA hm hpc hw he hc
      ((cond24 hcs).mpr hb))))
  have l725 : ∀ {S : SState} {b : Bool} {rest : List (SBool × Bool)} {st2 : MachineState},
      writesWithin S endL = true → edgeOkF 18 σNext c853 c725 9 S endL = true →
      (c853.dirty ++ endL).all (covered σNext [] c853 c725) = true →
      Match env S st2.data → CondsOk env ((SBool.cmp .eq .W64 (.var 38) (.lit 24), b) :: rest) →
      b = false → st2.pc = Host.addrOf (k + 725) → Eventually (x.tr (blks g)) (EndR x k g) st2 :=
    fun hw he hc hm hcs hb hpc ↦ .done _ (.inl (end_next hx (.inl rfl) hA hm hpc hw he hc
      fun h ↦ by have := (cond24 hcs).mp h; rw [hb] at this; cases this))
  have hd0 : ∀ {c : SBool} {rest : List (SBool × Bool)},
      CondsOk env ((c, true) :: (SBool.cmp .eq .W64 (.var 37) (.lit 0), false) :: rest) ∨
      CondsOk env ((c, false) :: (SBool.cmp .eq .W64 (.var 37) (.lit 0), false) :: rest) →
      g 37 ≠ 0#64 := by
    intro c rest h h0
    have h' : (g 37 == 0#64) = false := by rcases h with h | h <;> exact h.2.1
    rw [h0] at h'
    cases h'
  refine At2.walkR allocRun hp hA (cut_in hx hA rfl rfl rfl hA.p.1.1.1 (blks g)) (cuts := cuts) (jt := jumpTable code) w853
    ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ l27 w853_within w853_edge27 w853_cov27 hm hc rfl hpc,
      fun st1 ⟨hm, hc, hpc⟩ ↦ l725 w853_within w853_edge725 w853_cov725 hm hc rfl hpc,
      fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the 32-bit division
    obtain ⟨d0, pc0⟩ := st1
    simp only [Stop.Ok] at hpc hm
    subst hpc
    obtain ⟨hrax, hrcx, hrdx, -, -, -⟩ := w853_div
    have hsh : (g 38 ||| g 37) >>> 32 = 0#64 := by
      have h := hc.1
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
        beq_iff_eq] at h
      rw [show shiftCount .W64 32#64 = 32 by decide] at h
      exact h
    have h37 := hd0 (.inl hc)
    obtain ⟨eq1, eq2, lb⟩ := div32_eq hsh
    have erax : d0.regs.get64 .rax = UnOp.apply .trunc .W32 (g 38) := hm.regs .rax _ hrax
    have ercx : d0.regs.get64 .rcx = g 37 := hm.regs .rcx _ hrcx
    refine (toRun (step_divAcc (Or.inl rfl) (r := .rcx) (i := 47) (j := 48)
      (single_infix hp.1 code_870) hm ?_ ?_ ?_ ?_)).bindR fun s ⟨hps, hms⟩ ↦ ?_
    · rw [hm.regs .rdx _ hrdx]; rfl
    · rw [ercx]
      intro h0
      apply h37
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h0
      rw [lb] at this
      exact this
    · show g 47 = _
      rw [erax, ercx, h47, eq1]
    · show g 48 = _
      rw [erax, ercx, h48, eq2]
    refine walk_thenRun hp wDiv32 hA.wf (cut_in hx hA rfl rfl rfl hA.p.1.1.1 (blks g)) ⟨trivial, trivial, trivial, trivial, rfl, trivial⟩
      (by rw [hps, Nat.add_assoc]) hms
      ⟨fun st2 ⟨hm2, hc2, hpc2⟩ ↦ l27 wDiv32_chk.1 wDiv32_chk.2.1 wDiv32_chk.2.2.2.1 hm2 hc2 rfl hpc2,
        fun st2 ⟨hm2, hc2, hpc2⟩ ↦ l725 wDiv32_chk.1 wDiv32_chk.2.2.1 wDiv32_chk.2.2.2.2 hm2 hc2 rfl
          hpc2,
        fun st2 ⟨hm2, hc2, hpc2⟩ ↦ l27 wDiv32_chk.1 wDiv32_chk.2.1 wDiv32_chk.2.2.2.1 hm2 hc2 rfl hpc2,
        fun st2 ⟨hm2, hc2, hpc2⟩ ↦ l725 wDiv32_chk.1 wDiv32_chk.2.2.1 wDiv32_chk.2.2.2.2 hm2 hc2 rfl
          hpc2,
        fun st2 ⟨hm2, _, hpc2⟩ ↦ (end_call hx hlanes hA hm2 hpc2 wDiv32_call.1 wDiv32_call.2.1
          wDiv32_call.2.2.1 wDiv32_call.2.2.2.1 wDiv32_call.2.2.2.2).bindR fun st3 h ↦
            c879_step hp hx h, trivial⟩
  · -- the 64-bit division
    obtain ⟨d0, pc0⟩ := st1
    simp only [Stop.Ok] at hpc hm
    subst hpc
    obtain ⟨-, -, -, hrax, hrcx, hrdx⟩ := w853_div
    have h37 := hd0 (.inr hc)
    have erax : d0.regs.get64 .rax = g 38 := hm.regs .rax _ hrax
    have ercx : d0.regs.get64 .rcx = g 37 := hm.regs .rcx _ hrcx
    refine (toRun (step_divAcc (Or.inr rfl) (r := .rcx) (i := 47) (j := 48)
      (single_infix hp.1 code_863) hm ?_ ?_ ?_ ?_)).bindR fun s ⟨hps, hms⟩ ↦ ?_
    · rw [hm.regs .rdx _ hrdx]; rfl
    · rw [ercx, low_W64]; exact h37
    · show g 47 = _
      rw [erax, ercx, h47]
    · show g 48 = _
      rw [erax, ercx, h48]
    refine walk_thenRun hp wDiv64 hA.wf (cut_in hx hA rfl rfl rfl hA.p.1.1.1 (blks g)) ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩
      (by rw [hps, Nat.add_assoc]) hms
      ⟨fun st2 ⟨hm2, hc2, hpc2⟩ ↦ l27 wDiv64_chk.1 wDiv64_chk.2.1 wDiv64_chk.2.2.2.1 hm2 hc2 rfl hpc2,
        fun st2 ⟨hm2, hc2, hpc2⟩ ↦ l725 wDiv64_chk.1 wDiv64_chk.2.2.1 wDiv64_chk.2.2.2.2 hm2 hc2 rfl
          hpc2,
        fun st2 ⟨hm2, _, hpc2⟩ ↦ (end_call hx hlanes hA hm2 hpc2 wDiv64_call.1 wDiv64_call.2.1
          wDiv64_call.2.2.1 wDiv64_call.2.2.2.1 wDiv64_call.2.2.2.2).bindR fun st3 h ↦
            c879_step hp hx h,
        fun st2 ⟨hm2, hc2, hpc2⟩ ↦ l27 wDiv64_chk.1 wDiv64_chk.2.1 wDiv64_chk.2.2.2.1 hm2 hc2 rfl hpc2,
        fun st2 ⟨hm2, hc2, hpc2⟩ ↦ l725 wDiv64_chk.1 wDiv64_chk.2.2.1 wDiv64_chk.2.2.2.2 hm2 hc2 rfl
          hpc2, trivial⟩

/-- **The round loop**: from a round's start (`c725`), by induction on the rounds left, the frees
(`c27`) with the slot's `25` rounds done, or a stop entry. -/
theorem round_loop (hp : Placed code k) (hx : Ok x) (hlin : FcLinearSpec x.rt k)
    (hchi : FcChiSpec x.rt k) (hlanes : FcLanesSpec x.rt x.S') (n : Nat) :
    ∀ (g : Nat → BitVec 64) (st : MachineState),
      At2 k x.m0 48 x.Out (Hb x) c725 (P725 x) g st (rtRel x.Oth) → 24 - (g 38).toNat ≤ n →
      Eventually (x.tr (blks g)) (fun st' ↦
        (∃ g', At2 k x.m0 48 x.Out (Hb x) c27 (P27 x) g' st' (rtRel x.Oth) ∧ SameT g g') ∨ AtStop st') st := by
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro g st hA hn
    refine (c725_step hx hlin hA).bindR fun s1 h1 ↦ h1.elim (fun hA1 ↦
      (c730_step hp hx hA1).bindR fun s2 hA2 ↦ (c774_step hx hchi hA2).bindR fun s3 h3 ↦
        h3.elim (fun hA3 ↦ (c853_step hp hx hlanes hA3).bindR fun s4 h4 ↦ ?_)
          (fun h ↦ .done _ (.inr h))) (fun h ↦ .done _ (.inr h))
    rcases h4 with ⟨g', hA', h38, h25⟩ | ⟨g', hA', h25⟩ | h
    · have hle : (g' 38).toNat ≤ 24 := hA'.p.2.1.2.1
      have h38' : (g' 38).toNat = (g 38).toNat + 1 := h38
      have h25' : SameT g g' := h25
      first
      | exact absurd hn (by
          show ¬ 24 - (g 38).toNat ≤ 0
          omega)
      | exact h25'.2 ▸ (ih g' s4 hA' (by omega)).monoR fun st' h ↦ h.imp_left fun ⟨g'', h1, h2⟩ ↦ ⟨g'', h1, h25'.trans h2⟩
    · exact .done _ (.inl ⟨g', hA', h25⟩)
    · exact .done _ (.inr h)

end

end

end ProverAsm.Witness.X64.Tramp.Fc
