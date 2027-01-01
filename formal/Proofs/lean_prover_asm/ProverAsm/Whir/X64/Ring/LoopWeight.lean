module

public import ProverAsm.Whir.X64.Ring.LoopPhi

/-!
# The coordinate weights' loops: a weight

At a weight's head (`hO`, `WB w`) the basis element `x_w` is written to `640(%rsp)` and loaded as `Ψ`'s value
(`hO_step`, to `Ψ`'s head at step `0`); at the weight's store (`cW`, `PW`) the weight is written to its slot, and the
run goes on to the next weight's head or, after the last, to the stop (`cW_step`, `cZ`, `PZ`).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Field.Lanes
open ProverAsm.Whir.X64.FoldRows (add64 shr64)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

/-- **At the stop**: `PA`, the 192 weights stored, the frame past the weights at `9856(%rsp)`. -/
def PZ [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData)
    (sHat point : List E) (sponge : Sponge) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PA rt σ0 sc m0 sHat point sponge g d ∧ WeightsAt d.dmem m0 (ch16 sponge) 192 ∧
    g 160 = fragBase m0 + BitVec.ofNat 64 9864

end

public section

theorem lw_basis (w : Nat) :
    lw0 (coordinateBasisE w) = (if w / 64 = 0 then 1#64 <<< (w % 64) else 0#64) ∧
      lw1 (coordinateBasisE w) = (if w / 64 = 1 then 1#64 <<< (w % 64) else 0#64) ∧
      lw2 (coordinateBasisE w) = (if w / 64 = 2 then 1#64 <<< (w % 64) else 0#64) :=
  ⟨lane_basis w 0, lane_basis w 1, lane_basis w 2⟩

/-- **The basis element's limb index**, `w >> 6 < 3`. -/
theorem limbS_lt [Kraken.Labels] {env : Env} {w : Nat} (h112 : env.vars 112 = BitVec.ofNat 64 w) (hw : w < 192) :
    (limbS.eval env).toNat < 3 := by
  show (BinOp.apply .shr .W64 (env.vars 112) (BitVec.ofNat 64 6)).toNat < 3
  rw [shr64 _ (by decide), h112, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow]
  omega

/-- A word's bytes written, as an address's `get?`s. -/
theorem word_get {d : DataMem} {b : BitVec 64} {o : Nat} {v : BitVec 64}
    (h : BytesAt d (b + BitVec.ofNat 64 o) ((List.range 8).map (Sym.byteOf v))) :
    ∀ i < 8, d.get? (b + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf v i) := fun i hi => by
  have := h i (by simp; omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_map, List.getElem_range] at this

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

/-- **The bounds at a weight's head**: `640(%rsp)` aligned, the tables aligned, the limb index below `3`. -/
theorem hO_bounds (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    {g : Nat → BitVec 64} {d : MachineData} (h17 : g 17 = fragBase m0) (ha110 : (g 110).toNat % 16 = 0)
    (ha111 : (g 111).toNat % 16 = 0) {w : Nat} (h112 : g 112 = BitVec.ofNat 64 w) (hw : w < 192) :
    ∀ q ∈ hO.bounds, (q.1.eval (hO.envAt k g d)).toNat < q.2 := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact alignS_ok h.2.1 hR8 hRnw (Env.base_eq (show (hO.envAt k g d).regions[0]? = some (g 17, 5256) from rfl)
      |>.trans h17) _ List.mem_cons_self
  rcases List.mem_append.mp hq with hq | hq
  · exact alignT_ok rfl rfl ha110 ha111 q hq
  · rw [List.mem_singleton] at hq
    subst hq
    exact limbS_lt h112 hw

/-- **The basis element** (`hO` to `Ψ`'s head at step `0`). -/
theorem hO_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hO (WB rt σ0 sc m0 sHat point sponge w) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hG
      (PG rt σ0 sc m0 sHat point sponge w 0) g' st' (rtRel σ0.own)) st := by
  have hWB := hA.p
  have hWB0 := hWB
  obtain ⟨-, -, -, -, -, -, h160, h112, hw192, -⟩ := hWB0
  have h17 : g 17 = fragBase m0 := base17 hA
  obtain ⟨hok, hcov⟩ := wO_ok
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wO ⟨trivial, trivial⟩ ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  set E0 := hO.envAt k g st.data
  have hk : Keeps g (gOf σV E0) := keeps_gOf (σ := σV) (by decide) _
  have hWB' := WB.walk h hS hoff hA rfl hWB hm (lim := limO) rfl (by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2) hk
  have hWB'0 := hWB'
  obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB'0
  have hb := fun j (hj : j < 3) => basisS_eval (env := E0) h112 hw192 j hj
  obtain ⟨l0, l1, l2⟩ := lw_basis w
  have hP : PG rt σ0 sc m0 sHat point sponge w 0 (gOf σV E0) st'.data :=
    ⟨hWB', by decide, rfl, ⟨rfl, rfl, rfl⟩,
      ⟨(hb 0 (by decide)).trans l0.symm, (hb 1 (by decide)).trans l1.symm, (hb 2 (by decide)).trans l2.symm⟩⟩
  exact .done _ ⟨_, hA.next (B := hG) hm hpc hok (fresh2_none (by decide))
    (alias_ok (al := [rspAl]) rfl rfl rfl h110' h111'
      (rspAl_ok rfl rfl (hk.1 17 (by decide) ▸ h17) ((hk.2 160 (by simp)).trans h160)))
    (fun q hq => (List.mem_append.mp hq).elim (alignT_ok rfl rfl ha110' ha111' q) fun hq => by
      rw [List.mem_singleton] at hq; subst hq; exact r9_ok (j := 0) (by decide) rfl)
    (cov_next hcov) hP⟩

/-- **The weight's store** (`cW`), to the next weight's head or, after the last, to the stop. -/
theorem cW_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) cW (PW rt σ0 sc m0 sHat point sponge w) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (w + 1 < 192 ∧ ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hO
      (WB rt σ0 sc m0 sHat point sponge (w + 1)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) cZ (PZ rt σ0 sc m0 sHat point sponge) g' st'
          (rtRel σ0.own)) st := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  obtain ⟨hWB, hx, h143, h144⟩ := hA.p
  have hWB0 := hWB
  obtain ⟨hPA, -, -, -, -, -, -, h112, hw192, -, -, hWt⟩ := hWB0
  have h17 : g 17 = fragBase m0 := base17 hA
  obtain ⟨hokO, hcovO, hokZ, hcovZ, hwrd⟩ := wW_ok
  have hwd : ∀ o (v : Sym), (o, v) ∈ [(0, Sym.var 120), (8, .var 121), (16, .var 119)] →
      ∀ i < 8, findWrite 9 (o + i) wW.S0.mem = some (v, i) := fun o v hov i hi => by
    have := List.all_eq_true.mp hwrd i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hov
    rcases hov with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Nat.zero_add]; exact this.1.1
    · exact this.1.2
    · exact this.2
  have hwr : writesWithin wW.S0 limW = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hokZ; exact hokZ.1.1.2
  have hfb := fragBase_toNat (m := m0) hR8
  have h144n : (g 144).toNat = (rspOf m0).toNat + 5248 + 24 * w := by
    rw [h144, toNat_add_ofNat _ _ (by omega), hfb]; omega
  have hr9 : ∀ d, (cW.envAt k g d).regions[9]? = some (g 144, 24) := fun _ => rfl
  -- the slot's bytes
  have hslot : ∀ (d : MachineData) a, InLim (cW.envAt k g d) limW a →
      InFrag m0 18008 a ∧ (rspOf m0).toNat + 5248 + 24 * w ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 5248 + 24 * w + 24
          :=
    fun d a ha => by
      obtain ⟨q, hq, b', sz, hb', h1, h2⟩ := ha
      simp only [limW, List.mem_singleton] at hq
      subst hq
      rw [hr9 d, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      dsimp only at h1 h2
      rw [h144n] at h1 h2
      refine ⟨?_, by omega, by omega⟩
      unfold InFrag
      rw [inRange_iff (by rw [hfb]; omega), hfb]
      omega
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wW ⟨trivial, trivial, trivial⟩
    ⟨fun st' hh => ?_, fun st' hh => ?_, trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hh <;>
    (set E0 := cW.envAt k g st.data with hE0) <;>
    (have hs : SameOutside st.data.dmem st'.data.dmem (InLim E0 limW) := hm.sameOutside_within hA.wf hwr) <;>
    (have hkd := hm.kept_ro hA.wf) <;>
    (have hWt' : WeightsAt st'.data.dmem m0 (ch16 sponge) (w + 1) := by
      intro w' hw'
      rcases Nat.lt_or_ge w' w with hlt | hge
      · exact weightsAt_keep hWt hw192.le hRnw hs (fun a ha => .inr (hslot _ a ha).2.1) w' hlt
      · obtain rfl : w' = w := by omega
        have hb0 := hm.bytesAt_write (hr9 st.data) (o := 0) (n := 8) (by decide) (v := .var 120) (hwd 0 _ (by simp))
        have hb1 := hm.bytesAt_write (hr9 st.data) (o := 8) (n := 8) (by decide) (v := .var 121) (hwd 8 _ (by simp))
        have hb2 := hm.bytesAt_write (hr9 st.data) (o := 16) (n := 8) (by decide) (v := .var 119) (hwd 16 _ (by simp))
        have e : off (rspOf m0) (5248 + 24 * w') = g 144 + BitVec.ofNat 64 0 := by
          rw [h144, BitVec.add_zero, fragBase_add m0 (by omega), off, show 5256 + 24 * w' - 8 = 5248 + 24 * w' by
            omega]
        rw [e, ← ProverAsm.Bus.X64.LayoutTables.Term.ofWords_limbs ((coordinateWeights (ch16 sponge)).getD w' 0),
          show ((coordinateWeights (ch16 sponge)).getD w' 0).c0.lane.toBitVec = g 120 from hx.1.symm,
          show ((coordinateWeights (ch16 sponge)).getD w' 0).c1.lane.toBitVec = g 121 from hx.2.1.symm,
          show ((coordinateWeights (ch16 sponge)).getD w' 0).c2.lane.toBitVec = g 119 from hx.2.2.symm]
        exact ProverAsm.Bus.X64.LayoutTables.Term.esAt_ofWords (by unfold NoWrap; rw [BitVec.add_zero, h144n]; omega)
          (word_get hb0) (word_get hb1) (word_get hb2)) <;>
    (have htest := ProverAsm.Bus.X64.LayoutTables.eq_test (env := E0)
      (.bin .add .W64 (.var 112) (.lit 1)) 192 (cond_not hc)) <;>
    (rw [show (Sym.bin .add .W64 (.var 112) (.lit 1)).eval E0 = BitVec.ofNat 64 (w + 1) by
      show BinOp.apply .add .W64 (g 112) (BitVec.ofNat 64 1) = _
      rw [add64, h112, ← BitVec.ofNat_add]] at htest) <;>
    (have hcv : ∀ (B : Cut2) (σ : List (Nat × Sym)), cW.dirty.all (covered σ [] cW B) = true →
        ∀ a, InLim E0 (cW.dirty ++ limW) a ∨ HW m0 g a →
          InLim (B.envAt k (gOf σ E0) st'.data) B.dirty a ∨ HW m0 (gOf σ E0) a := fun B σ hcov a ha => by
      rcases ha with ha | ha
      · rcases inLim_append.mp ha with ha | ha
        · exact .inl (covered_all (ex := []) (fun _ _ => rfl) hcov ha)
        · obtain ⟨-, h1, h2⟩ := hslot _ a ha
          refine .inr ?_
          unfold HW
          have ho : (off (rspOf m0) 5248).toNat = (rspOf m0).toNat + 5248 := toNat_add_ofNat _ _ (by omega)
          rw [inRange_iff (by rw [ho]; omega), ho]
          omega
      · exact .inr ha)
  · have hw1 : w + 1 < 192 := by
      rcases Nat.lt_or_ge (w + 1) 192 with h' | h'
      · exact h'
      · exact absurd (htest.mpr (by congr 1; omega)) (by decide)
    set σ1 : List (Nat × Sym) := [(112, .bin .add .W64 (.var 112) (.lit 1))]
    have e112 : gOf σ1 E0 112 = BitVec.ofNat 64 (w + 1) := by
      show BinOp.apply .add .W64 (g 112) (BitVec.ofNat 64 1) = _
      rw [add64, h112, ← BitVec.ofNat_add]
    have hWB' := hWB.frame h hS hoff (hm.df.trans hPA.1.1.1.1.1) hkd hs
      (fun a ha => ⟨(hslot _ a ha).1, by have := (hslot _ a ha).2.2; omega⟩)
      (fun i hi => gOf_var E0 (by intro q hq; rw [List.mem_singleton] at hq; subst hq; dsimp only; omega))
      (fun i hi => gOf_var E0 (by
        intro q hq; rw [List.mem_singleton] at hq; subst hq; dsimp only
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; omega)) e112 hw1 hWt'
    have hWB'0 := hWB'
    obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB'0
    exact .done _ (.inl ⟨hw1, _, hA.next (B := hO) hm hpc hokO (fresh2_none (by decide))
      (alias_ok (al := []) rfl rfl rfl h110' h111' fun _ hq => by cases hq)
      (hO_bounds h ((gOf_var E0 (j := 17) (by decide)).trans h17) ha110' ha111' e112 hw1)
      (hcv hO σ1 hcovO) hWB'⟩)
  · have hw1 : w + 1 = 192 := by
      have := congrArg BitVec.toNat (htest.mp rfl)
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hPA' := PA.keepW h hS hoff hPA (hm.df.trans hPA.1.1.1.1.1) hkd hs
      (fun a ha => ⟨(hslot _ a ha).1, by have := (hslot _ a ha).2.2; omega⟩) (g' := gOf [] E0) fun _ _ => rfl
    have hWB'0 := hWB
    obtain ⟨-, -, h110, h111, -, -, h160, -⟩ := hWB'0
    exact .done _ (.inr ⟨_, hA.next (B := cZ) hm hpc hokZ (fresh2_none (by decide))
      (alias_ok (al := []) rfl rfl rfl h110 h111 fun _ hq => by cases hq) (fun _ hq => by cases hq)
      (hcv cZ [] hcovZ) ⟨hPA', hw1 ▸ hWt', h160⟩⟩)

end

end ProverAsm.Whir.X64.Ring
