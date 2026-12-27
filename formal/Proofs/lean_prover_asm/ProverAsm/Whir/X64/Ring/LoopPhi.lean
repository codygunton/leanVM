module

public import ProverAsm.Whir.X64.Ring.LoopPsi

/-!
# The coordinate weights' loops: `Φ`

`Φ`'s stage `p` (`PF` at `hF`): the stage's value `s` saved and `f_p` loaded (`hF_step`, to the squarings `hS`,
`PQ`); `s` squared eight times (`hS_step`, `sqI`); `f_p · s` (`eF_step`, to `pF`, `PFp`); the sum plus it, back to
`Φ`'s head at stage `p + 1` or, after the eighth, to the weight's store (`pF_step`, `cW`, `PW`).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Field.Lanes
open ProverAsm.FieldE (square64)
open ProverAsm.Whir.X64.FoldRows (cl ch xo add64 xor64)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked

set_option Elab.async false

@[expose] public section

/-- `s` squared `i` times. -/
abbrev sqI (s : E) (i : Nat) : E := Nat.repeat (fun v ↦ v * v) i s

section
variable [Kraken.Labels]

/-- `f_p`, the challenge `p`. -/
abbrev fP (sponge : Sponge) (p : Nat) : E := (ch16 sponge).getD p 0

/-- **At a squaring**, stage `p`, `i < 8` squarings done: EBP `8 - i`, the value `s` squared `i` times, `s`
saved, `f_p` loaded, the sum `phiAcc`'s. -/
def PQ (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w p i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 sc m0 sHat point sponge w g d ∧ p < 8 ∧ g 115 = BitVec.ofNat 64 (24 * p) ∧ i < 8 ∧
    g 122 = BitVec.ofNat 64 (8 - i) ∧ L3 g 116 117 118 (sqI (phiW sponge w p).2 i) ∧
    L3 g 134 135 136 (phiW sponge w p).2 ∧ L3 g 137 138 139 (fP sponge p) ∧ L3 g 120 121 119 (phiW sponge w p).1

/-- **At the squarings' end**: the next stage's value. -/
def PE (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 sc m0 sHat point sponge w g d ∧ p < 8 ∧ g 115 = BitVec.ofNat 64 (24 * p) ∧
    L3 g 116 117 118 (sqI (phiW sponge w p).2 8) ∧ L3 g 134 135 136 (phiW sponge w p).2 ∧
    L3 g 137 138 139 (fP sponge p) ∧ L3 g 120 121 119 (phiW sponge w p).1

/-- **At `Φ`'s product's coefficients**: R9 past `f_p`, the coefficients' words reduced `f_p · s`'s limbs. -/
def PFp (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 sc m0 sHat point sponge w g d ∧ p < 8 ∧ g 115 = BitVec.ofNat 64 (24 * (p + 1)) ∧
    L3 g 116 117 118 (sqI (phiW sponge w p).2 8) ∧ L3 g 120 121 119 (phiW sponge w p).1 ∧
    red (g 125) (g 127) = lw0 (fP sponge p * (phiW sponge w p).2) ∧
    red (g 126) (g 128) = lw1 (fP sponge p * (phiW sponge w p).2) ∧
    red (g 129) (g 130) = lw2 (fP sponge p * (phiW sponge w p).2)

/-- **At the weight's store**: the weight `w` in XMM2 and R10, RAX `3 w`, its slot at `5248 + 24 w(%rsp)`. -/
def PW (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 sc m0 sHat point sponge w g d ∧ L3 g 120 121 119 ((coordinateWeights (ch16 sponge)).getD w 0) ∧
    g 143 = BitVec.ofNat 64 (3 * w) ∧ g 144 = fragBase m0 + BitVec.ofNat 64 (5256 + 24 * w)

end

end

public section

/-- EBP's count down: `8 - i` less one, and its test. -/
theorem ebp_step : ∀ i : Fin 8,
    BinOp.apply .sub .W32 (BitVec.ofNat 64 (8 - i.val)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (8 - (i.val + 1)) ∧
      CmpOp.apply .eq .W32 (BitVec.ofNat 64 (8 - (i.val + 1))) (BitVec.ofNat 64 0) = decide (i.val + 1 = 8) := by
  decide

theorem sqI_succ (s : E) (i : Nat) : sqI s (i + 1) = sqI s i * sqI s i := rfl

theorem phiW_succ (sponge : Sponge) (w : Nat) {p : Nat} (hp : p < 8) :
    phiW sponge w (p + 1) = ((phiW sponge w p).1 + fP sponge p * (phiW sponge w p).2, sqI (phiW sponge w p).2 8) := by
  rw [phiW, phiAcc_succ _ (by simp [len_ch16]; omega)]
  rw [show (fsC sponge)[p]'(by simp [len_ch16]; omega) = fP sponge p by
    rw [fP, List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len_ch16]; omega),
      Option.getD_some]]
  rfl

/-- **The weight is `Φ` of the basis element.** -/
theorem weight_eq (sponge : Sponge) (w : Nat) (hw : w < 192) :
    (coordinateWeights (ch16 sponge)).getD w 0 = (phiW sponge w 8).1 := by
  rw [coordinateWeights, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hw, Option.map_some,
    Option.getD_some, ringPhi_eq _ _ (by simp [len_ch16, Verifier.ringMapWidth])
        (by simp [len_ch16, Verifier.ringMapWidth])]
  rfl

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

omit [Host] in
/-- **`f_p`'s limb `l`**, R9 `24 p`. -/
theorem fS_eval [Kraken.Labels] {env : Env}
    (hb : BytesAt env.mem0 (off (rspOf m0) 9888) ((ch16 sponge).flatMap E.toBytes))
    (h8 : env.base 8 = fragBase m0 + BitVec.ofNat 64 9864) {p : Nat} (hp : p < 8)
    (h115 : env.vars 115 = BitVec.ofNat 64 (24 * p)) {l : Nat} (hl : l < 3) :
    (fS l).eval env = ((fP sponge p).limb ⟨l, hl⟩).lane.toBitVec := by
  show env.load 8 (32 + 8 * l + (env.vars 115).toNat) 8 = _
  rw [h115, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show 32 + 8 * l + 24 * p = 32 + (24 * p + 8 * l) by omega,
    ch_load hb h8 (by rw [len_ch16]; omega) hl, fP, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [len_ch16]; omega), Option.getD_some]

/-- **`Φ`'s stage**: the stage's value saved, `f_p` loaded (`hF` to `hS`). -/
theorem hF_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS8 : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hF (PF rt σ0 sc m0 sHat point sponge w p) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hS
      (PQ rt σ0 sc m0 sHat point sponge w p 0) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hWB, hp8, h115, hv, hs⟩ := hA.p
  have hWB0 := hWB
  obtain ⟨hPA, -, -, -, -, -, h160, -⟩ := hWB0
  obtain ⟨hok, hcov⟩ := wF_ok
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wF ⟨trivial, trivial⟩ ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  set E0 := hF.envAt k g st.data
  have hk : Keeps g (gOf σT E0) := keeps_gOf (σ := σT) (by decide) _
  have hWB' := WB.walk h hS8 hoff hA rfl hWB hm (lim := limF) rfl (by
    simp only [edgeOk2, Bool.and_eq_true] at hok; exact hok.1.1.2) hk
  have hWB'0 := hWB'
  obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB'0
  have h8 : E0.base 8 = fragBase m0 + BitVec.ofNat 64 9864 := by
    rw [Env.base_eq (show E0.regions[8]? = some (g 160, 8152) from rfl), h160]
  have hf := fun l (hl : l < 3) => fS_eval (env := E0) hPA.2.2 h8 hp8 h115 hl
  have hP : PQ rt σ0 sc m0 sHat point sponge w p 0 (gOf σT E0) st'.data := by
    refine ⟨hWB', hp8, (gOf_var E0 (j := 115) (by decide)).trans h115, by decide, rfl, ?_, ?_, ?_, ?_⟩
    · exact ⟨(gOf_var E0 (j := 116) (by decide)).trans hv.1, (gOf_var E0 (j := 117) (by decide)).trans hv.2.1,
        (gOf_var E0 (j := 118) (by decide)).trans hv.2.2⟩
    · exact hv
    · exact ⟨hf 0 (by decide), hf 1 (by decide), hf 2 (by decide)⟩
    · exact ⟨(gOf_var E0 (j := 120) (by decide)).trans hs.1, (gOf_var E0 (j := 121) (by decide)).trans hs.2.1,
        (gOf_var E0 (j := 119) (by decide)).trans hs.2.2⟩
  exact .done _ ⟨_, hA.next (B := hS) hm hpc hok (fresh2_none (by decide))
    (alias_ok (al := []) rfl rfl rfl h110' h111' fun _ hq => by cases hq)
    (alignT_ok rfl rfl ha110' ha111') (cov_next hcov) hP⟩

/-- **A squaring**, to the next or, after the eighth, to the squarings' end (`hS` to `hS` or `eF`). -/
theorem hS_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS8 : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w p i : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hS (PQ rt σ0 sc m0 sHat point sponge w p i) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (i + 1 < 8 ∧ ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hS
      (PQ rt σ0 sc m0 sHat point sponge w p (i + 1)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) eF (PE rt σ0 sc m0 sHat point sponge w p) g' st'
          (rtRel σ0.own))
      st := by
  obtain ⟨hWB, hp8, h115, hi8, h122, hv, hs, hf, hsum⟩ := hA.p
  obtain ⟨hok, hcov, hwr, hokE, hcovE, -⟩ := wH_ok
  obtain ⟨esub, etest⟩ := ebp_step ⟨i, hi8⟩
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wH ⟨trivial, trivial, trivial⟩
    ⟨fun st' hh => ?_, fun st' hh => ?_, trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hh <;>
    (set E0 := hS.envAt k g st.data with hE0) <;>
    (have hk : Keeps g (gOf σH E0) := keeps_gOf (σ := σH) (by decide) _) <;>
    (have hWB' := WB.walk h hS8 hoff hA rfl hWB hm (lim := []) rfl hwr hk) <;>
    (have hWB'0 := hWB') <;>
    (obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB'0) <;>
    (have e122 : gOf σH E0 122 = BitVec.ofNat 64 (8 - (i + 1)) := by
      rw [show gOf σH E0 122 = BinOp.apply .sub .W32 (g 122) (BitVec.ofNat 64 1) from rfl, h122, esub]) <;>
    (have htest := cond_not hc) <;>
    (rw [show (SBool.cmp .eq .W32 (.bin .sub .W32 (.var 122) (.lit 1)) (.lit 0)).eval E0 =
      CmpOp.apply .eq .W32 (gOf σH E0 122) (BitVec.ofNat 64 0) from rfl, e122, etest] at htest) <;>
    (have hsq : L3 (gOf σH E0) 116 117 118 (sqI (phiW sponge w p).2 (i + 1)) := by
      rw [sqI_succ]
      refine ⟨?_, ?_, ?_⟩
      · rw [show gOf σH E0 116 = sqS0.eval E0 from rfl, sqS0_eval, lw0_sq, show E0.vars = g from rfl, hv.1]
      · rw [show gOf σH E0 117 = sqS1.eval E0 from rfl, sqS1_eval, lw1_sq, show E0.vars = g from rfl, hv.2.2]
      · rw [show gOf σH E0 118 = sqS2.eval E0 from rfl, sqS2_eval, lw2_sq, show E0.vars = g from rfl, hv.2.1,
          hv.2.2]) <;>
    (have hrest : L3 (gOf σH E0) 134 135 136 (phiW sponge w p).2 ∧ L3 (gOf σH E0) 137 138 139 (fP sponge p) ∧
        L3 (gOf σH E0) 120 121 119 (phiW sponge w p).1 ∧ gOf σH E0 115 = BitVec.ofNat 64 (24 * p) :=
      ⟨⟨hs.1, hs.2.1, hs.2.2⟩, ⟨hf.1, hf.2.1, hf.2.2⟩, ⟨hsum.1, hsum.2.1, hsum.2.2⟩, h115⟩)
  · have hi : i + 1 < 8 := by simp at htest; omega
    exact .done _ (.inl ⟨hi, _, hA.next (B := hS) hm hpc hok (fresh2_none (by decide))
      (alias_ok (al := []) rfl rfl rfl h110' h111' fun _ hq => by cases hq)
      (alignT_ok rfl rfl ha110' ha111') (cov_next (by rw [List.append_nil]; exact hcov))
      ⟨hWB', hp8, hrest.2.2.2, hi, e122, hsq, hrest.1, hrest.2.1, hrest.2.2.1⟩⟩)
  · have hi : i + 1 = 8 := by simpa using htest
    rw [hi] at hsq
    exact .done _ (.inr ⟨_, hA.next (B := eF) hm hpc hokE (fresh2_none (by decide))
      (alias_ok (al := []) rfl rfl rfl h110' h111' fun _ hq => by cases hq)
      (alignT_ok rfl rfl ha110' ha111') (cov_next (by rw [List.append_nil]; exact hcovE))
      ⟨hWB', hp8, hrest.2.2.2, hsq, hrest.1, hrest.2.1, hrest.2.2.1⟩⟩)

/-- **`Φ`'s product** (`eF` to `pF`). -/
theorem eF_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) eF (PE rt σ0 sc m0 sHat point sponge w p) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) pF
      (PFp rt σ0 sc m0 sHat point sponge w p) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hWB, hp8, h115, hv, hs, hf, hsum⟩ := hA.p
  obtain ⟨hok, hcov, hwr⟩ := wFE_ok
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wFE ⟨trivial, trivial⟩ ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  set E0 := eF.envAt k g st.data
  have hk : Keeps g (gOf σE E0) := keeps_gOf (σ := σE) (by decide) _
  have hWB' := WB.walk h hS hoff hA rfl hWB hm (lim := []) rfl hwr hk
  have hWB'0 := hWB'
  obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB'0
  have e115 : gOf σE E0 115 = BitVec.ofNat 64 (24 * (p + 1)) := by
    rw [show gOf σE E0 115 = BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 115) from rfl, h115, r9_add]
  have hP : PFp rt σ0 sc m0 sHat point sponge w p (gOf σE E0) st'.data := by
    refine ⟨hWB', hp8, e115, ⟨hv.1, hv.2.1, hv.2.2⟩, ⟨hsum.1, hsum.2.1, hsum.2.2⟩, ?_, ?_, ?_⟩
    · exact net_d0 (env := E0) hf.1 hf.2.1 hf.2.2 hs.1 hs.2.1 hs.2.2
    · exact net_d1 (env := E0) hf.1 hf.2.1 hf.2.2 hs.1 hs.2.1 hs.2.2
    · exact net_c2 (env := E0) hf.1 hf.2.1 hf.2.2 hs.1 hs.2.1 hs.2.2
  exact .done _ ⟨_, hA.next (B := pF) hm hpc hok (fresh2_none (by decide))
    (alias_ok (al := []) rfl rfl rfl h110' h111' fun _ hq => by cases hq)
    (alignT_ok rfl rfl ha110' ha111') (cov_next (by rw [List.append_nil]; exact hcov)) hP⟩


omit [Host] in
/-- `3 w` as the code computes it. -/
theorem w3_eval {w : Nat} (_hw : w < 192) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 w) (BinOp.apply .mul .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (3 * w) := by
  rw [add64, ProverAsm.Whir.X64.FoldRows.mul64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The weight's slot as the code computes it: `RSP + 5248 + 8 (3 w)`. -/
theorem slot_eval {w : Nat} (_hw : w < 192) {g0 : BitVec 64} :
    g0 + BitVec.ofInt 64 5256 + BinOp.apply .mul .W64 (BitVec.ofNat 64 (3 * w)) (BitVec.ofNat 64 8) =
      g0 + BitVec.ofNat 64 (5256 + 24 * w) := by
  rw [ProverAsm.Whir.X64.FoldRows.mul64, BitVec.add_assoc, show BitVec.ofInt 64 5256 = BitVec.ofNat 64 5256 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- The weight's slot's alias: `RSP + 8 (3 w)` is the slot less `5248`. -/
theorem slot_alias {w : Nat} (_hw : w < 192) {x : BitVec 64} :
    BinOp.apply .add .W64 (x + BitVec.ofInt 64 8) (BinOp.apply .mul .W64 (BitVec.ofNat 64 (3 * w)) (BitVec.ofNat 64
        8)) =
      x + BitVec.ofNat 64 (5256 + 24 * w) + BitVec.ofInt 64 (-5248) := by
  have hneg : BitVec.ofInt 64 (-5248) = -BitVec.ofNat 64 5248 := by
    rw [show (-5248 : Int) = -((5248 : Nat) : Int) from rfl, BitVec.ofInt_neg, BitVec.ofInt_natCast]
  have hm : BitVec.ofNat 64 (3 * w) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (24 * w) := by
    rw [← BitVec.ofNat_mul, show 3 * w * 8 = 24 * w by omega]
  rw [add64, ProverAsm.Whir.X64.FoldRows.mul64, hm, hneg, ← BitVec.sub_eq_add_neg,
    show 5256 + 24 * w = (8 + 24 * w) + 5248 by omega, BitVec.ofNat_add (8 + 24 * w), ← BitVec.add_assoc,
    BitVec.add_sub_cancel, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
    ← BitVec.ofNat_add]

/-- **The weight's slot is new at the store**: frame bytes past the region below the weights, before the frame
past them, apart from the regions past the frame. -/
theorem slot_fresh (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0)
    (hS : 8 ≤ S) {g : Nat → BitVec 64} {d : MachineData} (hk : KeptRel (rtRel σ0.own) m0.dmem d.dmem) {w : Nat} (hw :
      w < 192)
    (hFA : FrameApart m0 g) (h17 : g 17 = fragBase m0) (h160 : g 160 = fragBase m0 + BitVec.ofNat 64 9864)
    (h144 : g 144 = fragBase m0 + BitVec.ofNat 64 (5256 + 24 * w)) :
    Fresh2 m0 d (OutR S σ0 b point.length m0) cW g 9 := by
  have hR8 : 8 ≤ (rspOf m0).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.1.1
  have hRnw : (rspOf m0).toNat + 18008 ≤ 2 ^ 64 := h.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  have hmap : Mapped m0.dmem (fragBase m0) 18016 := (h.2.2.2.2.2.2.2.2.2.2.2.2.1).mapped h.1.1 hS
  have hfb := fragBase_toNat (m := m0) hR8
  have h144n : (g 144).toNat = (rspOf m0).toNat - 8 + 5256 + 24 * w := by
    rw [h144, toNat_add_ofNat _ _ (by omega), hfb]; omega
  intro r hr b' n hb'
  have hr9 : r = 9 := by
    rcases Nat.lt_or_ge r 10 with h' | h'
    · omega
    · rw [Cut.regions_get, List.getElem?_eq_none (by simp [cW, rsL, rsB, rs0]; omega)] at hb'; cases hb'
  subst hr9
  rw [Cut.regions_get] at hb'
  obtain ⟨rfl, rfl⟩ : b' = g 144 ∧ n = 24 := by
    simp [cW, rsL, rsB, rs0] at hb'; exact ⟨hb'.1.symm, hb'.2.symm⟩
  have hin : ∀ i < 24, InFrag m0 18008 (g 144 + BitVec.ofNat 64 i) := fun i hi => by
    unfold InFrag
    rw [h144, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add (by omega)
  refine ⟨fun i hi => ?_, by unfold NoWrap; rw [h144n]; omega, fun r2 b2 n2 hne hb2 _ => ?_,
    fun _ i hi hO => hO.2 (inFrag_out (hin i hi)), fun hb => by simp [cW] at hb⟩
  · have := hmap (5256 + 24 * w + i) (by omega)
    refine hk.getRt ((h.2.2.2.2.2.2.2.2.2.2.2.2.1).byte (hin i hi)).1 ?_
    rwa [h144, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [Cut.regions_get] at hb2
    have hr2 : r2 < 9 := by
      rcases Nat.lt_or_ge r2 9 with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none (by simp [cW, rsL, rsB, rs0]; omega)] at hb2; cases hb2
    have hq : ∀ q ∈ outerRs, Apart (g q.1) q.2 (fragBase m0) 18016 := hFA
    unfold Apart at hq ⊢
    rw [h144n]
    rw [hfb] at hq
    have q1 := hq (18, 8) (by simp [outerRs])
    have q2 := hq (19, 8) (by simp [outerRs])
    have q3 := hq (20, 48) (by simp [outerRs])
    have q4 := hq (28, 240) (by simp [outerRs])
    have q5 := hq (26, 1560) (by simp [outerRs])
    have q6 := hq (110, 16) (by simp [outerRs])
    have q7 := hq (111, 16) (by simp [outerRs])
    simp only at q1 q2 q3 q4 q5 q6 q7
    interval_cases r2 <;> simp [cW, rsL, rsB, rs0] at hb2 <;> obtain ⟨rfl, rfl⟩ := hb2
    · rw [h17, hfb]; omega
    all_goals first
      | (rw [h160, toNat_add_ofNat _ _ (by omega), hfb]; omega)
      | omega

/-- **`Φ`'s sum**, back to `Φ`'s head at stage `p + 1` or, after the eighth stage, to the weight's store
(`pF` to `hF` or `cW`). -/
theorem pF_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w p : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) pF (PFp rt σ0 sc m0 sHat point sponge w p) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (p + 1 < 8 ∧ ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hF
      (PF rt σ0 sc m0 sHat point sponge w (p + 1)) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) cW (PW rt σ0 sc m0 sHat point sponge w) g' st'
          (rtRel σ0.own))
      st := by
  obtain ⟨hWB, hp8, h115, hv, hsum, hc0, hc1, hc2⟩ := hA.p
  have hWB0 := hWB
  obtain ⟨-, hFA, h110, h111, -, -, h160, h112, hw192, -⟩ := hWB0
  have h17 : g 17 = fragBase m0 := base17 hA
  obtain ⟨t0, t1, -, -⟩ := tab_loads h hA rfl rfl (fun _ _ => rfl) hFA h110 h111
  obtain ⟨hok, hcov, hwr, hokW, hcovW, hwrW⟩ := wFQ_ok
  have hst := phiW_succ sponge w hp8
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wFQ ⟨trivial, trivial, trivial⟩
    ⟨fun st' hh => ?_, fun st' hh => ?_, trivial⟩ <;> obtain ⟨hm, hc, hpc⟩ := hh <;>
    (set E0 := pF.envAt k g st.data with hE0) <;>
    (have ht : VecOk E0 tabF tabVec := tabVecOk t0 t1) <;>
    (have htest := ProverAsm.Bus.X64.LayoutTables.eq_test (env := E0) (.var 115) 192 (cond_not hc)) <;>
    (rw [show (Sym.var 115).eval E0 = g 115 from rfl, h115] at htest) <;>
    (have hsum' : ∀ g' : Nat → BitVec 64, g' 120 = (accF 0).eval E0 → g' 121 = (accF 1).eval E0 →
        g' 119 = accF2.eval E0 → L3 g' 120 121 119 (phiW sponge w (p + 1)).1 := fun g' e0 e1 e2 => by
      rw [hst]
      refine ⟨?_, ?_, ?_⟩
      · rw [e0, accF_eval (j := 0) (by decide) ht, lw0_add, ← hc0, ← hsum.1]; rfl
      · rw [e1, accF_eval (j := 1) (by decide) ht, lw1_add, ← hc1, ← hsum.2.1]; rfl
      · rw [e2, accF2_eval ht, lw2_add, ← hc2, ← hsum.2.2]; rfl)
  · have hp1 : p + 1 < 8 := by
      rcases Nat.lt_or_ge (p + 1) 8 with h' | h'
      · exact h'
      · exact absurd (htest.mpr (by congr 1; omega)) (by decide)
    have hk : Keeps g (gOf σQ E0) := keeps_gOf (σ := σQ) (by decide) _
    have hWB' := WB.walk h hS hoff hA rfl hWB hm (lim := []) rfl hwr hk
    have hWB'0 := hWB'
    obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB'0
    have e115 : gOf σQ E0 115 = BitVec.ofNat 64 (24 * (p + 1)) := h115
    exact .done _ (.inl ⟨hp1, _, hA.next (B := hF) hm hpc hok (fresh2_none (by decide))
      (alias_ok (al := [rspAl]) rfl rfl rfl h110' h111'
        (rspAl_ok rfl rfl (hk.1 17 (by decide) ▸ h17) ((hk.2 160 (by simp)).trans h160)))
      (fun q hq => (List.mem_append.mp hq).elim (alignT_ok rfl rfl ha110' ha111' q) fun hq => by
        rw [List.mem_singleton] at hq; subst hq; exact r9_ok hp1 e115)
      (cov_next (by rw [List.append_nil]; exact hcov))
      ⟨hWB', hp1, e115, by rw [hst]; exact ⟨hv.1, hv.2.1, hv.2.2⟩, hsum' _ rfl rfl rfl⟩⟩)
  · have hp1 : p + 1 = 8 := by
      have := htest.mp rfl
      have := congrArg BitVec.toNat this
      simp only [BitVec.toNat_ofNat] at this
      omega
    have hk : Keeps g (gOf σW E0) := keeps_gOf (σ := σW) (by decide) _
    have hWB' := WB.walk h hS hoff hA rfl hWB hm (lim := []) rfl hwrW hk
    have hWB'0 := hWB'
    obtain ⟨-, -, h110', h111', -, -, -⟩ := hWB'0
    have e143 : gOf σW E0 143 = BitVec.ofNat 64 (3 * w) := by
      rw [show gOf σW E0 143 = BinOp.apply .add .W64 (g 112) (BinOp.apply .mul .W64 (g 112) (BitVec.ofNat 64 2))
        from rfl, h112, w3_eval hw192]
    have e144 : gOf σW E0 144 = fragBase m0 + BitVec.ofNat 64 (5256 + 24 * w) := by
      rw [show gOf σW E0 144 = E0.base 0 + BitVec.ofInt 64 5256 + BinOp.apply .mul .W64 (gOf σW E0 143)
        (BitVec.ofNat 64 8) from rfl, e143, slot_eval hw192,
        Env.base_eq (show E0.regions[0]? = some (g 17, 5256) from rfl), h17]
    have hP : PW rt σ0 sc m0 sHat point sponge w (gOf σW E0) st'.data := by
      refine ⟨hWB', ?_, e143, e144⟩
      rw [weight_eq sponge w hw192, ← hp1]
      exact hsum' _ rfl rfl rfl
    exact .done _ (.inr ⟨_, hA.next (B := cW) hm hpc hokW
      (slot_fresh h hS (hA.kept.trans (hm.kept_ro hA.wf)) hw192 (hk.frameApart hFA (hk.1 26 (by decide)))
        (hk.1 17 (by decide) ▸ h17) ((hk.2 160 (by simp)).trans h160) e144)
      (alias_ok (al := [(outS, 9, -5248)]) rfl rfl rfl h110' h111' fun q hq => by
        rw [List.mem_singleton] at hq; subst hq
        show BinOp.apply .add .W64 ((cW.envAt k (gOf σW E0) st'.data).base 0 + BitVec.ofInt 64 8)
          (BinOp.apply .mul .W64 (gOf σW E0 143) (BitVec.ofNat 64 8)) =
            (cW.envAt k (gOf σW E0) st'.data).base 9 + BitVec.ofInt 64 (-5248)
        rw [Env.base_eq (show (cW.envAt k (gOf σW E0) st'.data).regions[0]? = some (gOf σW E0 17, 5256) from rfl),
          Env.base_eq (show (cW.envAt k (gOf σW E0) st'.data).regions[9]? = some (gOf σW E0 144, 24) from rfl),
          e143, e144, hk.1 17 (by decide), h17, slot_alias hw192])
      (fun _ hq => by cases hq) (cov_next (by rw [List.append_nil]; exact hcovW)) hP⟩)

end

end ProverAsm.Whir.X64.Ring
