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
def PQ (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w p i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 T sc m0 sHat point sponge w g d ∧ p < 8 ∧ g 115 = BitVec.ofNat 64 (24 * p) ∧ i < 8 ∧
    g 122 = BitVec.ofNat 64 (8 - i) ∧ L3 g 116 117 118 (sqI (phiW sponge w p).2 i) ∧
    L3 g 134 135 136 (phiW sponge w p).2 ∧ L3 g 137 138 139 (fP sponge p) ∧ L3 g 120 121 119 (phiW sponge w p).1

/-- **At the squarings' end**: the next stage's value. -/
def PE (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 T sc m0 sHat point sponge w g d ∧ p < 8 ∧ g 115 = BitVec.ofNat 64 (24 * p) ∧
    L3 g 116 117 118 (sqI (phiW sponge w p).2 8) ∧ L3 g 134 135 136 (phiW sponge w p).2 ∧
    L3 g 137 138 139 (fP sponge p) ∧ L3 g 120 121 119 (phiW sponge w p).1

/-- **At `Φ`'s product's coefficients**: R9 past `f_p`, the coefficients' words reduced `f_p · s`'s limbs. -/
def PFp (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 T sc m0 sHat point sponge w g d ∧ p < 8 ∧ g 115 = BitVec.ofNat 64 (24 * (p + 1)) ∧
    L3 g 116 117 118 (sqI (phiW sponge w p).2 8) ∧ L3 g 120 121 119 (phiW sponge w p).1 ∧
    red (g 125) (g 127) = lw0 (fP sponge p * (phiW sponge w p).2) ∧
    red (g 126) (g 128) = lw1 (fP sponge p * (phiW sponge w p).2) ∧
    red (g 129) (g 130) = lw2 (fP sponge p * (phiW sponge w p).2)

/-- **At the weight's store**: the weight `w` in XMM2 and R10, RAX `3 w`, its slot at `5248 + 24 w(%rsp)`. -/
def PW (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 T sc m0 sHat point sponge w g d ∧ L3 g 120 121 119 ((coordinateWeights (ch16 sponge)).getD w 0) ∧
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
    Option.getD_some, ringPhi_eq _ _ (by simp [len_ch16, Verifier.ringMapWidth]) (by simp [len_ch16, Verifier.ringMapWidth])]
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
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hF (PF rt σ0 T sc m0 sHat point sponge w p) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hS
      (PQ rt σ0 T sc m0 sHat point sponge w p 0) g' st') st := by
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
  have hP : PQ rt σ0 T sc m0 sHat point sponge w p 0 (gOf σT E0) st'.data := by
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
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hS (PQ rt σ0 T sc m0 sHat point sponge w p i) g st) :
    Eventually (step1 Host.exe) (fun st' => (i + 1 < 8 ∧ ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hS
      (PQ rt σ0 T sc m0 sHat point sponge w p (i + 1)) g' st') ∨
      ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) eF (PE rt σ0 T sc m0 sHat point sponge w p) g' st')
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
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) eF (PE rt σ0 T sc m0 sHat point sponge w p) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) pF
      (PFp rt σ0 T sc m0 sHat point sponge w p) g' st') st := by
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
  have hP : PFp rt σ0 T sc m0 sHat point sponge w p (gOf σE E0) st'.data := by
    refine ⟨hWB', hp8, e115, ⟨hv.1, hv.2.1, hv.2.2⟩, ⟨hsum.1, hsum.2.1, hsum.2.2⟩, ?_, ?_, ?_⟩
    · exact net_d0 (env := E0) hf.1 hf.2.1 hf.2.2 hs.1 hs.2.1 hs.2.2
    · exact net_d1 (env := E0) hf.1 hf.2.1 hf.2.2 hs.1 hs.2.1 hs.2.2
    · exact net_c2 (env := E0) hf.1 hf.2.1 hf.2.2 hs.1 hs.2.1 hs.2.2
  exact .done _ ⟨_, hA.next (B := pF) hm hpc hok (fresh2_none (by decide))
    (alias_ok (al := []) rfl rfl rfl h110' h111' fun _ hq => by cases hq)
    (alignT_ok rfl rfl ha110' ha111') (cov_next (by rw [List.append_nil]; exact hcov)) hP⟩

end

end ProverAsm.Whir.X64.Ring
