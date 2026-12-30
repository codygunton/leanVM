module

public import ProverAsm.Whir.X64.Ring.LoopKit

/-!
# The coordinate weights' loops: `Ψ`

`Ψ` of the basis element `x_w` (`coordinateBasisE w`) over the last eight challenges, step `j`: at its head
(`hG`, `PG`) the sum and the value are `psiAcc`'s after `j` steps; the product `g_j · v` (`hG_step`, to `pG`,
`PGp`); the sum and the value's spread limbs (`pG_step`, to `sG`, `PGs`); the square, back to the head or, after
the eighth step, on to `Φ`'s head at stage `0` (`sG_step`).
-/

namespace ProverAsm.Whir.X64.Ring

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol LeanVM.Prover
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverAsm.Runtime ProverAsm.Runtime.Fragment ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir ProverAsm.Field.Lanes
open ProverAsm.FieldE (evenBits square64)
open ProverX64V3Clmul.Pool.GPowers (sqAsm sqAsm_eq)
open ProverAsm.Whir.X64.FoldRows (cl ch xo nibS shr60 nib_eval shr64 add64 xor64)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked
open ProverAsm.Transcript.X64Tier (length_sampledN)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The last eight challenges, `g`. -/
abbrev gsC (sponge : Sponge) : List E := (ch16 sponge).drop 8

/-- The first eight, `f`. -/
abbrev fsC (sponge : Sponge) : List E := (ch16 sponge).take 8

/-- `Ψ` of the basis element `w` after `j` steps. -/
abbrev psiW (sponge : Sponge) (w j : Nat) : E × E := psiAcc (coordinateBasisE w) (gsC sponge) j

/-- **At `Ψ`'s head**, step `j`: R9 `24 j`, the sum and the value `psiAcc`'s. -/
def PG (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 sc m0 sHat point sponge w g d ∧ j < 8 ∧ g 115 = BitVec.ofNat 64 (24 * j) ∧
    L3 g 116 117 118 (psiW sponge w j).1 ∧ L3 g 120 121 119 (psiW sponge w j).2

/-- **At `Ψ`'s product's coefficients**: `PG`, the coefficients' words reduced `g_j · v`'s limbs, `.LCPI648_0`'s
words. -/
def PGp (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PG rt σ0 sc m0 sHat point sponge w j g d ∧
    red (g 125) (g 127) = lw0 ((ch16 sponge).getD (8 + j) 0 * (psiW sponge w j).2) ∧
    red (g 126) (g 128) = lw1 ((ch16 sponge).getD (8 + j) 0 * (psiW sponge w j).2) ∧
    red (g 129) (g 130) = lw2 ((ch16 sponge).getD (8 + j) 0 * (psiW sponge w j).2) ∧
    g 131 = BitVec.ofNat 64 tab0 ∧ g 132 = BitVec.ofNat 64 tab1

/-- `v`'s limbs' halves spread to the even bits, in ghosts 148 to 153. -/
def SpreadAt (g : Nat → BitVec 64) (v : E) : Prop :=
  g 148 = BitVec.pdep (lw0 v) evenBits ∧ g 149 = BitVec.pdep (lw0 v >>> 32) evenBits ∧
    g 150 = BitVec.pdep (lw1 v) evenBits ∧ g 151 = BitVec.pdep (lw1 v >>> 32) evenBits ∧
    g 152 = BitVec.pdep (lw2 v) evenBits ∧ g 153 = BitVec.pdep (lw2 v >>> 32) evenBits

/-- **At the value's spread limbs**: the sum after step `j`, the value's spread limbs. -/
def PGs (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 sc m0 sHat point sponge w g d ∧ j < 8 ∧ g 115 = BitVec.ofNat 64 (24 * j) ∧
    L3 g 145 146 147 (psiW sponge w (j + 1)).1 ∧ SpreadAt g (psiW sponge w j).2

/-- `Φ` of the basis element `w` after `p` stages. -/
abbrev phiW (sponge : Sponge) (w p : Nat) : E × E := phiAcc (psiW sponge w 8).1 (fsC sponge) p

/-- **At `Φ`'s head**, stage `p`: R9 `24 p`, the stage's value and the sum `phiAcc`'s. -/
def PF (rt : Runtime) (σ0 : RtState) (sc : Scratches) (m0 : MachineData) (sHat point : List E)
    (sponge : Sponge) (w p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  WB rt σ0 sc m0 sHat point sponge w g d ∧ p < 8 ∧ g 115 = BitVec.ofNat 64 (24 * p) ∧
    L3 g 116 117 118 (phiW sponge w p).2 ∧ L3 g 120 121 119 (phiW sponge w p).1

end

end

public section

theorem limb0 (x : E) (h : 0 < 3) : (x.limb ⟨0, h⟩).lane.toBitVec = lw0 x := rfl
theorem limb1 (x : E) (h : 1 < 3) : (x.limb ⟨1, h⟩).lane.toBitVec = lw1 x := rfl
theorem limb2 (x : E) (h : 2 < 3) : (x.limb ⟨2, h⟩).lane.toBitVec = lw2 x := rfl

theorem lw_zero : lw0 (0 : E) = 0#64 ∧ lw1 (0 : E) = 0#64 ∧ lw2 (0 : E) = 0#64 := ⟨rfl, rfl, rfl⟩

theorem len_ch16 (sponge : Sponge) : (ch16 sponge).length = 16 := length_sampledN _ _

theorem r9_add {j : Nat} : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * j)) =
    BitVec.ofNat 64 (24 * (j + 1)) := by
  rw [add64, ← BitVec.ofNat_add]
  congr 1
  omega

/-- **R9's exit test**: `24 + 24 j = 192` when `j + 1 = 8`. -/
theorem r9_test [Kraken.Labels] {env : Env} {c : Bool}
    (hc : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.var 115)) (.lit 192)).eval env = c) {j : Nat}
    (hj : j < 8) (h115 : env.vars 115 = BitVec.ofNat 64 (24 * j)) : c = decide (j + 1 = 8) := by
  have e := ProverAsm.Bus.X64.LayoutTables.eq_test _ 192 hc
  rw [show (Sym.bin .add .W64 (.lit 24) (.var 115)).eval env = BinOp.apply .add .W64 (BitVec.ofNat 64 24)
    (env.vars 115) from rfl, h115, r9_add] at e
  have : BitVec.ofNat 64 (24 * (j + 1)) = BitVec.ofNat 64 192 ↔ j + 1 = 8 := by
    constructor
    · intro he
      have := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at this
      omega
    · intro he
      rw [he]
  cases c <;> simp_all

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex : BitVec 64} {sc : Scratches} {sponge : Sponge} {b : RingBufs} {offset : Nat}
  {point sHat : List E} {m0 : MachineData}

omit [Host] in
/-- **`g_j`'s limb `l`**, R9 `24 j`. -/
theorem gS_eval [Kraken.Labels] {env : Env} (hb : BytesAt env.mem0 (off (rspOf m0) 9888) ((ch16 sponge).flatMap
    E.toBytes))
    (h8 : env.base 8 = fragBase m0 + BitVec.ofNat 64 9864) {j : Nat} (hj : j < 8)
    (h115 : env.vars 115 = BitVec.ofNat 64 (24 * j)) {l : Nat} (hl : l < 3) :
    (gS l).eval env = (((ch16 sponge)[8 + j]'(by rw [len_ch16]; omega)).limb ⟨l, hl⟩).lane.toBitVec := by
  show env.load 8 (224 + 8 * l + (env.vars 115).toNat) 8 = _
  rw [h115, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    show 224 + 8 * l + 24 * j = 32 + (24 * (8 + j) + 8 * l) by omega]
  exact ch_load hb h8 _ hl

/-- **`Ψ`'s product** (`hG` to `pG`). -/
theorem hG_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hG (PG rt σ0 sc m0 sHat point sponge w j) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) pG
      (PGp rt σ0 sc m0 sHat point sponge w j) g' st' (rtRel σ0.own)) st := by
  obtain ⟨hWB, hj, h115, hs1, hv⟩ := hA.p
  have hWB0 := hWB
  obtain ⟨hPA, hFA, h110, h111, -, -, h160, -⟩ := hWB0
  obtain ⟨hok, hcov, hwr⟩ := wG_ok
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wG ⟨trivial, trivial⟩ ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  have hk : Keeps g (gOf σG (hG.envAt k g st.data)) := keeps_gOf (σ := σG) (by decide) _
  have hWB' := WB.walk h hS hoff hA rfl hWB hm (lim := []) rfl hwr hk
  have hWB'0 := hWB'
  obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB'0
  have e : ∀ i ∈ [115, 116, 117, 118, 119, 120, 121], gOf σG (hG.envAt k g st.data) i = g i := by
    intro i hi
    exact gOf_var _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;> decide)
  have h8 : (hG.envAt k g st.data).base 8 = fragBase m0 + BitVec.ofNat 64 9864 := by
    rw [Env.base_eq (show (hG.envAt k g st.data).regions[8]? = some (g 160, 8152) from rfl), h160]
  have hgS := fun l (hl : l < 3) => gS_eval (env := hG.envAt k g st.data) hPA.2.2 h8 hj h115 hl
  have hgb : (ch16 sponge)[8 + j]'(by rw [len_ch16]; omega) = (ch16 sponge).getD (8 + j) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len_ch16]; omega), Option.getD_some]
  have h0 := (hgS 0 (by decide)).trans ((limb0 _ _).trans (by rw [hgb]))
  have h1 := (hgS 1 (by decide)).trans ((limb1 _ _).trans (by rw [hgb]))
  have h2 := (hgS 2 (by decide)).trans ((limb2 _ _).trans (by rw [hgb]))
  obtain ⟨t0, t1, -, -⟩ := tab_loads h hA rfl rfl (fun _ _ => rfl) hFA h110 h111
  set E0 := hG.envAt k g st.data
  have hP : PGp rt σ0 sc m0 sHat point sponge w j (gOf σG E0) st'.data := by
    refine ⟨⟨hWB', hj, (e 115 (by simp)).trans h115, ?_, ?_⟩, net_c0 h0 h1 h2 hv.1 hv.2.1 hv.2.2,
      net_c1 h0 h1 h2 hv.1 hv.2.1 hv.2.2, net_c2 h0 h1 h2 hv.1 hv.2.1 hv.2.2, t0, t1⟩
    · rw [L3, e 116 (by simp), e 117 (by simp), e 118 (by simp)]; exact hs1
    · rw [L3, e 120 (by simp), e 121 (by simp), e 119 (by simp)]; exact hv
  exact .done _ ⟨_, hA.next (B := pG) hm hpc hok (fresh2_none (by decide))
    (alias_ok (al := []) rfl rfl rfl h110' h111' fun _ hq => by cases hq)
    (fun q hq => (List.mem_append.mp hq).elim (alignT_ok rfl rfl ha110' ha111' q) fun hq => by
      rw [List.mem_singleton] at hq; subst hq; exact r9_ok hj ((e 115 (by simp)).trans h115))
    (cov_next (by rw [List.append_nil]; exact hcov)) hP⟩


/-- **`Ψ`'s sum and the value's spread limbs** (`pG` to `sG`). -/
theorem pG_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) pG (PGp rt σ0 sc m0 sHat point sponge w j) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) sG
      (PGs rt σ0 sc m0 sHat point sponge w j) g' st' (rtRel σ0.own)) st := by
  obtain ⟨⟨hWB, hj, h115, hs1, hv⟩, hc0, hc1, hc2, h131, h132⟩ := hA.p
  obtain ⟨hok, hcov, hwr⟩ := wGP_ok
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wGP ⟨trivial, trivial⟩ ⟨fun st' hh => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hh
  set E0 := pG.envAt k g st.data
  have hk : Keeps g (gOf σP E0) := keeps_gOf (σ := σP) (by decide) _
  have hWB' := WB.walk h hS hoff hA rfl hWB hm (lim := []) rfl hwr hk
  have hWB'0 := hWB'
  obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB'0
  have ht : VecOk E0 tabG tabVec := tabVecOk h131 h132
  have hsh0 : (shufLaneSym tabG [shr60 (.var 127), shr60 (.var 128)] 0).eval E0 = spill (g 127 >>> 60) :=
    shuf_nib ht (by decide) (shr64 _ (by decide))
  have hsh1 : (shufLaneSym tabG [shr60 (.var 127), shr60 (.var 128)] 1).eval E0 = spill (g 128 >>> 60) :=
    shuf_nib ht (by decide) (shr64 _ (by decide))
  have hsh2 : (shufLaneSym tabG [nibS (.var 130), nibS (.var 130)] 0).eval E0 = spill (g 130 >>> 60) :=
    shuf_nib ht (by decide) nib_eval
  have hst := psiAcc_succ (coordinateBasisE w) (gs := gsC sponge) (b := j) (by simp [len_ch16]; omega)
  have hgj : (gsC sponge)[j]'(by simp [len_ch16]; omega) = (ch16 sponge).getD (8 + j) 0 := by
    rw [List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len_ch16]; omega),
      Option.getD_some]
  have hst' : psiW sponge w (j + 1) = psiStep (psiW sponge w j) ((ch16 sponge).getD (8 + j) 0) := by
    rw [← hgj]; exact hst
  have e145 : gOf σP E0 145 = g 116 ^^^ red (g 125) (g 127) := by
    rw [show gOf σP E0 145 = BinOp.apply .xor .W64 (g 116) ((redS (.var 125) (.var 127)
      (shufLaneSym tabG [shr60 (.var 127), shr60 (.var 128)] 0)).eval E0) from rfl, xor64, redS_eval (lo := .var 125)
        (hi := .var 127) hsh0]
    rfl
  have e146 : gOf σP E0 146 = g 117 ^^^ red (g 126) (g 128) := by
    rw [show gOf σP E0 146 = BinOp.apply .xor .W64 (g 117) ((redS (.var 126) (.var 128)
      (shufLaneSym tabG [shr60 (.var 127), shr60 (.var 128)] 1)).eval E0) from rfl, xor64, redS_eval (lo := .var 126)
        (hi := .var 128) hsh1]
    rfl
  have e147 : gOf σP E0 147 = g 118 ^^^ red (g 129) (g 130) := by
    rw [show gOf σP E0 147 = (redS2 (.var 118) (.var 129) (.var 130)
      (shufLaneSym tabG [nibS (.var 130), nibS (.var 130)] 0)).eval E0 from rfl, redS2_eval (acc := .var 118) (lo :=
        .var 129) (hi := .var 130) hsh2]
    rfl
  have hP : PGs rt σ0 sc m0 sHat point sponge w j (gOf σP E0) st'.data := by
    refine ⟨hWB', hj, (gOf_var E0 (j := 115) (by decide)).trans h115, ?_, ?_⟩
    · rw [hst', psiStep]
      refine ⟨?_, ?_, ?_⟩
      · rw [e145, lw0_add, hc0, hs1.1]
      · rw [e146, lw1_add, hc1, hs1.2.1]
      · rw [e147, lw2_add, hc2, hs1.2.2]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show gOf σP E0 148 = (spLo (.var 120)).eval E0 from rfl, spLo_eval, ← hv.1]; rfl
      · rw [show gOf σP E0 149 = (spHi (.var 120)).eval E0 from rfl, spHi_eval, ← hv.1]; rfl
      · rw [show gOf σP E0 150 = (spLo (.var 121)).eval E0 from rfl, spLo_eval, ← hv.2.1]; rfl
      · rw [show gOf σP E0 151 = (spHi (.var 121)).eval E0 from rfl, spHi_eval, ← hv.2.1]; rfl
      · rw [show gOf σP E0 152 = (spLo (.var 119)).eval E0 from rfl, spLo_eval, ← hv.2.2]; rfl
      · rw [show gOf σP E0 153 = (spHi (.var 119)).eval E0 from rfl, spHi_eval, ← hv.2.2]; rfl
  exact .done _ ⟨_, hA.next (B := sG) hm hpc hok (fresh2_none (by decide))
    (alias_ok (al := []) rfl rfl rfl h110' h111' fun _ hq => by cases hq)
    (fun q hq => (List.mem_append.mp hq).elim (alignT_ok rfl rfl ha110' ha111' q) fun hq => by
      rw [List.mem_singleton] at hq; subst hq
      exact r9_ok hj ((gOf_var E0 (j := 115) (by decide)).trans h115))
    (cov_next (by rw [List.append_nil]; exact hcov)) hP⟩


omit [Host] in
/-- A leaf's condition `¬ c` taken (`true`) or not (`false`): `c`'s value. -/
theorem cond_not [Kraken.Labels] {env : Env} {c : SBool} {t : Bool} (h : CondsOk env [(.not c, t)]) :
    c.eval env = !t := by
  have := h.1
  simp only [SBool.eval] at this
  cases t <;> simp_all

/-- **`Ψ`'s square** (`sG`), back to `Ψ`'s head at step `j + 1` or, after the eighth, to `Φ`'s at stage `0`. -/
theorem sG_step (hp : Placed code k)
    (h : RingPre rt S σ0 T pool wp cell tlsIndex sc openRingLoc sponge b offset point sHat m0) (hS : 8 ≤ S)
    (hoff : RegionsOff σ0 S m0 (ringOut b point.length m0)) {w j : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) sG (PGs rt σ0 sc m0 sHat point sponge w j) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hG
      (PG rt σ0 sc m0 sHat point sponge w (j + 1)) g' st' (rtRel σ0.own)) ∨
      (j + 1 = 8 ∧ ∃ g', At2 k m0 8 (OutR S σ0 b point.length m0) (HW m0) hF
        (PF rt σ0 sc m0 sHat point sponge w 0) g' st' (rtRel σ0.own))) st := by
  obtain ⟨hWB, hj, h115, hs1, hsp⟩ := hA.p
  have hWB0 := hWB
  obtain ⟨-, -, -, -, -, -, h160, -, -, h113, h114, -⟩ := hWB0
  have h17 : g 17 = fragBase m0 := base17 hA
  obtain ⟨hok, hcov, hwr, hokF, hcovF, hwrF⟩ := wGS_ok
  refine At2.walk (cuts := cutsL) (jt := jtL) hp hA wGS ⟨trivial, trivial, trivial⟩
    ⟨fun st' hh => ?_, fun st' hh => ?_, trivial⟩
  · obtain ⟨hm, hc, hpc⟩ := hh
    set E0 := sG.envAt k g st.data
    have hj8 : j + 1 < 8 := by
      have := r9_test (env := E0) (cond_not hc) hj h115
      simp at this
      omega
    have hk : Keeps g (gOf σS E0) := keeps_gOf (σ := σS) (by decide) _
    have hWB' := WB.walk h hS hoff hA rfl hWB hm (lim := []) rfl hwr hk
    have hWB'0 := hWB'
    obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB'0
    have hst := psiAcc_succ (coordinateBasisE w) (gs := gsC sponge) (b := j) (by simp [len_ch16]; omega)
    have hv2 : (psiW sponge w (j + 1)).2 = (psiW sponge w j).2 * (psiW sponge w j).2 := by
      rw [show psiW sponge w (j + 1) = _ from hst]; rfl
    have hv1 : (psiW sponge w (j + 1)).1 = (psiAcc (coordinateBasisE w) (gsC sponge) (j + 1)).1 := rfl
    have e115 : gOf σS E0 115 = BitVec.ofNat 64 (24 * (j + 1)) := by
      rw [show gOf σS E0 115 = BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 115) from rfl, h115, r9_add]
    have hP : PG rt σ0 sc m0 sHat point sponge w (j + 1) (gOf σS E0) st'.data := by
      refine ⟨hWB', hj8, e115, ?_, ?_⟩
      · exact ⟨hs1.1, hs1.2.1, hs1.2.2⟩
      · rw [hv2]
        refine ⟨?_, ?_, ?_⟩
        · rw [show gOf σS E0 120 = sq0.eval E0 from rfl, sq0_eval h113, show E0.vars = g from rfl, hsp.1, hsp.2.1,
              sqAsm_eq, lw0_sq]
        · rw [show gOf σS E0 121 = sq1.eval E0 from rfl, sq1_eval h114, show E0.vars = g from rfl, hsp.2.2.2.2.1,
              hsp.2.2.2.2.2, sqAsm_eq,
            lw1_sq]
        · rw [show gOf σS E0 119 = sq2.eval E0 from rfl, sq2_eval, show E0.vars = g from rfl, hsp.2.2.1, hsp.2.2.2.1,
              hsp.2.2.2.2.1,
            hsp.2.2.2.2.2, sqAsm_xor, lw2_sq]
    exact .done _ (.inl ⟨_, hA.next (B := hG) hm hpc hok (fresh2_none (by decide))
      (alias_ok (al := [rspAl]) rfl rfl rfl h110' h111'
        (rspAl_ok rfl rfl (hk.1 17 (by decide) ▸ h17) ((hk.2 160 (by simp)).trans h160)))
      (fun q hq => (List.mem_append.mp hq).elim (alignT_ok rfl rfl ha110' ha111' q) fun hq => by
        rw [List.mem_singleton] at hq; subst hq; exact r9_ok hj8 e115)
      (cov_next (by rw [List.append_nil]; exact hcov)) hP⟩)
  · obtain ⟨hm, hc, hpc⟩ := hh
    set E0 := sG.envAt k g st.data
    have hj8 : j + 1 = 8 := by
      have := r9_test (env := E0) (cond_not hc) hj h115
      simpa using this
    have hk : Keeps g (gOf σF E0) := keeps_gOf (σ := σF) (by decide) _
    have hWB' := WB.walk h hS hoff hA rfl hWB hm (lim := []) rfl hwrF hk
    have hWB'0 := hWB'
    obtain ⟨-, -, h110', h111', ha110', ha111', -⟩ := hWB'0
    have e115 : gOf σF E0 115 = BitVec.ofNat 64 (24 * 0) := rfl
    have hP : PF rt σ0 sc m0 sHat point sponge w 0 (gOf σF E0) st'.data := by
      refine ⟨hWB', by decide, e115, ?_, ?_⟩
      · have e : (phiW sponge w 0).2 = (psiW sponge w (j + 1)).1 := by rw [hj8]; rfl
        rw [e]; exact ⟨hs1.1, hs1.2.1, hs1.2.2⟩
      · exact ⟨rfl, rfl, rfl⟩
    exact .done _ (.inr ⟨hj8, _, hA.next (B := hF) hm hpc hokF (fresh2_none (by decide))
      (alias_ok (al := [rspAl]) rfl rfl rfl h110' h111'
        (rspAl_ok rfl rfl (hk.1 17 (by decide) ▸ h17) ((hk.2 160 (by simp)).trans h160)))
      (fun q hq => (List.mem_append.mp hq).elim (alignT_ok rfl rfl ha110' ha111' q) fun hq => by
        rw [List.mem_singleton] at hq; subst hq; exact r9_ok (by decide) e115)
      (cov_next (by rw [List.append_nil]; exact hcovF)) hP⟩)

end

end ProverAsm.Whir.X64.Ring
