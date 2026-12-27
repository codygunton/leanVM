module

public import ProverX64V3Clmul.Ntt.Transform.Plan2
public import ProverX64V3Clmul.Ntt.Transform.TransposeCuts
import all ProverX64V3Clmul.Ntt.Transform.Walks
import ProverAsm.Heavy

/-!
# `transform`'s plan: from `.L…_29` (`c157`) to `.L…_36` (`c196`) or `.L…_75` (`c430`)

- `Pre.s157`: the walk computes `max_g` (ghost `27`), `planFit (2^17) num_ntts`, and tests whether the first gathered
  pass reads the lanes (`ReadsLanes`, `Plan::reads_lanes`). The leaves of `w157`, 4: `num_ntts` not a multiple of `8`,
  `deep_start ≤ start`, and at most two layers past the first gathered pass go to `c180`, each with `¬ ReadsLanes`; the
  last goes to `c430`, the gathered passes, with `ReadsLanes`. No fact at `c157` excludes `c430`, so it stays.
- `Pre.s180r`, `c180` to `c196r`: the window's rows (ghost `28`), its length by `num_ntts`, and its length in R8 (ghost
  `39`), which 182 loads. `Pre.s180` is its corollary at `c196`, which does not name R8 (`Pre.at196`). The leaves of
  `w180`, 2: the divisions at 195 (`divl %ecx`, both operands below `2^32`) and 190 (`divq %rcx`), by `num_ntts`, which
  is nonzero. `w191`, after 190, has one leaf, at `c196`.
- `Pre.s106_196r` joins the steps from `c106`: `c196r` or `c430`. `Pre.s106_196` is its corollary at `c196`.

No stop is on the way, and no walk calls, or reads the pool, the thread's storage or a `Once` word. `c196` and `c430`
are the ends of the checked walks.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (planFit_lt)

set_option Elab.async false

@[expose] public section

/-! ## `Plan::reads_lanes` -/

/-- **The first gathered pass reads the lanes** (`Plan::reads_lanes`): there is one, a row is whole lane blocks of
eight, and it leaves at least three layers. -/
def ReadsLanes (T N numNtts start : Nat) : Prop :=
  start < planDeepStart T N numNtts start ∧ numNtts % 8 = 0 ∧
    3 ≤ N - start - min (planDeepStart T N numNtts start - start) (planFit (2 ^ 17) numNtts)

/-- `RebuildsFromLanes` is `ReadsLanes` with one gathered pass. -/
theorem rebuildsFromLanes_iff (T N numNtts start : Nat) : RebuildsFromLanes T N numNtts start ↔
    ReadsLanes T N numNtts start ∧ planDeepStart T N numNtts start - start ≤ planFit (2 ^ 17) numNtts :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, c, d⟩⟩

/-! ## The symbolic values -/

/-- The first gathered pass's layers, `min(deep_start - start, max_g)`. -/
def gS : Sym :=
  .ite (.cmp .ult .W64 (fitS (.var 24) (.var 24)) (.bin .sub .W64 (.var 26) (.var 2)))
    (fitS (.var 24) (.var 24)) (.bin .sub .W64 (.var 26) (.var 2))

/-- The layers past the first gathered pass, `log_d - (start + min(deep_start - start, max_g))`. -/
def restS : Sym := .bin .sub .W64 (.var 21) (.bin .add .W64 (.var 2) gS)

/-- `num_ntts`'s low byte, a multiple of `8`. -/
def m8B : SBool := .cmp .eq .W8 (.bin .and .W8 (.un (.bytes 0 1) .W64 (.var 29)) (.lit 7)) (.lit 0)

/-- `m8B`'s test on each byte. -/
theorem m8_table : ∀ m < 256, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 m) (BitVec.ofNat 64 7))
    (BitVec.ofNat 64 0) = decide (m % 8 = 0) := by
  decide +kernel

section
variable [Kraken.Labels] {env : Env}

/-- `m8B` tests `num_ntts` modulo `8`. -/
theorem m8_eval {n : Nat} (h29 : env.vars 29 = BitVec.ofNat 64 n) :
    m8B.eval env = decide (n % 8 = 0) := by
  simp only [m8B, SBool.eval, Sym.eval, UnOp.apply, h29]
  rw [show Sym.bytesOf (BitVec.ofNat 64 n) 0 1 = BitVec.ofNat 64 (n % 256) by
      simp [Sym.bytesOf],
    m8_table _ (Nat.mod_lt _ (by decide)), Nat.mod_mod_of_dvd n (show 8 ∣ 256 by decide)]

/-- `restS`'s number. -/
theorem rest_eval {N s ds mg : Nat} (h21 : env.vars 21 = BitVec.ofNat 64 N) (h2 : env.vars 2 = BitVec.ofNat 64 s)
    (h26 : env.vars 26 = BitVec.ofNat 64 ds) (hF : (fitS (.var 24) (.var 24)).eval env = BitVec.ofNat 64 mg)
    (hmg : mg < 2 ^ 64) (hs : s ≤ ds) (hd : ds ≤ N) (hN : N < 2 ^ 64) :
    restS.eval env = BitVec.ofNat 64 (N - (s + min (ds - s) mg)) := by
  have hD : BinOp.apply .sub .W64 (env.vars 26) (env.vars 2) = BitVec.ofNat 64 (ds - s) := by
    rw [h26, h2, ProverAsm.Commit.X64.Keep.sub_nat hs (by omega)]
  have hG : gS.eval env = BitVec.ofNat 64 (min (ds - s) mg) := by
    simp only [gS, Sym.eval, SBool.eval, hF, hD, ProverAsm.Commit.X64.Keep.ult_nat hmg (show ds - s < 2 ^ 64 by omega)]
    by_cases h : mg < ds - s
    · simp only [h, decide_true, ite_true]
      congr 1
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      congr 1
      omega
  simp only [restS, Sym.eval, hG, h2, h21, ProverAsm.Commit.X64.Keep.add_nat]
  exact ProverAsm.Commit.X64.Keep.sub_nat (by omega) hN

end

/-! ## The walks' checks -/

/-- `w180`'s states at 195 (`S0`) and 190 (`S1`): the window's length (RAX), `0` (RDX) and `num_ntts` (RCX). -/
theorem w180_regs : w180.S0.reg .rax = some (.un .trunc .W32 (.load 1 8 8)) ∧ w180.S0.reg .rdx = some (.lit 0) ∧
    w180.S0.reg .rcx = some (.var 29) ∧ w180.S1.reg .rax = some (.load 1 8 8) ∧
    w180.S1.reg .rdx = some (.lit 0) ∧ w180.S1.reg .rcx = some (.var 29) := by
  decide +kernel

/-- The divisions at 190 (`divq %rcx`) and 195 (`divl %ecx`). -/
theorem code_div180 : AdditiveNttF64Transform.code[190]? = some (divDir .W64 .rcx) ∧
    AdditiveNttF64Transform.code[195]? = some (divDir .W32 .rcx) := by
  decide +kernel

/-- `c180`'s state reads none of the divisions' ghosts. -/
theorem free_180 : stFree (some 52) c180.S = true ∧ stFree (some 53) c180.S = true ∧
    stFree (some 54) c180.S = true ∧ stFree (some 55) c180.S = true := by
  decide +kernel

/-- `max_g` at the edges into `c180` and `c430`. -/
theorem σ180_vals : σ180 w157.S0 = [(27, fitS (.var 24) (.var 24))] ∧
    σ180 w157.S1 = [(27, fitS (.var 24) (.var 24))] ∧ σ180 w157.S2 = [(27, fitS (.var 24) (.var 24))] := by
  decide +kernel

/-- `w191_0` with R8, the window's length (ghost `39`). -/
theorem w191_0r : edgeOk2 [(28, .var 52), (39, .load 1 8 8)] c180 c196r 7 w191.S0 limF = true := by
  decide +kernel

/-- `w180_0` with R8, the window's length (ghost `39`). -/
theorem w180_0r : edgeOk2 [(28, .var 54), (39, .load 1 8 8)] c180 c196r 7 (afterDiv 54 55 w180.S0) limF = true := by
  decide +kernel

/-- `c196r` is `c196` with one more register. -/
theorem c196r_196 : edgeOk2 [] c196r c196 7 c196r.S limF = true := by
  decide +kernel

/-! ## The facts at `c180`, `c196` and `c430` -/

section
variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- **The plan computed**: the facts at `c157`, and `max_g` (ghost `27`), the L2 budget's layers. -/
def Call.PPlan (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.P157 g d ∧ (g 27).toNat = planFit (2 ^ 17) c.a.numNtts

/-- **At `.L…_33`** (`c180`): the plan, whose first gathered pass does not read the lanes. -/
def Call.P180 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.PPlan g d ∧ ¬ ReadsLanes c.T c.a.N c.a.numNtts c.a.start

/-- **At `.L…_36`** (`c196`): the facts at `c180`, and the window's rows (ghost `28`). -/
def Call.P196 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.P180 g d ∧ (g 28).toNat = c.a.windowRows

/-- **At `.L…_36` with R8** (`c196r`): the facts at `c196`, and the window's length (ghost `39`). -/
def Call.P196r (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.P196 g d ∧ (g 39).toNat = c.a.windowRows * c.a.numNtts

/-- **At `.L…_75`** (`c430`): the plan, whose first gathered pass reads the lanes. -/
def Call.P430 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.PPlan g d ∧ ReadsLanes c.T c.a.N c.a.numNtts c.a.start

/-- The facts at `c157` for the same ghosts, at a state that keeps the entry's memory. -/
theorem P157_of (h : c.P157 g d) (hd : d'.df = false) (hf : c.Fr0 d')
    (hg : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 29], g' j = g j) : c.P157 g' d' :=
  ⟨P140_of h.1 hd hf fun j hj =>
      hg j ((by decide : ∀ j ∈ [20, 21, 22, 23, 29], j ∈ [20, 21, 22, 23, 24, 25, 26, 29]) j hj),
    by rw [hg 24 (by decide)]; exact h.2.1, by rw [hg 25 (by decide)]; exact h.2.2.1,
    by rw [hg 26 (by decide)]; exact h.2.2.2⟩

/-- As `P157_of`, at `c180`. -/
theorem P180_of (h : c.P180 g d) (hd : d'.df = false) (hf : c.Fr0 d')
    (hg : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 27, 29], g' j = g j) : c.P180 g' d' :=
  ⟨⟨P157_of h.1.1 hd hf fun j hj =>
      hg j ((by decide : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 29], j ∈ [20, 21, 22, 23, 24, 25, 26, 27, 29]) j hj),
    by rw [hg 27 (by decide)]; exact h.1.2⟩, h.2⟩

/-- The facts at `c180` name no ghost from `44` on. -/
theorem P180_low (hg : ∀ j < 44, g' j = g j) (h : c.P180 g d) : c.P180 g' d :=
  P180_of h h.1.1.1.1.1.1 h.1.1.1.1.1.2.1 fun j hj =>
    hg j ((by decide : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 27, 29], j < 44) j hj)

/-- As `P180_of`, at `c196r`. -/
theorem P196r_of (h : c.P196r g d) (hd : d'.df = false) (hf : c.Fr0 d')
    (hg : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 39], g' j = g j) : c.P196r g' d' :=
  ⟨⟨P180_of h.1.1 hd hf fun j hj =>
      hg j ((by decide : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 27, 29],
        j ∈ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 39]) j hj),
    by rw [hg 28 (by decide)]; exact h.1.2⟩, by rw [hg 39 (by decide)]; exact h.2⟩

/-- The facts at `c196r` name no ghost from `44` on. -/
theorem P196r_low (hg : ∀ j < 44, g' j = g j) (h : c.P196r g d) : c.P196r g' d :=
  P196r_of h h.1.1.1.1.1.1.1.1 h.1.1.1.1.1.1.1.2.1 fun j hj =>
    hg j ((by decide : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 39], j < 44) j hj)

end

section
variable [Host] {k : Nat} {c : Call}

/-! ## `c157` to `c180` or `c430` -/

/-- **From `c157`**: to `c180`, or to `c430` when the first gathered pass reads the lanes, with `max_g`. No stop is on
the way. -/
theorem Pre.s157 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c157 c.P157 g st) :
    Eventually (step1 Host.exe)
      (fun s => (∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c180 c.P180 g' s) ∨
        ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c430 c.P430 g' s) st := by
  obtain ⟨_, _, -, -, -, hrcx, hsN, hN63, -⟩ := hp.args
  obtain ⟨p140, p24, p25, p26⟩ := id hA.p
  have hds := planDeepStart_le (T := c.T) (numNtts := c.a.numNtts) hsN
  have hds' := planDeepStart_eq c.T c.a.N c.a.numNtts c.a.start
  have hmg : planFit (2 ^ 17) c.a.numNtts < 19 := planFit_lt (by decide)
  let E := c157.envAt k g st.data
  have e2 : (E.vars 2).toNat = c.a.start := (congrArg BitVec.toNat (hA.fixed.regs .rcx)).trans hrcx
  have e25 : (E.vars 25).toNat =
      max (planParLog c.T c.a.N) (c.a.N - planDeep c.a.N c.a.numNtts c.a.start) := p25
  have v2 : E.vars 2 = BitVec.ofNat 64 c.a.start := ofNat_of_toNat e2
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := ofNat_of_toNat p140.1.1.2.2.2.1
  have v24 : (Sym.var 24).eval E = BitVec.ofNat 64 (2 ^ 17 / c.a.numNtts) := ofNat_of_toNat p24
  have v26 : E.vars 26 = BitVec.ofNat 64 (planDeepStart c.T c.a.N c.a.numNtts c.a.start) := ofNat_of_toNat p26
  have v29 : E.vars 29 = BitVec.ofNat 64 c.a.numNtts := ofNat_of_toNat p140.1.1.2.2.2.2
  have hF : (fitS (.var 24) (.var 24)).eval E = BitVec.ofNat 64 (planFit (2 ^ 17) c.a.numNtts) :=
    fit_eval' v24 (by decide)
  have h27 : ((fitS (.var 24) (.var 24)).eval E).toNat = planFit (2 ^ 17) c.a.numNtts := by
    rw [hF, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨σa, σb, σc⟩ := σ180_vals
  -- an edge to a cut of the plan, its facts the plan's
  have go : ∀ {S : SState} {s : MachineState} {B : Cut2} {P' : (Nat → BitVec 64) → MachineData → Prop},
      BaseLike B → Match E S s.data → s.pc = Host.addrOf (k + B.i) →
      edgeOk2 (σ180 S) c157 B 7 S limF = true → σ180 S = [(27, fitS (.var 24) (.var 24))] →
      (∀ {g' : Nat → BitVec 64} {d : MachineData}, c.PPlan g' d → P' g' d) →
      ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) B P' g' s := by
    intro S s B P' hBl hm hpc hok hσ hP
    have hlk : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 29], (σ180 S).lookup j = none := by
      rw [hσ]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
    have e27 : gOf (σ180 S) E 27 = (fitS (.var 24) (.var 24)).eval E :=
      (congrArg (fun σ => gOf σ E 27) hσ).trans rfl
    exact ⟨_, hp.edge ⟨rfl, rfl, rfl, rfl⟩ hBl hA p140.1.1.1 p140.1.1.2.1 hm hpc hok (by rw [hσ]; rfl) fun hd hf =>
      hP ⟨P157_of hA.p hd hf fun j hj => gOf_none (hlk j hj) E, (congrArg BitVec.toNat e27).trans h27⟩⟩
  -- `max_g` as an atom for the layers' arithmetic
  obtain ⟨mg, hmgE⟩ : ∃ mg, mg = planFit (2 ^ 17) c.a.numNtts := ⟨_, rfl⟩
  rw [← hmgE] at hF hmg
  have hr := rest_eval v21 v2 v26 hF (by omega) (by omega) hds (by omega)
  have hX : c.a.N - (c.a.start + min (planDeepStart c.T c.a.N c.a.numNtts c.a.start - c.a.start) mg) < 2 ^ 64 := by
    omega
  refine At2.walk (cuts := cuts) (jt := jt) hk hA w157 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨hm, hc, hpc⟩ => ?_,
      fun _ ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `num_ntts` not a multiple of `8`
    obtain ⟨h2, -⟩ := hc
    change (!m8B.eval E) = true at h2
    rw [m8_eval v29, Bool.not_eq_true', decide_eq_false_iff_not] at h2
    exact .done _ (.inl (go ⟨rfl, rfl, rfl, rfl⟩ hm hpc w157_0 σa fun h => ⟨h, fun hrl => h2 hrl.2.1⟩))
  · -- no gathered pass: `deep_start ≤ start`
    obtain ⟨h1, -⟩ := hc
    dsimp only at h1
    rw [le_eval, decide_eq_true_eq] at h1
    simp only [Sym.eval] at h1
    rw [e25, e2] at h1
    exact .done _ (.inl (go ⟨rfl, rfl, rfl, rfl⟩ hm hpc w157_1 σb fun h => ⟨h, fun hrl => by
      have := hrl.1
      omega⟩))
  · -- three or more layers past the first gathered pass, which has one to run, `num_ntts` a multiple of `8`
    obtain ⟨h0, h1, h2, -⟩ := hc
    change SBool.eval E (.and (.not (.cmp .ult .W64 restS (.lit 2))) (.not (.cmp .eq .W64 restS (.lit 2)))) = true
      at h0
    simp only [SBool.eval, hr, Sym.eval, ProverAsm.Commit.X64.Keep.ult_nat hX (show 2 < 2 ^ 64 by decide),
      ProverAsm.Commit.X64.Keep.eq_nat hX (show 2 < 2 ^ 64 by decide), Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h0
    dsimp only at h1 h2
    rw [le_eval, decide_eq_false_iff_not] at h1
    change (!m8B.eval E) = false at h2
    rw [m8_eval v29, Bool.not_eq_false', decide_eq_true_eq] at h2
    simp only [Sym.eval] at h1
    rw [e25, e2] at h1
    exact .done _ (.inr (go ⟨rfl, rfl, rfl, rfl⟩ hm hpc w157_2 σc fun h => ⟨h, by omega, h2, by
      rw [← hmgE]
      omega⟩))
  · -- at most two layers past the first gathered pass
    obtain ⟨h0, -⟩ := hc
    change SBool.eval E (.and (.not (.cmp .ult .W64 restS (.lit 2))) (.not (.cmp .eq .W64 restS (.lit 2)))) =
      false at h0
    simp only [SBool.eval, hr, Sym.eval, ProverAsm.Commit.X64.Keep.ult_nat hX (show 2 < 2 ^ 64 by decide),
      ProverAsm.Commit.X64.Keep.eq_nat hX (show 2 < 2 ^ 64 by decide), Bool.and_eq_false_iff,
      Bool.not_eq_false', decide_eq_true_eq] at h0
    exact .done _ (.inl (go ⟨rfl, rfl, rfl, rfl⟩ hm hpc w157_3 σc fun h => ⟨h, fun hrl => by
      have := hrl.2.2
      rw [← hmgE] at this
      omega⟩))

/-! ## `c180` to `c196` -/

/-- **The window's header's words at a cut of the plan** (region `1`, RDX's 33 bytes): as at the entry. -/
theorem Pre.win_load (h : Pre c) {A : Cut2} (hAl : BaseLike A) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st)
    (hF : c.Fr0 st.data) {o v : Nat} (ho : o + 8 ≤ 32) (hw : UsizeAt c.m0.dmem (off c.a.win o) v) :
    (A.envAt k g st.data).load 1 o 8 = BitVec.ofNat 64 v := by
  have hb1 : (A.envAt k g st.data).regions[1]? = some (reg c.m0 .rdx, 33) :=
    (regions_at (A := A) (r := 1) (j := Reg64.rdx.idx) (n := 33) (by rw [hAl.rs]; rfl)).trans
      (congrArg (fun x => some (x, 33)) (hA.fixed.regs .rdx))
  obtain ⟨_, _, -, hrdx, -⟩ := h.args
  obtain ⟨hall, hpw⟩ := h.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw hall
  obtain ⟨⟨aFW, -⟩, -⟩ := hpw
  obtain ⟨-, ⟨hnW, -⟩, -⟩ := hall
  have hw' : UsizeAt c.m0.dmem (reg c.m0 .rdx + BitVec.ofNat 64 o) v := by
    rw [hrdx]
    exact hw
  refine ProverAsm.Bus.X64.Coarsen.load_usize hb1 (ProverAsm.Bus.X64.UsizeAt.of_eq hw' fun j hj => ?_)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.frame_same hF aFW hnW (by omega)

/-- **From `c180` to `c196r`**, with the window's rows, and its length in R8. No stop is on the way. -/
theorem Pre.s180r (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c180 c.P180 g st) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c196r c.P196r g' s) st := by
  obtain ⟨_, _, -, -, hwin, -⟩ := hp.args
  have hn0 := hp.num_pos
  have hLlt : c.a.windowRows * c.a.numNtts < 2 ^ 64 := hwin.2.1.1
  have hn64 : c.a.numNtts < 2 ^ 64 := hwin.2.2.1.1
  have hdiv : c.a.windowRows * c.a.numNtts / c.a.numNtts = c.a.windowRows := Nat.mul_div_cancel _ hn0
  have hrow : c.a.windowRows < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn0) hLlt
  obtain ⟨f52, f53, f54, f55⟩ := free_180
  have hBl : BaseLike c180 := ⟨rfl, rfl, rfl, rfl⟩
  -- both divisions' ghosts: the quotient and the remainder of the window's length by `num_ntts`
  have hA1 := Call.upd (c := c) (P := c.P180) (x := BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts % c.a.numNtts))
    hBl P180_low
    (Call.upd (c := c) (P := c.P180) (x := BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts)) hBl P180_low
      (Call.upd (c := c) (P := c.P180) (x := BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts % c.a.numNtts)) hBl P180_low
        (Call.upd (c := c) (P := c.P180) (x := BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts)) hBl
          P180_low hA (by decide) f52) (by decide) f53) (by decide) f54) (by decide) f55
  generalize hg1 : setG (setG (setG (setG g 52 (BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts))) 53
    (BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts % c.a.numNtts))) 54
    (BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts))) 55
    (BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts % c.a.numNtts)) = g1 at hA1
  have e52 : g1 52 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts) := by
    rw [← hg1, setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
  have e53 : g1 53 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts % c.a.numNtts) := by
    rw [← hg1, setG_ne (by decide), setG_ne (by decide), setG_eq]
  have e54 : g1 54 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts) := by
    rw [← hg1, setG_ne (by decide), setG_eq]
  have e55 : g1 55 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts % c.a.numNtts) := by rw [← hg1, setG_eq]
  let E := c180.envAt k g1 st.data
  have v29 : E.vars 29 = BitVec.ofNat 64 c.a.numNtts := ofNat_of_toNat hA1.p.1.1.1.1.1.2.2.2.2
  have l8 : E.load 1 8 8 = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts) :=
    hp.win_load hBl hA1 hA1.p.1.1.1.1.1.2.1 (by decide) hwin.2.1
  have go : ∀ {S : SState} {s : MachineState} {q : Nat}, Match E S s.data → s.pc = Host.addrOf (k + c196r.i) →
      edgeOk2 [(28, .var q), (39, .load 1 8 8)] c180 c196r 7 S limF = true →
      g1 q = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts / c.a.numNtts) →
      Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c196r c.P196r g' s) s := by
    intro S s q hm hpc hok hq
    have hlk : ∀ j ∈ [20, 21, 22, 23, 24, 25, 26, 27, 29],
        List.lookup j [(28, Sym.var q), (39, Sym.load 1 8 8)] = none := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
    have e28 : gOf [(28, .var q), (39, .load 1 8 8)] E 28 = g1 q := rfl
    have e39 : gOf [(28, .var q), (39, .load 1 8 8)] E 39 = E.load 1 8 8 := rfl
    have h28 : (gOf [(28, .var q), (39, .load 1 8 8)] E 28).toNat = c.a.windowRows := by
      rw [e28, hq, hdiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrow]
    have h39 : (gOf [(28, .var q), (39, .load 1 8 8)] E 39).toNat = c.a.windowRows * c.a.numNtts := by
      rw [e39, l8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLlt]
    exact .done _ ⟨_, hp.edge hBl ⟨rfl, rfl, rfl, rfl⟩ hA1 hA1.p.1.1.1.1.1.1 hA1.p.1.1.1.1.1.2.1 hm hpc hok rfl
      fun hd hf => ⟨⟨P180_of hA1.p hd hf fun j hj => gOf_none (hlk j hj) E, h28⟩, h39⟩⟩
  obtain ⟨rax0, rdx0, rcx0, rax1, rdx1, rcx1⟩ := w180_regs
  refine At2.walk (cuts := cuts) (jt := jt) hk hA1 w180 ⟨trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, _, hpc⟩ => ?_, trivial⟩
  · -- `divl %ecx` (195): both operands below `2^32`
    have h0 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.vars 29))
        (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true := hc.1
    rw [l8, v29, ProverAsm.Commit.X64.Absorb.shr_or_eq_zero hLlt hn64, decide_eq_true_eq] at h0
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 195) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts) := by
      have ht : d.regs.get64 .rax = UnOp.apply .trunc .W32 (E.load 1 8 8) := hm.regs .rax _ rax0
      rw [ht, l8, ProverAsm.Commit.X64.Absorb.trunc32_apply h0.1]
    have hrcx : d.regs.get64 .rcx = BitVec.ofNat 64 c.a.numNtts := (hm.regs .rcx _ rcx0).trans v29
    have hrdx : d.regs.get64 .rdx = 0 := hm.regs .rdx _ rdx0
    obtain ⟨hq, hr⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat h0.1 h0.2
    refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 54) (j := 55)
      (placed_infix hk code_div180.2) hm (by rw [hrdx]; rfl)
      (by rw [hrcx]; exact ProverAsm.Commit.X64.Absorb.low32_ne h0.2 hn0)
      (by rw [hrax, hrcx, hq]; exact e54) (by rw [hrax, hrcx, hr]; exact e55)) fun _ ⟨hps, hms⟩ => ?_
    exact go hms (by rw [hps]; rfl) w180_0r e54
  · -- `divq %rcx` (190)
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 190) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 (c.a.windowRows * c.a.numNtts) := (hm.regs .rax _ rax1).trans l8
    have hrcx : d.regs.get64 .rcx = BitVec.ofNat 64 c.a.numNtts := (hm.regs .rcx _ rcx1).trans v29
    have hrdx : d.regs.get64 .rdx = 0 := hm.regs .rdx _ rdx1
    obtain ⟨hq, hr⟩ := ProverAsm.Commit.X64.Absorb.div64_apply _ _ hLlt hn64
    refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 52) (j := 53)
      (placed_infix hk code_div180.1) hm (by rw [hrdx]; rfl)
      (by rw [hrcx]; exact ProverAsm.Commit.X64.Absorb.ofNat_ne hn64 hn0)
      (by rw [hrax, hrcx, hq]; exact e52) (by rw [hrax, hrcx, hr]; exact e53)) fun _ ⟨hps, hms⟩ => ?_
    exact walk_then hk w191 hA1.wf ⟨trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun _ ⟨hm', _, hpc'⟩ => go hm' hpc' w191_0r e52, trivial⟩

/-- **`c196r` is at `c196`**, R8 forgotten. -/
theorem Pre.at196 (hp : Pre c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c196r c.P196r g s) :
    ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c196 c.P196 g' s :=
  ⟨_, hp.edge (A := c196r) (B := c196) (P := c.P196r) (P' := c.P196) (σ := []) ⟨rfl, rfl, rfl, rfl⟩
    ⟨rfl, rfl, rfl, rfl⟩ hA hA.p.1.1.1.1.1.1.1.1 hA.p.1.1.1.1.1.1.1.2.1 hA.m hA.pc c196r_196 rfl fun hd hf =>
      (P196r_of hA.p hd hf fun _ _ => gOf_none rfl _).1⟩

/-- **From `c180` to `c196`**, with the window's rows. No stop is on the way. -/
theorem Pre.s180 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c180 c.P180 g st) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c196 c.P196 g' s) st :=
  (hp.s180r hk hA).mono fun _ ⟨_, h⟩ => hp.at196 h

/-! ## `c106` to `c196` or `c430` -/

/-- **From `c106`**: to `c196r`, the transpose with R8 named, with the facts `Call.P196r`, or to `c430`, the gathered
passes, with `Call.P430`. No stop is on the way. -/
theorem Pre.s106_196r (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c106 c.P106 g st) :
    Eventually (step1 Host.exe)
      (fun s => (∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c196r c.P196r g' s) ∨
        ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c430 c.P430 g' s) st :=
  (hp.s106 hk hA).bind fun _ ⟨_, h140⟩ => (hp.s140 hk h140).bind fun _ ⟨_, h157⟩ =>
    (hp.s157 hk h157).bind fun _ h => h.elim
      (fun ⟨_, h180⟩ => (hp.s180r hk h180).mono fun _ h196 => .inl h196) fun h430 => .done _ (.inr h430)

/-- **From `c106`**: to `c196`, the transpose, with the facts `Call.P196`, or to `c430`, the gathered passes, with
`Call.P430`. No stop is on the way. -/
theorem Pre.s106_196 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c106 c.P106 g st) :
    Eventually (step1 Host.exe)
      (fun s => (∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c196 c.P196 g' s) ∨
        ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c430 c.P430 g' s) st :=
  (hp.s106_196r hk hA).mono fun _ h => h.imp_left fun ⟨_, h196⟩ => hp.at196 h196

end

end

#guard_axioms Pre.s157
#guard_axioms Pre.s180r
#guard_axioms Pre.at196
#guard_axioms Pre.s180
#guard_axioms Pre.s106_196r
#guard_axioms Pre.s106_196

end ProverX64V3Clmul.Ntt.Transform
