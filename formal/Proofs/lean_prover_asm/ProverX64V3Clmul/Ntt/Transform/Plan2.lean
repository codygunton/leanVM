module

public import ProverX64V3Clmul.Ntt.Transform.Plan1
public import ProverAsm.Commit.X64.LeafHash.Basic
import all ProverX64V3Clmul.Ntt.Transform.Walks
import ProverAsm.Heavy

/-!
# `transform`'s plan: from `.L…_22` (`c106`) to `.L…_29` (`c157`)

- `Pre.edge`: a walk's leaf at a cut, between two cuts of the plan (`BaseLike`: the same regions, the frame dirty).
- `Pre.s106`, `c106` to `c140`: `par_log` (ghost `23`) is `planParLog`. The leaves of `w106`, 3: `log_d < 12`, to
  `c140` with `0`; the stop 1538 (`next_power_of_two` is `0`), refuted: the thread count `T` is below `2^60`, since
  for two threads or more the pool's workers' array, `24` bytes a worker, does not wrap around (`Pre.T_lt`); and
  `12 ≤ log_d`, to `c140`. The walk reads `TOPOLOGY`: its counts are the entry's (`TopologyAt`, `Pre.topo_load`), and
  its `Once` word is `0`, so it calls no initialization.
- `Pre.s140`, `c140` to `c157`: `2^17 / num_ntts` (ghost `24`), `max(par_log, log_d - deep)` (`25`) and `deep_start`
  (`26`), which is `planDeepStart`. The leaves of `w140`, 2: `num_ntts > 2^17`, to `c157` with the quotient `0`; and the
  division at 156 (`divl 64(%rsp)`) by `num_ntts`, which is nonzero and at most `2^17` there, then `c157`.

No stop is on the way.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (ult_nat eq_nat sub_nat planFit_lt)

set_option Elab.async false

@[expose] public section

/-! ## The symbolic values -/

/-- `max(a, b)` (`cmp; cmova`). -/
def maxS (a b : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))) a b

/-- `log_d ∸ deep` (ghosts `21`, `22`). -/
def subDS : Sym := .ite (.cmp .ult .W64 (.var 21) (.var 22)) (.lit 0) (.bin .sub .W64 (.var 21) (.var 22))

/-- `max(par_log, log_d ∸ deep)`, ghost `25`. -/
def g25S : Sym := maxS (.var 23) subDS

/-- `deep_start`, `max(start, g25)`, ghost `26`. -/
def g26S : Sym := maxS (.var 2) g25S

/-- `TOPOLOGY`'s thread count (region `5`), both orders the code adds them in. -/
def topoS : Sym := .bin .add .W64 (.load 5 0 8) (.load 5 8 8)
def topoS' : Sym := .bin .add .W64 (.load 5 8 8) (.load 5 0 8)

/-- `num_threads().next_power_of_two()`. -/
def npoS : Sym :=
  .ite (.not (.cmp .ult .W64 topoS (.lit 2)))
    (.bin .add .W64 (.bin .shr .W64 (.lit 18446744073709551615) (.un .clz .W64 (.bin .sub .W64 topoS' (.lit 1))))
      (.lit 1))
    (.lit 1)

/-- `log_d - 8`. -/
def n8S : Sym := .bin .add .W64 (.var 21) (.lit 18446744073709551608)

/-- `par_log` from `2^12` rows on: `min(tzcnt npo, log_d - 8)`, ghost `23`. -/
def parS : Sym := .ite (.cmp .ult .W64 n8S (.un .ctz .W64 npoS)) n8S (.un .ctz .W64 npoS)

/-! ## The plan's numbers -/

/-- The deep pass's layers are fewer than `19`. -/
theorem planDeep_lt (N numNtts start : Nat) : planDeep N numNtts start < 19 := by
  unfold planDeep
  split
  · exact planFit_lt (by decide)
  · exact planFit_lt (by decide)

/-- `par_log` below `2^12` rows: `0`. -/
theorem planParLog_of_lt {T N : Nat} (h : N < 12) : planParLog T N = 0 := by
  simp [planParLog, show ¬ 12 ≤ N by omega]

/-- `par_log` is at most `log_d`. -/
theorem planParLog_le (T N : Nat) : planParLog T N ≤ N := by
  unfold planParLog
  split <;> omega

/-- `deep_start` is at most `log_d`. -/
theorem planDeepStart_le {T N numNtts start : Nat} (h : start ≤ N) : planDeepStart T N numNtts start ≤ N := by
  have := planParLog_le T N
  rw [planDeepStart_eq]
  omega

/-- A thread count below `2^60` rounds up to a power of two in `[1, 2^60]`. -/
theorem npo_lt {T : Nat} (h1 : 1 ≤ T) (hT : T < 2 ^ 60) : 0 < T.nextPowerOfTwo ∧ T.nextPowerOfTwo < 2 ^ 64 := by
  rcases Nat.lt_or_ge T 2 with h | h
  · rw [show T = 1 by omega, Nat.nextPowerOfTwo_eq_self Nat.isPowerOfTwo_one]
    decide
  · rw [ProverAsm.Commit.X64.Keep.npo_log h]
    have hl : Nat.log2 (T - 1) < 60 := (Nat.log2_lt (by omega)).mpr (by omega)
    refine ⟨Nat.two_pow_pos _, Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (show _ ≤ 60 by omega)) (by decide)⟩

/-- A word whose number is `n` is `n`. -/
theorem ofNat_of_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) : x = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (h ▸ x.isLt), h])

section
variable [Kraken.Labels] {env : Env}

/-- `max(a, b)`. -/
theorem max_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (maxS a b).eval env = BitVec.ofNat 64 (max x y) := by
  simp only [maxS, Sym.eval, SBool.eval, ha, hb, ult_nat hx hy, eq_nat hx hy]
  by_cases h : y < x
  · simp [show ¬ x < y by omega, show ¬ x = y by omega, Nat.max_eq_left (Nat.le_of_lt h)]
  · by_cases h' : x = y
    · simp [h']
    · simp [show x < y by omega, h', Nat.max_eq_right (by omega : x ≤ y)]

section
variable {N deep par start : Nat}

/-- `log_d ∸ deep`. -/
theorem subD_eval (h21 : env.vars 21 = BitVec.ofNat 64 N) (h22 : env.vars 22 = BitVec.ofNat 64 deep)
    (hN : N < 2 ^ 64) (hd : deep < 2 ^ 64) : subDS.eval env = BitVec.ofNat 64 (N - deep) := by
  simp only [subDS, Sym.eval, SBool.eval, h21, h22, ult_nat hN hd]
  by_cases h : N < deep
  · simp only [h, decide_true, ite_true]
    rw [show N - deep = 0 by omega]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact sub_nat (by omega) hN

/-- **Ghost `25`**: `max(par_log, log_d ∸ deep)`. -/
theorem g25_eval (h21 : env.vars 21 = BitVec.ofNat 64 N) (h22 : env.vars 22 = BitVec.ofNat 64 deep)
    (h23 : env.vars 23 = BitVec.ofNat 64 par) (hN : N < 2 ^ 64) (hd : deep < 2 ^ 64) (hp : par < 2 ^ 64) :
    g25S.eval env = BitVec.ofNat 64 (max par (N - deep)) :=
  max_eval h23 (subD_eval h21 h22 hN hd) hp (by omega)

/-- **Ghost `26`, `deep_start`**: `max(start, par_log, log_d ∸ deep)`. -/
theorem g26_eval (h2 : env.vars 2 = BitVec.ofNat 64 start) (h21 : env.vars 21 = BitVec.ofNat 64 N)
    (h22 : env.vars 22 = BitVec.ofNat 64 deep) (h23 : env.vars 23 = BitVec.ofNat 64 par) (hs : start < 2 ^ 64)
    (hN : N < 2 ^ 64) (hd : deep < 2 ^ 64) (hp : par < 2 ^ 64) :
    g26S.eval env = BitVec.ofNat 64 (max (max (N - deep) par) start) := by
  rw [g26S, max_eval (a := .var 2) (b := g25S) h2 (g25_eval h21 h22 h23 hN hd hp) hs (Nat.max_lt.mpr ⟨hp, by omega⟩)]
  congr 1
  omega

end

/-- The environment that reads region `5` and ghost `21` as `commit_keeping`'s plan reads region `1` and ghost
`37`. -/
def envK (env : Env) : Env := { env with regions := [(0, 0), (env.base 5, 0)], vars := fun _ => env.vars 21 }

theorem npo_envK : npoS.eval env = ProverAsm.Commit.X64.Keep.npoS.eval (envK env) := rfl

theorem par_envK : parS.eval env = ProverAsm.Commit.X64.Keep.parS.eval (envK env) := rfl

/-- **Ghost `23`, `par_log`**, from `2^12` rows on, for a thread count `perf + eff` whose power of two is below
`2^64` (else the code panics, `w106`'s stop at 1538). -/
theorem par_eval {perf eff N : Nat} (h0 : env.load 5 0 8 = BitVec.ofNat 64 perf)
    (h8 : env.load 5 8 8 = BitVec.ofNat 64 eff) (h1 : 1 ≤ perf + eff) (hT : perf + eff < 2 ^ 64)
    (h21 : env.vars 21 = BitVec.ofNat 64 N) (h12 : 12 ≤ N) (hN : N < 64) (hnz : npoS.eval env ≠ 0#64) :
    parS.eval env = BitVec.ofNat 64 (planParLog (perf + eff) N) := by
  rw [par_envK]
  exact ProverAsm.Commit.X64.Keep.par_eval h0 h8 h1 hT h21 h12 hN (by rwa [← npo_envK])

end

/-! ## The walks' checks -/

/-- `num_ntts` at `64(%rsp)`, four bytes: the divisor at 156. -/
abbrev div156 : RegOrMem .W32 := .mem ⟨some (.reg .rsp), none, .int64 64, none⟩

/-- `w140`'s state at 156: the L2 budget (RAX), `0` (RDX) and the divisor, `num_ntts`'s four low bytes. -/
theorem w140_regs : w140.S1.reg .rax = some (.lit 131072) ∧ w140.S1.reg .rdx = some (.lit 0) ∧
    w140.S1.readRM div156 = some (.un (.bytes 0 4) .W64 (.var 29)) := by
  decide +kernel

/-- The division at 156: `divl 64(%rsp)`. -/
theorem code_div156 :
    AdditiveNttF64Transform.code[156]? = some (.instr (.regular .W64 .W32 (.div div156))) := by
  decide +kernel

/-- `c140`'s state reads none of the division's ghosts. -/
theorem free_140 : stFree (some 50) c140.S = true ∧ stFree (some 51) c140.S = true := by
  decide +kernel

/-- The values at the edges into `c140` and `c157`. -/
theorem σ140_vals : σ140 w106.S0 = [(23, .lit 0)] ∧ σ140 w106.S2 = [(23, parS)] ∧
    σ157 w140.S0 = [(24, .lit 0), (25, g25S), (26, g26S)] ∧
    σ157 (afterDiv 50 51 w140.S1) = [(24, .var 50), (25, g25S), (26, g26S)] := by
  decide +kernel

/-! ## The ghosts an edge keeps -/

/-- `σ` names no ghost below `20`. -/
theorem sv_low {σ : List (Nat × Sym)} (h : σ.all (fun q => decide (20 ≤ q.1)) = true) {j : Nat}
    (hj : j < 20) : sv σ j = .var j := by
  unfold sv
  cases hl : σ.lookup j with
  | none => rfl
  | some v =>
    have := List.all_eq_true.mp h _ (mem_of_lookup hl)
    simp only [decide_eq_true_eq] at this
    omega

/-- A ghost below `20` keeps its value. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} (h : σ.all (fun q => decide (20 ≤ q.1)) = true)
    (env : Env) {j : Nat} (hj : j < 20) : gOf σ env j = env.vars j := by
  simp only [gOf, sv_low h hj]
  rfl

/-- A ghost `σ` does not name keeps its value. -/
theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) (env : Env) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h]
  rfl

/-! ## The facts at `c140` and `c157` -/

section
variable [Kraken.Labels] {c : Call} {g g' : Nat → BitVec 64} {d d' : MachineData}

/-- **At `.L…_27`** (`c140`): the facts at `c106`, and `par_log` (ghost `23`). -/
def Call.P140 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.P106 g d ∧ (g 23).toNat = planParLog c.T c.a.N

/-- **At `.L…_29`** (`c157`): the facts at `c140`, the L2 budget's rows `2^17 / num_ntts` (ghost `24`), `deep_start`
before `start`'s floor (`25`), and `deep_start` (`26`). -/
def Call.P157 (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.P140 g d ∧ (g 24).toNat = 2 ^ 17 / c.a.numNtts ∧
    (g 25).toNat = max (planParLog c.T c.a.N) (c.a.N - planDeep c.a.N c.a.numNtts c.a.start) ∧
    (g 26).toNat = planDeepStart c.T c.a.N c.a.numNtts c.a.start

/-- The facts at `c106` for the same ghosts, at a state that keeps the entry's memory. -/
theorem P106_of (h : c.P106 g d) (hd : d'.df = false) (hf : c.Fr0 d') (hg : ∀ j ∈ [20, 21, 22, 29], g' j = g j) :
    c.P106 g' d' := by
  obtain ⟨⟨-, -, h20, h21, h29⟩, h22⟩ := h
  exact ⟨⟨hd, hf, by rw [hg 20 (by decide)]; exact h20, by rw [hg 21 (by decide)]; exact h21,
    by rw [hg 29 (by decide)]; exact h29⟩, by rw [hg 22 (by decide)]; exact h22⟩

/-- As `P106_of`, at `c140`. -/
theorem P140_of (h : c.P140 g d) (hd : d'.df = false) (hf : c.Fr0 d')
    (hg : ∀ j ∈ [20, 21, 22, 23, 29], g' j = g j) : c.P140 g' d' :=
  ⟨P106_of h.1 hd hf fun j hj => hg j ((by decide : ∀ j ∈ [20, 21, 22, 29], j ∈ [20, 21, 22, 23, 29]) j hj),
    by rw [hg 23 (by decide)]; exact h.2⟩

/-- The facts at `c140` name no ghost from `44` on. -/
theorem P140_low (hg : ∀ j < 44, g' j = g j) (h : c.P140 g d) : c.P140 g' d :=
  P140_of h h.1.1.1 h.1.1.2.1 fun j hj => hg j ((by decide : ∀ j ∈ [20, 21, 22, 23, 29], j < 44) j hj)

end

/-! ## A leaf at a cut -/

/-- A cut of the plan (`base`): the entry's regions and the stack argument's, the frame dirty below the return address,
the stack argument's alias, no bounds. -/
structure BaseLike (A : Cut2) : Prop where
  rs : A.rs = entry.rs ++ [stkR]
  dirty : A.dirty = [(0, 0, 624)]
  aliases : A.aliases = stkA
  bounds : A.bounds = []

section
variable [Host] {k : Nat} {c : Call}

/-- **A leaf at a cut**, from a cut `A` of the plan to a cut `B`, under `σ` naming ghosts from `20` on: `B` with its
facts, given them from the direction flag and the kept memory. -/
theorem Pre.edge (h : Pre c) {A B : Cut2} (hAl : BaseLike A) (hBl : BaseLike B)
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {S : SState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st) (hdf : st.data.df = false) (hF : c.Fr0 st.data)
    (hm : Match (A.envAt k g st.data) S s.data) (hpc : s.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 7 S limF = true) (hσ : σ.all (fun q => decide (20 ≤ q.1)) = true)
    (hP : s.data.df = false → c.Fr0 s.data → P' (gOf σ (A.envAt k g st.data)) s.data) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) B P' (gOf σ (A.envAt k g st.data)) s := by
  obtain ⟨hS0, hS1, -⟩ := h.stackOk
  have hst := h.stack
  have hf : fsz = 624 := rfl
  have hfr : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have hw : writesWithin S limF = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  -- both cuts' frame and stack argument
  have r0A : (A.envAt k g st.data).regions[0]? = some (g 17, fsz + 8) :=
    regions_at (A := A) (r := 0) (j := 17) (n := fsz + 8) (by rw [hAl.rs]; rfl)
  have r6A : (A.envAt k g st.data).regions[6]? = some (g 19, 8) :=
    regions_at (A := A) (r := 6) (j := 19) (n := 8) (by rw [hAl.rs]; rfl)
  have r0B : (B.envAt k (gOf σ (A.envAt k g st.data)) s.data).regions[0]? = some (g 17, fsz + 8) :=
    (regions_at (A := B) (r := 0) (j := 17) (n := fsz + 8) (by rw [hBl.rs]; rfl)).trans
      (congrArg (fun x => some (x, fsz + 8)) (gOf_low hσ _ (by decide)))
  have r6B : (B.envAt k (gOf σ (A.envAt k g st.data)) s.data).regions[6]? = some (g 19, 8) :=
    (regions_at (A := B) (r := 6) (j := 19) (n := 8) (by rw [hBl.rs]; rfl)).trans
      (congrArg (fun x => some (x, 8)) (gOf_low hσ _ (by decide)))
  refine hA.next hm hpc hok (fresh2_none (by rw [hBl.rs]; decide)) (fun q hq => ?_)
    (fun q hq => by rw [hBl.bounds] at hq; cases hq) (fun a ha => ?_) (hP (hm.df.trans hdf) fun a ha => ?_)
  · -- the stack argument's alias, as at `A`
    rw [hBl.aliases] at hq
    simp only [stkA, List.mem_singleton] at hq
    subst hq
    have hal : (A.envAt k g st.data).base 0 + BitVec.ofInt 64 632 =
        (A.envAt k g st.data).base 6 + BitVec.ofInt 64 0 :=
      hA.m.aliases (.ptr 0 632) 6 0 (by unfold Cut2.S; rw [hAl.aliases, hAl.bounds]; rfl)
    show (B.envAt k (gOf σ (A.envAt k g st.data)) s.data).base 0 + BitVec.ofInt 64 632 =
      (B.envAt k (gOf σ (A.envAt k g st.data)) s.data).base 6 + BitVec.ofInt 64 0
    rw [Env.base_eq r0B, Env.base_eq r6B]
    rwa [Env.base_eq r0A, Env.base_eq r6A] at hal
  · -- the walk writes the frame below the return address, which is dirty at both cuts
    rcases ha with ⟨x, hx, b, sz, hb, h1, h2⟩ | hF'
    · rw [hAl.dirty] at hx
      have hx' : x ∈ [((0, 0, 624) : Nat × Nat × Nat), (0, 0, 624)] := hx
      obtain rfl : x = (0, 0, 624) := by simpa using hx'
      have hb' : some (g 17, fsz + 8) = some (b, sz) := r0A.symm.trans hb
      cases hb'
      exact .inl ⟨(0, 0, 624), by rw [hBl.dirty]; exact List.mem_singleton_self _, g 17, fsz + 8, r0B, h1, h2⟩
    · exact False.elim hF'
  · -- memory as at the entry but in the frame
    refine (hm.sameOutside_within hA.wf hw a fun ⟨x, hx, b, sz, hb, h1, h2⟩ => ha ?_).trans (hF a ha)
    simp only [limF, List.mem_singleton] at hx
    subst hx
    have hb' : some (g 17, fsz + 8) = some (b, sz) := r0A.symm.trans hb
    cases hb'
    rw [h17, hfr] at h1 h2
    rw [inRange_iff (by rw [hfr]; omega), hfr]
    simp only at h1 h2
    omega

/-- **A ghost from `44` on set** at a cut of the plan whose facts name none of them. -/
theorem Call.upd {A : Cut2} (hAl : BaseLike A) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ {g g' : Nat → BitVec 64} {d : MachineData}, (∀ j < 44, g' j = g j) → P g d → P g' d)
    {g : Nat → BitVec 64} {st : MachineState} {j : Nat} {x : BitVec 64}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st) (hj : 44 ≤ j) (hS : stFree (some j) A.S = true) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) A P (setG g j x) st := by
  refine At2.update hA (by omega) (fun p hp => ?_) hS (fun _ => Iff.rfl) (hP (fun i hi => setG_ne (by omega)) hA.p)
  rw [hAl.rs] at hp
  have hlt : ∀ p ∈ entry.rs ++ [stkR], p.1 < 20 := by decide
  have := hlt p hp
  omega

/-! ## `TOPOLOGY` -/

/-- A byte of a region apart from the frame is as at the entry. -/
theorem Pre.frame_same (h : Pre c) {d : MachineData} (hF : c.Fr0 d) {b : BitVec 64} {n i : Nat}
    (hap : Apart (rspOf c.m0 - BitVec.ofNat 64 fsz) (fsz + 8) b n) (hnw : NoWrap b n) (hi : i < n) :
    d.dmem.get? (b + BitVec.ofNat 64 i) = c.m0.dmem.get? (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1, -⟩ := h.stackOk
  have hst := h.stack
  have hfr : (rspOf c.m0 - BitVec.ofNat 64 fsz).toNat = (rspOf c.m0).toNat - fsz :=
    ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  refine hF _ fun hin => ?_
  have hq : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)
  replace hin : InRange (rspOf c.m0 - BitVec.ofNat 64 fsz) fsz (b + BitVec.ofNat 64 i) := hin
  rw [inRange_iff (by rw [hfr]; omega), hq] at hin
  unfold Apart at hap
  omega

/-- **`TOPOLOGY`'s words at a cut** (region `5`, a label region): as at the entry. -/
theorem Pre.topo_load (h : Pre c) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g st) (hF : c.Fr0 st.data)
    (hl : A.labels.lookup topologyLabel = some 5) {o v : Nat} (ho : o + 8 ≤ 20)
    (hw : WordAt c.m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v) :
    (A.envAt k g st.data).load 5 o 8 = BitVec.ofNat 64 v := by
  have hb5 : (A.envAt k g st.data).base 5 = addrOf topologyLabel := hA.m.labels topologyLabel 5 hl
  obtain ⟨hall, hpw⟩ := h.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw hall
  obtain ⟨⟨-, -, -, -, aFT⟩, -⟩ := hpw
  obtain ⟨-, -, -, -, -, ⟨hnT, -⟩⟩ := hall
  have hsame : ∀ j < 8, st.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      c.m0.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.frame_same hF aFT hnT (by omega)
  have hagree : wordOf st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 =
      wordOf c.m0.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) 8 := by
    unfold wordOf
    congr 1
    exact List.map_congr_left fun j hj => by rw [hsame j (List.mem_range.mp hj)]
  refine ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) ?_
  show WordAt st.data.dmem _ _ _
  rw [hb5]
  exact ⟨fun j hj => by rw [hsame j hj]; exact hw.1 j hj, hagree.trans hw.2⟩

/-- **The thread count is below `2^60`**: from two threads on, the pool's workers' array, `24` bytes a worker, does not
wrap around. -/
theorem Pre.T_lt (h : Pre c) : c.T < 2 ^ 60 := by
  rcases Nat.lt_or_ge c.T 2 with h2 | h2
  · omega
  · have hnw := (h.pre.2.2.2.1.1.2.1 h2).pool.2.2.2.2.2.2.2.2.2.2.1
    unfold NoWrap workerBytes at hnw
    omega

/-! ## `c106` to `c140` -/

/-- **From `c106` to `c140`**, with `par_log`. The stop 1538 is refuted (`Pre.T_lt`), so no stop is on the way. -/
theorem Pre.s106 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c106 c.P106 g st) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c140 c.P140 g' s) st := by
  obtain ⟨_, _, -, -, -, -, -, hN63, -⟩ := hp.args
  let E := c106.envAt k g st.data
  have h21 : ((c106.envAt k g st.data).vars 21).toNat = c.a.N := hA.p.1.2.2.2.1
  obtain ⟨σ0, σ2, -, -⟩ := σ140_vals
  have go : ∀ {S : SState} {s : MachineState} {v : Sym}, Match E S s.data → s.pc = Host.addrOf (k + c140.i) →
      edgeOk2 (σ140 S) c106 c140 7 S limF = true → σ140 S = [(23, v)] →
      (v.eval E).toNat = planParLog c.T c.a.N →
      Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c140 c.P140 g' s) s := by
    intro S s v hm hpc hok hσ hv
    have hlk : ∀ j ∈ [20, 21, 22, 29], (σ140 S).lookup j = none := by
      rw [hσ]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro j (rfl | rfl | rfl | rfl) <;> rfl
    have e23 : gOf (σ140 S) E 23 = v.eval E := (congrArg (fun σ => gOf σ E 23) hσ).trans rfl
    exact .done _ ⟨_, hp.edge ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hA hA.p.1.1 hA.p.1.2.1 hm hpc hok
      (by rw [hσ]; rfl) fun hd hf =>
        ⟨P106_of hA.p hd hf fun j hj => gOf_none (hlk j hj) E, (congrArg BitVec.toNat e23).trans hv⟩⟩
  -- `TOPOLOGY`'s thread count, rounded up to a power of two: nonzero
  obtain ⟨perf, eff, hw0, hw8, -, hTpe, hT1⟩ := hp.topo
  have t0 : (c106.envAt k g st.data).load 5 0 8 = BitVec.ofNat 64 perf :=
    hp.topo_load hA hA.p.1.2.1 rfl (by decide)
      (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hw0)
  have t8 : (c106.envAt k g st.data).load 5 8 8 = BitVec.ofNat 64 eff :=
    hp.topo_load hA hA.p.1.2.1 rfl (by decide) hw8
  have hT := hp.T_lt
  have hnz : npoS.eval E ≠ 0#64 := by
    obtain ⟨hp0, hp64⟩ := npo_lt (T := perf + eff) (by omega) (by omega)
    rw [npo_envK, ProverAsm.Commit.X64.Keep.npo_eval (env := envK E) t0 t8 (by omega) (by omega)]
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64] at this
    have h0 : (perf + eff).nextPowerOfTwo = 0 := this
    omega
  refine At2.walk (cuts := cuts) (jt := jt) hk hA w106 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `log_d < 12`: `par_log = 0`
    obtain ⟨h0, -⟩ := hc
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h0
    exact go hm hpc w106_0 σ0 (by rw [planParLog_of_lt (by omega)]; rfl)
  · -- 1538: `next_power_of_two` overflowed, which it does not
    exfalso
    obtain ⟨h0, -⟩ := hc
    have h0' : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (npoS.eval E) (npoS.eval E)) (BitVec.ofNat 64 0) = true :=
      h0
    rw [ProverAsm.Commit.X64.Absorb.and_self_apply, cmp_eq, decide_eq_true_eq] at h0'
    exact hnz h0'
  · -- from `2^12` rows: `TOPOLOGY`'s thread count
    obtain ⟨-, h1, -⟩ := hc
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h1
    have hle := planParLog_le c.T c.a.N
    exact go hm hpc w106_2 σ2 (by
      rw [par_eval t0 t8 (by omega) (by omega) (ofNat_of_toNat h21) (by omega) (by omega) hnz, ← hTpe,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])

/-! ## `c140` to `c157` -/

/-- **From `c140` to `c157`**, with `2^17 / num_ntts` and `deep_start`. No stop is on the way. -/
theorem Pre.s140 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c140 c.P140 g st) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c157 c.P157 g' s) st := by
  obtain ⟨_, _, -, -, -, hrcx, hsN, hN63, -⟩ := hp.args
  have hn0 := hp.num_pos
  obtain ⟨f50, f51⟩ := free_140
  have hBl : BaseLike c140 := ⟨rfl, rfl, rfl, rfl⟩
  have hA1 := Call.upd (c := c) (P := c.P140) (x := BitVec.ofNat 64 (131072 % c.a.numNtts)) hBl P140_low
    (Call.upd (c := c) (P := c.P140) (x := BitVec.ofNat 64 (131072 / c.a.numNtts)) hBl P140_low hA (by decide) f50)
      (by decide) f51
  generalize hg1 : setG (setG g 50 (BitVec.ofNat 64 (131072 / c.a.numNtts))) 51
    (BitVec.ofNat 64 (131072 % c.a.numNtts)) = g1 at hA1
  have e50 : g1 50 = BitVec.ofNat 64 (131072 / c.a.numNtts) := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e51 : g1 51 = BitVec.ofNat 64 (131072 % c.a.numNtts) := by rw [← hg1, setG_eq]
  let E := c140.envAt k g1 st.data
  have hn29 : ((c140.envAt k g1 st.data).vars 29).toNat = c.a.numNtts := hA1.p.1.1.2.2.2.2
  have v2 : E.vars 2 = BitVec.ofNat 64 c.a.start :=
    ofNat_of_toNat ((congrArg BitVec.toNat (hA1.fixed.regs .rcx)).trans hrcx)
  have v21 : E.vars 21 = BitVec.ofNat 64 c.a.N := ofNat_of_toNat hA1.p.1.1.2.2.2.1
  have v22 : E.vars 22 = BitVec.ofNat 64 (planDeep c.a.N c.a.numNtts c.a.start) := ofNat_of_toNat hA1.p.1.2
  have v23 : E.vars 23 = BitVec.ofNat 64 (planParLog c.T c.a.N) := ofNat_of_toNat hA1.p.2
  have v29 : E.vars 29 = BitVec.ofNat 64 c.a.numNtts := ofNat_of_toNat hn29
  have hpar := planParLog_le c.T c.a.N
  have hdf := planDeep_lt c.a.N c.a.numNtts c.a.start
  have h25 : (g25S.eval E).toNat =
      max (planParLog c.T c.a.N) (c.a.N - planDeep c.a.N c.a.numNtts c.a.start) := by
    rw [g25_eval v21 v22 v23 (by omega) (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h26 : (g26S.eval E).toNat = planDeepStart c.T c.a.N c.a.numNtts c.a.start := by
    rw [g26_eval v2 v21 v22 v23 (by omega) (by omega) (by omega) (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), planDeepStart_eq]
  have hq64 : 2 ^ 17 / c.a.numNtts < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  obtain ⟨-, -, σ0, σ1⟩ := σ140_vals
  have go : ∀ {S : SState} {s : MachineState} {a : Sym}, Match E S s.data → s.pc = Host.addrOf (k + c157.i) →
      edgeOk2 (σ157 S) c140 c157 7 S limF = true → σ157 S = [(24, a), (25, g25S), (26, g26S)] →
      a.eval E = BitVec.ofNat 64 (2 ^ 17 / c.a.numNtts) →
      Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c157 c.P157 g' s) s := by
    intro S s a hm hpc hok hσ hv
    have hlk : ∀ j ∈ [20, 21, 22, 23, 29], (σ157 S).lookup j = none := by
      rw [hσ]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro j (rfl | rfl | rfl | rfl | rfl) <;> rfl
    have e24 : gOf (σ157 S) E 24 = a.eval E := (congrArg (fun σ => gOf σ E 24) hσ).trans rfl
    have e25 : gOf (σ157 S) E 25 = g25S.eval E := (congrArg (fun σ => gOf σ E 25) hσ).trans rfl
    have e26 : gOf (σ157 S) E 26 = g26S.eval E := (congrArg (fun σ => gOf σ E 26) hσ).trans rfl
    have h24 : (gOf (σ157 S) E 24).toNat = 2 ^ 17 / c.a.numNtts := by
      rw [e24, hv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq64]
    exact .done _ ⟨_, hp.edge hBl ⟨rfl, rfl, rfl, rfl⟩ hA1 hA1.p.1.1.1 hA1.p.1.1.2.1 hm hpc hok (by rw [hσ]; rfl)
      fun hd hf => ⟨P140_of hA1.p hd hf fun j hj => gOf_none (hlk j hj) E, h24,
        (congrArg BitVec.toNat e25).trans h25, (congrArg BitVec.toNat e26).trans h26⟩⟩
  refine At2.walk (cuts := cuts) (jt := jt) hk hA1 w140 ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hm, hc, hpc⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `num_ntts > 2^17`: no division, the quotient is `0`
    obtain ⟨h0, -⟩ := hc
    dsimp only at h0
    rw [gt_eval, decide_eq_true_eq] at h0
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0
    rw [hn29] at h0
    refine go hm hpc w140_0 σ0 ?_
    rw [Nat.div_eq_of_lt (show 2 ^ 17 < c.a.numNtts by omega)]
    rfl
  · -- `num_ntts ≤ 2^17`: `2^17 / num_ntts` at 156, then `c157`
    obtain ⟨h0, -⟩ := hc
    dsimp only at h0
    rw [gt_eval, decide_eq_false_iff_not] at h0
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0
    rw [hn29] at h0
    obtain ⟨rax1, rdx1, rm1⟩ := w140_regs
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 156) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 131072 := hm.regs .rax _ rax1
    have hrdx : d.regs.get64 .rdx = BitVec.ofNat 64 0 := hm.regs .rdx _ rdx1
    have hdv : (Sym.un (.bytes 0 4) .W64 (.var 29)).eval E = BitVec.ofNat 64 c.a.numNtts := by
      show bytesOf (g1 29) 0 4 = _
      rw [show g1 29 = _ from v29]
      exact bytesOf_eq_of_lt (by rw [BitVec.toNat_ofNat]; omega)
    obtain ⟨hq2, hr2⟩ := ProverAsm.Commit.X64.Keep.udiv32_nat (n := 131072) (w := c.a.numNtts) (by decide)
      (by omega)
    refine Eventually.bind (step_divRM (Or.inl rfl) (o := div156) (i := 50) (j := 51)
      (placed_infix hk code_div156) hm hA1.wf rm1 (by rw [hrdx]; rfl)
      (by rw [hdv]; exact ProverAsm.Commit.X64.Absorb.low32_ne (by omega) (by omega))
      (by rw [hrax, hdv, hq2]; exact e50) (by rw [hrax, hdv, hr2]; exact e51)) fun _ ⟨hps, hms⟩ => ?_
    exact go hms (by rw [hps]; rfl) w140_1 σ1 e50

end

end

#guard_axioms Pre.edge
#guard_axioms Pre.s106
#guard_axioms Pre.s140

end ProverX64V3Clmul.Ntt.Transform
