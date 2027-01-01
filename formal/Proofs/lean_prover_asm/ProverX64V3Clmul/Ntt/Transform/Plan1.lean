module

public import ProverX64V3Clmul.Ntt.Transform.Entry
import all ProverX64V3Clmul.Ntt.Transform.Walks
import ProverAsm.Heavy

/-!
# `transform`'s plan: from `.L…_11` (`c66`) to `.L…_22` (`c106`)

`Pre.s66`: the walk from `c66` computes the layers of the deep pass, `deep` (R15, ghost `22`): the log of the rows that
the L3 budget holds (`planFit (2^18) num_ntts`) if every layer fits it, else that of the L2 budget (`planDeep`, the
`deep` inside `planDeepStart`). The machine reaches `c106` and no stop. The leaves of the walks:

- `w66`, 7 leaves. Three are stops, which the facts refute: 1544 (the table's dimension is not `log_d`; both are `N`),
  1549 (`log_d < start`; `start ≤ N`), 1911 (`num_ntts` zero; `0 < nLanes ≤ num_ntts`). Two are at `c106` with
  `deep = 1`: `num_ntts` is above the budgets. One is the division at 97 under `num_ntts ≤ 2^17` and
  `num_ntts > 2^18`, which do not hold together: so `w98a`, the walk after this division, has no run. The last is the
  division at 82.
- `w83`, after 82, 3 leaves: two at `c106`, and the division at 97.
- `w98b`, after 97, one leaf, at `c106`.

Both divisions (`divl %esi`) divide a constant by `num_ntts`, which is nonzero and at most `2^18` there. Before the walk
the ghosts 44, 45, 48 and 49 are set to their results (`At2.update`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep (ult_nat eq_nat bsr_nat planFit_lt)

set_option Elab.async false

@[expose] public section

/-! ## The plan's numbers -/

/-- The deep pass's layers, the `deep` inside `planDeepStart`: the L3 budget's if every layer fits it, else the L2
budget's. -/
def planDeep (N numNtts start : Nat) : Nat :=
  if N - start ≤ planFit (2 ^ 18) numNtts then planFit (2 ^ 18) numNtts else planFit (2 ^ 17) numNtts

/-- `planDeep` is `planDeepStart`'s `deep`. -/
theorem planDeepStart_eq (T N numNtts start : Nat) : planDeepStart T N numNtts start =
    max (max (N - planDeep N numNtts start) (planParLog T N)) start := rfl

/-- `planFit` of a budget below a row: `1`. -/
theorem planFit_of_lt {w n : Nat} (h : w < n) : planFit w n = 1 := by
  simp [planFit, Nat.div_eq_of_lt h]

/-! ## The symbolic values -/

/-- `max(q, 2)` (`cmp $3; cmovae`). -/
def max2S (q : Sym) : Sym := .ite (.not (.cmp .ult .W64 q (.lit 3))) q (.lit 2)

/-- `planFit`: `bsr max(q, 2)`, `fb` kept on a zero source. -/
def fitS (q fb : Sym) : Sym := .ite (.cmp .eq .W64 (max2S q) (.lit 0)) fb (.un .bsr .W64 (max2S q))

section
variable [Kraken.Labels] {env : Env}

/-- **`planFit`**, from the quotient `x` (`budget / num_ntts`). -/
theorem fit_eval {q fb : Sym} {x : Nat} (hq : q.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) :
    (fitS q fb).eval env = BitVec.ofNat 64 (Nat.log2 (max x 2)) := by
  have hm : (max2S q).eval env = BitVec.ofNat 64 (max x 2) := by
    simp only [max2S, Sym.eval, SBool.eval, hq, ult_nat hx (show 3 < 2 ^ 64 by decide)]
    by_cases h : x < 3
    · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      congr 1
      omega
    · simp only [h, decide_false, Bool.not_false, ite_true]
      congr 1
      omega
  have hlt : max x 2 < 2 ^ 64 := Nat.max_lt.mpr ⟨hx, by decide⟩
  simp only [fitS, Sym.eval, SBool.eval, hm, eq_nat hlt (show 0 < 2 ^ 64 by decide),
    show ¬ max x 2 = 0 by omega, decide_false, Bool.false_eq_true, ite_false]
  exact bsr_nat (by omega) hlt

/-- **`planFit budget num_ntts`** from its quotient ghost. -/
theorem fit_eval' {q fb : Sym} {w n : Nat} (hq : q.eval env = BitVec.ofNat 64 (w / n)) (hw : w < 2 ^ 64) :
    (fitS q fb).eval env = BitVec.ofNat 64 (planFit w n) :=
  fit_eval hq (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hw)

end

/-! ## The walks' checks -/

/-- `w66`'s state at 82 and `w83`'s at 97: the budget (RAX), `0` (RDX) and `num_ntts` (ghost `29`, RSI). -/
theorem w66_regs : w66.S6.reg .rax = some (.lit 262144) ∧ w66.S6.reg .rdx = some (.lit 0) ∧
    w66.S6.reg .rsi = some (.var 29) ∧ w83.S2.reg .rax = some (.lit 131072) ∧
    w83.S2.reg .rdx = some (.lit 0) ∧ w83.S2.reg .rsi = some (.var 29) := by
  decide +kernel

/-- The plan's divisions to `c106`: `divl %esi`, at 82 and 97. -/
theorem code_divP : AdditiveNttF64Transform.code[82]? = some (divDir .W32 .rsi) ∧
    AdditiveNttF64Transform.code[97]? = some (divDir .W32 .rsi) := by
  decide +kernel

/-- `c66`'s state reads none of the divisions' ghosts. -/
theorem plan_free : stFree (some 44) c66.S = true ∧ stFree (some 45) c66.S = true ∧
    stFree (some 48) c66.S = true ∧ stFree (some 49) c66.S = true := by
  decide +kernel

/-- The value of `deep` at each edge into `c106`. -/
theorem σ106_vals : σ106 w66.S3 = [(22, .lit 1)] ∧ σ106 w66.S4 = [(22, .lit 1)] ∧
    σ106 w83.S0 = [(22, fitS (.var 44) (.var 15))] ∧ σ106 w83.S1 = [(22, .lit 1)] ∧
    σ106 w98b.S0 = [(22, fitS (.var 48) (fitS (.var 44) (.var 15)))] := by
  decide +kernel

/-! ## The branches' values -/

theorem cmp_ult (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem cmp_eq (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x = y) := by
  simp only [CmpOp.apply, low_W64]
  rfl

theorem low32_of_lt {x : BitVec 64} (h0 : x ≠ 0#64) (h : x.toNat < 2 ^ 32) : low .W32 x ≠ 0 := by
  intro h'
  apply h0
  apply BitVec.eq_of_toNat_eq
  have : (low .W32 x).toNat = x.toNat % 2 ^ 32 := by
    show (x.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
  rw [h', Nat.mod_eq_of_lt h] at this
  rw [← this]
  rfl

/-- `x ≤ y`, as the code compares. -/
theorem le_eval [Kraken.Labels] (env : Env) (x y : Sym) :
    SBool.eval env (.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)) =
      decide ((x.eval env).toNat ≤ (y.eval env).toNat) := by
  simp only [SBool.eval, cmp_ult, cmp_eq]
  by_cases h : (x.eval env).toNat < (y.eval env).toNat
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : x.eval env = y.eval env
    · simp [h']
    · have : (x.eval env).toNat ≠ (y.eval env).toNat := fun e => h' (BitVec.eq_of_toNat_eq e)
      simp [h, h']
      omega

/-- `y < x`, as the code compares. -/
theorem gt_eval [Kraken.Labels] (env : Env) (x y : Sym) :
    SBool.eval env (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) =
      decide ((y.eval env).toNat < (x.eval env).toNat) := by
  simp only [SBool.eval, cmp_ult, cmp_eq]
  by_cases h : (x.eval env).toNat < (y.eval env).toNat
  · simp [h]
    omega
  · by_cases h' : x.eval env = y.eval env
    · simp [h']
    · have : (x.eval env).toNat ≠ (y.eval env).toNat := fun e => h' (BitVec.eq_of_toNat_eq e)
      simp [h, h']
      omega

/-- `log_d - start`, from their ghosts. -/
theorem sub21_eval [Kraken.Labels] {env : Env} {N s : Nat} (h21 : (env.vars 21).toNat = N)
    (h2 : (env.vars 2).toNat = s) (hs : s ≤ N) :
    ((Sym.bin .sub .W64 (.var 21) (.var 2)).eval env).toNat = N - s := by
  show (BinOp.apply .sub .W64 (env.vars 21) (env.vars 2)).toNat = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub]
  omega

/-- The quotient of a constant by `num_ntts`, below `2^32`. -/
theorem udiv_num {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 32) (hx : x.toNat < 2 ^ 32) :
    udivW .W32 (BitVec.ofNat 64 n) x = BitVec.ofNat 64 (n / x.toNat) := by
  have e : BitVec.ofNat 64 x.toNat = x := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have := (ProverAsm.Commit.X64.Keep.udiv32_nat hn hx).1
  rwa [e] at this

/-- `num_ntts` nonzero and at most `2^18` (a branch's condition): its low half nonzero. -/
theorem num_low32 {x : BitVec 64} (h0 : 0 < x.toNat) (h : x.toNat ≤ 262144) : low .W32 x ≠ 0 :=
  low32_of_lt (fun h' => by rw [h'] at h0; exact absurd h0 (by decide)) (by omega)

/-! ## The facts at `c106` -/

/-- **At `.L…_22`** (`c106`): the facts at `c66`, and the deep pass's layers (ghost `22`) `planDeep`. -/
def Call.P106 [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  c.P66 g d ∧ (g 22).toNat = planDeep c.a.N c.a.numNtts c.a.start

/-- `num_ntts` is nonzero: a row has at least the message's lanes. -/
theorem Pre.num_pos [Kraken.Labels] {c : Call} (h : Pre c) : 0 < c.a.numNtts := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnl0, hnlN, -⟩ := h.pre
  exact Nat.lt_of_lt_of_le hnl0 hnlN

section
variable [Host] {k : Nat} {c : Call}

/-- **The table's dimension at `c66`** (region `2`, the table's 48 bytes at RSI): the word at `40`, its `Vec`'s length,
is `N`, as at the entry. -/
theorem Pre.tbl_N (h : Pre c) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c66 P g st) :
    ((c66.envAt k g st.data).load 2 40 8).toNat = c.a.N := by
  have hb2 : (c66.envAt k g st.data).regions[2]? = some (reg c.m0 .rsi, 48) :=
    (regions_at (A := c66) (r := 2) (j := Reg64.rsi.idx) (n := 48) rfl).trans
      (congrArg (fun x => some (x, 48)) (hA.fixed.regs .rsi))
  obtain ⟨_, _, hntt, -⟩ := h.args
  obtain ⟨_, -, -, hlen, -⟩ := hntt.2.1
  have hw : UsizeAt c.m0.dmem (reg c.m0 .rsi + BitVec.ofNat 64 40) c.a.N := by
    unfold ProverAsm.Statement.Commit.off at hlen
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at hlen
  obtain ⟨hall, hpw⟩ := h.entry_facts
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.Pairwise.nil, and_true] at hpw hall
  obtain ⟨⟨-, aFR, -⟩, -⟩ := hpw
  obtain ⟨-, -, ⟨hnR, -⟩, -⟩ := hall
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hsame : ∀ j < 8, st.data.dmem.get? (reg c.m0 .rsi + BitVec.ofNat 64 40 + BitVec.ofNat 64 j) =
      c.m0.dmem.get? (reg c.m0 .rsi + BitVec.ofNat 64 40 + BitVec.ofNat 64 j) := by
    intro j hj
    have e : reg c.m0 .rsi + BitVec.ofNat 64 40 + BitVec.ofNat 64 j = reg c.m0 .rsi + BitVec.ofNat 64 (40 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    have hq : (reg c.m0 .rsi + BitVec.ofNat 64 (40 + j)).toNat = (reg c.m0 .rsi).toNat + (40 + j) :=
      toNat_add_ofNat _ _ (by unfold NoWrap at hnR; omega)
    refine hA.frame _ fun hx => ?_
    rcases hx with ⟨q, hq', b, sz, hb, h1, h2⟩ | hx | hx | hx
    · have hq2 : q ∈ [((0, 0, 624) : Nat × Nat × Nat)] := hq'
      obtain rfl := List.mem_singleton.mp hq2
      have hb' : some (g 17, fsz + 8) = some (b, sz) :=
        (regions_at (k := k) (A := c66) (g := g) (d := st.data) (r := 0) rfl).symm.trans hb
      cases hb'
      unfold Apart at aFR
      simp only at h1 h2
      rw [h17, hq] at h1 h2
      simp only [fsz] at aFR h1 h2
      omega
    · exact False.elim hx
    · refine hx ⟨(reg c.m0 .rsi, 48), ?_, ProverAsm.Commit.X64.inRange_add _ (show 40 + j < 48 by omega)⟩
      unfold Call.regs
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · unfold Unm at hx
      have := ProverAsm.Bus.X64.bytes_of_usizeAt hw j hj
      rw [e, Option.isNone_iff_eq_none.mp hx] at this
      cases this
  rw [ProverAsm.Bus.X64.Coarsen.load_usize hb2 (ProverAsm.Bus.X64.UsizeAt.of_eq hw hsame), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hw.1]

/-- **The edge into `c106`** from a leaf of the plan's walks, `v` the value of `deep`. -/
theorem Pre.e106 (h : Pre c) {g : Nat → BitVec 64} {st s : MachineState} {S : SState} {v : Sym}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c66 c.P66 g st)
    (hm : Match (c66.envAt k g st.data) S s.data) (hpc : s.pc = Host.addrOf (k + c106.i))
    (hok : edgeOk2 (σ106 S) c66 c106 7 S limF = true) (hσ : σ106 S = [(22, v)])
    (hv : (v.eval (c66.envAt k g st.data)).toNat = planDeep c.a.N c.a.numNtts c.a.start) :
    ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c106 c.P106 g' s := by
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
  -- the edge's ghosts are `c66`'s, but `22`
  let E := c66.envAt k g st.data
  have e17 : gOf (σ106 S) E 17 = g 17 := (congrArg (fun σ => gOf σ E 17) hσ).trans rfl
  have e19 : gOf (σ106 S) E 19 = g 19 := (congrArg (fun σ => gOf σ E 19) hσ).trans rfl
  have e20 : gOf (σ106 S) E 20 = g 20 := (congrArg (fun σ => gOf σ E 20) hσ).trans rfl
  have e21 : gOf (σ106 S) E 21 = g 21 := (congrArg (fun σ => gOf σ E 21) hσ).trans rfl
  have e22 : gOf (σ106 S) E 22 = v.eval E := (congrArg (fun σ => gOf σ E 22) hσ).trans rfl
  have e29 : gOf (σ106 S) E 29 = g 29 := (congrArg (fun σ => gOf σ E 29) hσ).trans rfl
  refine ⟨_, hA.next hm hpc hok (fresh2_none (Nat.le_of_eq (show c106.rs.length = 7 from rfl))) ?al
    (fun q hq => by simp [c106, base] at hq) ?cov ?P⟩
  case al =>
    -- the stack argument's alias, as at `c66`
    intro x hx
    simp only [c106, base, stkA, List.mem_singleton] at hx
    subst hx
    have hal : E.base 0 + BitVec.ofInt 64 632 = E.base 6 + BitVec.ofInt 64 0 := hA.m.aliases (.ptr 0 632) 6 0 rfl
    have a0 : E.base 0 = g 17 := Env.base_eq (regions_at (A := c66) (r := 0) (j := 17) (n := fsz + 8) rfl)
    have a6 : E.base 6 = g 19 := Env.base_eq (regions_at (A := c66) (r := 6) (j := 19) (n := 8) rfl)
    have b0 : (c106.envAt k (gOf (σ106 S) E) s.data).base 0 = g 17 :=
      (Env.base_eq (regions_at (A := c106) (r := 0) (j := 17) (n := fsz + 8) rfl)).trans e17
    have b6 : (c106.envAt k (gOf (σ106 S) E) s.data).base 6 = g 19 :=
      (Env.base_eq (regions_at (A := c106) (r := 6) (j := 19) (n := 8) rfl)).trans e19
    show (c106.envAt k (gOf (σ106 S) E) s.data).base 0 + BitVec.ofInt 64 632 =
      (c106.envAt k (gOf (σ106 S) E) s.data).base 6 + BitVec.ofInt 64 0
    rw [b0, b6]
    rwa [a0, a6] at hal
  case cov =>
    -- the walk writes the frame below the return address, which is dirty at both cuts
    rintro a (⟨x, hx, b, sz, hb, h1, h2⟩ | hF)
    · have hx' : x ∈ [((0, 0, 624) : Nat × Nat × Nat), (0, 0, 624)] := hx
      obtain rfl : x = (0, 0, 624) := by simpa using hx'
      have hb' : some (g 17, fsz + 8) = some (b, sz) :=
        (regions_at (k := k) (A := c66) (g := g) (d := st.data) (r := 0) rfl).symm.trans hb
      cases hb'
      refine .inl ⟨(0, 0, 624), List.mem_singleton_self _, g 17, fsz + 8, ?_, h1, h2⟩
      exact (regions_at (A := c106) (r := 0) (j := 17) (n := fsz + 8) rfl).trans
        (congrArg (fun x => some (x, fsz + 8)) e17)
    · exact False.elim hF
  case P =>
    obtain ⟨p1, p2, p3, p4, p5⟩ := hA.p
    refine ⟨⟨hm.df.trans p1, fun a ha => ?_, (congrArg BitVec.toNat e20).trans p3,
      (congrArg BitVec.toNat e21).trans p4, (congrArg BitVec.toNat e29).trans p5⟩, (congrArg BitVec.toNat e22).trans hv⟩
    refine (hm.sameOutside_within hA.wf hw a fun ⟨x, hx, b, sz, hb, h1, h2⟩ => ha ?_).trans (p2 a ha)
    simp only [limF, List.mem_singleton] at hx
    subst hx
    have hb' : some (g 17, fsz + 8) = some (b, sz) :=
      (regions_at (k := k) (A := c66) (g := g) (d := st.data) (r := 0) rfl).symm.trans hb
    cases hb'
    rw [h17, hfr] at h1 h2
    rw [inRange_iff (by rw [hfr]; omega), hfr]
    simp only at h1 h2
    omega

/-! ## `c66` to `c106` -/

/-- `c66`'s ghosts with the divisions' results: `2^18` (82) and `2^17` (97) by `num_ntts`. -/
def g66 (g : Nat → BitVec 64) : Nat → BitVec 64 :=
  setG (setG (setG (setG g 44 (udivW .W32 (BitVec.ofNat 64 262144) (g 29))) 45
    (umodW .W32 (BitVec.ofNat 64 262144) (g 29))) 48 (udivW .W32 (BitVec.ofNat 64 131072) (g 29))) 49
    (umodW .W32 (BitVec.ofNat 64 131072) (g 29))

omit [Host] in
/-- A ghost below `44` of `g66`. -/
theorem g66_low {g : Nat → BitVec 64} {j : Nat} (hj : j < 44) : g66 g j = g j := by
  simp only [g66]
  rw [setG_ne (by omega), setG_ne (by omega), setG_ne (by omega), setG_ne (by omega)]

/-- **A ghost from `44` on set** at `c66`: the facts name none of them. -/
theorem Call.upd66 {g : Nat → BitVec 64} {st : MachineState} {j : Nat} {x : BitVec 64}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c66 c.P66 g st) (hj : 44 ≤ j) (hS : stFree (some j) c66.S = true) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) c66 c.P66 (setG g j x) st := by
  have hrs : ∀ p ∈ c66.rs, p.1 < 20 := by decide
  obtain ⟨p1, p2, p3, p4, p5⟩ := hA.p
  refine At2.update hA (by omega) (fun p hp => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hrs p hp) (by omega))) hS
    (fun _ => Iff.rfl) ⟨p1, p2, ?_, ?_, ?_⟩
  · rw [setG_ne (by omega)]; exact p3
  · rw [setG_ne (by omega)]; exact p4
  · rw [setG_ne (by omega)]; exact p5

/-- **From `c66` to `c106`**: the machine reaches directive 106 with the facts `Call.P106`. The three stops of the walk
(1544, 1549, 1911) are refuted, so no stop is on the way. -/
theorem Pre.s66 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c66 c.P66 g st) :
    Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c106 c.P106 g' s) st := by
  obtain ⟨f44, f45, f48, f49⟩ := plan_free
  have hA1 : At2 k c.m0 fsz c.Out (fun _ _ => False) c66 c.P66 (g66 g) st :=
    Call.upd66 (Call.upd66 (Call.upd66 (Call.upd66 hA (by decide) f44) (by decide) f45) (by decide) f48) (by decide) f49
  have hn0 := hp.num_pos
  obtain ⟨_, _, -, -, -, hrcx, hsN, -⟩ := hp.args
  let E := c66.envAt k (g66 g) st.data
  have e29 : (c66.envAt k (g66 g) st.data).vars 29 = g 29 := g66_low (g := g) (j := 29) (by decide)
  have hn29 : (g 29).toNat = c.a.numNtts := hA.p.2.2.2.2
  have h21 : ((c66.envAt k (g66 g) st.data).vars 21).toNat = c.a.N := hA1.p.2.2.2.1
  have h2 : ((c66.envAt k (g66 g) st.data).vars 2).toNat = c.a.start :=
    (congrArg BitVec.toNat (hA1.fixed.regs .rcx)).trans hrcx
  have hsub := sub21_eval h21 h2 hsN
  obtain ⟨rax6, rdx6, rsi6, rax83, rdx83, rsi83⟩ := w66_regs
  obtain ⟨σ3, σ4, σ83a, σ83b, σ98⟩ := σ106_vals
  have go : ∀ {S : SState} {s : MachineState} {v : Sym}, Match E S s.data → s.pc = Host.addrOf (k + c106.i) →
      edgeOk2 (σ106 S) c66 c106 7 S limF = true → σ106 S = [(22, v)] →
      (v.eval E).toNat = planDeep c.a.N c.a.numNtts c.a.start →
      Eventually (step1 Host.exe) (fun s => ∃ g', At2 k c.m0 fsz c.Out (fun _ _ => False) c106 c.P106 g' s) s :=
    fun hm hpc hok hσ hv => .done _ (hp.e106 hA1 hm hpc hok hσ hv)
  -- `num_ntts` above the L2 budget
  have hl2 : 2 ^ 17 < c.a.numNtts → ¬ c.a.N - c.a.start ≤ planFit (2 ^ 18) c.a.numNtts →
      planDeep c.a.N c.a.numNtts c.a.start = 1 := fun h hn => by
    unfold planDeep
    rw [ite_eq_right hn, planFit_of_lt h]
  refine At2.walk (cuts := cuts) (jt := jt) hk hA1 w66
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_, fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- 1544, `assert_eq!(log_d, self.log_domain_size())`: the table's dimension is `N`, so no run
    obtain ⟨h0, -⟩ := hc
    change SBool.eval E (.not (.cmp .eq .W64 (.var 21) (.load 2 40 8))) = true at h0
    simp only [SBool.eval, Sym.eval, cmp_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    exact (h0 (BitVec.eq_of_toNat_eq (by rw [h21, hp.tbl_N hA1]))).elim
  · -- 1549, `assert!(start <= log_d)`: no run
    obtain ⟨h0, -⟩ := hc
    change SBool.eval E (.cmp .ult .W64 (.var 21) (.var 2)) = true at h0
    simp only [SBool.eval, Sym.eval, cmp_ult, decide_eq_true_eq] at h0
    rw [h21, h2] at h0
    omega
  · -- 1911, the division by `num_ntts`, which is nonzero: no run
    obtain ⟨h0, -⟩ := hc
    change SBool.eval E (.cmp .eq .W64 (.bin .and .W64 (.var 29) (.var 29)) (.lit 0)) = true at h0
    simp only [SBool.eval, Sym.eval, cmp_eq, decide_eq_true_eq] at h0
    rw [ProverAsm.Commit.X64.Absorb.and_self_apply] at h0
    have := congrArg BitVec.toNat h0
    rw [e29, hn29] at this
    simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
    omega
  · -- `log_d - start ≤ 1`, `num_ntts > 2^18`: `deep = 1`
    obtain ⟨h0, h1, -⟩ := hc
    dsimp only at h0 h1
    rw [le_eval, decide_eq_true_eq, hsub] at h0
    rw [gt_eval, decide_eq_true_eq] at h1
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0 h1
    rw [e29, hn29] at h1
    refine go hm hpc w66_3 σ3 ?_
    show (BitVec.ofNat 64 1).toNat = _
    unfold planDeep
    rw [planFit_of_lt (show 2 ^ 18 < c.a.numNtts by omega), ite_eq_left (by omega)]
    rfl
  · -- `num_ntts > 2^17`, `log_d - start > 1`: `deep = 1`
    obtain ⟨h0, h1, h2', -⟩ := hc
    dsimp only at h0 h1 h2'
    rw [gt_eval, decide_eq_true_eq] at h0 h2'
    rw [le_eval, decide_eq_false_iff_not, hsub] at h1
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0 h1 h2'
    rw [e29, hn29] at h0 h2'
    exact go hm hpc w66_4 σ4 (by
      rw [hl2 (by omega) (by rw [planFit_of_lt (show 2 ^ 18 < c.a.numNtts by omega)]; omega)]
      rfl)
  · -- 97 under `num_ntts ≤ 2^17` and `num_ntts > 2^18`: no run, so none of `w98a`
    obtain ⟨h0, -, h2', -⟩ := hc
    dsimp only at h0 h2'
    rw [gt_eval, decide_eq_false_iff_not] at h0
    rw [gt_eval, decide_eq_true_eq] at h2'
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0 h2'
    omega
  · -- 82, `num_ntts ≤ 2^18`
    obtain ⟨h0, -⟩ := hc
    dsimp only at h0
    rw [gt_eval, decide_eq_false_iff_not] at h0
    simp only [Sym.eval, BitVec.toNat_ofNat] at h0
    rw [e29] at h0
    have hle : (g 29).toNat ≤ 262144 := by omega
    obtain ⟨d, pc⟩ := s
    change pc = Host.addrOf (k + 82) at hpc
    subst hpc
    have hrax : d.regs.get64 .rax = BitVec.ofNat 64 262144 := hm.regs .rax _ rax6
    have hrsi : d.regs.get64 .rsi = g 29 := (hm.regs .rsi _ rsi6).trans e29
    have v44 : (c66.envAt k (g66 g) st.data).vars 44 = udivW .W32 (BitVec.ofNat 64 262144) (g 29) := by
      show g66 g 44 = _
      simp only [g66]
      rw [setG_ne (by decide), setG_ne (by decide), setG_ne (by decide), setG_eq]
    have v45 : (c66.envAt k (g66 g) st.data).vars 45 = umodW .W32 (BitVec.ofNat 64 262144) (g 29) := by
      show g66 g 45 = _
      simp only [g66]
      rw [setG_ne (by decide), setG_ne (by decide), setG_eq]
    have v48 : (c66.envAt k (g66 g) st.data).vars 48 = udivW .W32 (BitVec.ofNat 64 131072) (g 29) := by
      show g66 g 48 = _
      simp only [g66]; rw [setG_ne (by decide), setG_eq]
    have v49 : (c66.envAt k (g66 g) st.data).vars 49 = umodW .W32 (BitVec.ofNat 64 131072) (g 29) := by
      show g66 g 49 = _
      simp only [g66]; rw [setG_eq]
    -- the L3 budget's layers
    have hf3 : ((fitS (.var 44) (.var 15)).eval E).toNat = planFit (2 ^ 18) c.a.numNtts := by
      have hq : (Sym.var 44).eval E = BitVec.ofNat 64 (2 ^ 18 / c.a.numNtts) := by
        show (c66.envAt k (g66 g) st.data).vars 44 = BitVec.ofNat 64 (262144 / c.a.numNtts)
        rw [v44, udiv_num (by decide) (by omega), hn29]
      have hlt := planFit_lt (w := 2 ^ 18) (rw := c.a.numNtts) (Nat.le_refl _)
      rw [fit_eval' hq (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine Eventually.bind (step_div (Or.inl rfl) (i := 44) (j := 45) (placed_infix hk code_divP.1) hm
      (by rw [hm.regs .rdx _ rdx6]; rfl) (by rw [hrsi]; exact num_low32 (by omega) hle)
      (by rw [hrax, hrsi]; exact v44) (by rw [hrax, hrsi]; exact v45)) fun _ ⟨hps, hms⟩ => ?_
    refine walk_then hk w83 hA1.wf ⟨trivial, trivial, trivial, trivial⟩ (by rw [hps]) hms
      ⟨fun _ ⟨hm', hc', hpc'⟩ => ?_, fun _ ⟨hm', hc', hpc'⟩ => ?_, fun s' ⟨hm', hc', hpc'⟩ => ?_, trivial⟩
    · -- `log_d - start` within the L3 budget's layers, which are `deep`
      obtain ⟨h0', -⟩ := hc'
      dsimp only at h0'
      rw [le_eval, decide_eq_true_eq, hsub] at h0'
      change _ ≤ ((fitS (.var 44) (.var 15)).eval _).toNat at h0'
      rw [hf3] at h0'
      exact go hm' hpc' w83_0 σ83a (by rw [hf3]; unfold planDeep; rw [ite_eq_left h0'])
    · -- `num_ntts > 2^17`: `deep = 1`
      obtain ⟨h0', h1', -⟩ := hc'
      dsimp only at h0' h1'
      rw [gt_eval, decide_eq_true_eq] at h0'
      rw [le_eval, decide_eq_false_iff_not, hsub] at h1'
      change ¬ _ ≤ ((fitS (.var 44) (.var 15)).eval _).toNat at h1'
      rw [hf3] at h1'
      simp only [Sym.eval, BitVec.toNat_ofNat] at h0'
      rw [e29, hn29] at h0'
      exact go hm' hpc' w83_1 σ83b (by rw [hl2 (by omega) h1']; rfl)
    · -- 97: `num_ntts ≤ 2^17`, `log_d - start` above the L3 budget's layers: `deep` the L2 budget's
      obtain ⟨-, h1', -⟩ := hc'
      dsimp only at h1'
      rw [le_eval, decide_eq_false_iff_not, hsub] at h1'
      change ¬ _ ≤ ((fitS (.var 44) (.var 15)).eval _).toNat at h1'
      rw [hf3] at h1'
      have hf2 : ((fitS (.var 48) (fitS (.var 44) (.var 15))).eval E).toNat = planFit (2 ^ 17) c.a.numNtts := by
        have hq : (Sym.var 48).eval E = BitVec.ofNat 64 (2 ^ 17 / c.a.numNtts) := by
          show (c66.envAt k (g66 g) st.data).vars 48 = BitVec.ofNat 64 (131072 / c.a.numNtts)
          rw [v48, udiv_num (by decide) (by omega), hn29]
        have hlt := planFit_lt (w := 2 ^ 17) (rw := c.a.numNtts) (by decide)
        rw [fit_eval' hq (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨d', pc'⟩ := s'
      change pc' = Host.addrOf (k + 97) at hpc'
      subst hpc'
      have hrax' : d'.regs.get64 .rax = BitVec.ofNat 64 131072 := hm'.regs .rax _ rax83
      have hrsi' : d'.regs.get64 .rsi = g 29 := (hm'.regs .rsi _ rsi83).trans e29
      refine Eventually.bind (step_div (Or.inl rfl) (i := 48) (j := 49) (placed_infix hk code_divP.2) hm'
        (by rw [hm'.regs .rdx _ rdx83]; rfl) (by rw [hrsi']; exact num_low32 (by omega) hle)
        (by rw [hrax', hrsi']; exact v48) (by rw [hrax', hrsi']; exact v49)) fun _ ⟨hps', hms'⟩ => ?_
      exact walk_then hk w98b hA1.wf ⟨trivial, trivial⟩ (by rw [hps']) hms'
        ⟨fun _ ⟨hm'', _, hpc''⟩ => go hm'' hpc'' w98b_0 σ98 (by
          rw [hf2]
          unfold planDeep
          rw [ite_eq_right h1']), trivial⟩

end

end

#guard_axioms Pre.tbl_N
#guard_axioms Pre.e106
#guard_axioms Pre.s66

end ProverX64V3Clmul.Ntt.Transform
