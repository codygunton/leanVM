module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Stops
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Cmp
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Div
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.TabCell
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Div

/-!
# `segments::run`'s part a2 (x86-64): the bounds

`(0..=segs).map(|c| 5 + c (n - 6) / segs)` in a new block (`bd`), from 1451 after iteration 5's check to 1707:

- `fe_alloc`: `__rust_alloc` of `8 (segs + 1)` bytes; the capacity's panic is refuted; `ba_step`: the run stops
  without a block;
- `bl_loop`: two bounds a turn (`bl_turn`); `bz_end`, `be_end`: the last ones, `segs` odd or even.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.Ends (cT_eval)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (eq64 ult64)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (cond_nz)

@[expose] public section

/-- **Bound `i`** of `s` segments over `n` iterations. -/
def bd (n s i : Nat) : Nat := 5 + i * (n - 6) / s

/-- **The numbers of the bounds**: the segment count `s`, `n` and `n - 6` in the ghosts 201 to 203, small enough. -/
structure BdN [Host] (X : Px a2Fx) (s n : Nat) : Prop where
  segs : X.g0 201 = BitVec.ofNat 64 s
  cnt : X.g0 202 = BitVec.ofNat 64 n
  six : X.g0 203 = BitVec.ofNat 64 (n - 6)
  two : 2 ≤ s
  le : 8 * s ≤ n - 6
  n32 : n < 2 ^ 32

/-- At the loop (1621): `c` bounds stored in the block `b`. -/
def BlQ (b : BitVec 64) (n s c : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Fill b (bd n s) c d ∧ g 280 = b ∧ g 282 = BitVec.ofNat 64 c ∧ g 281 = BitVec.ofNat 64 (c * (n - 6)) ∧
    g 287 = b + BitVec.ofNat 64 (8 * c)

/-- At the last bounds (1657), `c` stored. -/
def BzQ (b : BitVec 64) (n s c : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Fill b (bd n s) c d ∧ g 280 = b ∧ g 282 = BitVec.ofNat 64 c ∧ g 288 = b + BitVec.ofNat 64 (8 * c) ∧
    g 315 = b + BitVec.ofNat 64 (8 * s)

/-- **All the bounds** (1707): the index `s - 1`, the last bound 289. -/
def BwQ (b : BitVec 64) (n s : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Fill b (bd n s) (s + 1) d ∧ g 280 = b ∧ g 282 = BitVec.ofNat 64 (s - 1) ∧ g 289 = BitVec.ofNat 64 (n - 1) ∧ g 290 = b

/-- `5 + ` the quotient `i`. -/
def b5 (i : Nat) : Sym := .bin .add .W64 (.lit 5) (.var i)

/-- The end of the pairs, `segs` rounded down to even, against the index. -/
def endS : SBool := .cmp .eq .W64 (.bin .and .W64 (.lit 2305843009213693950) (.var 201)) (.bin .add .W64 (.lit 2) (.var 282))

end

public section

/-! ## The numbers -/

section

variable {E : Env} {s n c : Nat}

/-- The capacity's test, its two overflows false. -/
theorem fe_cap [Host] {E : Env} {p q : SBool} (hp : p.eval E = false) (hq : q.eval E = false) :
    (SBool.not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800) (.ite p (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.lit 2305843009213693951) (.ite q (.lit 1) (.lit 0)))) (.lit 0))).eval E = false := by
  simp only [SBool.eval, Sym.eval, hp, hq]
  decide +kernel

/-- The bytes asked. -/
theorem fe_size [Host] {E : Env} (h : E.vars 201 = BitVec.ofNat 64 s) :
    (Sym.bin .add .W64 (.bin .mul .W64 (.var 201) (.lit 8)) (.lit 8)).eval E = BitVec.ofNat 64 (8 * (s + 1)) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.vars 201) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 8) = _
  rw [mul8_of h, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
  rfl

/-- `segs` rounded down to even. -/
theorem even_eval [Host] {E : Env} (h : E.vars 201 = BitVec.ofNat 64 s) (hs : s < 2 ^ 59) :
    (Sym.bin .and .W64 (.lit 2305843009213693950) (.var 201)).eval E = BitVec.ofNat 64 (2 * (s / 2)) := by
  show BinOp.apply .and .W64 (BitVec.ofNat 64 2305843009213693950) (E.vars 201) = _
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (2 : Nat) ^ Width.W64.bits =
      2 ^ 64 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  have e : (2305843009213693950 : Nat) = 2 ^ 1 * (2 ^ 60 - 1) := by norm_num
  have e2 : 2 * (s / 2) = 2 ^ 1 * (s / 2 ^ 1) := by norm_num
  rw [Nat.testBit_and, e, e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h1 : 1 ≤ i
  · rw [Nat.sub_add_cancel h1]
    by_cases h2 : i - 1 < 60
    · simp [h1, h2]
    · have h3 : s.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide)
        (by omega)))
      simp [h3]
  · simp [h1]

/-- The end's test. -/
theorem end_cond [Host] {E : Env} {x : Bool} (h : E.vars 201 = BitVec.ofNat 64 s) (hs : s < 2 ^ 59)
    (h282 : E.vars 282 = BitVec.ofNat 64 c) (hc : c < 2 ^ 60) (hx : endS.eval E = x) : 2 * (s / 2) = c + 2 ↔ x = true := by
  have e : endS.eval E = decide (2 * (s / 2) = c + 2) := by
    show CmpOp.apply .eq .W64 ((Sym.bin .and .W64 (.lit 2305843009213693950) (.var 201)).eval E)
      (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (E.vars 282)) = _
    rw [even_eval h hs, h282, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, eq64 (by omega) (by omega), Nat.add_comm]
  rw [← hx, e, decide_eq_true_eq]

/-- A quotient plus 5 is a bound. -/
theorem b5_eval [Host] {E : Env} {i x : Nat} (h : E.vars i = BitVec.ofNat 64 (c * (n - 6) / s))
    (hx : c * (n - 6) < 2 ^ 63) (e : x = bd n s c) : ((b5 i).eval E).toNat = x := by
  show (BinOp.apply .add .W64 (BitVec.ofNat 64 5) (E.vars i)).toNat = x
  have hd : c * (n - 6) / s ≤ c * (n - 6) := Nat.div_le_self _ _
  rw [h, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, BitVec.toNat_ofNat, e, bd, Nat.mod_eq_of_lt (by omega)]

end

variable [Host] {X : Px a2Fx} {g : Nat → BitVec 64} {st st' : MachineState} {b : BitVec 64} {s n c : Nat}
  {R : MachineState → Prop} {nb : List Region}

/-- The segment count is small. -/
theorem BdN.lt (B : BdN X s n) : s < 2 ^ 59 := by
  have := B.le
  have := B.n32
  omega

theorem BdN.n6 (B : BdN X s n) : 6 ≤ n := by
  have := B.le
  have := B.two
  omega

/-- No dividend overflows. -/
theorem BdN.prod (B : BdN X s n) : s * (n - 6) + 2 * n < 2 ^ 63 := by
  have h1 := B.le
  have h2 := B.n32
  have h : s * (n - 6) ≤ 2 ^ 29 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
  have e : (2 : Nat) ^ 29 * 2 ^ 32 = 2 ^ 61 := by norm_num
  omega

/-! ## The block -/

omit [Host] in
/-- `ok_Fe` with the return address `1471`, and the call's registers. -/
theorem ok_Fe_1471 : callOk2 [] [(.rax, 280)] [] (fe.withRet 1471) ba 13 wFe.S2 [(0, 0, 2400)] [] [] = true ∧
    ((fe.withRet 1471).dirty ++ [(0, 0, 2400)] ++ []).all (covered [] (exOf [(.rax, 280)] []) (fe.withRet 1471) ba) = true ∧
    wFe.S2.reg .rsp = some (.ptr 0 0) ∧
    wFe.S2.reg .rdi = some (.bin .add .W64 (.bin .mul .W64 (.var 201) (.lit 8)) (.lit 8)) ∧
    wFe.S2.reg .rsi = some (.lit 8) := by
  decide +kernel

omit [Host] in
theorem free_Fe : stFree none fe.S = true := by
  decide +kernel

omit [Host] in
theorem free_Ba : stFree none ba.S = true := by
  decide +kernel

/-- **The bounds' block asked** (1451 to 1471), after iteration 5's check. -/
theorem fe_alloc (hX : X.Ok) (hal : RustAllocSpec X.c.rt (X.c.S + walkFrame)) (B : BdN X s n)
    (hk : X.g0 220 = BitVec.ofNat 64 5) (hA : X.At fe [] (fun _ _ ↦ True) g st)
    (kB : ∀ nb g' st', X.At ba nb (fun g _ ↦ Got (g 280) (8 * (s + 1)) nb) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hA' := At2.withRet hA free_Fe 1471
  have hgs := hA.p.1
  have hlt := B.lt
  have h201 : ((fe.withRet 1471).envAt X.c.k g st.data).vars 201 = BitVec.ofNat 64 s := (hgs 201 rfl).trans B.segs
  have h220 : ((fe.withRet 1471).envAt X.c.k g st.data).vars 220 = BitVec.ofNat 64 5 := (hgs 220 rfl).trans hk
  have hsz := fe_size h201
  have hk6 : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.var 220) (.lit 1)) (.lit 6))).eval
      ((fe.withRet 1471).envAt X.c.k g st.data) = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (((fe.withRet 1471).envAt X.c.k g st.data).vars 220)
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 6)) = false
    rw [h220]
    decide +kernel
  have hcap := fe_cap (E := (fe.withRet 1471).envAt X.c.k g st.data)
    (p := .and (.not (.cmp .ult .W64 (.bin .add .W64 (.bin .mul .W64 (.var 201) (.lit 8)) (.lit 8)) (.lit
        9223372036854775800)))
      (.not (.cmp .eq .W64 (.bin .add .W64 (.bin .mul .W64 (.var 201) (.lit 8)) (.lit 8)) (.lit 9223372036854775800))))
    (q := .cmp .eq .W64 (.var 201) (.lit 2305843009213693951)) (by
      show ((!CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 9223372036854775800)) && _) = false
      rw [hsz, ult64 (by omega) (by norm_num), decide_eq_true (by omega)]
      rfl) (by
      show CmpOp.apply .eq .W64 _ (BitVec.ofNat 64 2305843009213693951) = false
      rw [show (Sym.var 201).eval _ = _ from h201, eq64 (by omega) (by norm_num), decide_eq_false (by omega)])
  refine At2.walkRetB hX.placed hA free_Fe wFe 1471 ⟨fun _ ↦ trivial, fun hc ↦ absurd (hc.1.symm.trans hcap) (by decide),
    fun _ ↦ rfl, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hk6) (by decide),
      fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hcap) (by decide), fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hrdi : (reg st1.data .rdi).toNat = 8 * (s + 1) := by
    rw [show reg st1.data .rdi = _ from hm.regs _ _ ok_Fe_1471.2.2.2.1, hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrsi : (reg st1.data .rsi).toNat = 8 := by
    rw [show reg st1.data .rsi = _ from hm.regs _ _ ok_Fe_1471.2.2.2.2]
    rfl
  refine (Px.alloc (B := ba) hX hA' (ws0 := []) rfl (fun q hq ↦ absurd hq List.not_mem_nil) rfl rfl (bd := []) rfl
    (fun q hq ↦ absurd hq List.not_mem_nil) hm ok_Fe_1471.2.2.1 hpc free_nil (by decide) ok_Fe_1471.1 ok_Fe_1471.2.1
        (by decide)
    (n := 8 * (s + 1)) (al := fun p ↦ p.toNat % 8 = 0) (Z := fun _ ↦ True) (fun σ hrt hdf ↦ ?_)
    (Q' := fun nb g _ ↦ Got (g 280) (8 * (s + 1)) nb) fun σ' m2 nb hg _ _ _ _ ej ↦ ej ▸ hg).bind fun st2 ⟨nb, hB⟩ ↦ ?_
  · refine (hal σ st1.data ⟨hrt, by omega, ⟨3, hrsi⟩, hdf⟩).mono fun q h ↦ ?_
    dsimp only at h
    rw [hrdi, hrsi] at h
    exact ⟨h.1, h.2.1, h.2.2.1, trivial, h.2.2.2⟩
  · rw [List.append_nil] at hB
    exact kB nb _ st2 hB

/-- **The loop's window** in the block. -/
theorem bl_win (hX : X.Ok) {σ : RtState} {d : DataMem} (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d)
    (hb : (b, 8 * (s + 1)) ∈ nb) {i m : Nat} (hm : 0 < m) (h : i + m ≤ s + 1) :
    Win X.c d (b + BitVec.ofNat 64 (8 * i)) (8 * m) ∧
      ∀ r ∈ Top.baseRegions X.c, Apart (b + BitVec.ofNat 64 (8 * i)) (8 * m) r.1 r.2 :=
  live_win hX.layout hS.sofar (List.mem_append_left _ hb) (by omega) (by omega)

omit [Host] in
/-- The error's layout alignment. -/
theorem ba_rdi : wBa.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

/-- **The loop's start** (1471): the run stops without a block. -/
theorem ba_step (hX : X.Ok) (hR : ∀ st', AllocAbort st' → R st') (B : BdN X s n)
    (hA : X.At ba nb (fun g _ ↦ Got (g 280) (8 * (s + 1)) nb) g st)
    (kL : ∀ b g' st', X.At bl [(b, 8 * (s + 1))] (BlQ b n s 0) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, -, hg⟩ := hA.p
  have hz : ∀ r, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 280) (.var 280)) (.lit 0)).eval
      ((ba.withRet r).envAt X.c.k g st.data) = decide (g 280 = 0) := fun r ↦ cT_eval _ (.var 280)
  rcases hg with ⟨h0, -, hw⟩ | ⟨h0, rfl⟩
  · exact At2.walkRetB hX.placed hA free_Ba wBa 4923 ⟨fun _ ↦ rfl, fun _ ↦ trivial, trivial⟩
      ⟨fun st' ⟨hm, _, hpc⟩ ↦ .done _ (hR _ (.of_raw hpc.1 (by
          rw [show reg st'.data .rdi = _ from hm.regs .rdi _ ba_rdi]; exact (by decide : BitVec.ofNat 64 8 ≠ 0)) hw)),
        fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans ((hz 4923).trans (decide_eq_true h0))) (by decide), trivial⟩
  · have hz0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 280) (.var 280)) (.lit 0)).eval (ba.envAt X.c.k g st.data) =
      false :=
      (cT_eval _ (.var 280)).trans (decide_eq_false h0)
    refine At2.walkC hX.placed hA free_Ba wBa ⟨fun hc ↦ absurd (hc.1.symm.trans hz0) (by decide), fun _ ↦ trivial, trivial⟩
      ⟨fun st' ⟨_, hc, _⟩ ↦ absurd (hc.1.symm.trans hz0) (by decide), fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have h2 := B.two
    have e : gOf σBa1 (ba.envAt X.c.k g st.data) 287 = g 280 + BitVec.ofNat 64 (8 * 0) :=
      ProverX64V3Clmul.Trace.add_apply _ _
    refine kL (g 280) _ st' (Px.next (B := bl) (ws := [(287, 16)]) (ro := []) (bd := []) (ws0 := []) hX hA rfl rfl rfl
        (by decide)
      rfl hm hpc (by decide) ok_Ba.1 ok_Ba.2 (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun σ' hS' _ ↦ ⟨?_, fun q hq ↦ ?_, fun q hq ↦ absurd hq List.not_mem_nil⟩)
      fun _ _ _ _ ↦ ⟨Fill.zero, rfl, rfl, by rw [Nat.zero_mul]; rfl, e⟩)
    · have W := bl_win hX hS' (s := s) (List.mem_singleton_self _) (i := 0) (m := 2) (by decide) (by omega)
      show Wins X.c st'.data.dmem _ [(gOf σBa1 (ba.envAt X.c.k g st.data) 287, 16)]
      rw [e]
      exact Wins.one W.1 fun _ ↦ W.2
    · obtain rfl := List.mem_singleton.mp hq
      rw [Env.base_eq (env := bl.envAt X.c.k (gOf σBa1 (ba.envAt X.c.k g st.data)) st'.data) (r := 13) (n := 16)
        (show (bl.regions _)[13]? = _ from rfl)]
      exact (BitVec.add_zero _).symm

/-! ## The loop -/

omit [Host] in
/-- What a turn stores. -/
theorem bl_store : ∀ T ∈ [wBl32a.S0, wBl32b.S0, wBl64a.S0, wBl64b.S0], ∀ j < 2, ∀ x < 8,
    findWrite 13 (8 * j + x) T.mem = some (b5 (283 + 2 * j), x) := by
  decide +kernel

/-- **Two bounds more** after a turn. -/
theorem bl_fill (B : BdN X s n) (hnb : (b, 8 * (s + 1)) ∈ nb) (hc : c + 2 ≤ s)
    (hA : X.At bl nb (BlQ b n s c) (blG g) st) (h281 : g 281 = BitVec.ofNat 64 (c * (n - 6)))
    (h203 : g 203 = BitVec.ofNat 64 (n - 6)) (h201 : g 201 = BitVec.ofNat 64 s) {T : SState}
    (hT : T ∈ [wBl32a.S0, wBl32b.S0, wBl64a.S0, wBl64b.S0]) (hm : Match (bl.envAt X.c.k (blG g) st.data) T st'.data)
    (hso : SameOutside st.data.dmem st'.data.dmem (InLim (bl.envAt X.c.k (blG g) st.data) [(13, 0, 16)])) :
    Fill b (bd n s) (c + 2) st'.data.dmem := by
  obtain ⟨-, -, ⟨σ, hS⟩, hF, -, -, -, h287⟩ := hA.p
  have hp := B.prod
  have h2 := B.two
  have hc1 : c * (n - 6) + (n - 6) ≤ s * (n - 6) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hs : (g 201).toNat = s := by rw [h201, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := B.lt; omega)]
  have e1 : (g 281).toNat = c * (n - 6) := by rw [h281, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e2 : (BinOp.apply .add .W64 (g 203) (g 281)).toNat = (c + 1) * (n - 6) := by
    rw [h203, h281, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        omega), Nat.succ_mul, Nat.add_comm]
  have hreg : (bl.envAt X.c.k (blG g) st.data).regions[13]? = some (b + BitVec.ofNat 64 (8 * c), 16) := by
    rw [← h287]
    rfl
  refine Fill.leaf (N := s + 1) (n := c) (m := 2) hm hF (hS.sofar.apart.2.2 _ (hS.live hnb)).2.1 (by omega) hreg (by
      decide) hso
    fun j hj ↦ ⟨b5 (283 + 2 * j), bl_store T hT j hj, ?_⟩
  match j, hj with
  | 0, _ => exact b5_eval (c := c) (by
      show blG g 283 = _
      rw [blG, divG_283, hs, e1]) (by omega) rfl
  | 1, _ => exact b5_eval (c := c + 1) (by
      show blG g 285 = _
      rw [blG, divG_285, hs, e2]) (by rw [Nat.succ_mul]; omega) rfl

/-- The ghosts after a turn. -/
theorem bl_gnext {E : Env} (h202 : E.vars 202 = BitVec.ofNat 64 n) (h6 : 6 ≤ n) (h280 : E.vars 280 = b)
    (h282 : E.vars 282 = BitVec.ofNat 64 c) (h281 : E.vars 281 = BitVec.ofNat 64 (c * (n - 6))) :
    gOf σBl32a1 E 282 = BitVec.ofNat 64 (c + 2) ∧ gOf σBl32a1 E 281 = BitVec.ofNat 64 ((c + 2) * (n - 6)) ∧
      gOf σBl32a1 E 287 = b + BitVec.ofNat 64 (8 * (c + 2)) := by
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 2) (E.vars 282) = BitVec.ofNat 64 (c + 2) := by
    rw [h282, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, Nat.add_comm]
  refine ⟨e2, ?_, ?_⟩
  · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551604)
      (BinOp.apply .mul .W64 (E.vars 202) (BitVec.ofNat 64 2))) (E.vars 281) = _
    have hm : BinOp.apply .mul .W64 (E.vars 202) (BitVec.ofNat 64 2) = BitVec.ofNat 64 (n * 2) := by
      rw [h202]
      exact ProverX64V3Clmul.Trace.mul_apply n 2
    rw [hm, h281, ProverX64V3Clmul.Trace.add_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h6
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, show 18446744073709551604 + (6 + m) * 2 + c * (6 + m - 6) =
      (c + 2) * (6 + m - 6) + 2 ^ 64 by rw [Nat.add_sub_cancel_left]; ring, Nat.add_mod_right]
  · show BinOp.apply .add .W64 (E.vars 280) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (E.vars 282))
      (BitVec.ofNat 64 8)) = _
    rw [e2, mul8_of (i := c + 2) rfl, ProverX64V3Clmul.Trace.add_apply, h280]

/-- The ghosts at the pairs' end. -/
theorem bl_gend {E : Env} (h201 : E.vars 201 = BitVec.ofNat 64 s) (h280 : E.vars 280 = b)
    (h282 : E.vars 282 = BitVec.ofNat 64 c) : gOf σBl32a0 E 282 = BitVec.ofNat 64 (c + 2) ∧
      gOf σBl32a0 E 288 = b + BitVec.ofNat 64 (8 * (c + 2)) ∧ gOf σBl32a0 E 315 = b + BitVec.ofNat 64 (8 * s) := by
  have e2 : BinOp.apply .add .W64 (BitVec.ofNat 64 2) (E.vars 282) = BitVec.ofNat 64 (c + 2) := by
    rw [h282, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add, Nat.add_comm]
  refine ⟨e2, ?_, ?_⟩
  · show BinOp.apply .add .W64 (E.vars 280) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 2) (E.vars 282))
      (BitVec.ofNat 64 8)) = _
    rw [e2, mul8_of (i := c + 2) rfl, ProverX64V3Clmul.Trace.add_apply, h280]
  · show BinOp.apply .add .W64 (E.vars 280) (BinOp.apply .mul .W64 (E.vars 201) (BitVec.ofNat 64 8)) = _
    rw [mul8_of h201, ProverX64V3Clmul.Trace.add_apply, h280]

omit [Host] in
/-- What a leaf of a turn gives: its state `T`, and whether the pairs end (`e`). -/
theorem bl_ends {lf : Leaf} (h : lf ∈ blTail) : ∃ (T : SState) (e : Bool) (cs : List (SBool × Bool)),
    lf = ⟨(endS, e) :: cs, T, .at (if e then 1657 else 1621)⟩ ∧ T ∈ [wBl32a.S0, wBl32b.S0, wBl64a.S0, wBl64b.S0] ∧
    (edgeOk2 σBl32a0 bl bz 13 T [(13, 0, 16)] = true ∧ edgeOk2 σBl32a0 bl bzE 13 T [(13, 0, 16)] = true ∧
      edgeOk2 σBl32a1 bl bl 13 T [(13, 0, 16)] = true) := by
  unfold blTail at h
  rw [wBl32a, wBl32b, wBl64a, wBl64b] at h
  simp only [Option.getD_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (((rfl | rfl) | (rfl | rfl)) | (rfl | rfl)) | (rfl | rfl)
  · exact ⟨_, true, _, rfl, by simp, ok_Bl32a.1, ok_Bl32a.2.2.1, ok_Bl32a.2.2.2.2.1⟩
  · exact ⟨_, false, _, rfl, by simp, ok_Bl32a.1, ok_Bl32a.2.2.1, ok_Bl32a.2.2.2.2.1⟩
  · exact ⟨_, true, _, rfl, by simp, ok_Bl32b.1, ok_Bl32b.2.2.1, ok_Bl32b.2.2.2.2.1⟩
  · exact ⟨_, false, _, rfl, by simp, ok_Bl32b.1, ok_Bl32b.2.2.1, ok_Bl32b.2.2.2.2.1⟩
  · exact ⟨_, true, _, rfl, by simp, ok_Bl64a.1, ok_Bl64a.2.2.1, ok_Bl64a.2.2.2.2.1⟩
  · exact ⟨_, false, _, rfl, by simp, ok_Bl64a.1, ok_Bl64a.2.2.1, ok_Bl64a.2.2.2.2.1⟩
  · exact ⟨_, true, _, rfl, by simp, ok_Bl64b.1, ok_Bl64b.2.2.1, ok_Bl64b.2.2.2.2.1⟩
  · exact ⟨_, false, _, rfl, by simp, ok_Bl64b.1, ok_Bl64b.2.2.1, ok_Bl64b.2.2.2.2.1⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
