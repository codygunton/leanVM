module

public import ProverAsm.Layout.X64.Build.Along
public import ProverAsm.Layout.X64.Build.Walks1
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Layout.X64.Build.Named
public import ProverAsm.Commit.X64.Keep.Hold
public import ProverAsm.Commit.X64.Keep.Asserts
public import ProverX64V3Clmul.Mle.EqEval.Facts
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.X64.CallRule
public meta import ProverAsm.Layout.X64.Build.Walks1
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The build fragment's first segment (S1): from its start to `__tls_get_addr`'s return

At `c0` the state is the start `m0` (`P0`). The walk `w0` reaches `panic` (1289), `capacity_overflow` (177), the
dangling buffer `8` (`n = 0`, to `cZ`) or `malloc`'s call (to `cM`); `wM` a null block's `handle_error` (7571) or
`cZ`; `wZ` `__tls_get_addr`'s call (to `cT`, where D1 begins). The facts every cut from `cM` on carries (`PB`): the
direction flag clear, the regions' ghosts as at the start, the edge ghosts (`σ0`) at their values over the start,
`g_powers`' length `n` (ghost 26) below `2^61` (`w0`'s bound on `capacity_overflow`'s branch). With them the runtime
along the fragment and what the start set up (`Along`) and the buffer (ghost 22): `malloc`'s result
(`PM`), then `8` when `n = 0` or a block of `8 n` bytes handed out along the fragment (`PZ`); at `cT` ghost 23 is the
thread's block of thread-local storage `tb` (`PT`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section
variable [Host]

/-- The facts at `c0`: the state is the start. -/
def P0 (m0 : MachineData) (_ : Nat → BitVec 64) (d : MachineData) : Prop := d = m0

/-- The facts every cut of S1 from `cM` on carries, `IN_TASK` at `it`: the direction flag clear; the bases of the
execution, the `Blocks` and `IN_TASK` as at the start; the edge ghosts (24 to 55) at their values over the start
(`σ0`); `n` below `2^61`; the buffer (ghost 22) aligned to a word. -/
def PB (k : Nat) (it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ g 18 = startG it m0 18 ∧ g 19 = startG it m0 19 ∧ g 56 = it ∧
    (∀ j, j = 21 ∨ 24 ≤ j → j < 56 → g j = (sv σ0 j).eval (c0.envAt k (startG it m0) m0)) ∧ (g 26).toNat < 2 ^ 61 ∧
    (g 22).toNat % 8 = 0

/-- The facts at `cM`: `PB`'s; `Along` at some `σ`; `malloc`'s result (ghost 22) null or a block of `8 n` bytes
handed out along the fragment. -/
def PM (rt : Runtime) (S : Nat) (σs : RtState) (k : Nat) (it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB k it m0 g d ∧ ∃ σ, Along rt S σs it m0 σ d ∧
    (g 22 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)

/-- The facts at `cZ`: `PB`'s; `Along` at some `σ`; the buffer (ghost 22) the dangling `8` when `n = 0`, else a
block of `8 n` bytes handed out along the fragment. -/
def PZ (rt : Runtime) (S : Nat) (σs : RtState) (k : Nat) (it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PB k it m0 g d ∧ ∃ σ, Along rt S σs it m0 σ d ∧
    ((g 26 = 0 ∧ g 22 = 8) ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)

/-- The facts at `cT`: `PZ`'s, and ghost 23 the thread's block of thread-local storage `tb`. -/
def PT (rt : Runtime) (S : Nat) (σs : RtState) (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PZ rt S σs k it m0 g d ∧ g 23 = tb

/-- **The call of `malloc` that `cM` is the return of**, kept for a stop's cause: at `c`, a state that is no stop of
`Stp`, `malloc`'s entry with `cM` as the return address; a run from `c` to its return `d`, RSP 8 above. -/
def MallocCall (Stp : MachineState → Prop) (k : Nat) (d : MachineData) : Prop :=
  ∃ c : MachineState, ¬ Stp c ∧ c.pc = Kraken.label! "malloc" ∧ retOf c.data = Host.addrOf (k + 187) ∧
    ProverX64V3Clmul.DispKit.Runs Host.exe c ⟨d, Host.addrOf (k + 187)⟩ ∧ rspOf d = rspOf c.data + 8#64

/-- The facts at `cM` with the call: `PM`'s, ghost 22 in RAX, and `MallocCall`. -/
def PMC (Stp : MachineState → Prop) (rt : Runtime) (S : Nat) (σs : RtState) (k : Nat) (it : BitVec 64)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PM rt S σs k it m0 g d ∧ g 22 = reg d .rax ∧ MallocCall Stp k d

end

/-! ## A `Vec<u64>`'s allocation's conditions

`w0` allocates `g_powers`' buffer of `n` words (`nS`), `split_stack`'s `w339` the stack `q` (`qLenS`): the same
checks on a count `x` of words. -/

/-- `8 x` is above `2^63 - 8`. -/
def ovf8 (x : Sym) : SBool :=
  (SBool.cmp .ult .W64 (.bin .mul .W64 x (.lit 8)) (.lit 9223372036854775800)).not.and
    (SBool.cmp .eq .W64 (.bin .mul .W64 x (.lit 8)) (.lit 9223372036854775800)).not

/-- `x` is above `2^61 - 1`. -/
def ovfN (x : Sym) : SBool :=
  (SBool.cmp .ult .W64 x (.lit 2305843009213693951)).not.and
    (SBool.cmp .eq .W64 x (.lit 2305843009213693951)).not

/-- `capacity_overflow`'s branch: `seta`'s two bytes, or-ed (`orb %al, %cl`), zero, the bytes merged into `u`
and `v`. -/
def ovfC (x u v : Sym) : SBool :=
  .cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 u (.ite (ovf8 x) (.lit 1) (.lit 0)))
    (.bin .merge .W8 v (.ite (ovfN x) (.lit 1) (.lit 0)))) (.lit 0)

/-- The buffer's size `8 x` is zero (`testq`). -/
def zC (x : Sym) : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .mul .W64 x (.lit 8)) (.bin .mul .W64 x (.lit 8))) (.lit 0)

/-- The low byte of a byte merged in (as `Commit.X64.Absorb.low8_merge`, whose module this one does not import). -/
private theorem low8_merge (v y : BitVec 64) : low .W8 (BinOp.apply .merge .W8 v y) = low .W8 y := by
  show BitVec.setWidth 8 (v.replaceLow (y.setWidth 8)) = y.setWidth 8
  generalize BitVec.setWidth 8 y = z
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := z) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [show i < 64 by omega]
  exact h

section
variable [Kraken.Labels] {env : Env}

/-- **`n` is below `2^61`** past `capacity_overflow`'s branch. -/
theorem n_lt {x u v : Sym} (h : (ovfC x u v).eval env = true) : (x.eval env).toNat < 2 ^ 61 := by
  by_contra hx
  have hC : (BitVec.ofNat 64 2305843009213693951).toNat = 2 ^ 61 - 1 := rfl
  have hN : (ovfN x).eval env = true := by
    have hu : (x.eval env).ult (BitVec.ofNat 64 2305843009213693951) = false := by
      simp only [BitVec.ult, decide_eq_false_iff_not, hC]
      omega
    have he : (x.eval env == BitVec.ofNat 64 2305843009213693951) = false := by
      simp only [beq_eq_false_iff_ne]
      intro hh
      rw [hh, hC] at hx
      omega
    simp only [ovfN, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hu, he]
    rfl
  have hor : ∀ x y : BitVec 64, low .W8 (BinOp.apply .or .W8 x y) = low .W8 x ||| low .W8 y :=
    fun _ _ => low_ext _ _
  revert h
  simp only [ovfC, SBool.eval, Sym.eval, CmpOp.apply, hor, low8_merge, hN]
  cases SBool.eval env (ovf8 x) <;> decide

/-- `cmova`'s larger of two. -/
theorem bigger_eval (E : Env) (x y : Sym) :
    ((Sym.ite (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) x y).eval E).toNat = max
    (x.eval E).toNat (y.eval E).toNat := by
  show (if (!CmpOp.apply .ult .W64 (x.eval E) (y.eval E) && !CmpOp.apply .eq .W64 (x.eval E) (y.eval E)) = true then
      x.eval E else y.eval E).toNat = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h1 : (x.eval E).toNat < (y.eval E).toNat
  · simp [h1]
    omega
  · by_cases h2 : x.eval E = y.eval E
    · simp [h2]
    · have : (x.eval E).toNat ≠ (y.eval E).toNat := fun h ↦ h2 (BitVec.eq_of_toNat_eq h)
      simp [h1, h2]
      omega

/-- **`capacity_overflow`'s branch** needs `2^60` words or more. -/
theorem n_ge {x u v : Sym} (h : (ovfC x u v).eval env = false) : 2 ^ 60 ≤ (x.eval env).toNat := by
  by_contra hx
  have hx' : (x.eval env).toNat < 2 ^ 60 := Nat.lt_of_not_le hx
  have hm : (BinOp.apply .mul .W64 (x.eval env) (BitVec.ofNat 64 8)).toNat = 8 * (x.eval env).toNat := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    exact Nat.mul_comm _ _
  have h8 : (ovf8 x).eval env = false := by
    have key : ∀ v : BitVec 64, v.toNat ≤ 9223372036854775800 →
        (!v.ult (BitVec.ofNat 64 9223372036854775800) && !(v == BitVec.ofNat 64 9223372036854775800)) = false := by
      intro v hv
      rcases Nat.lt_or_eq_of_le hv with hv | hv
      · rw [show v.ult (BitVec.ofNat 64 9223372036854775800) = true from decide_eq_true hv]
        rfl
      · rw [show v = BitVec.ofNat 64 9223372036854775800 from BitVec.eq_of_toNat_eq hv]
        decide
    simp only [ovf8, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
    exact key _ (by rw [hm]; omega)
  have hN : (ovfN x).eval env = false := by
    have : (x.eval env).ult (BitVec.ofNat 64 2305843009213693951) = true := by
      refine decide_eq_true ?_
      show (x.eval env).toNat < 2305843009213693951
      omega
    simp only [ovfN, SBool.eval, Sym.eval, CmpOp.apply, low_W64, this]
    rfl
  have hor : ∀ x y : BitVec 64, low .W8 (BinOp.apply .or .W8 x y) = low .W8 x ||| low .W8 y :=
    fun _ _ => low_ext _ _
  revert h
  simp only [ovfC, SBool.eval, Sym.eval, CmpOp.apply, hor, low8_merge, hN, h8]
  decide

omit [Kraken.Labels] in
/-- The buffer's size `8 n`, `n` below `2^61`. -/
theorem size_eq {x : BitVec 64} (hx : x.toNat < 2 ^ 61) :
    (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = 8 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **`n = 0`** on the dangling buffer's branch. -/
theorem n_zero {x : Sym} (h : (zC x).eval env = true) (hb : (x.eval env).toNat < 2 ^ 61) : x.eval env = 0 := by
  have hs := size_eq hb
  simp only [zC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_iff_eq] at h hs
  rw [h] at hs
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat] at hs
  show _ = 0
  omega

/-- **`n > 0`** on `malloc`'s branch. -/
theorem n_pos {x : Sym} (h : (zC x).eval env = false) (hb : (x.eval env).toNat < 2 ^ 61) :
    0 < (x.eval env).toNat := by
  have hs := size_eq hb
  simp only [zC, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_eq_false_iff_ne] at h hs
  rcases Nat.eq_zero_or_pos (x.eval env).toNat with h0 | h0
  · exact absurd (BitVec.eq_of_toNat_eq (by rw [hs, h0]; rfl)) h
  · exact h0

end

/-! ## From the start (`c0`) -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop} [StopOk Stp a]

omit [StopOk Stp a] in
/-- **`g_powers`' length at the start is the model's `span`.** -/
theorem nS_spanCore (h : BuildPreCore cold rt S σs T pool wp cell tb sc proveBuildLoc a m0) {cd : Nat} {it : BitVec 64} :
    (nS.eval (c0.envAt cd (startG it m0) m0)).toNat = a.run.span := by
  obtain ⟨⟨-, -, -, -, -, ⟨-, -, -, -, -, -, -, e6⟩, -, e8⟩, ⟨pb, ⟨cap, -, -, p3, -⟩, -⟩, -⟩ := h.args
  have hin : frameWord m0 112 = wordOf m0.dmem (off (reg m0 .r12) 16) 8 := h.2.2.2.2.2.1
  have w : ∀ {o v : Nat}, UsizeAt m0.dmem (off (proveBuildLoc.exec m0) o) v →
      (Sym.load 1 o 8).eval (c0.envAt cd (startG it m0) m0) = BitVec.ofNat 64 v := fun hv ↦
    ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.wordAt_of_usizeAt hv)
  have v21 : (Sym.var 21).eval (c0.envAt cd (startG it m0) m0) = BitVec.ofNat 64 a.prog.size := by
    show word m0.dmem (frameAt m0 112) = _
    have h1 : wordOf m0.dmem (frameAt m0 112) 8 = a.prog.size := hin.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt p3).2
    have h2 : WordAt m0.dmem (frameAt m0 112) 8 a.prog.size := by
      refine ⟨fun i hi ↦ ?_, h1⟩
      rw [frameAt, off, add_ofNat_add]
      exact h.frame.2.2.1 _ (by omega)
    exact ProverAsm.Bus.X64.word_of_usizeAt (ProverAsm.Bus.X64.usizeAt_of_wordAt h2 p3.1)
  have w6 := w (o := 272) (v := a.counts) (by
    have := e6
    rw [off, off, add_ofNat_add] at this
    exact this)
  have w8 := w (o := 288) e8
  rw [nS, bigger_eval, maxPS, bigger_eval, w6, w8,
    v21,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt e6.1, Nat.mod_eq_of_lt e8.1,
        Nat.mod_eq_of_lt p3.1]
  show max a.counts (max a.prog.size a.memUsed) = max (max a.memUsed a.prog.size) a.counts
  omega

omit [StopOk Stp a] in
/-- `nS_span` from `BuildPreCore` (`nS_spanCore`). -/
theorem nS_span (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0) {cd : Nat} {it : BitVec 64} :
    (nS.eval (c0.envAt cd (startG it m0) m0)).toNat = a.run.span :=
  nS_spanCore (h := h.core)

omit [StopOk Stp a] in
/-- **From the start**: `w0` reaches a stop, `cZ` (`n = 0`) or `malloc`'s call; `malloc`'s contract (with
`Sr + 8 ≤ S` bytes of stack) returns at `cM`, with the call (`PMC`). Only the panics are asked of `Stp`. -/
theorem c0_stepCCore [PanicOk Stp a] (hp : Placed code k)
    (h : BuildPreCore cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c0 (P0 m0)
      (startG (tb + addrOf inTaskDtpoffLabel) m0) st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cM
        (PMC Stp rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ
        (PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ Stp st2) st := by
  obtain ⟨d, pc⟩ := st
  have hd : m0 = d := hA.p.symm
  subst hd
  have hS8 : 8 ≤ S := by omega
  have hF := h.frame
  have hRt := h.rtPre
  have hstk := hRt.1
  have hrs : c0.rs[0]? = some (17, 2888 + 8) := rfl
  have h0 := Fragment.region0 hA hrs m0
  refine At2.walk (cuts := cuts1) (jt := jt) hp hA w0 ⟨trivial, trivial, rfl, trivial, trivial⟩ ?_
  obtain ⟨r0, r3, r1⟩ := stops1_rsp
  refine ⟨fun s hl => (panic_leaf (a := a) hp hA hrs hl.1 r0 (by decide) hl.2.2 fun hf => ?_).mono fun _ h => .inr
      (.inr h),
    fun st1 hl => ?_, fun st1 hl => ?_,
    fun s hl => (panic_leaf (a := a) hp hA hrs hl.1 r3 (by decide) hl.2.2 fun hf => ?_).mono fun _ h => .inr (.inr h),
    trivial⟩
  · -- the memory's length is a power of two
    obtain ⟨-, ⟨hx, -⟩, -⟩ := hl
    obtain ⟨κ, hκ⟩ := hf.memLen
    have hlt : 2 ^ κ < 2 ^ 64 := hκ ▸ h.args.1.1.2.1.1
    have hv : (Sym.load 1 24 8).eval (c0.envAt k (startG (tb + addrOf inTaskDtpoffLabel) m0) m0) = BitVec.ofNat 64
        (2 ^ κ) :=
      (ProverX64V3Clmul.Mle.EqEval.load_of_wordAt' (ProverAsm.Bus.X64.wordAt_of_usizeAt h.args.1.1.2.1)).trans
        (by rw [hκ])
    have hp1 := ProverAsm.Commit.X64.Keep.popcnt_pow κ ((Nat.pow_lt_pow_iff_right (by decide)).mp hlt)
    rw [← hv] at hp1
    have hx' : (!CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 ((Sym.load 1 24 8).eval
      (c0.envAt k (startG (tb + addrOf inTaskDtpoffLabel) m0) m0))) (BitVec.ofNat 64 1)) = true := hx
    rw [hp1] at hx'
    cases hx'
  · -- `n = 0`: the dangling buffer, to `cZ`
    obtain ⟨hm, ⟨hz, hov, -⟩, hpc⟩ := hl
    have hb := n_lt (x := nS) (u := .lit 9223372036854775800) (v := .load 1 272 8) hov
    have hn0 := n_zero (x := nS) hz hb
    obtain ⟨hok, hcov⟩ := w0_z_ok
    have hw : writesWithin w0.S1 dirtyF = true := by
      simp only [edgeOk2, Bool.and_eq_true] at hok
      exact hok.1.1.2
    have hrt := Along.walkCore h hS8 hA hrs (Along.start h.rtPre) hm (by decide) hw
    refine .done _ (.inr (.inl ⟨_, At2.next (B := cZ) (σ := (22, .lit 8) :: σ0) (p := 19) (lim := dirtyF)
      (H' := fun _ _ => False) (P' := PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok
      (fresh2_none (by decide)) (fun q hq => by simp [cZ] at hq)
      (aligned_atCore (B := cZ) (g' := gOf ((22, .lit 8) :: σ0) _) h hA rfl rfl rfl _) (fun a ha => .inl ?_) ?_⟩))
    · rcases ha with ha | ha
      · exact covered_all (fun _ _ => rfl) hcov (by
          rcases inLim_append.mp ha with ha | ha
          · obtain ⟨q, hq, -⟩ := ha; cases hq
          · exact ha)
      · exact ha.elim
    · refine ⟨⟨hm.df.trans h.1, rfl, rfl, rfl, fun j h1 h2 => ?_, hb, (show (BitVec.ofNat 64 8).toNat % 8 = 0 by
        decide)⟩, σs, hrt, .inl ⟨hn0, rfl⟩⟩
      show (sv ((22, .lit 8) :: σ0) j).eval (c0.envAt k (startG (tb + addrOf inTaskDtpoffLabel) m0) m0) = _
      simp only [sv, List.lookup_cons, show (j == 22) = false by simp; omega]
  · -- `malloc`'s call, to `cM`
    obtain ⟨hm, ⟨hz, hov, -⟩, hpc, hret⟩ := hl
    by_cases hstp : Stp st1
    · exact .done _ (.inr (.inr hstp))
    have hb := n_lt (x := nS) (u := .lit 9223372036854775800) (v := .load 1 272 8) hov
    have hnp := n_pos (x := nS) hz hb
    obtain ⟨rdi, rsp⟩ := w0_malloc_regs
    obtain ⟨hok, hcov⟩ := w0_malloc_ok
    have hw := writes_of_callOk2 hok
    have hrsp := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm rsp
    have hrb := Along.walkCore h hS8 hA hrs (Along.start h.rtPre) hm (by decide) hw
    have hrdi : (reg st1.data .rdi).toNat = 8 * (nS.eval (c0.envAt k (startG (tb + addrOf inTaskDtpoffLabel) m0) m0)).toNat := by
      rw [show reg st1.data .rdi = _ from hm.regs _ _ rdi]
      exact size_eq hb
    have hpre : RtPre rt Sr σs st1.data := hrb.pre hRt hSr hrsp
    refine (At2.call (B := cM) (σ := σ0) (res := [(.rax, 22)]) (resM := []) (p := 19) (lim := dirtyF) (clim := [])
      (cp := []) (Rc := fun q => σs.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone)
      (H' := fun _ _ => False) (P' := PMC Stp rt S σs k (tb + addrOf inTaskDtpoffLabel) m0)
      hA hm ⟨hpc, hret⟩ (Spec.runs (hmal σs)) ⟨hpre, by rw [hrdi]; exact Nat.mul_pos (by decide) hnp,
        call_rule_fragCore h hrsp (hm.df.trans h.1)⟩ rfl hok fun st2 hq => ?_).mono
      fun _ h => .inl ⟨_, h⟩
    obtain ⟨⟨⟨σ', hpost, hres, hhk⟩, hdf2⟩, hrsp2, hruns⟩ := hq
    have hcall : MallocCall Stp k st2.data := ⟨st1, hstp, hpc, hret, by
      rcases st1 with ⟨d1, p1⟩
      dsimp only at hpc hret hruns ⊢
      subst hpc
      rw [← hret]
      exact hruns, hrsp2⟩
    have haln : (reg st2.data .rax).toNat % 8 = 0 := by
      rcases hres with ⟨h0, -⟩ | ⟨-, -, h0, -⟩
      · rw [h0]; rfl
      · exact h0 3 (by decide) (by rw [hrdi]; exact Nat.le_mul_of_pos_right 8 hnp)
    refine ⟨callEffACore h hSr hA (fun r b n hr i hi => s1_region hA rfl rfl ⟨rfl, rfl, rfl⟩ hr hi) hm hrsp hrb hpost,
      fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => by simp [cM] at hq,
      aligned_atCore (B := cM) (g' := gC σ0 [(.rax, 22)] [] _ st2.data) h hA rfl rfl rfl _, fun a ha => .inl ?_,
      ⟨⟨hdf2, rfl, rfl, rfl, fun j h1 h2 => ?_, hb, haln⟩, σ', ?_, ?_⟩, rfl, hcall⟩
    · rcases ha with ha | ha
      · exact covered_all (gC_gok σ0 [(.rax, 22)] [] _ st2.data) hcov (by
          rcases inLim_append.mp ha with ha | ha
          · rcases inLim_append.mp ha with ha | ha
            · obtain ⟨q, hq, -⟩ := ha; cases hq
            · exact ha
          · obtain ⟨q, hq, -⟩ := ha; cases hq)
      · exact ha.elim
    · exact gC_gok σ0 [(.rax, 22)] [] _ st2.data j (by simp [exOf]; omega)
    · refine hrb.call hstk hSr hrsp hpost (fun b hb' => ?_) ?_ hhk
      · rcases hres with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl] <;> simp [hb']
      · intro b hb hn q hq
        rcases hres with ⟨-, hl⟩ | ⟨-, hH, -, hl⟩
        · exact absurd (hl ▸ hb) hn
        · rw [hl] at hb
          rcases List.mem_cons.mp hb with rfl | hb
          · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
            exact (hH.2.2 j hj).1.elim .inl fun h => .inr (h.resolve_right id)
          · exact absurd hb hn
    · rcases hres with ⟨h0', -⟩ | ⟨-, hH, -, hl⟩
      · exact .inl h0'
      · refine .inr ?_
        rw [hrdi] at hH hl
        exact freshK_handed hRt.2.2.1 hrb hH (by rw [hl]; exact List.mem_cons_self)
          (Nat.mul_pos (by decide) hnp)
  · -- `g_powers`' span is below the largest allocation
    obtain ⟨-, hc, -⟩ := hl
    have hge := n_ge (x := nS) (u := .lit 9223372036854775800) (v := .load 1 272 8) hc.1
    have hsp := hf.span
    rw [nS_spanCore h] at hge
    omega

omit [StopOk Stp a] in
/-- `c0_stepC` from `BuildPreCore` (`c0_stepCCore`). -/
theorem c0_stepC [PanicOk Stp a] (hp : Placed code k)
    (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c0 (P0 m0)
      (startG (tb + addrOf inTaskDtpoffLabel) m0) st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cM
        (PMC Stp rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ
        (PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ Stp st2) st :=
  c0_stepCCore (h := h.core) (hp := hp) (hSr := hSr) (hmal := hmal) (hA := hA)

/-- **From the start**: `w0` reaches a stop, `cZ` (`n = 0`) or `malloc`'s call; `malloc`'s contract (with
`Sr + 8 ≤ S` bytes of stack) returns at `cM`. -/
theorem c0_step (hp : Placed code k) (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c0 (P0 m0)
      (startG (tb + addrOf inTaskDtpoffLabel) m0) st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cM
        (PM rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ
        (PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ Stp st2) st :=
  (c0_stepC (Stp := Stp) hp h hSr hmal hA).mono fun _ h => h.imp_left fun ⟨g, hA⟩ => ⟨g, { hA with p := hA.p.1 }⟩

omit [StopOk Stp a] in
/-- **From `malloc`'s return** (`cM`): a null block (ghost 22 `0`) comes to a failed allocation (`handle_error`, 7571),
else `wM` reaches `cZ`. -/
theorem cM_stepCCore (hp : Placed code k) (h : BuildPreCore cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cM
      (PM rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ
        (PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ (FailStop st2 ∧ g 22 = 0)) st := by
  have hrs : cM.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨hB, σ, hrb, hbuf⟩ := hA.p
  refine At2.walk (cuts := cuts1) (jt := jt) hp hA wM ⟨trivial, trivial, trivial⟩ ?_
  obtain ⟨-, -, r1⟩ := stops1_rsp
  refine ⟨fun s hl => ?_, fun st1 hl => ?_, trivial⟩
  · obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
    have h0 : g 22 = 0 := by
      revert hc
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      show (g 22 == BitVec.ofNat 64 0) = true → _
      simp
    exact (fail_leaf_raw (lf := ⟨[], wM.S0, _⟩) hp hA hrs hm r1 wM_fail rfl hpc).mono fun _ h => .inr ⟨h, h0⟩
  obtain ⟨hm, ⟨hc, -⟩, hpc⟩ := hl
  obtain ⟨hok, hcov⟩ := wM_z_ok
  have hw : writesWithin wM.S1 [] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hrb1 := Along.walkCore h hS8 hA hrs hrb hm (by decide) hw
  have hg : gOf [] (cM.envAt k g st.data) = g := rfl
  refine .done _ (.inl ⟨_, At2.next (B := cZ) (σ := []) (p := 19) (lim := [])
    (H' := fun _ _ => False) (P' := PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) hA hm hpc hok
    (fresh2_none (by decide)) (fun q hq => by simp [cZ] at hq)
    (aligned_atCore (B := cZ) (g' := gOf [] _) h hA rfl rfl rfl _) (fun a ha => .inl ?_) ?_⟩)
  · rcases ha with ha | ha
    · exact covered_all (fun _ _ => rfl) hcov (by rwa [List.append_nil] at ha)
    · exact ha.elim
  · rw [hg]
    refine ⟨⟨hm.df.trans hB.1, hB.2⟩, σ, hrb1, .inr ?_⟩
    rcases hbuf with h0 | hf
    · -- a null block took the branch to 7571
      exfalso
      revert hc
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      show (g 22 == BitVec.ofNat 64 0) = false → False
      rw [h0]
      decide
    · exact freshK_step hf hf.1 fun i hi => hm.kept_ro hA.wf _ (hf.2.2.1 i hi)

omit [StopOk Stp a] in
/-- `cM_stepC` from `BuildPreCore` (`cM_stepCCore`). -/
theorem cM_stepC (hp : Placed code k) (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cM
      (PM rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ
        (PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ (FailStop st2 ∧ g 22 = 0)) st :=
  cM_stepCCore (h := h.core) (hp := hp) (hS8 := hS8) (hA := hA)

/-- **From `malloc`'s return** (`cM`): a null block stops (`handle_error`, 7571), else `wM` reaches `cZ`. -/
theorem cM_step (hp : Placed code k) (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cM
      (PM rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ
        (PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ Stp st2) st :=
  (cM_stepC hp h hS8 hA).mono fun _ h => h.imp_right fun h => StopOk.fail (a := a) _ h.1

omit [StopOk Stp a] in
/-- **S1 to `cZ` with its failed allocation named**: from the start the run comes to `cZ`, or to a stop of `Stp`,
which for a null block of `malloc` (186) gets the call (`StopOkC`), for the stage `G` that lists it. -/
theorem s1_namedCore {G : Stage} [StopOkC G Stp a]
    (hG : LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit ∈ G.libs) (hp : Placed code k)
    (h : BuildPreCore cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c0 (P0 m0)
      (startG (tb + addrOf inTaskDtpoffLabel) m0) st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ
        (PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ Stp st2) st := by
  have hS8 : 8 ≤ S := by omega
  refine (c0_stepCCore (Stp := Stp) hp h hSr hmal hA).bind fun s hs ↦ ?_
  rcases hs with ⟨g, hA⟩ | ⟨g, hA⟩ | hs
  · obtain ⟨hPM, h22, c, hc, hcpc, hcret, hruns, hrsp⟩ := hA.p
    have hpc : s.pc = Host.addrOf (k + 187) := hA.pc
    refine (ProverX64V3Clmul.DispKit.eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim)
      (cM_stepCCore hp h hS8 { hA with p := hPM })).mono fun s2 ⟨hs2, hr⟩ ↦ ?_
    rcases hs2 with hz | ⟨hf, h0⟩
    · exact .inl hz
    · have hfail := StopOkC.fail (G := G) (Stp := Stp) (a := a)
      refine .inr (hfail _ hG c ⟨s.data, Host.addrOf (k + 187)⟩ s2 hc
        ⟨hcpc, hcret, hruns, rfl, hrsp, ?_, trivial, ?_⟩ hf)
      · show reg s.data .rax = 0
        rw [← h22, h0]
      · rw [← hpc]
        exact hr
  · exact .done _ (.inl ⟨g, hA⟩)
  · exact .done _ (.inr hs)

omit [StopOk Stp a] in
/-- `s1_named` from `BuildPreCore` (`s1_namedCore`). -/
theorem s1_named {G : Stage} [StopOkC G Stp a]
    (hG : LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit ∈ G.libs) (hp : Placed code k)
    (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 c0 (P0 m0)
      (startG (tb + addrOf inTaskDtpoffLabel) m0) st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ
        (PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st2) ∨ Stp st2) st :=
  s1_namedCore (h := h.core) (hG := hG) (hp := hp) (hSr := hSr) (hmal := hmal) (hA := hA)

/-- **`__tls_get_addr`'s call to `cT`**: from `cZ`, `wZ` calls it through its procedure linkage table entry with
`IN_TASK`'s `tls_index` (`addrOf inTaskTlsIndexLabel`, whose module offset at `addrOf inTaskTlsIndexLabel + 8` is `0`), so it returns the thread's block
`tb` (ghost 23), `IN_TASK` at `@DTPOFF` (`dtpoff`) above it. -/
theorem cZ_stepCore (hp : Placed code k) (h : BuildPreCore cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ
      (PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cT (PT rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st := by
  have hS8 : 8 ≤ S := by omega
  have hrs : cZ.rs[0]? = some (17, 2888 + 8) := rfl
  obtain ⟨hB, σ, hrb, hbuf⟩ := hA.p
  refine At2.walk (cuts := cuts1) (jt := jt) hp hA wZ ⟨rfl, trivial⟩ ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc, hret⟩ := hl
  obtain ⟨rdi, rsp⟩ := wZ_tls_regs
  obtain ⟨hok, hcov⟩ := wZ_tls_ok
  have hw := writes_of_callOk2 hok
  have hrsp := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm rsp
  have hrb1 := Along.walkCore h hS8 hA hrs hrb hm (by decide) hw
  have hrdi : reg st1.data .rdi = addrOf inTaskTlsIndexLabel := by
    rw [show reg st1.data .rdi = _ from hm.regs _ _ rdi]
    rfl
  -- the `tls_index`: data memory, not wrapping, its module offset `0`, as at the start
  have hr : (addrOf inTaskTlsIndexLabel, 16) ∈ vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
    List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have hnw : NoWrap (addrOf inTaskTlsIndexLabel) 16 := (h.entry (List.mem_append_right _ hr)).1.1
  have hsame : ∀ q, InRange (addrOf inTaskTlsIndexLabel) 16 q → st1.data.dmem.get? q = m0.dmem.get? q := fun q hq => by
    obtain ⟨h1, h2, -⟩ := region_offCore h (List.mem_append_right _ hr) hq
    rw [entry_scratchCore h] at h1
    refine hrb1.fixed q (BarFix.mapped h.2.2.2.2.2.2.1 hq) h2 (fun hs => h1 ?_) (fun hs => h1 ?_) fun hi => ?_
    · have hstk := h.rtPre.1
      have h1 := hstk.1
      unfold scratchRet at hs
      rw [inRange_iff (by rw [Fragment.sub_toNat h1]; have := hstk.2.1; omega), Fragment.sub_toNat h1] at hs
      omega
    · rw [h.frame.inFrag_iff] at hs
      omega
    · have hx : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++
          traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
      exact Fragment.not_apart (h.entry (List.mem_append_left _ hx)).1.1 hnw hi hq (h.front_apart hx hr)
  have hmap : Mapped st1.data.dmem (addrOf inTaskTlsIndexLabel) 16 := fun i hi => by
    rw [hsame _ (inR _ hi)]
    exact h.2.2.2.2.2.2.1 i hi
  have h8 : wordOf st1.data.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 = 0 := by
    have hw0 : ProverAsm.Runtime.WordAt m0.dmem (addrOf inTaskTlsIndexLabel + 8#64) 8 0 := h.2.2.2.2.2.2.2.1
    exact (hw0.of_agree fun i hi => hsame _ (by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
      exact inR _ (by omega))).2
  have hpre : RtPre rt Sr σ st1.data := hrb1.pre h.rtPre hSr hrsp
  refine (At2.call (B := cT) (σ := []) (res := [(.rax, 23)]) (resM := []) (p := 19) (lim := dirtyF) (clim := [])
    (cp := []) (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone)
    (H' := fun _ _ => False) (P' := PT rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0)
    hA hm ⟨hpc, hret⟩ (ProverX64V3Clmul.Runtime.TlsGetAddrSpec.plt htls hplt σ)
      ⟨hpre, by rw [hrdi]; exact hmap, by rw [hrdi]; exact hnw,
        call_rule_fragCore h hrsp (hm.df.trans hB.1)⟩ rfl hok
      fun st2 hq => ?_).mono fun _ h => ⟨_, h⟩
  obtain ⟨⟨σ', hpost, hlive, hrax, hhk⟩, hdf2⟩ := hq
  rw [hrdi, h8] at hrax
  have hgC : ∀ j, j ≠ 23 → gC [] [(.rax, 23)] [] (cZ.envAt k g st.data) st2.data j = g j := fun j hj =>
    gC_gok [] [(.rax, 23)] [] _ st2.data j (by simp [exOf]; omega)
  have h23 : gC [] [(.rax, 23)] [] (cZ.envAt k g st.data) st2.data 23 = tb := by
    show st2.data.regs.get64 .rax = tb
    rw [show st2.data.regs.get64 .rax = reg st2.data .rax from rfl, hrax]
    exact BitVec.add_zero _
  refine ⟨callEffACore h hSr hA (fun r b n hr i hi => s1_region hA rfl rfl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ hr hi) hm
      hrsp hrb1 hpost,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none (by decide), fun q hq => ?_,
    aligned_atCore (B := cT) (g' := gC [] [(.rax, 23)] [] _ st2.data) h hA rfl rfl (hgC 17 (by decide)) _,
    fun a ha => .inl ?_, ⟨⟨⟨hdf2, ?_, ?_, ?_, fun j h1 h2 => ?_, ?_⟩, σ', hrb1.call h.rtPre.1 hSr hrsp hpost
      (fun b hb => hlive ▸ hb) (fun b hb hn => absurd (hlive ▸ hb) hn) hhk, ?_⟩, h23⟩⟩
  · -- `IN_TASK` at `tb + @DTPOFF`, region 4's base
    simp only [cT, List.mem_singleton] at hq
    subst hq
    show gC [] [(.rax, 23)] [] (cZ.envAt k g st.data) st2.data 23 + (Kraken.Labels.label! inTaskDtpoffLabel).toBitVec =
      gC [] [(.rax, 23)] [] (cZ.envAt k g st.data) st2.data 56 + BitVec.ofInt 64 0
    rw [h23, hgC 56 (by decide), hB.2.2.2.1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  · rcases ha with ha | ha
    · exact covered_all (gC_gok [] [(.rax, 23)] [] _ st2.data) hcov (by rwa [List.append_nil] at ha)
    · exact ha.elim
  · rw [hgC 18 (by decide)]; exact hB.2.1
  · rw [hgC 19 (by decide)]; exact hB.2.2.1
  · rw [hgC 56 (by decide)]; exact hB.2.2.2.1
  · rw [hgC j (by omega)]; exact hB.2.2.2.2.1 j h1 h2
  · rw [hgC 26 (by decide), hgC 22 (by decide)]; exact hB.2.2.2.2.2
  · rw [hgC 22 (by decide), hgC 26 (by decide)]
    rcases hbuf with h0 | hf
    · exact .inl h0
    · refine .inr (freshK_step hf (hlive ▸ hf.1) fun i hi => hpost.1.2 _ (fun hx => ?_) (hm.kept_ro hA.wf _ (hf.2.2.1 i hi)))
      exact hx.elim (hrb1.rt.2.1.1 _ hf.1 i hi) id

/-- `cZ_step` from `BuildPreCore` (`cZ_stepCore`). -/
theorem cZ_step (hp : Placed code k) (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cZ
      (PZ rt S σs k (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtB k σs T sc a (tb + addrOf inTaskDtpoffLabel) m0 cT (PT rt S σs k tb (tb + addrOf inTaskDtpoffLabel) m0) g st2) st :=
  cZ_stepCore (h := h.core) (hp := hp) (hSr := hSr) (htls := htls) (hplt := hplt) (hA := hA)

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.s1_named
