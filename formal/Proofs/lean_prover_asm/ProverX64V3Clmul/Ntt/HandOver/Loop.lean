module

public import ProverX64V3Clmul.Ntt.HandOver.Call
public import ProverX64V3Clmul.KeccakGkr.Blocks
public import Elf.X64.Sym.Cfg.Div

/-!
# `hand_over`'s task loop: the tasks

`task_step`: from the head of task `t`, the chunk's test (`0`: the panic), the division (`step_div`,
32-bit when the window's words and the chunk are below `2^32`, else 64-bit), then the sink's call
(`call_step`). `loop`: the tasks from `t` to the claim's last, by the tasks left, to the loop's exit.
-/

namespace ProverX64V3Clmul.Ntt.HandOver

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters

public section

theorem nS_eval [Kraken.Labels] {env : Env} {q : Nat} (h0 : env.vars 0 = BitVec.ofNat 64 q)
    (h1 : env.vars 1 = BitVec.ofNat 64 0) : nS.eval env = BitVec.ofNat 64 q := by
  show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 0) (BitVec.ofNat 64 18446744073709551615))
    (if (SBool.cmp .ult .W64 (.var 1) (.lit 1)).eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  have hc : (SBool.cmp .ult .W64 (.var 1) (.lit 1)).eval env = true := by
    show CmpOp.apply .ult .W64 (env.vars 1) (BitVec.ofNat 64 1) = true
    rw [h1]; decide
  rw [hc, h0]
  simp only [↓reduceIte, BinOp.apply, low_W64, ext_W64]
  have e : ∀ y : BitVec 64, y - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = y := by
    intro y; bv_omega
  exact e _

section
variable [Host] {x : Ctx} {code : List Directive} {k : Nat}

namespace Ctx.Ok
variable (h : x.Ok)
include h

/-- The chunk's test. -/
theorem zeroC_eval {d : MachineData} (hkp : ∀ p, x.Keep p → d.dmem.get? p = x.m0.dmem.get? p) :
    zeroC.eval (x.headEnv k d) = decide (x.chunk = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((x.headEnv k d).load 2 8 8) ((x.headEnv k d).load 2 8 8))
    (BitVec.ofNat 64 0) = _
  rw [(h.head_loads (k := k) hkp).2.2.2.1]
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  exact ProverX64V3Clmul.Calib.eq_ofNat h.chunk_lt (by decide)

/-- The 32-bit division's test: the window's words and the chunk below `2^32`. -/
theorem smallC_eval {d : MachineData} (hkp : ∀ p, x.Keep p → d.dmem.get? p = x.m0.dmem.get? p)
    (hs : smallC.eval (x.headEnv k d) = true) : x.len < 2 ^ 32 ∧ x.chunk < 2 ^ 32 := by
  obtain ⟨-, -, -, lc, ll, -⟩ := h.head_loads (k := k) hkp
  change CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64
    ((x.headEnv k d).load 2 16 8) ((x.headEnv k d).load 2 8 8)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at hs
  rw [lc, ll] at hs
  have hsh : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, hsh, beq_iff_eq] at hs
  have := congrArg BitVec.toNat hs
  have hl := h.len_lt
  have hc := h.chunk_lt
  change ((BitVec.ofNat 64 x.len ||| BitVec.ofNat 64 x.chunk) >>> 32).toNat = (0#64).toNat at this
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hl, Nat.shiftRight_eq_div_pow] at this
  have h1 : x.len ≤ x.len ||| x.chunk := Nat.left_le_or
  have h2 : x.chunk ≤ x.len ||| x.chunk := by rw [Nat.or_comm]; exact Nat.left_le_or
  simp at this
  omega

/-- The task is one of the chunks: the division's count of them is past it. -/
theorem inC_eval {G : BitVec 64 → Prop} {σ : RtState} {t : Nat} {d : MachineData} (hd : Head x G σ t d)
    (hc0 : x.chunk ≠ 0) : x.L.inC.eval (x.headEnv k d) = true := by
  have hq : (x.headEnv k d).vars 0 = BitVec.ofNat 64 (x.held / 2 ^ x.lr) := by
    show x.divVars 0 = _; simp only [Ctx.divVars, ↓reduceIte, h.div_eq hc0]
  have hr : (x.headEnv k d).vars 1 = BitVec.ofNat 64 0 := by
    show x.divVars 1 = _; simp only [Ctx.divVars, Nat.one_ne_zero, ↓reduceIte, h.mod_eq]
  have h1 := hd.hi; have h2 := h.stop_le; have h3 := Nat.div_le_self x.held (2 ^ x.lr); have h4 := h.fh
  show CmpOp.apply .ult .W64 ((x.headEnv k d).regs x.L.cR) (nS.eval (x.headEnv k d)) = true
  rw [nS_eval hq hr, show (x.headEnv k d).regs x.L.cR = BitVec.ofNat 64 t from hd.rc,
    ProverX64V3Clmul.Calib.ult_ofNat (by omega) (by omega)]
  simp only [decide_eq_true_eq]
  omega

end Ctx.Ok

/-- A byte of a live block holds no byte of the runtime's GOT slots. -/
theorem gotApart_live {rt : Runtime} {σ : RtState} {d : DataMem} (hrt : RtAt rt σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) {p : BitVec 64} (hp : InRange b.1 b.2 p) : GotApart p 1 :=
  ProverX64V3Clmul.Runtime.GotApart.mono (hrt.2.2.2.1 b hb) fun q hq ↦ by rw [inRange_one.mp hq]; exact hp

end

end

end ProverX64V3Clmul.Ntt.HandOver
