module

public import ProverAsm.Layout.X64.Build.D1Head
public import ProverAsm.Layout.X64.Build.D1InlineCuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Div
public import ProverX64V3Clmul.Pool.GPowers.SeedModel
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import ProverAsm.Runtime.X64.Reserve
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverX64V3Clmul.Pool.GPowers.Seed

/-!
# `g_powers`' inline path (D1): the tasks' invariant and the steps

From the tasks' loop's head (`c377`) at task `t` (ghost 93), the words `[0, min (4096 t) n)` of `g_powers`' buffer
(ghost 22, `n` words, ghost 26) hold `gWord` (`Done`). A task computes its seed `g^(4096 t)` by square-and-multiply
(`c436`, `c444`) and writes its chunk's words (`c466`, `c479`, `c501`); the last task ends at `split_stack`'s start
(`c339`) with every word written.

With `n = 0` the task count RBX is `0` and the loop runs `2^64` turns, each with an empty chunk (`ChunkAt`'s second
case), so the facts carry `t < 2^64` and either `t < ⌈n / 4096⌉` or `n = 0`.

Every step keeps `PD`: the walks write only the turn's words, bytes of the buffer, a block handed out
along the fragment, and their writes past the target's dirty ranges are outer memory or were not
data
memory at the start.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution
open ProverX64V3Clmul.Pool.GPowers (gWord mulByG stepS maskS powAcc mulAsm mulHi spillByte)
open ProverAsm.FieldE (mul64 square64)

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

/-- `g_powers`' length `n` (ghost 26). -/
abbrev nOf (g : Nat → BitVec 64) : Nat := (g 26).toNat

/-- The task count `⌈n / 4096⌉`. -/
def nTasks (n : Nat) : Nat := (n + 4095) / 4096

/-- Task `t`'s chunk's length, `min (n - 4096 t) 4096`. -/
def lenOf (n t : Nat) : Nat := min (n - 4096 * t) 4096

/-- **The buffer's first `j` words hold `gWord`.** -/
def Done (g : Nat → BitVec 64) (d : MachineData) (j : Nat) : Prop :=
  ∀ i < j, WordAt d.dmem (g 22 + BitVec.ofNat 64 (8 * i)) 8 (gWord i).toNat

/-- Task `t`'s chunk and seed, `g^(4096 t)` once the seed's loop ends with `r` and the base `b` left for the
exponent `e`; or no task (`n = 0`), the chunk empty. -/
def SeedChunk (t e : Nat) (r b : BitVec 64) (g : Nat → BitVec 64) : Prop :=
  (t < nTasks (nOf g) ∧ g 100 = g 22 + BitVec.ofNat 64 (8 * (4096 * t)) ∧
    g 101 = BitVec.ofNat 64 (lenOf (nOf g) t) ∧ powAcc r b e = gWord (4096 * t)) ∨ (nOf g = 0 ∧ g 101 = 0)

/-- **The seed's loop** (`c436`) at task `t`, exponent `e > 0` left (ghosts 98, 99), the seed (96) and the base
(97). -/
def Sd (t e : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  t < 2 ^ 64 ∧ g 93 = BitVec.ofNat 64 t ∧ 0 < e ∧ e < 2 ^ 64 ∧ g 98 = BitVec.ofNat 64 e ∧ g 99 = 0 ∧
    SeedChunk t e (g 96) (g 97) g ∧ Done g d (min (4096 * t) (nOf g))

/-! ## Arithmetic -/

theorem nTasks_le {n : Nat} (hn : n < 2 ^ 61) : nTasks n < 2 ^ 50 := by
  unfold nTasks
  omega

/-- `(n + 4095) >> 12` is the task count below `2^61`. -/
theorem tasksS_eval [Kraken.Labels] {env : Env} (hn : (env.vars 26).toNat < 2 ^ 61) :
    tasksS.eval env = BitVec.ofNat 64 (nTasks (env.vars 26).toNat) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 12) = 12 := rfl
  show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (env.vars 26) (BitVec.ofNat 64 4095)) (BitVec.ofNat 64 12) = _
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  change ((env.vars 26 + 4095#64) >>> 12).toNat = _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  unfold nTasks
  simp only [Width.bits] at *
  omega

/-! ## The buffer's words -/

section
variable {g : Nat → BitVec 64}

end

/-! ## The runtime across the inline path's walks -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

end

/-! ## An edge of the inline path -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

end

/-! ## The loop's conditions and counters -/

section
variable [Kraken.Labels] {env : Env}

end

/-! ## The turn's words -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

end

/-! ## The remainder loop -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

end

/-! ## The unrolled loop -/

section
variable [Kraken.Labels] {env : Env}

end

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

end

/-! ## The fill's start -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

end

/-! ## The seed's arithmetic -/

section
variable [Kraken.Labels] {env : Env}

end

/-! ## The seed's loop -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

end

/-! ## The tasks' loop's head -/

section
variable [Kraken.Labels] {env : Env}

end

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}

end

end

end ProverAsm.Layout.X64.Build
