module

public import ProverAsm.Layout.X64.Build.Along
public import ProverAsm.Layout.X64.Build.Walks1
public import ProverAsm.Layout.X64.Build.Stops
public import ProverAsm.Commit.X64.Keep.Hold
public import ProverAsm.Commit.X64.Keep.NewArgs
public import ProverAsm.Commit.X64.Keep.PlanArith
public import Bridge.ProverAsm.Statement.Runtime.Alloc
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Runtime.Mono
public import ProverX64V3Clmul.Mle.EqEval.Facts
public import ProverX64V3Clmul.Runtime.Common
public meta import ProverAsm.Layout.X64.Build.Walks1

/-!
# The build fragment's first segment (S1): its facts (x86-64)

`P0`: the state at `c0` is the start `m0`. `PB`: what every cut from `cM` on carries: the direction flag clear, the
regions' ghosts as at the start, the edge ghosts (`σ0`) at their values over the start, and `g_powers`' length `n`
(ghost 26) below `2^61`.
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

end

/-! ## A `Vec<u64>`'s allocation's conditions

`w0` allocates `g_powers`' buffer of `n` words (`nS`), `split_stack`'s walk the stack `q`: the same
checks on a count `x` of words. -/

section
variable [Kraken.Labels] {env : Env}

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

end

/-! ## From the start (`c0`) -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop} [StopOk Stp a]

omit [StopOk Stp a] in
/-- **`g_powers`' length at the start is the model's `span`.** -/
theorem nS_span (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0) {cd : Nat} {it : BitVec 64} :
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

end

end

end ProverAsm.Layout.X64.Build
