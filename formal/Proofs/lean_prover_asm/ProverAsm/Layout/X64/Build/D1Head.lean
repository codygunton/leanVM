module

public import ProverAsm.Layout.X64.Build.S1
public import ProverAsm.Layout.X64.Build.D1InlineCuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Elf.X64.Sym.Cfg.Div
public import ProverX64V3Clmul.Runtime.Join

/-!
# `g_powers`' dispatch (D1): its head, from `__tls_get_addr`'s return (209) to the two paths

`cT` does not mention `TOPOLOGY`'s counts (ghosts 84, 85): `At2.update` gives them their values from `PoolReady` at
the start.

- `cT_step`: `wT` sets `IN_TASK` (its `panic_fmt`, 1296, is not reachable: `IN_TASK` is `0`), to `cD`, where
  `.LCPI325_0` is a region.
  The statics have their words since the start (`Along.lab`).
- `cD_step`: `wD` goes to the inline path (`c377`, task `0`) or, for more than `4096` words and two threads or more,
  to the publication's
  start (`cP`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section
variable [Host]

/-- **The facts from `cD` on**: `PT`'s, but the buffer only empty when `n = 0`; `TOPOLOGY`'s counts (84, 85) add to
`T`; `.LCPI325_0`'s base
(87) is its label. -/
def PD (rt : Runtime) (S : Nat) (σs : RtState) (T k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat →
    BitVec 64) (d : MachineData) :
    Prop :=
  ((PB k it m0 g d ∧ ∃ σ, Along rt S σs it m0 σ d ∧ (g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d)) ∧
      g 23 = tb) ∧
    (g 84).toNat + (g 85).toNat = T ∧ g 87 = addrOf ".LCPI325_0"

variable {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat} {k : Nat} {tb it : BitVec 64}
    {m0 : MachineData} {d d' : MachineData}
  {g g' : Nat → BitVec 64}

end

/-! ## Bytes -/

/-- Byte `i` of a word `v` that `x` holds. -/
theorem byte_of_word {d : DataMem} {a : BitVec 64} {n v : Nat} (hw : WordAt d a n v) {x : BitVec 64}
    (hx : x.toNat = v) {i : Nat} (hi : i < n) : d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf x i) := by
  rw [hw.byte hi, ProverAsm.Commit.X64.Keep.byteOf_digit, hx]

/-- An edge's ghosts below `n`, its `σ` giving none of them, are the source's. -/
theorem gOf_low [Kraken.Labels] {σ : List (Nat × Sym)} {n : Nat} (hσ : ∀ q ∈ σ, n ≤ q.1) (env : Env) {j : Nat}
    (hj : j < n) : gOf σ env j = env.vars j := by
  have hl : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      obtain ⟨a, b⟩ := q
      have ha := hσ (a, b) List.mem_cons_self
      have hne : (j == a) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [List.lookup, hne]
      exact ih fun q hq => hσ q (List.mem_cons_of_mem _ hq)
  simp only [gOf, sv, hl, Option.getD_none]
  rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs σ : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData}

/-- **`IN_TASK` is off the fragment's frame**: apart from it above RSP, off the stack below. -/
theorem it_notFrag (h : BuildPreAt cold rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) :
    ¬ Fragment.InFrag m0 2888 (tb + addrOf inTaskDtpoffLabel) := fun hf => by
  have hIt : (tb + addrOf inTaskDtpoffLabel, 1) ∈ buildReads proveBuildLoc m0 ++ [(tb + addrOf inTaskDtpoffLabel, 1)] :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨hoff, -, -, hap⟩ := h.read hIt
  have hq : InRange (tb + addrOf inTaskDtpoffLabel) 1 (tb + addrOf inTaskDtpoffLabel) := by
    unfold InRange; simp
  have hstk := h.rtPre.1
  rw [h.frame.inFrag_iff] at hf
  by_cases hlo : (rspOf m0).toNat ≤ (tb + addrOf inTaskDtpoffLabel).toNat
  · exact hap _ ⟨_, List.mem_singleton_self _, (ProverX64V3Clmul.Runtime.inRange_iff h.frame.2.1).mpr ⟨hlo, hf.2⟩⟩
      ⟨_, List.mem_singleton_self _, hq⟩
  · refine Fragment.not_scratchRet_of_offStack hstk hoff hq ?_
    have hs := Fragment.sub_toNat (x := rspOf m0) hstk.1
    have := hstk.1
    have := hstk.2.1
    unfold scratchRet
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hs]; omega), hs]
    omega

end

end

end ProverAsm.Layout.X64.Build
