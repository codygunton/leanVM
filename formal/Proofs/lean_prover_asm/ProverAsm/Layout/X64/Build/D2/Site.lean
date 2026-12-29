module

public import ProverAsm.Layout.X64.Build.D2.Cuts
public import ProverAsm.Layout.X64.Build.T.Past
public import ProverAsm.Layout.X64.Build.T.Base
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Bufs
public import ProverAsm.Commit.X64.Keep.Inv
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.LeafHash.Basic
public import ProverAsm.Layout.X64.Build.Disp.Cut
public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Cuts
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Trampoline
public import ProverAsm.Runtime.Sites.WitnessBuild

/-!
# RSP at a cut of the build (x86-64)

`rsp_cut`: at a cut whose RSP is the frame's, RSP is the start's.
-/

namespace ProverAsm.Layout.X64.Build.D2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns (fillChunk)
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp ProverAsm.Layout.X64.Build.Jobs
    ProverAsm.Layout.X64.Build.Jobs.PadTail
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S Sr Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc
    : Scratches}
    {a : BuildArgs} {k kt : Nat}
  {tb : BitVec 64} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState} {q : BitVec 64}

/-- `RSP` at a cut whose first register is the frame's. -/
theorem rsp_cut {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtT k m0 A P g st) (h0 : A.rs[0]? = some (17, 2888 + 8)) (hr : A.S.reg .rsp = some (.ptr 0 8)) :
    rspOf st.data = rspOf m0 := by
  refine (hA.m.regs _ _ hr).trans ?_
  show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
  rw [ProverAsm.Commit.X64.Keep.base0 hA h0 st.data, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl,
      Fragment.fragBase_add m0 (Nat.le_refl 8)]
  exact BitVec.add_zero _

end

end

end ProverAsm.Layout.X64.Build.D2
