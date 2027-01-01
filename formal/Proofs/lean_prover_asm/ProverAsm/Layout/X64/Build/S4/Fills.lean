module

public import ProverAsm.Layout.X64.Build.S4.Run
public import ProverAsm.Layout.TableFill.Keccak.Claim
public import ProverAsm.Layout.TableFill.Spec
public import ProverAsm.Layout.X64.Tables.KeccakPadding
public import ProverAsm.Layout.X64.Tables.NCommitted

/-!
# The tables' fills (S4) (x86-64), for the placed code

`fills_run_of`: `FillsRun` from the placed code of the tables' methods (`FillsCode`), the contracts of the C library, of
the runtime and of `drain`, and the bounds of the stack.
-/

namespace ProverAsm.Layout.X64.Build.S4

open NativeRustcX64
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64 ProverAsm.Layout.TableFill ProverAsm.Layout.X64.Tables
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

/-- **The placed code of the tables' methods**: the five `fill`s, their trampolines, the field functions and `keccak_f`,
the five `padding`s and `n_committed_columns`. -/
structure FillsCode [Host] : Prop where
  setF : ∃ k, Placed ProverX64V3Clmul.Witness.TableFill.code k
  derefF : ∃ k, Placed ProverX64V3Clmul.Witness.TableFill2.code k
  jumpF : ∃ k, Placed ProverX64V3Clmul.Witness.TableFill3.code k
  keccakF : ∃ k, Placed ProverX64V3Clmul.Witness.TableFill4.code k
  arithF : ∃ k, Placed ProverX64V3Clmul.Witness.TableFill5.code k
  setT : ∃ k, Placed ProverX64V3Clmul.Witness.Closure0Closure22.code k
  derefT : ∃ k, Placed ProverX64V3Clmul.Witness.Closure0Closure23.code k
  jumpT : ∃ k, Placed ProverX64V3Clmul.Witness.Closure2Closure2.code k
  arithT : ∃ k, Placed ProverX64V3Clmul.Witness.Closure0Closure24.code k
  keccakT : ∃ k, Placed ProverX64V3Clmul.Witness.Closure0Closure2.code k
  perm : ∃ k, Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code k
  clmul : ∃ k, Placed ProverX64V3Clmul.Verifier.FieldClmul.code k
  inv : ∃ k, Placed ProverX64V3Clmul.Field.F64Inv.code k
  frob : ∃ k, Placed ProverX64V3Clmul.Field.Gf264Frobenius.code k
  pad : (∃ k, Placed ProverX64V3Clmul.Witness.TablePadding3.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Witness.TablePadding4.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Witness.TablePadding2.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Witness.TablePadding5.code k) ∧
    ∃ k, Placed ProverX64V3Clmul.Witness.TablePadding.code k
  count : (∃ k, Placed ProverX64V3Clmul.Witness.TableNCommittedColumns5.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Witness.TableNCommittedColumns.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Witness.TableNCommittedColumns2.code k) ∧
    (∃ k, Placed ProverX64V3Clmul.Witness.TableNCommittedColumns3.code k) ∧
    ∃ k, Placed ProverX64V3Clmul.Witness.TableNCommittedColumns4.code k

/-- **The fragment's tables' fills** (2009 to 2126) for the placed code, where `prove_execution` is placed but for 2656. -/
theorem fills_run_ofB [Host] {cd : Nat} (hp : NativeRustcX64.Sym.PlacedBut 2656 code cd) (hc : FillsCode) (Stp : MachineState → Prop) {rt : Runtime}
    {S Sr Sc Sd Sf T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    (hSr : Sr + 72464 ≤ Sf) (hSc : Sc + 520 ≤ S) (hSd : 72464 + Sd + drainFrame ≤ Sf) (hSf : Sf + 8 ≤ S)
    (hSs : FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSe : FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd)
    (hSj : FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd)
    (hSa : FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSk : rt.budget + 8 + 51600 ≤ Sd)
    (hSp : ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd) (hSl : 56 + 51600 ≤ Sd)
    (hfree : FreeSpec rt Sr) (hcal : CallocSpec rt Sc) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hmem : MemSpecs rt rt.budget) (hdr : DrainSpecMachine rt Sd cell sc.off) :
    FillsRun Stp rt S cd T pool wp cell tb sc := by
  obtain ⟨⟨_, pS⟩, ⟨_, pD⟩, ⟨_, pJ⟩, ⟨_, pK⟩, ⟨_, pA⟩, ⟨_, tS⟩, ⟨_, tD⟩, ⟨_, tJ⟩, ⟨_, tA⟩, ⟨_, tK⟩, ⟨_, pP⟩,
    ⟨_, pC⟩, ⟨_, pI⟩, ⟨_, pF⟩,
    ⟨⟨_, q1⟩, ⟨_, q2⟩, ⟨_, q3⟩, ⟨_, q4⟩, ⟨_, q5⟩⟩, ⟨_, n1⟩, ⟨_, n2⟩, ⟨_, n3⟩, ⟨_, n4⟩, ⟨_, n5⟩⟩ := hc
  exact fills_run hp (by omega) hSf hfree (nCommitted_spec n1 n2 n3 n4 n5) (Sp := Sc + 512) (by omega)
      (paddingSpec q1 q2 q3 q4 q5 hcal (Nat.le_refl _))
    ((fills_spec pS pD pJ pK pA tS tD tJ tA pC pI pF hSr hSd hSs hSe hSj hSa hmc htls hplt hmem hdr
      (keccak_claim tK pC pP hSk hSp hSl)).on Stp)

/-- `fills_run_ofB` where the function is placed. -/
theorem fills_run_of [Host] {cd : Nat} (hp : Placed code cd) (hc : FillsCode) (Stp : MachineState → Prop) {rt : Runtime}
    {S Sr Sc Sd Sf T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    (hSr : Sr + 72464 ≤ Sf) (hSc : Sc + 520 ≤ S) (hSd : 72464 + Sd + drainFrame ≤ Sf) (hSf : Sf + 8 ≤ S)
    (hSs : FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSe : FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd)
    (hSj : FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd)
    (hSa : FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSk : rt.budget + 8 + 51600 ≤ Sd)
    (hSp : ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd) (hSl : 56 + 51600 ≤ Sd)
    (hfree : FreeSpec rt Sr) (hcal : CallocSpec rt Sc) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hmem : MemSpecs rt rt.budget) (hdr : DrainSpecMachine rt Sd cell sc.off) :
    FillsRun Stp rt S cd T pool wp cell tb sc :=
  fills_run_ofB hp.but hc Stp hSr hSc hSd hSf hSs hSe hSj hSa hSk hSp hSl hfree hcal hmc htls hplt hmem hdr

/-- **The tables' fills from the placed code, the padding functions' stops in `Stp`** (`PaddingS`, in the place of
their placed code, whose failed allocation is `FailStop`): `FillsRunP`. The fills' claims have no stop. -/
theorem fills_run_ofP [Host] {cd : Nat} (hp : NativeRustcX64.Sym.PlacedBut 2656 code cd) (hc : FillsCode) (Stp : MachineState → Prop)
    {rt : Runtime} {S Sr Sp Sd Sf T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    (hSr : Sr + 72464 ≤ Sf) (hSp : Sp + 8 ≤ S) (hSd : 72464 + Sd + drainFrame ≤ Sf) (hSf : Sf + 8 ≤ S)
    (hSs : FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSe : FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd)
    (hSj : FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd)
    (hSa : FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSk : rt.budget + 8 + 51600 ≤ Sd)
    (hSq : ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd) (hSl : 56 + 51600 ≤ Sd)
    (hfree : FreeSpec rt Sr) (hmc : MemcpySpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hmem : MemSpecs rt rt.budget) (hdr : DrainSpecMachine rt Sd cell sc.off)
    (hpad : PaddingS Stp rt Sp) :
    FillsRunP Stp rt S cd T pool wp cell tb sc := by
  obtain ⟨⟨_, pS⟩, ⟨_, pD⟩, ⟨_, pJ⟩, ⟨_, pK⟩, ⟨_, pA⟩, ⟨_, tS⟩, ⟨_, tD⟩, ⟨_, tJ⟩, ⟨_, tA⟩, ⟨_, tK⟩, ⟨_, pP⟩,
    ⟨_, pC⟩, ⟨_, pI⟩, ⟨_, pF⟩, -, ⟨_, n1⟩, ⟨_, n2⟩, ⟨_, n3⟩, ⟨_, n4⟩, ⟨_, n5⟩⟩ := hc
  exact fills_runP hp (by omega) hSf hfree (nCommitted_spec n1 n2 n3 n4 n5) hSp hpad
    ((fills_spec pS pD pJ pK pA tS tD tJ tA pC pI pF hSr hSd hSs hSe hSj hSa hmc htls hplt hmem hdr
      (keccak_claim tK pC pP hSk hSq hSl)).on Stp)

end

#guard_axioms fills_run_of
#guard_axioms fills_run_ofP

end ProverAsm.Layout.X64.Build.S4
