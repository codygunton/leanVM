module

public import ProverAsm.Layout.TableFill.Set.Spec
public import ProverAsm.Layout.TableFill.Deref.Spec
public import ProverAsm.Layout.TableFill.Jump.Spec
public import ProverAsm.Layout.TableFill.Arith.Spec
public import ProverAsm.Layout.TableFill.Keccak.Spec

/-!
# The five fills' contract, one clause a table

`FillsSpec`: each table's fill (`tableKinds`: `Arith` for `XOR` and `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`) meets its contract (`FillClause`). It is what
`Layout::build` needs of `Table::fill`. `fills_spec`: from the placed code of the five functions, of the trampolines of all but `KECCAK` and of their
callees, from the contracts of the C library and of the pool, and from `KECCAK`'s trampoline's claims (`FillClaimIn … .keccak`), which its job's modules
supply. `KECCAK`'s frame (`72464` bytes) is the largest, so the bounds of the stack are its.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout

public section

variable [Host]

/-- **Every table's fill meets its contract.** -/
@[expose] def FillsSpec (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → FillClause rt S cell tb off v.fill kind

/-- **The fills' contract**, `Sr` bytes of stack for the C library's functions and `Sd` for a claim. -/
theorem fills_spec {kS kD kJ kK kA tS tD tJ tA kC kI kF : Nat} (hpS : Placed ProverX64V3Clmul.Witness.TableFill.code kS)
    (hpD : Placed ProverX64V3Clmul.Witness.TableFill2.code kD) (hpJ : Placed ProverX64V3Clmul.Witness.TableFill3.code kJ)
    (hpK : Placed ProverX64V3Clmul.Witness.TableFill4.code kK) (hpA : Placed ProverX64V3Clmul.Witness.TableFill5.code kA)
    (htS : Placed ProverX64V3Clmul.Witness.Closure0Closure22.code tS) (htD : Placed ProverX64V3Clmul.Witness.Closure0Closure23.code tD)
    (htJ : Placed ProverX64V3Clmul.Witness.Closure2Closure2.code tJ) (htA : Placed ProverX64V3Clmul.Witness.Closure0Closure24.code tA)
    (hpC : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kC) (hpI : Placed ProverX64V3Clmul.Field.F64Inv.code kI)
    (hpF : Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kF) {rt : Runtime} {S Sr Sd : Nat} {cell tb : BitVec 64} {off : Nat}
    (hSr : Sr + 72464 ≤ S) (hSd : 72464 + Sd + drainFrame ≤ S) (hSs : FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd)
    (hSe : FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hSj : FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd)
    (hSa : FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd) (hmc : MemcpySpec Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hmem : MemSpecs rt.budget) (hdr : DrainSpecMachine rt Sd cell off) (hK : FillClaimIn rt Sd .keccak) : FillsSpec rt S cell tb off := by
  have leR : ∀ {n}, n ≤ 72464 → Sr + n ≤ S := fun hn => Nat.le_trans (Nat.add_le_add_left hn Sr) hSr
  have leD : ∀ {n}, n ≤ 72464 → n + Sd + drainFrame ≤ S := fun hn => by omega
  intro v kind hk
  simp only [tableKinds, tableVtables, ProverAsm.Model.Witness.Tables.tables, List.zip_cons_cons, List.zip_nil_right,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Arith.arith_fill hpA htA hpC (leR (by decide)) (leD (by decide)) hSa hmc htls hplt hmem hdr true
  · exact Arith.arith_fill hpA htA hpC (leR (by decide)) (leD (by decide)) hSa hmc htls hplt hmem hdr false
  · exact Set.set_fill hpS htS hpC (leR (n := 2352) (by decide)) (leD (n := 2352) (by decide)) hSs htls hplt hmem hdr
  · exact Deref.deref_fill hpD htD hpC (leR (n := 8176) (by decide)) (leD (n := 8176) (by decide)) hSe hmc htls hplt hmem hdr
  · exact Jump.jump_fill hpJ htJ hpC hpI hpF (leR (n := 7664) (by decide)) (leD (n := 7664) (by decide)) hSj hmc htls hplt hmem hdr
  · exact Keccak.keccak_spec hpK hSr hSd hmc htls hplt (by omega) hmem hK hdr

#guard_axioms fills_spec

end

end ProverAsm.Layout.TableFill
