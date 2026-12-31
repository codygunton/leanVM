module

public import ProverAsm.Runtime.X64.Topology.PathBack.ParseSpec
public import ProverAsm.Runtime.X64.Topology.PathBack.AsPathSpec
public import ProverAsm.Runtime.X64.Topology.PathBack.Next
public import ProverAsm.Runtime.X64.Topology.PathBack.Pop
public import ProverAsm.Heavy

/-!
# `Components::as_path` and `PathBuf::pop`, from where their code is

The two contracts that the other directories use, with the pinned callees put together: 200 bytes of stack for `as_path`, 376
for `pop`. What is left is `from_utf8`'s contract and the addresses of the five functions' code.
-/

namespace ProverAsm.Runtime.Topo.PathBack

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime

public section

variable [Host] {rt : Runtime} {k1 k2 k3 k4 k5 : Nat}

/-- **`Components::as_path`.** -/
theorem asPath_all (h1 : NativeRustcX64.Placed PathParseBack.code k1) (h2 : NativeRustcX64.Placed PathAsPath.code k2) : AsPathSpec rt 200 :=
  AsPath.asPath_spec (AsPath.asPath_mem (S0 := 8) h2 (Parse.parse_spec h1 (Nat.le_refl 8)) (by decide))

/-- **`PathBuf::pop`.** -/
theorem pop_all (h1 : NativeRustcX64.Placed PathParseBack.code k1) (h2 : NativeRustcX64.Placed PathAsPath.code k2) (h3 : NativeRustcX64.Placed PathNextBack.code k3)
    (h4 : NativeRustcX64.Placed OsStrBoundary.code k4) (h5 : NativeRustcX64.Placed PathBufPop.code k5)
    (hU : ProverX64V3Clmul.Shim.StartK.FromUtf8Spec 24) : PopSpec rt 376 :=
  have hp := Parse.parse_spec h1 (Nat.le_refl 8)
  Pop.pop_spec (S0 := 200) h5 (Next.next_spec (S0 := 8) h3 hp (by decide)) (AsPath.asPath_mem (S0 := 8) h2 hp (by decide))
    (Slow.slow_spec (S0 := 24) h4 (Slow.utf8Mem hU (Nat.le_refl 24)) (by decide)) (by decide)

end

#guard_axioms asPath_all
#guard_axioms pop_all

end ProverAsm.Runtime.Topo.PathBack
