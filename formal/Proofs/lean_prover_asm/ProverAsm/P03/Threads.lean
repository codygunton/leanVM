import ProverAsm.P03.TlsLd
import ProverX64V3Clmul.Runtime.Threads.Instance

/-!
# The thread model's `__tls_get_addr@PLT` on P.02's certificate

The thread model takes `__tls_get_addr@PLT` as a place of the library (`StartLibs.tlsLib`, `TlsCalls`, `SiteLib`). In
the certificate's host, with ANY library part `lib`, that label is the image's own stub (`Code.stubSec ∈ Xs`,
`stub_only`: `jmpq *__tls_get_addr@GOTPCREL(%rip)`, 6 bytes at `0xb050`). So:

- `stub_hlib`: no `lib` with a place there meets `hlib` (`NoCodeAt`);
- `stub_not_lib`: no `lib` apart from the program's sections (`LibOffSecs`) has a place there.

The ruled fix: the TLS call is keyed at the library's `__tls_get_addr`, the stub one step of the program through its
GOT slot (`plt`).
-/

namespace ProverAsm.P03.Cert

open NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Threads.Instance Wave.L

theorem stub_mem {lib : List (FlatSec Instr ConstExpr)} :
    Code.stubSec ∈ (layOf fs ts).rawSectionsExt (specOf fs ts) (Xs ++ lib) :=
  List.mem_append_right ((layOf fs ts).rawSections (specOf fs ts))
    (List.mem_append_left lib (List.mem_filter.mp (stub_only ▸ List.mem_singleton_self Code.stubSec)).1)

/-- **`hlib` is false at the stub**, in each host of the certified layout. -/
theorem stub_hlib {lib : List (FlatSec Instr ConstExpr)}
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX
    ∀ p : Int64 → Prop, p (Kraken.label! "__tls_get_addr@PLT") → ¬ NoCodeAt p :=
  not_noCodeAt_sec hX stub_mem (j := 0) rfl

/-- **No place of a library apart from the program's sections is the stub**, in each host of the certified layout. -/
theorem stub_not_lib {lib : List (FlatSec Instr ConstExpr)}
    (hX : (layOf fs ts).structuralOkExt (specOf fs ts) (Xs ++ lib) = true) :
    letI : Host := mkX64HostExt (specOf fs ts) (layOf fs ts) (Xs ++ lib) hX
    ∀ p : Int64 → Prop, LibOffSecs (fs.map fnSec ++ (ts.map tabSec ++ Xs)) p →
      ¬ p (Kraken.label! "__tls_get_addr@PLT") :=
  not_lib_of_image hX stub_mem rfl (by decide) (by decide)
    (List.mem_append_right _ (List.mem_append_right _
      (List.mem_filter.mp (stub_only ▸ List.mem_singleton_self Code.stubSec)).1))

#guard_axioms stub_hlib
#guard_axioms stub_not_lib

end ProverAsm.P03.Cert
