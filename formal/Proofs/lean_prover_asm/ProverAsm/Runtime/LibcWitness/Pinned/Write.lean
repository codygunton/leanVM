module

public import ProverAsm.Runtime.LibcWitness.Pinned.Entropy
public import ProverAsm.Runtime.X64.Eprint.Calls
import ProverAsm.Heavy

/-!
# A `write` that meets the contract of `__eprint` (x86-64)

`writeCalls_of`: a `write` that returns `1` and does nothing meets `WriteCalls`.

**This is for a witness only.** It shows that the contract can be met. It is no model of the C library, of Linux, or of a file: no byte is written.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverAsm.Runtime.Eprint
open Kraken.X64.Parser

@[expose] public section

def oneB : List Directive := ⸨prog|
  movl $1, %eax ⸩

/-- `write(fd, buf, len)`: it returns `1`. -/
def writeCode : List Directive := (.label "write" :: oneB) ++ gv1

end

public section

set_option Elab.async false

sym_block e_oneB := exec oneB (init [])

/-- **The contracts of `write` and `__errno_location` for `__eprint`**, where `write` returns `1`. -/
theorem writeCalls_of [Host] {rt : Runtime} {k S : Nat} (hdf : DfKept) (hp : NativeRustcX64.Placed writeCode k) (he : ErrnoLocationSpec rt S bumpW) :
    WriteCalls rt Comes (againE rt).Lowers S bumpW where
  errno := he
  write σ m h := (fn_run (b := .label "write" :: oneB) hdf hp rfl (show exec oneB (init []) = _ from e_oneB) rfl rfl rfl (by decide) h.1).mono
    fun st ⟨h1, h2, h3, h4, h5, h6⟩ ↦ by
      have h5 : reg st.data .rax = 1#64 := h5
      refine ⟨h1, h2, io_ok h.1 h3 h4 h6 fun h ↦ absurd (h5.symm.trans h.1) (by decide), .inr ?_⟩
      rw [h5]
      exact h.2.2.1

end

#guard_axioms writeCalls_of

end ProverAsm.Runtime.LibcWitness
