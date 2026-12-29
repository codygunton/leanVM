module

public import Elf.X64.Sym.Basic

/-!
# Memories that read the same (x86-64)

`dmem_ext`: they are one memory.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64

@[expose] public section

/-- Memories that read the same are one memory. -/
theorem dmem_ext {d d' : DataMem} (h : ∀ q, d.get? q = d'.get? q) : d = d' := by
  apply Std.ExtHashMap.ext_getElem?
  intro q
  simp only [← Std.ExtHashMap.get?_eq_getElem?]
  exact h q

end

end ProverAsm.Commit.X64.Keep
