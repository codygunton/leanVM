module

public import Bridge.Elf.X64.Host

/-!
# One result kept, for compiled code

The compiler copies a table's definition into each use of the labels that are read from it, and the table would be made again at each look-up. `cached` keeps the last result of a function, for the
argument at the same place in memory: the same object has the same value, and the kept argument is not freed, so its place is not used again. This is compiled code only (`implemented_by`):
no proof sees it.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

public section

@[noinline] unsafe def cached {α β : Type} (r : IO.Ref (Option (α × β))) (f : α → β) (a : α) : β :=
  (unsafeBaseIO (do
    match ← r.get with
    | some (a', b) =>
      if ptrAddrUnsafe a == ptrAddrUnsafe a' then return b
      let b := f a
      r.set (some (a, b))
      return b
    | none =>
      let b := f a
      r.set (some (a, b))
      return b))

end

end ProverX64V3Clmul.Runtime.RealRun
