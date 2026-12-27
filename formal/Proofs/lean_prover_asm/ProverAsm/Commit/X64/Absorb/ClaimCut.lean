module

public import ProverAsm.Commit.X64.Absorb.Cuts

/-!
# `MerkleBuilder::absorb`: the cut at the load of the `Once` word

`c8`'s walk to the claim goes through `absorb`'s load of the `Once` word (`movl 304(%rdi), %eax`). `cLd` is the cut at
the load, and `cutsLd` are the cuts with it, so a walk stops before the load.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- **At the load of the `Once` word**: the claim's registers and words, and the builder in RDI too. -/
def cLd : Cut2 where
  i := 80
  rs := rs3
  regs := (.rdi, .ptr 1 0) :: claimRegs
  words := pushW ++ gotW ++ claimW
  dirty := [(0, 0, fsz)]
  labels := [(gotLabel "memcpy", 2)]
  ro := [2]

/-- The cuts, with `cLd`. -/
def cutsLd : List Nat := 80 :: cuts

end

end ProverAsm.Commit.X64.Absorb
