module

public import Kraken.X64.Parser
public meta import Kraken.X64.Parser

/-!
# A `getenv` of the witness's C library

It returns null for each name: no variable is set.
-/

namespace ProverAsm.Runtime.LibcWitness

open Kraken.X64.Parser

@[expose] public section

def gv0 : List Directive := ⸨prog|
getenv:
  xorl %eax, %eax ⸩

def gv1 : List Directive := ⸨prog|
  retq ⸩

/-- The two blocks of `getenv`. -/
def getenvBlocks : List (List Directive) := [gv0, gv1]

/-- **`getenv`**: it returns null. -/
def getenvCode : List Directive := getenvBlocks.flatten

end

end ProverAsm.Runtime.LibcWitness
