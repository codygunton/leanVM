import ProverAsm.Wave0.Cert.ElfCert

/-!
# The one jump through `_Unwind_Resume`'s slot (the image alone)

The checker reads each of the 1,475,340 places of the executable segment. `#scan_chunks a b` certifies the parts `a` to
`b - 1`, 4,096 places each.
-/

namespace Wave0.Cert

open Lean Elab Command NativeRustc.Binary.Elf64 NativeRustc.ElfWitness

/-- The slot of `_Unwind_Resume`, and its stub. -/
def unwSlot : Nat := 0x1a5dd8
def unwStub : Nat := 45200

/-- `n` places from the place `i`: the hits before it are `acc`, after them `acc'`. -/
noncomputable def scanOk (n i : Nat) (acc acc' : List Nat) : Bool :=
  natsEq (P.scanRipJmpsAux (win imgTree 0 imgSize) 0xb000 0xb000 unwSlot n i acc) acc'

theorem scan_step {a b k m : Nat} {acc acc' : List Nat}
    (h : P.scanRipJmpsAux (win imgTree 0 imgSize) 0xb000 0xb000 unwSlot a 0 [] = acc) (hc : scanOk k a acc acc' = true)
    (hb : a + k = b) (hm : m = b) : P.scanRipJmpsAux (win imgTree 0 imgSize) 0xb000 0xb000 unwSlot m 0 [] = acc' := by
  subst hm hb
  rw [scan_add, h, Nat.zero_add]
  exact natsEq_eq hc

def scanTotal : Nat := 0x168311 - 5

elab "#scan_chunks " a:num b:num : command => do
  for k in (List.range b.getNat).drop a.getNat do
    let i := 4096 * k
    let n := min 4096 (scanTotal - i)
    let acc ← if k == 0 then `(([] : List Nat)) else `([unwStub])
    let t ← `(scanOk $(quote n) $(quote i) $acc [unwStub])
    liftTermElabM do kernelTrue (`Wave0.Cert ++ Name.mkSimple s!"scan_{k}") (← elabBool t)

end Wave0.Cert
