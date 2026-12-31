module

public import ProverAsm.Runtime.X64.FileFast

/-!
# A file with one byte changed

The controls of the certificate (`ProverAsm.P02Cert.Refused`, `RefusedCode`) change one byte of the file's tree and ask that the same test is refused.
`flipByte t o` is the tree `t` with the lowest bit of the byte at `o` changed.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.ElfWitness

@[expose] public section

/-- The leaf `n` of the tree, set to `v` (the index is read as `NatTree.get` reads it). -/
def setLeaf : NatTree → Nat → Nat → NatTree
  | .leaf _, _, v => .leaf v
  | .node l r, n, v => if n % 2 == 0 then .node (setLeaf l (n / 2) v) r else .node l (setLeaf r (n / 2) v)

/-- The tree of a file (1,024 bytes in a leaf, least significant first) with the lowest bit of the byte at `o` changed. -/
def flipByte (t : NatTree) (o : Nat) : NatTree :=
  setLeaf t (o / 1024) (Nat.xor (t.get (o / 1024)) (2 ^ (8 * (o % 1024))))

/-- The context of a file (`ProverAsm.Runtime.X64.Ctx`) with that byte changed. -/
def flipC (C : ProverAsm.Runtime.X64.Ctx) (o : Nat) : ProverAsm.Runtime.X64.Ctx := { C with t := flipByte C.t o }

/-- The relocations of a tree, with the addend of the one at the address `off` raised by `d`. -/
def bumpRel (off d : Nat) : ProverAsm.Runtime.X64.RTree → ProverAsm.Runtime.X64.RTree
  | .leaf lo hi rs => .leaf lo hi (rs.map fun r ↦ if r.offset == off then { r with addend := r.addend + Int64.ofNat d } else r)
  | .node lo hi l r => .node lo hi (bumpRel off d l) (bumpRel off d r)

/-- The context of a file with the addend of the relocation at `off` raised by `d`. -/
def bumpC (C : ProverAsm.Runtime.X64.Ctx) (off d : Nat) : ProverAsm.Runtime.X64.Ctx := { C with rels := bumpRel off d C.rels }

end

end ProverAsm.P02CertSrc
