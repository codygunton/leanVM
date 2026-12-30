import ProverAsm.Wave0.Cert.LoadName
import ProverAsm.Wave0.Cert.Ext1
import ProverAsm.Wave0.Cert.TabsLit

/-! # The assembler-local names of `proverExtern`: the kernel's checks (depends on the pinned lists) -/

namespace Wave0.Cert

noncomputable section

open NativeRustc.Binary.Elf64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64 Wave0.Host

/-- An external name that begins with `.L` is no checked label of `lay0` and does not end in `L`. -/
noncomputable def freeN (k _ _ : Nat) : Bool := !dotK k || ((labels0.get k).isNone && !Nat.beq (lastK k k) 77)

/-- The names of the fifth clause's four classes. -/
noncomputable def classes : List Label := proverLoaderSyms ++ (proverPltLabels ++ (runtimeSyms ++ proverModelOnlyLabels))

def dotCount : KTree → Nat
  | .tip => 0
  | .node k _ _ l r => (bif dotK k then 1 else 0) + dotCount l + dotCount r

#kernel_true sy_nodot : sy0.all fun k => !dotK k.key
#kernel_true ext_free : allNodes freeN ext0
#kernel_true class_nodot : classes.all fun l => !dotK (labelKey l)
-- `ext0` is the tree of `proverExtern`'s 1,147 names
#kernel_true ext_dots : Nat.beq (dotCount ext0) 1029

/-- One of the 18 names that packet B1 of `h4-split` leaves unbound too. -/
def heldLocal : Label := ".Lanon.0e00032d7fdf1d0fe2533a7209ff0aa2.12"

#kernel_true held_in : (ext0.get (labelKey heldLocal)).isSome
#kernel_true held_dot : dotK (labelKey heldLocal)

end

end Wave0.Cert
