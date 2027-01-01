import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
import Bridge.Elf.X64.Basic

/-!
# Places inside the two walks, by the labels of the pinned assembly

`walkCut`: a directive of `walk::<Mem>` or `walk::<Segment>`, counted from a named block. C6.12, C6.15 and C6.16 name the places inside the handlers with it.
-/

namespace Deployment.C6.Target

open NativeRustcX64
open ProverX64V3Clmul.Execute

/-- A directive of the placed function, at or after a named assembly block.
The offset counts directives, not x86 bytes; `.Ltmp` labels are not ingested. -/
def pinnedCut [Host] (code : List Directive) (k : Nat) (label : Label)
    (delta : Nat) (st : MachineState) : Prop :=
  ∃ i, code[i]? = some (.label label) ∧ i + delta < code.length ∧
    st.pc = Host.addrOf (k + i + delta)

def walkCode (seg : Bool) : List Directive :=
  if seg then SegmentsSegment.code else ExecuteMem.code

def walkBlock (seg : Bool) (n : Nat) : Label :=
  if seg then s!".LSegmentsSegment_{n}" else s!".LExecuteMem_{n}"

def walkCut [Host] (seg : Bool) (k n delta : Nat) (st : MachineState) : Prop :=
  pinnedCut (walkCode seg) k (walkBlock seg n) delta st

end Deployment.C6.Target
