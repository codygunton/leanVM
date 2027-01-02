module

public import ProverAsm.Bus.X64.Sort.DriftB.Merge
public import ProverAsm.Bus.X64.Sort.SmallB.Fn
import ProverAsm.Heavy

/-!
# `drift::sort<&LeafBlock>`: the regions of its walks

The frame's parts as regions: `rsL` the words up to `64(%rsp)`, the flag at `68(%rsp)`, the words from `72(%rsp)` to `120(%rsp)`.
-/

namespace ProverAsm.Bus.X64.Sort.DriftB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure04

@[expose] public section

def rsL : List Rg := [{ c := 9, al := [(.reg .rsp, 8), (.bin .sub .W64 (.reg .rsp) (.lit 8), 0)] },
  { s := 4, al := [((.bin .add .W64 (.reg .rsp) (.lit 68)), 0)] },
  { c := 7, al := [((.bin .add .W64 (.reg .rsp) (.lit 72)), 0), ((.bin .add .W64 (.reg .rsp) (.lit 80)), 8), ((.bin .add .W64 (.reg .rsp) (.lit 88)), 16), ((.bin .add .W64 (.reg .rsp) (.lit 96)), 24), ((.bin .add .W64 (.reg .rsp) (.lit 104)), 32), ((.bin .add .W64 (.reg .rsp) (.lit 112)), 40), ((.bin .add .W64 (.reg .rsp) (.lit 120)), 48)] }]
/-- The entry's frame. -/
def rsN : List Rg := [{ c := 7, al := [((.reg .rsp), 48), ((.bin .sub .W64 (.reg .rsp) (.lit 8)), 40), ((.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)), 32), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)), 24), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 16), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 8), ((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 0)] },
  { c := 9, al := [((.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 728)), 8)] }, { s := 4, al := [((.bin .add .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rsp) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 728)) (.lit 68)), 0)] }]
/-- The epilogue's. -/
def rsX : List Rg := [{ c := 7, al := [((.bin .add .W64 (.lit 728) (.reg .rsp)), 0), ((.bin .add .W64 (.bin .add .W64 (.lit 728) (.reg .rsp)) (.lit 8)), 8), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 728) (.reg .rsp)) (.lit 8)) (.lit 8)), 16), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 728) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)), 24), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 728) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 32), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 728) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 40), ((.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.bin .add .W64 (.lit 728) (.reg .rsp)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)) (.lit 8)), 48)] }]
/-- The stack's word and the depth's byte at index `r9`. -/
def rsP : List Rg := rsL ++ [{ al := [((.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.bin .mul .W64 (.reg .r9) (.lit 8))) (.lit 200)), 0)] },
  { s := 1, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .r9)) (.lit 134)), 0)] }]
/-- The depth and the word below index `r9`. -/
def rsT : List Rg := rsL ++ [{ s := 1, ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.reg .r9)) (.lit 133)), 0)] },
  { ro := true, al := [((.bin .add .W64 (.bin .add .W64 (.reg .rsp) (.bin .mul .W64 (.bin .sub .W64 (.reg .r9) (.lit 1)) (.lit 8))) (.lit 200)), 0)] }]
/-- The slice's first two words at the scan, and their keys. -/
def rs2 : List Rg := rsL ++ [{ ro := true, al := [(.load 0 8 8, 0)] }, { ro := true, al := [(.bin .add .W64 (.load 0 8 8) (.lit 8), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 3 0 8) (.lit 32), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 4 0 8) (.lit 32), 0)] }]
/-- The word that a scan reads, and its key. -/
def rsSc : List Rg := rsL ++ [{ ro := true, al := [(.bin .add .W64 (.load 0 8 8) (.bin .mul .W64 (.reg .rax) (.lit 8)), 0)] }, { ro := true, al := [(.bin .add .W64 (.load 3 0 8) (.lit 32), 0)] }]

end

end ProverAsm.Bus.X64.Sort.DriftB
