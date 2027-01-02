import ProverX64V3Clmul.Whir.JoinBytes.Edges
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk ProverX64V3Clmul.Whir.JoinBytes
def A1 : Cut2 := L.cut 421 [] [] [(5, 24)] [(.rsp, .ptr 0 8)] W (aliases := [(.var 5, 3, 0)])
def A2 : Cut2 := L.cut 421 [] [] [] [(.rsp, .ptr 0 8), (.rbx, .lit 0)] W
def A3 : Cut2 := L.cut 421 [] [] [] [(.rsp, .ptr 0 8)] W
def A4 : Cut2 := L.cut 421 [] [] [] [(.rsp, .ptr 0 8)] []
#eval (w194.S2.reg .rbx, w194.S2.reg .r13, w194.S2.reg .rsp, callC 256 [] [] c194 A1 w194.S2 [] [], callC 256 [] [] c194 A2 w194.S2 [] [], callC 256 [] [] c194 A3 w194.S2 [] [], callC 256 [] [] c194 A4 w194.S2 [] [])
example [Kraken.Labels] (A : Cut2) (g : Nat → BitVec 64) (d : MachineData) (ret b : BitVec 64) (v : UInt8) (h : d.dmem.get? b = some v) (hb : (A.regions g)[3]? = some (b, 1)) :
    NativeRustcX64.Sym.byteOf ((byS 3).eval (A.env g d ret)) 0 = v := by
  show NativeRustcX64.Sym.byteOf (UnOp.apply (.zext .W8) .W32 ((Sym.load 3 0 1).eval (A.env g d ret))) 0 = v
  have : (Sym.load 3 0 1).eval (A.env g d ret) = BitVec.ofNat 64 (wordOf d.dmem (b + BitVec.ofNat 64 0) 1) := by
    sorry
  rw [this]
  trace_state
  sorry
example (y : BitVec 64) : NativeRustcX64.Sym.byteOf (UnOp.apply .trunc .W8 y) 0 = NativeRustcX64.Sym.byteOf y 0 := by
  simp [UnOp.apply, NativeRustcX64.Sym.byteOf]
#print NativeRustcX64.Sym.byteOf
#print NativeRustcX64.wordOf
