import Bridge.ProverX64V3Clmul.Code.Execute.HintsGPowClosure02
import ProverX64V3Clmul.Hints.Extend.Blocks
open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.HintsGPowClosure02
def lab : Label := ".LCPI546_0"
sym_part e5 := exec b5 (init [1384, 16, 8] [(.rsp, .ptr 0 8)] [(lab, 1)] [alignFact 1 16] [(.bin .add .W64 (.load 0 688 8) (.lit 16376), 2, 0)])
def P : Sym := ProverX64V3Clmul.Hints.ExtendProof.mulTG [.load 1 0 8, .load 1 8 8] (.load 2 0 8) (.load 0 1320 8) (.lit 27)
#eval [e5.out.reg .rdi == some (.bin .xor .W64 (.bin .and .W64 (.bin .sar .W64 P (.lit 63)) (.lit 27)) (.bin .add .W64 P P)),
  e5.out.reg .rdi == some (.bin .xor .W64 (.bin .add .W64 P P) (.bin .and .W64 (.bin .sar .W64 P (.lit 63)) (.lit 27))),
  e5.out.reg .rdi == some (.bin .xor .W64 (.bin .and .W32 (.bin .sar .W64 P (.lit 63)) (.lit 27)) (.bin .add .W64 P P)),
  e5.out.reg .rdi == some (.bin .xor .W64 (.bin .add .W64 P P) (.bin .and .W32 (.bin .sar .W64 P (.lit 63)) (.lit 27)))]
#eval match e5.out.reg .rdi with | some (.bin op w a b) => (op, w, a == P, b == P, match a with | .bin o2 w2 _ _ => (o2, w2) | _ => (.add, .W8), match b with | .bin o2 w2 _ _ => (o2, w2) | _ => (.add, .W8)) | _ => default
