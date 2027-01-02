module

public import ProverX64V3Clmul.Whir.LigeroOpen.LevelCuts
import all ProverX64V3Clmul.Whir.LigeroOpen.LevelCuts
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Calls
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`, the loop over the tree's levels: the edges' checks
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk

set_option Elab.async false

@[expose] public section

/-! ## The siblings' digests -/

def s644 : List (Nat × Sym) := [(48, .un .ctz .W64 (.var 43)), (49, .bin .sub .W64 (.lit 18446744073709551608) (.var 38)), (50, .bin .shr .W64 (.bin .add .W64 (.var 43) (.var 43)) (.var 28)), (51, .bin .add .W64 (.var 43) (.var 43)),
  (52, .bin .add .W64 (.var 44) (.var 44)), (53, .lit 0), (54, .var 39)]
/-- The logarithm of a group's nodes. -/
def wS : Sym := .bin .and .W32 (.bin .sub .W32 (.un .trunc .W32 (.var 28)) (.var 53)) (.lit 63)
def s683 : List (Nat × Sym) := [(55, .bin .shl .W64 (.lit 18446744073709551615) wS), (56, .bin .sub .W64 (.var 50) (.bin .shr .W64 (.var 51) (.var 53))), (57, .bin .sub .W64 (.var 52) (.bin .shr .W64 (.var 52) (.var 53))),
  (58, pw (.var 38) (.var 54)), (59, wS), (60, .var 38), (68, .bin .mul .W64 (.var 54) (.lit 8))]
def s721 : List (Nat × Sym) := [(60, .bin .add .W64 (.lit 8) (.var 60))]
/-- The sibling of the node. -/
def yS : Sym := .bin .xor .W64 (.load 4 0 8) (.lit 1)
def s725 : List (Nat × Sym) := [(61, yS), (62, .lit 0), (63, .var 54), (70, pw (.var 38) (.bin .add .W64 (half (.var 54)) (.lit 0)))]
def s725o : List (Nat × Sym) := [(61, yS), (62, .lit 0), (70, .var 38)]
/-- A step of a search for `a`: what is left, and where it starts. -/
def lfT : Sym := .bin .sub .W64 (.var 63) (half (.var 63))
def bsT (a : Sym) : Sym := .ite (.and (.not (.cmp .ult .W64 (.load 4 0 8) a)) (.not (.cmp .eq .W64 (.load 4 0 8) a))) (.var 62) (.bin .add .W64 (half (.var 63)) (.var 62))
def s737 : List (Nat × Sym) := [(62, bsT (.var 61)), (63, lfT), (70, pw (.var 38) (.bin .add .W64 (half lfT) (bsT (.var 61))))]
def s737e : List (Nat × Sym) := [(62, bsT (.var 61)), (70, pw (.var 38) (bsT (.var 61)))]
def s747t : List (Nat × Sym) := [(65, .bin .add .W64 (.var 56) (.var 61)), (66, .var 46)]
def s747o : List (Nat × Sym) := [(62, .lit 0), (64, .bin .shr .W64 (.var 61) (.var 59)), (70, .var 34)]
def s747l : List (Nat × Sym) := [(62, .lit 0), (63, .var 35), (64, .bin .shr .W64 (.var 61) (.var 59)), (70, pw (.var 34) (.bin .add .W64 (half (.var 35)) (.lit 0)))]
def s761 : List (Nat × Sym) := [(62, bsT (.var 64)), (63, lfT), (70, pw (.var 34) (.bin .add .W64 (half lfT) (bsT (.var 64))))]
def s761e : List (Nat × Sym) := [(62, bsT (.var 64)), (70, pw (.var 34) (bsT (.var 64)))]
/-- The digest's place in the local tree. -/
def ixS : Sym := .bin .add .W64 (.bin .shl .W64 (.var 62) (.var 59)) (.bin .add .W64 (.var 57) (.bin .and .W64 (.un .not .W64 (.var 55)) (.var 61)))
def s782 : List (Nat × Sym) := [(65, ixS), (66, .var 36)]
def s796 : List (Nat × Sym) := [(70, adS)]
def s808 : List (Nat × Sym) := [(70, nxT)]
def s709 : List (Nat × Sym) := [(42, .bin .add .W64 (.var 42) (.lit 1))]
def m798 : List (Nat × Nat × Nat) := [(0, 104, 41), (0, 112, 40)]

theorem e644 : edgeC 656 s644 c643 c683 w644.S1 = true := by decide +kernel
theorem e683 : edgeC 656 s683 c683 c725 w683.S1 = true := by decide +kernel
theorem e721 : edgeC 656 s721 c721 c725 w721.S0 = true := by decide +kernel
theorem e721e : edgeC 656 [] c721 c811 w721.S0 = true := by decide +kernel
theorem e725 : edgeC 656 s725 c725 c737 w725.S0 = true := by decide +kernel
theorem e725o : edgeC 656 s725o c725 c747 w725.S1 = true := by decide +kernel
theorem e737 : edgeC 656 s737 c737 c737 w737.S0 = true := by decide +kernel
theorem e737e : edgeC 656 s737e c737 c747 w737.S0 = true := by decide +kernel
theorem e747 : edgeC 656 [] c747 c721 w747.S0 = true := by decide +kernel
theorem e747t : edgeC 656 s747t c747 c793 w747.S2 = true := by decide +kernel
theorem e747o : edgeC 656 s747o c747 c782 w747.S3 = true := by decide +kernel
theorem e747l : edgeC 656 s747l c747 c761 w747.S3 = true := by decide +kernel
theorem e761 : edgeC 656 s761 c761 c761 w761.S0 = true := by decide +kernel
theorem e761e : edgeC 656 s761e c761 c782 w761.S0 = true := by decide +kernel
theorem e782 : edgeC 656 s782 c782 c793 w782.S2 = true := by decide +kernel
theorem e793 : callC 656 [] [(.rax, 67)] c793 c796 w793.S0 [] [] = true := by decide +kernel
theorem r793 : w793.S0.reg .rsp = some (.ptr 0 0) ∧ w793.S0.reg .rdi = some (.lit 32) := by decide +kernel
theorem r796 : w796.S0.reg .rdi = some (.lit 1) := by decide +kernel
theorem e796t : edgeC 656 s796 c796 c798t w796.S1 = true := by decide +kernel
theorem e796l : edgeC 656 s796 c796 c798l w796.S1 = true := by decide +kernel
theorem e798t : edgeC 656 s808 c798t c709 w798t.S0 [(5, 0, 32)] = true := by decide +kernel
theorem e798l : edgeC 656 s808 c798l c709 w798l.S0 [(5, 0, 32)] = true := by decide +kernel
theorem g798t : callC 656 [] [] c798t c808 w798t.S1 [(5, 0, 32)] [(0, 104, 120)] m798 = true := by decide +kernel
theorem g798l : callC 656 [] [] c798l c808 w798l.S1 [(5, 0, 32)] [(0, 104, 120)] m798 = true := by decide +kernel
theorem r798t : w798t.S1.reg .rsp = some (.ptr 0 0) ∧ w798t.S1.reg .rdi = some (.ptr 0 104) := by decide +kernel
theorem r798l : w798l.S1.reg .rsp = some (.ptr 0 0) ∧ w798l.S1.reg .rdi = some (.ptr 0 104) := by decide +kernel
theorem w4t : ∀ S ∈ [w798t.S0, w798t.S1, w798l.S0, w798l.S1], ∀ j < 4, ∀ t < 8, findWrite 5 (8 * j + t) S.mem = some (.load 4 (8 * j) 8, t) := by decide +kernel
theorem w41 : ∀ S ∈ [w798t.S1, w798l.S1], ∀ t < 8, findWrite 0 (104 + t) S.mem = some (.var 41, t) ∧ findWrite 0 (112 + t) S.mem = some (.var 40, t) := by decide +kernel
theorem e808 : edgeC 656 s808 c808 c709 w808.S0 = true := by decide +kernel
theorem e709 : edgeC 656 s709 c709 c721 w709.S0 [(4, 0, 24)] = true := by decide +kernel
theorem m709 : ∀ t < 8, findWrite 4 (0 + t) w709.S0.mem = some (.lit 32, t) ∧ findWrite 4 (8 + t) w709.S0.mem = some (.var 67, t) ∧ findWrite 4 (16 + t) w709.S0.mem = some (.lit 32, t) := by decide +kernel

/-! ## The known nodes become their parents -/

/-- The bits in which the two nodes differ. -/
def x01 : Sym := .bin .xor .W64 (.load 4 0 8) (.load 4 8 8)
def s811 : List (Nat × Sym) := [(61, .lit 1), (62, .bin .add .W64 (.var 38) (.lit 8))]
def s817n : List (Nat × Sym) := [(63, .bin .add .W64 (.var 54) (.lit 18446744073709551614)), (61, .lit 0)]
def s817y : List (Nat × Sym) := [(61, .lit 2), (62, .lit 1)]
def s832e : List (Nat × Sym) := [(61, .var 54), (62, .bin .add .W64 (.var 38) (.var 68))]
def s832 : List (Nat × Sym) := [(70, .bin .add .W64 (pw (.var 38) (.var 61)) (.lit 8))]
def s834n : List (Nat × Sym) := [(61, .bin .add .W64 (.var 61) (.lit 1))]
def s834e : List (Nat × Sym) := [(61, .bin .add .W64 (.lit 2) (.var 61)), (62, pw (.var 38) (.bin .add .W64 (.lit 2) (.var 61)))]
def s834y : List (Nat × Sym) := [(61, .bin .add .W64 (.var 61) (.lit 3)), (62, .bin .add .W64 (.lit 2) (.var 61))]
/-- The places at the end of the kept nodes, for `w` kept ones. -/
def kpS (w : Sym) : Sym := .bin .add .W64 (pw (.var 38) w) (.lit 18446744073709551608)
def s845 : List (Nat × Sym) := [(63, .bin .add .W64 (.var 61) (.lit 1))]
def s845o : List (Nat × Sym) := [(63, .bin .add .W64 (.var 61) (.lit 1)), (70, kpS (.var 62)), (71, pw (.var 38) (.var 61))]
def s850 : List (Nat × Sym) := [(61, .var 63)]
def s850p : List (Nat × Sym) := [(61, .var 63), (62, .bin .add .W64 (.var 62) (.lit 1))]
def s860 : List (Nat × Sym) := [(70, kpS (.var 62)), (71, pw (.var 38) (.var 61))]
def s860e : List (Nat × Sym) := [(61, .var 62), (62, pw (.var 38) (.var 62))]
def s869 : List (Nat × Sym) := [(61, .bin .add .W64 (.lit 2) (.var 61)), (70, kpS (.var 62)), (71, pw (.var 38) (.bin .add .W64 (.lit 2) (.var 61)))]
def s873 : List (Nat × Sym) := [(71, .bin .add .W64 (.lit 8) (.var 71))]
def s873p : List (Nat × Sym) := [(62, .bin .add .W64 (.var 62) (.lit 1)), (70, .bin .add .W64 (.lit 8) (.var 70)), (71, .bin .add .W64 (.lit 8) (.var 71))]
def s881p : List (Nat × Sym) := [(62, .bin .add .W64 (.var 62) (.lit 1))]

theorem e811e : edgeC 656 s811 c811 c898 w811.S0 = true := by decide +kernel
theorem e811 : edgeC 656 [] c811 c817 w811.S0 = true := by decide +kernel
theorem e817n : edgeC 656 s817n c817 c832 w817.S0 = true := by decide +kernel
theorem e817y : edgeC 656 s817y c817 c845 w817.S1 = true := by decide +kernel
theorem e817e : edgeC 656 s811 c817 c898 w817.S1 = true := by decide +kernel
theorem e832e : edgeC 656 s832e c832 c898 w832.S0 = true := by decide +kernel
theorem e832 : edgeC 656 s832 c832 c834 w832.S1 = true := by decide +kernel
theorem e834n : edgeC 656 s834n c834 c832 w834.S0 = true := by decide +kernel
theorem e834e : edgeC 656 s834e c834 c898 w834.S1 = true := by decide +kernel
theorem e834y : edgeC 656 s834y c834 c845 w834.S2 = true := by decide +kernel
theorem e845 : edgeC 656 s845 c845 c860 w845.S0 = true := by decide +kernel
theorem e845o : edgeC 656 s845o c845 c850 w845.S0 = true := by decide +kernel
theorem e850 : edgeC 656 s850 c850 c860 w850.S0 = true := by decide +kernel
theorem e850p : edgeC 656 s850p c850 c860 w850.S1 [(5, 8, 16)] = true := by decide +kernel
theorem e860 : edgeC 656 s860 c860 c873 w860.S0 = true := by decide +kernel
theorem e860e : edgeC 656 s860e c860 c898 w860.S2 = true := by decide +kernel
theorem e869 : edgeC 656 s869 c869 c873 w869.S2 = true := by decide +kernel
theorem e869e : edgeC 656 s860e c869 c898 w869.S1 = true := by decide +kernel
theorem e873 : edgeC 656 s873 c873 c881 w873.S0 = true := by decide +kernel
theorem e873p : edgeC 656 s873p c873 c881 w873.S1 [(5, 8, 16)] = true := by decide +kernel
theorem e881 : edgeC 656 [] c881 c869 w881.S0 = true := by decide +kernel
theorem e881p : edgeC 656 s881p c881 c869 w881.S1 [(5, 8, 16)] = true := by decide +kernel
theorem mPush : ∀ S ∈ [w850.S1, w873.S1, w881.S1], ∀ t < 8, findWrite 5 (8 + t) S.mem = some (.load 4 0 8, t) := by decide +kernel

/-! ## The numbers are halved -/

/-- The count of the numbers, as the code makes it again. -/
def ctS : Sym := .bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.var 62) (.var 49)) (.lit 3)) (.lit 1)
def mk4 (a : Sym) : Sym := .bin .and .W64 (.lit 4611686018427387900) a
def mk16 (a : Sym) : Sym := .bin .and .W64 a (.lit 4611686018427387888)
def s898o : List (Nat × Sym) := [(65, .var 38)]
def s898x : List (Nat × Sym) := [(63, ctS), (64, mk16 ctS), (65, pw (.var 38) (mk16 ctS)), (66, .lit 0), (70, .var 38)]
def s898f : List (Nat × Sym) := [(63, ctS), (64, mk4 ctS), (65, pw (.var 38) (mk4 ctS)), (66, .lit 0), (70, .var 38)]
def s918 : List (Nat × Sym) := [(66, .bin .add .W64 (.lit 16) (.var 66)), (70, pw (.var 38) (.bin .add .W64 (.lit 16) (.var 66)))]
def s918f : List (Nat × Sym) := [(64, mk4 (.var 63)), (65, pw (.var 38) (mk4 (.var 63))), (66, .var 64), (70, pw (.var 38) (.var 64))]
def s944 : List (Nat × Sym) := [(66, .bin .add .W64 (.lit 4) (.var 66)), (70, pw (.var 38) (.bin .add .W64 (.lit 4) (.var 66)))]
def s954 : List (Nat × Sym) := [(65, .bin .add .W64 (.lit 8) (.var 65))]
def s676 : List (Nat × Sym) := [(53, .bin .add .W64 (.var 53) (.lit 1)), (54, .var 61)]

theorem e898o : edgeC 656 s898o c898 c954 w898.S0 = true := by decide +kernel
theorem e898x : edgeC 656 s898x c898 c918 w898.S1 = true := by decide +kernel
theorem e898f : edgeC 656 s898f c898 c944 w898.S2 = true := by decide +kernel
theorem e918 : edgeC 656 s918 c918 c918 w918.S0 [(4, 0, 128)] = true := by decide +kernel
theorem e918e : edgeC 656 [] c918 c676 w918.S1 [(4, 0, 128)] = true := by decide +kernel
theorem e918o : edgeC 656 [] c918 c954 w918.S2 [(4, 0, 128)] = true := by decide +kernel
theorem e918f : edgeC 656 s918f c918 c944 w918.S3 [(4, 0, 128)] = true := by decide +kernel
theorem e944 : edgeC 656 s944 c944 c944 w944.S0 [(4, 0, 32)] = true := by decide +kernel
theorem e944e : edgeC 656 [] c944 c676 w944.S1 [(4, 0, 32)] = true := by decide +kernel
theorem e944o : edgeC 656 [] c944 c954 w944.S1 [(4, 0, 32)] = true := by decide +kernel
theorem e954 : edgeC 656 s954 c954 c954 w954.S0 [(4, 0, 8)] = true := by decide +kernel
theorem e954e : edgeC 656 [] c954 c676 w954.S0 [(4, 0, 8)] = true := by decide +kernel
theorem e676 : edgeC 656 s676 c676 c683 w676.S0 = true := by decide +kernel
theorem e676e : edgeC 656 [] c676 c960 w676.S0 = true := by decide +kernel
theorem m918 : ∀ S ∈ [w918.S0, w918.S1, w918.S2, w918.S3], ∀ j < 16, ∀ t < 8, findWrite 4 (8 * j + t) S.mem = some (half (.load 4 (8 * j) 8), t) := by decide +kernel
theorem m944 : ∀ S ∈ [w944.S0, w944.S1], ∀ j < 4, ∀ t < 8, findWrite 4 (8 * j + t) S.mem = some (half (.load 4 (8 * j) 8), t) := by decide +kernel
theorem m954 : ∀ t < 8, findWrite 4 (0 + t) w954.S0.mem = some (half (.load 4 0 8), t) := by decide +kernel

end

end ProverX64V3Clmul.Whir.LigeroOpen
