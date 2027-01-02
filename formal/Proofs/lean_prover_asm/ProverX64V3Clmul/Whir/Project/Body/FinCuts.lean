module

public import ProverX64V3Clmul.Whir.Project.Body.Jumps
public import ProverX64V3Clmul.Whir.Project.Body.PjKit
public import ProverX64V3Clmul.Whir.Project.Body.FoldBits
public meta import ProverX64V3Clmul.Whir.Project.Body.Jumps
public meta import ProverX64V3Clmul.Whir.Project.Body.PjKit
public meta import ProverX64V3Clmul.Whir.Project.Body.FoldBits

/-!
# The closure of `Terms::project`: the cuts of its finish

`c4163` a pattern; `c4193` one of its claims, `c4249` eight products of the claim's sum, `c4429` the sum, `c4468` a product after the eights, `c4181` the sum goes to the row, `c4189` the next claim.
`c4528` the ring; `c4564` after the `memset`, `c4573` an element of the ring's sums, `cBit l j` bit `j` of its limb `l`, `c4586`, `c4595` the next limb; `c4606` the copy, `c4612` after it,
`c4649 n` four words added to the row, `c4665 m` one word. `c4675` the drop of the projection, `c4680` the return.

Ghosts: `93` the blocks of a lane, as the code computes them, `94` their logarithm; `195` the number of patterns, as the code finds it; `196` the pattern, `199` the place of its vector of claims, `197`,
`198` this vector, `95` its end, `200` the pattern's dots; `201` the claim's place, `96` the claim, `97`–`99` its range. `100`–`147` the words of eight entries of `gamma` and eight dots, `148`–`153` the sums
before the reduction; `160`, `161` the entries' and the dots' places, `162` the turn, `163` the turns that are left, `164`, `165` the number of products, `166`, `167` the eights. `168`–`173` the same for a product
after the eights, `174`–`176` the reduced sum; `177` the row's entry. `178`, `179` the element of the sums and its offset, `180` its place, `181`–`183` its limbs, `184` the bit of the element; `185` the row's entry,
`186`, `187` the code's count of the vector turns and their end, `188`–`191` a register's words.
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Project.Walk

set_option Elab.async false

@[expose] public section

/-- The division of 32 bits, before RAX is cut to its low half. -/
def c4133p : Cut2 := cut 4133 [] [] [] (rY ++ [(.rcx, .var 64), (.rax, .var 65), (.rdx, .lit 0)]) fy

/-- The words of the frame from the first pattern on. -/
def wZ : List Write :=
  [loc 264 (.var 34), loc 112 (.var 53), loc 48 n53, loc 56 (.var 75), loc 80 (.var 53), loc 8 (.var 70), loc 64 (.lit 1), loc 120 (.var 48), loc 136 (.var 49), loc 144 (.var 195), loc 152 (.var 71),
    loc 160 (.var 62), loc 168 (.var 23), loc 176 (.var 94), loc 184 (.var 64), loc 376 (.var 63), loc 504 (.var 22), loc 520 (.var 65), loc 528 (.var 70), loc 544 (.lit 64), loc 552 (.var 71),
    loc 568 (.var 31), loc 576 (.var 72), loc 592 (.lit 1), loc 600 (.var 73), loc 616 (.lit 1), loc 624 (.var 74)]

def rX : List (Reg64 × Sym) := [(.rsi, .var 51), (.r13, .var 50), (.rdx, .var 93)]
def r9h : Reg64 × Sym := (.r9, .var 63)
def patP : Sym := .bin .add .W64 (.var 34) (.bin .mul .W64 (.var 196) (.lit 120))

def c4163p : Cut2 := cut 4163 [] [] [] (rX ++ [r9h, (.rax, .var 196)]) wZ
def c4163 : Cut2 := cut 4163 [(199, 16)] [] [] (rX ++ [r9h, (.rax, .var 196)]) (wZ ++ [⟨33, 0, 8, .var 197⟩, ⟨33, 8, 8, .var 198⟩]) [] [(patP, 33, -32)]

def wC : List Write := loc 72 (.var 196) :: loc 40 (.var 200) :: wZ
def rC4 : List (Reg64 × Sym) := rX ++ [(.r14, .var 201), (.r12, .var 95)]
def c4189 : Cut2 := cut 4189 [] [] [] (rC4 ++ [r9h]) wC
def c4193p : Cut2 := cut 4193 [] [] [] (rC4 ++ [r9h]) wC
def c4193 : Cut2 := cut 4193 [(201, 8), (97, 16)] [] [] (rC4 ++ [r9h]) (wC ++ [⟨33, 0, 8, .var 96⟩, ⟨34, 0, 8, .var 98⟩, ⟨34, 8, 8, .var 99⟩]) []
  [(.var 201, 33, 0), (.bin .add .W64 (.var 50) (.bin .shl .W64 (.var 96) (.lit 4)), 34, 0)]

/-- The sums before the reduction. -/
def acR : List (RegMm × List Sym) := [(.mm8, [.var 148, .var 150]), (.mm2, [.var 149, .var 151]), (.mm3, [.var 152, .var 153])]
def rD : List (Reg64 × Sym) := rC4 ++ [(.rdi, .var 96), (.r8, .var 160), (.r9, .var 161), (.r11, .var 164), (.r10, .var 165)]
/-- `192 k`, as the code finds it. -/
def o192 : Sym := .bin .add .W64 (.bin .shl .W64 (.var 162) (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 (.var 162) (.lit 6)) (.lit 2))
def c4249p : Cut2 := cut 4249 [] [] [] (rD ++ [(.rbx, .var 162), (.rbp, .var 163)]) wC acR
def eltW : List Write := (List.range 24).map (fun j ↦ ⟨33, 8 * j, 8, .var (100 + j)⟩) ++ (List.range 24).map fun j ↦ ⟨34, 8 * j, 8, .var (124 + j)⟩
def c4249 : Cut2 := cut 4249 [(166, 192)] [] [(167, 192)] (rD ++ [(.rbx, .var 162), (.rbp, .var 163)]) (wC ++ eltW) acR
  [(.bin .add .W64 (.var 160) o192, 33, 0), (.bin .add .W64 (.var 161) o192, 34, 0)]
def c4429 : Cut2 := cut 4429 [] [] [] rD wC acR

/-- The reduced sum. -/
def vE : List (RegMm × List Sym) := [(.mm2, [.var 174, .var 175])]
def rE : List (Reg64 × Sym) := rC4 ++ [(.rdi, .var 96), (.rbp, .var 176)]
def o24 : Sym := .bin .add .W64 (.bin .shl .W64 (.var 170) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.var 170) (.lit 3)) (.lit 2))
def rG : List (Reg64 × Sym) := rE ++ [(.r8, .var 168), (.r9, .var 169), (.r11, .var 170), (.rcx, .var 171)]
def v9 : RegMm × List Sym := (.mm9, (List.range 2).map fun i ↦ .lit (leWord (((cstL.getD 0 ("", [], 0)).2.1.drop (8 * i)).take 8)))
def c4468p : Cut2 := cut 4468 [] [] [] rG wC (v9 :: vE)
def c4468 : Cut2 := cut 4468 [(172, 24)] [] [(173, 24)] rG wC (v9 :: vE) [(.bin .add .W64 (.var 168) o24, 33, 0), (.bin .add .W64 (.var 169) o24, 34, 0)]

/-- The row's entry. -/
def rowA : Sym := .bin .add .W64 (.var 75) (.bin .mul .W64 (.bin .add .W64 (.var 96) (.bin .mul .W64 (.var 96) (.lit 2))) (.lit 8))
def c4181p : Cut2 := cut 4181 [] [] [] rE wC vE
def c4181 : Cut2 := cut 4181 [] [] [(177, 24)] rE wC vE [(rowA, 33, 0)]

/-! ## The ring -/

def c4528 : Cut2 := cut 4528 [] [] [] [] wZ (ret := 4564)
/-- The row's end. -/
def endP : Reg64 × Sym := (.r12, .bin .add .W64 (.var 75) (.bin .mul .W64 (.bin .add .W64 (.var 53) (.bin .mul .W64 (.var 53) (.lit 2))) (.lit 8)))
def rN : List (Reg64 × Sym) := [(.rbx, .lit 1), endP, (.r15, .lit 1), (.rbp, .var 59)]
def wN : List Write := loc 416 (.var 35) :: wZ
def rO : List (Reg64 × Sym) := rN ++ [(.r13, .var 71), (.r14, .lit 1)]
def c4564 : Cut2 := cut 4564 [] [] [] rO wN
def rI : List (Reg64 × Sym) := rO ++ [(.rcx, .var 178), (.rax, .var 179)]
def c4573p : Cut2 := cut 4573 [] [] [] rI wN
def c4573 : Cut2 := cut 4573 [] [] [(180, 24)] rI wN [] [(.bin .add .W64 (.var 71) (.var 179), 33, 0)]
/-- Bit `j` of limb `l`, the limb's bits that are left in ghost `181 + l`. -/
def cBit (l j : Nat) : Cut2 :=
  cut ([4583, 4592, 4601].getD l 0) [] [] [] (rI ++ [(.rsi, .var 184), (.rdx, .var 183)] ++
    if l = 0 then [(.r9, .lit j), (.r8, .var 181), (.rdi, .var 182)] else if l = 1 then [(.r8, .lit j), (.rdi, .var 182)] else [(.rdi, .lit j)]) wN
/-- The same before the index is known. -/
def cBitp (l : Nat) : Cut2 :=
  cut ([4583, 4592, 4601].getD l 0) [] [] [] (rI ++ [(.rsi, .var 184), (.rdx, .var 183)] ++
    if l = 0 then [(.r9, .un .ctz .W64 (.var 181)), (.r8, .var 181), (.rdi, .var 182)] else if l = 1 then [(.r8, .un .ctz .W64 (.var 182)), (.rdi, .var 182)] else [(.rdi, .un .ctz .W64 (.var 183))]) wN
def c4586 : Cut2 := cut 4586 [] [] [] (rI ++ [(.rsi, .var 184), (.rdx, .var 183), (.rdi, .var 182)]) wN
def c4595 : Cut2 := cut 4595 [] [] [] (rI ++ [(.rsi, .var 184), (.rdx, .var 183)]) wN
def c4606 : Cut2 := cut 4606 [] [] [] rN wN (ret := 4612)
def c4612 : Cut2 := cut 4612 [] [] [] (rN ++ [(.r13, .ptr 0 3776)]) wN

def rM : List (Reg64 × Sym) := [(.rbx, .lit 1), endP, (.r15, .lit 1), (.rdi, .var 53)]
/-- The register of which a vector turn reads two words that it does not use. -/
def v0 : List (RegMm × List Sym) := [(.mm0, [.var 188, .var 189, .var 190, .var 191])]
def c4649p : Cut2 := cut 4649 [] [] [] (rM ++ [(.rax, .var 185), (.rcx, .var 186), (.rdx, .var 187), (.rsi, .lit 0)]) wN v0
def c4649 (n : Nat) : Cut2 := cut 4649 [] [] [(185, 96)] (rM ++ [(.rax, .var 185), (.rcx, .lit 188), (.rdx, .var 187), (.rsi, .lit (4 * n))]) wN v0 [(.var 185, 33, 0)]
def c4665 (m : Nat) : Cut2 := cut 4665 [] [] [(185, 24)] (rM ++ [(.rax, .var 185), (.rcx, .lit m)]) wN [] [(.var 185, 33, 0)]
def c4675 : Cut2 := cut 4675 [] [] [] [(.rdi, .var 53)] wN (ret := 4680)
def c4680p : Cut2 := cut 4680 [] [] [] [(.rbx, .var 53)] wN
def c4680 : Cut2 := cut 4680 [] [] [(22, 24)] [(.rbx, .var 53)] wN [] [(.var 22, 33, 0)]

def cutsX : List Nat := [4129, 4133, 4134, 4163, 4189, 4193, 4249, 4429, 4468, 4181, 4528, 4573, 4583, 4592, 4601, 4586, 4595, 4606, 4649, 4665, 4675, 4728, 4732, 4737, 4749, 4768, 4880, 4886, 4890]

/-- The slots of the frame that the code writes by aligned moves. -/
def frB : List (Sym × Nat) := [alignFactAt 0 24 16, alignFactAt 0 248 16, alignFactAt 0 312 16]

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
