module

public import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Cuts
import ProverAsm.Heavy

/-!
# From the table sumcheck to the Keccak reduction: the templates of the walks

The conventions are those of `BusTables/Cuts.lean`: region `0` is the frame, ghosts start at 18.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProveJoin.BusTables

@[expose] public section

/-- The jumps of the stretch: each one's directive and its target's. -/
def jumps : List (Nat × Nat) := [(5292, 5295), (5297, 5300), (5302, 5305), (5307, 5310), (5312, 5315), (5317, 5320), (5322, 5325), (5327, 5330), (5332, 5335), (5337, 5340), (5342, 5345), (5347, 5350), (5384, 5397), (5386, 
  5391), (5390, 5397), (5393, 5387), (5396, 5387), (5399, 5402), (5404, 5417), (5406, 5411), (5410, 5417), (5413, 5407), (5416, 5407), (5419, 5422), (5426, 5432), (5431, 5436), (5439, 7915), 
  (5444, 7920), (5450, 5459), (5458, 5478), (5469, 5478), (5477, 5497), (5488, 5497), (5496, 5516), (5507, 5516), (5515, 5535), (5526, 5535), (5534, 5554), (5545, 5554), (5553, 5570), (5564, 
  5570), (5569, 5574), (5589, 7416), (5591, 7419), (5594, 7424), (5597, 7428), (5600, 7433), (5604, 5619), (5612, 7941), (5618, 5622), (5627, 7925), (5756, 5701), (5761, 7930), (5838, 5841), 
  (5853, 7440), (5876, 5884), (5883, 5976), (5892, 5877), (5895, 7591), (5904, 5927), (5926, 5877), (5931, 5922), (5935, 5958), (5945, 6005), (5956, 5964), (5957, 7457), (5963, 7457), (5972, 
  5906), (5975, 5906), (5979, 7935), (5982, 7447), (5989, 5995), (5994, 8023), (5997, 6008), (6004, 6011), (6007, 5991), (6014, 6022), (6021, 6026), (6025, 7992), (6038, 7971), (6091, 7975), 
  (6141, 7979), (6200, 6204), (6229, 7496), (6253, 6289), (6257, 6367), (6264, 6271), (6267, 7624), (6270, 7624), (6273, 7622), (6276, 6843), (6285, 6258), (6299, 7986), (6302, 7507), (6307, 
  7514), (6312, 7453)]

/-! ## The drops of the table sumcheck's inputs -/

/-- The directives where a walk of the drops stops. -/
def dropCuts : List Nat := [5295, 5300, 5305, 5310, 5315, 5320, 5325, 5330, 5335, 5340, 5345, 5350, 5391, 5397, 5402, 5411, 5417, 5422]

/-- The place of the `Vec` with the number `j` in the six inputs: two in each. -/
abbrev inputOff (j : Nat) : Nat := 96 * (j / 2) + 24 * (j % 2)

/-- The first `Vec`: region 1 is the inputs' array, region 2 the GOT slot of `free`. -/
abbrev cIn0 : Cut2 := tm 5290 5295 [(.r14, .ptr 1 0)] [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 21⟩, ⟨2, 0, 8, .label "free"⟩] [(18, 576), (19, 8)] [1, 2] [(gotLabel "free", 2)]
/-- The `Vec` with the number `j + 1`. -/
abbrev cIn (j : Nat) : Cut2 := tm (5295 + 5 * j) (5300 + 5 * j) [(.rbx, .label "free"), (.r14, .ptr 1 0)]
  [⟨1, inputOff (j + 1), 8, .var 20⟩, ⟨1, inputOff (j + 1) + 8, 8, .var 21⟩, ⟨2, 0, 8, .label "free"⟩] [(18, 576), (19, 8)] [1, 2] [(gotLabel "free", 2)]
/-- The leaves of a drop of a `Vec` with the capacity `var 20`: nothing, or a call of `free`. -/
abbrev dropped (i : Nat) (regs : List (Reg64 × Sym)) : List Exp := [here i [(isE (.var 20) (.lit 0), true)] regs [] [], into "free" i [(isE (.var 20) (.lit 0), false)] (regs ++ [(.rdi, .var 21)]) [] []]
abbrev eIn0 : List Exp := dropped 5295 [(.rbx, .label "free"), (.r14, .ptr 1 0)]
abbrev eIn (j : Nat) : List Exp := dropped (5300 + 5 * j) [(.rbx, .label "free"), (.r14, .ptr 1 0)]
/-- The array itself. -/
abbrev cArray : Cut2 := tm 5350 5353 [(.rbx, .label "free"), (.r14, .var 18)] []
abbrev eArray : List Exp := [into "free" 5353 [] [(.rbx, .label "free"), (.rdi, .var 18)] [] []]

/-! ## The drops of the columns' slices and of the virtual columns -/

/-- The two `Vec`s of virtual columns (18 to 23), the bus's result (24 to 38), the tables' claims (39 to 41), the slices (42). -/
abbrev cMove : Cut2 := tm 5353 5376 [(.rbx, .label "free")] (fws 1848 18 6 ++ fws 480 24 15 ++ fws 1712 39 3 ++ [fw 120 (.var 42)]) (al := [816])
/-- What is left of the two `Vec`s in registers. -/
abbrev colR : List (Reg64 × Sym) := [(.r13, .var 18), (.r14, .var 19), (.rbx, .var 22), (.r12, .var 23)]
abbrev eMove : List Exp := [into "free" 5376 [] (colR ++ [(.rbp, .var 20), (.rdi, .var 42)]) (fw 192 (.var 21) :: (fws 320 24 15 ++ fws 816 39 3)) [(192, 200), (320, 440), (816, 840)]]
abbrev cEmpty : Cut2 := tm 5376 0 (colR ++ [(.rbp, .var 20)]) []
abbrev emptyW : List Write := [fw 1848 (.lit 0), fw 1856 (.lit 8), fw 1864 (.lit 0), fw 1872 (.lit 0), fw 1880 (.lit 8), fw 1888 (.lit 0)]
abbrev eEmpty : List Exp := [here 5397 [(isZ (.var 20), true)] colR emptyW [(1848, 1896)], here 5391 [(isZ (.var 20), false)] (colR ++ [(.rbp, .var 20), (.r15, ad (.var 19) (.lit 8))]) emptyW [(1848, 1896)]]

/-- `n - 1`. -/
abbrev pred (v : Sym) : Sym := .bin .sub .W64 v (.lit 1)

/-- The registers that the loop over a `Vec`'s elements keeps: `b` says which of the two copies of the loop. -/
abbrev loopR : Bool → List (Reg64 × Sym)
  | false => colR
  | true => [(.rbx, .var 22)]
/-- The loop's cursor and its counter. -/
abbrev curR (b : Bool) : Reg64 := if b then .r14 else .r15
abbrev cntR (b : Bool) : Reg64 := if b then .r12 else .rbp

/-- The head of a loop: the cursor is 8 bytes into the `Vec` in region 1, `var 25` the number left. -/
abbrev cHead (b : Bool) : Cut2 := tm (at2 b 5391 5411) (at2 b 5396 5416) (loopR b ++ [(curR b, .ptr 1 8), (cntR b, .var 25)]) [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 21⟩, ⟨2, 0, 8, .label "free"⟩] [(24, 24), (26, 8)] [1, 2] [(gotLabel "free", 2)]
abbrev eHead (b : Bool) : List Exp := [here (at2 b 5397 5417) [(isE (.var 20) (.lit 0), true), (isE (pred (.var 25)) (.lit 0), true)] (loopR b) [] [],
  here (at2 b 5391 5411) [(isE (.var 20) (.lit 0), true), (isE (pred (.var 25)) (.lit 0), false)] (loopR b ++ [(curR b, .ptr 1 32), (cntR b, pred (.var 25))]) [] [],
  into "free" (at2 b 5396 5416) [(isE (.var 20) (.lit 0), false)] (loopR b ++ [(curR b, .ptr 1 8), (cntR b, .var 25), (.rdi, .var 21)]) [] []]
/-- After `free`. -/
abbrev cNext (b : Bool) : Cut2 := tm (at2 b 5396 5416) 0 (loopR b ++ [(curR b, .var 24), (cntR b, .var 25)]) []
abbrev eNext (b : Bool) : List Exp := [here (at2 b 5397 5417) [(isE (pred (.var 25)) (.lit 0), true)] (loopR b) [] [],
  here (at2 b 5391 5411) [(isE (pred (.var 25)) (.lit 0), false)] (loopR b ++ [(curR b, ad (.lit 24) (.var 24)), (cntR b, pred (.var 25))]) [] []]

/-- The first `Vec`'s own buffer. -/
abbrev restR : List (Reg64 × Sym) := [(.rbx, .var 22), (.r12, .var 23)]
abbrev cOuterA : Cut2 := tm 5397 5402 colR [⟨1, 0, 8, .label "free"⟩] [(24, 8)] [1] [(gotLabel "free", 1)]
abbrev eOuterA : List Exp := [here 5402 [(isZ (.var 18), true)] restR [] [], into "free" 5402 [(isZ (.var 18), false)] (restR ++ [(.rdi, .var 19)]) [] []]
/-- Is the second `Vec` empty? -/
abbrev cTest : Cut2 := tm 5402 0 restR []
abbrev eTest : List Exp := [here 5417 [(isZ (.var 23), true)] [(.rbx, .var 22)] [] [], here 5411 [(isZ (.var 23), false)] (restR ++ [(.r14, ad (.var 22) (.lit 8))]) [] []]
/-- The second `Vec`'s own buffer. -/
abbrev cOuterB : Cut2 := tm 5417 5422 [(.rbx, .var 21)] [fw 192 (.var 20), ⟨1, 0, 8, .label "free"⟩] [(24, 8)] [1] [(gotLabel "free", 1)]
abbrev eOuterB : List Exp := dropped 5422 []

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
