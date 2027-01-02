module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.Cuts
import ProverAsm.Heavy

/-!
# From the return of `pcs::open` to the return of `prove_execution`: the templates of the walks

The code after the result's write has two copies: one after an error, and one after a proof (`b = true`). The conventions are those of `BusTables/Cuts.lean`: region `0` is the frame, ghosts start at 18.

- `One`: the drop of one `Vec`, whose two words are in the frame or in registers;
- `Tst`: the load of an array's `Vec` and the test of its length;
- `Lp`: a loop over an array, each element with one or two `Vec`s.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateTail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProveJoin.BusTables
open ProverX64V3Clmul.Shim.ProveJoin.LateClaims (pred)

@[expose] public section

/-- The jumps of the code after the Keccak reduction: each one's directive and its target's. -/
def tailJumps : List (Nat × Nat) := [(6338, 6390), (6340, 6345), (6344, 6390), (6347, 6341), (6350, 6341), (6392, 6395), (6398, 6401), (6458, 6483), (6465, 6542), (6467, 6472), (6471, 6542), (6474, 6477), (6479, 6468),
  (6482, 6468), (6522, 6663), (6524, 6529), (6528, 6663), (6531, 6535), (6537, 6525), (6541, 6525), (6544, 6547), (6551, 6564), (6553, 6558), (6557, 6564), (6560, 6554), (6563, 6554), (6566, 6569), (6572, 6574), (6576, 6579),
  (6581, 6584), (6588, 6606), (6590, 6595), (6594, 6606), (6597, 6600), (6602, 6591), (6605, 6591), (6608, 6611), (6614, 6617), (6623, 6626), (6628, 6631), (6633, 6636), (6638, 6641), (6645, 6658), (6647, 6652), (6651, 6658),
  (6654, 6648), (6657, 6648), (6660, 6769), (6662, 6767), (6665, 6669), (6673, 6687), (6675, 6680), (6679, 6687), (6682, 6676), (6686, 6676), (6689, 6693), (6696, 6699), (6701, 6705), (6707, 6711), (6715, 6735), (6717, 6722),
  (6721, 6735), (6724, 6728), (6730, 6718), (6734, 6718), (6737, 6741), (6744, 6748), (6755, 6758), (6760, 6763), (6765, 6769), (6774, 60)]

/-- Registers with ghosts. -/
abbrev vr (l : List (Reg64 × Nat)) : List (Reg64 × Sym) := l.map fun r ↦ (r.1, .var r.2)
/-- Words of the frame with ghosts. -/
abbrev vw (l : List (Nat × Nat)) : List Write := l.map fun w ↦ fw w.1 (.var w.2)
/-- The GOT slot of `free` as region `r`. -/
abbrev gotW (r : Nat) : Write := ⟨r, 0, 8, .label "free"⟩

/-! ## The result -/

/-- After the return of `pcs::open`: RAX (18), R12 (19), RBP (20); region 1 is the result's slot. -/
abbrev cTurn : Cut2 := tm 6457 0 [(.rax, .var 18), (.r12, .var 19), (.rbp, .var 20)] [fw 1816 (.ptr 1 0), fw 856 (.var 22), fw 864 (.var 23)] [(21, 296)]
/-- AL = 0. -/
abbrev alC : SBool := .cmp .eq .W8 (.bin .and .W8 (.var 18) (.var 18)) (.lit 0)
abbrev eTurn : List Exp := [here 6483 [(alC, true)] [(.rbp, .var 20)] [] [],
  here 6542 [(alC, false), (isZ (.var 23), true)] [(.rbp, .var 20), (.rbx, .var 22)] [⟨1, 0, 8, ad (.lit 4) (.var 19)⟩] [] [] [(1, 0, 8)],
  here 6472 [(alC, false), (isZ (.var 23), false)] [(.rbp, .var 20), (.rbx, .var 22), (.r14, .var 23), (.r15, ad (.var 22) (.lit 32))] [⟨1, 0, 8, ad (.lit 4) (.var 19)⟩] [] [] [(1, 0, 8)]]
/-- The copy of the `ProverState` for `into_proof`. -/
abbrev cCopy : Cut2 := tm 6483 6489 [(.rbp, .var 18)] [⟨1, 0, 8, .label "memcpy"⟩] [(22, 8)] [1] [(gotLabel "memcpy", 1)]
abbrev eCopy : List Exp := [into "memcpy" 6489 [] [(.rbp, .var 18), (.rbx, fp 480), (.rdi, fp 480), (.rsi, fp 960), (.rdx, .lit 288)] [] []]
abbrev intoL : Label := "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState10into_proof"
abbrev cInto : Cut2 := tm 6489 6492 [(.rbp, .var 18), (.rbx, .var 19)] []
abbrev eInto : List Exp := [into intoL 6492 [] [(.rbp, .var 18), (.rdi, fp 1344), (.rsi, .var 19)] [] []]
/-- The result's words are written: the proof's `Vec` is at 1344. -/
abbrev cStored : Cut2 := tm 6492 0 [(.rbp, .var 18)] [fw 1816 (.ptr 1 0), fw 1344 (.var 19), fw 1352 (.var 20), fw 1360 (.var 24), fw 856 (.var 22), fw 864 (.var 23)] [(21, 296)] (al := [480])
abbrev storedW : List Write := [⟨1, 0, 8, .lit 18446744073709551615⟩, ⟨1, 8, 8, .var 19⟩, ⟨1, 16, 8, .var 20⟩, ⟨1, 24, 8, .var 24⟩]
abbrev eStored : List Exp := [here 6663 [(isZ (.var 23), true)] [(.rbp, .var 18), (.rbx, .var 22)] storedW [(480, 568)] [] [(1, 0, 104)],
  here 6529 [(isZ (.var 23), false)] [(.rbp, .var 18), (.rbx, .var 22), (.r14, .var 23), (.r15, ad (.var 22) (.lit 32))] storedW [(480, 568)] [] [(1, 0, 104)]]

/-! ## One `Vec` -/

/-- **The drop of one `Vec`**, from directive `i` to `n`: the capacity is the ghost 20 and the buffer 21. `rg`, `fs`: the registers and the words of the frame that it reads or keeps; `test`: the capacity is tested with `test`, and not with `cmp`; `out`: the registers after it. -/
structure One where
  i : Nat
  n : Nat
  rg : List (Reg64 × Nat)
  fs : List (Nat × Nat)
  test : Bool := false
  out : List (Reg64 × Nat) := []

abbrev One.cond (o : One) : SBool := if o.test then isZ (.var 20) else isE (.var 20) (.lit 0)
abbrev One.cut (o : One) : Cut2 := tm o.i o.n (vr o.rg) (vw o.fs ++ [gotW 1]) [(22, 8)] [1] [(gotLabel "free", 1)]
abbrev One.exps (o : One) : List Exp := [here o.n [(o.cond, true)] (vr o.out) [] [], into "free" o.n [(o.cond, false)] (vr o.out ++ [(.rdi, .var 21)]) [] []]

/-- The ring claim's array. -/
abbrev oRing (b : Bool) : One := ⟨at2 b 6542 6663, at2 b 6547 6669, [(.rbp, 18), (.rbx, 21)], [(848, 20)], false, [(.rbp, 18)]⟩
/-- The opening's claims' array. -/
abbrev oClaims (b : Bool) : One := ⟨at2 b 6564 6687, at2 b 6569 6693, [(.rbp, 18), (.rbx, 21)], [(296, 20)], false, [(.rbp, 18)]⟩
/-- The output claim's three buffers. -/
abbrev oInst (b : Bool) : One := ⟨at2 b 6569 6693, at2 b 6574 6699, [(.rbp, 20)], [(136, 21)], true, []⟩
abbrev oWeights (b : Bool) : One := ⟨at2 b 6574 6699, at2 b 6579 6705, [], [(88, 20), (232, 21)], false, []⟩
abbrev oBlocks (b : Bool) : One := ⟨at2 b 6579 6705, at2 b 6584 6711, [], [(472, 20), (464, 21)], false, []⟩
/-- The tables' claims' array. -/
abbrev oTables (b : Bool) : One := ⟨at2 b 6606 6735, at2 b 6611 6741, [(.rbx, 21)], [(816, 20)], false, []⟩
/-- The bus's point; RBX is then the spans' array. -/
abbrev oPoint (b : Bool) : One := ⟨at2 b 6611 6741, at2 b 6617 6748, [], [(344, 20), (96, 19), (352, 21)], false, [(.rbx, 19)]⟩
/-- The owners' three `Vec`s. -/
abbrev oOwner (b : Bool) : Nat → One
  | 0 => ⟨at2 b 6622 6754, at2 b 6626 6758, [], [(1264, 20), (1272, 21)], false, []⟩
  | 1 => ⟨at2 b 6626 6758, at2 b 6631 6763, [], [(1288, 20), (1296, 21)], false, []⟩
  | _ => ⟨at2 b 6631 6763, at2 b 6636 6769, [], [(1312, 20), (1320, 21)], false, []⟩
/-- After an error: the transcript's bytes, and the array of its openings. -/
abbrev oBytes : One := ⟨6636, 6641, [], [(1200, 20), (1208, 21)], false, []⟩
abbrev oOpenings : One := ⟨6658, 6769, [(.rbx, 21)], [(1224, 20)], false, []⟩

/-- The spans' array, which is always there, and the call before it. -/
abbrev cForms (b : Bool) : Cut2 := tm (at2 b 6617 6748) (at2 b 6620 6752) [(.rbx, .var 18)] []
abbrev formsL : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueAINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul4leaf7BusFormEj3_EB1d_"
abbrev eForms (b : Bool) : List Exp := [into formsL (at2 b 6620 6752) [] [(.rbx, .var 18), (.rdi, fp 368)] [] []]
abbrev cSpans (b : Bool) : Cut2 := tm (at2 b 6620 6752) (at2 b 6622 6754) [(.rbx, .var 18)] [gotW 1] [(22, 8)] [1] [(gotLabel "free", 1)]
abbrev eSpans (b : Bool) : List Exp := [into "free" (at2 b 6622 6754) [] [(.rdi, .var 18)] [] []]

/-- The last two calls. -/
abbrev pairL : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueTINtNtCsgFX3jaOk65H_5alloc3vec3VecIBD_NtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_643F64EEBC_EECsfRVUItdVKpH_23lean_vm_core_x86v3clmul"
abbrev layoutL : Label := "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout6LayoutEBH_"
abbrev cPair : Cut2 := tm 6769 6772 [] []
abbrev ePair : List Exp := [into pairL 6772 [] [(.rdi, fp 1848)] [] []]
abbrev cLayout : Cut2 := tm 6772 6774 [] []
abbrev eLayout : List Exp := [into layoutL 6774 [] [(.rdi, fp 1896)] [] []]

/-! ## Arrays -/

/-- **The start of a loop**: the array is the word `o` of the frame, its length the next one; the cursor is `c` bytes into the first element. -/
structure Tst where
  i : Nat
  head : Nat
  exit : Nat
  o : Nat
  c : Nat

abbrev Tst.cut (t : Tst) : Cut2 := tm t.i 0 [(.rbp, .var 18)] (vw [(t.o, 19), (t.o + 8, 20)])
abbrev Tst.exps (t : Tst) : List Exp := [here t.exit [(isZ (.var 20), true)] (vr [(.rbp, 18), (.rbx, 19)]) [] [],
  here t.head [(isZ (.var 20), false)] (vr [(.rbp, 18), (.rbx, 19), (.r14, 20)] ++ [(.r15, ad (.var 19) (.lit t.c))]) [] []]

abbrev tClaims (b : Bool) : Tst := ⟨at2 b 6547 6669, at2 b 6558 6680, at2 b 6564 6687, 304, 8⟩
abbrev tTables (b : Bool) : Tst := ⟨at2 b 6584 6711, at2 b 6595 6722, at2 b 6606 6735, 824, 32⟩
abbrev tOpenings : Tst := ⟨6641, 6652, 6658, 1232, 8⟩

/-- **A loop over elements of `sz` bytes**, from `head` to `exit`. R15 is `c` bytes into the element and R14 counts. At `mid` it tests the `Vec` at `o` of the element, whose capacity has a tag if `opt`; if `head` is another directive, it tests the one at 0 before. `ret`: the return of `mid`'s call. -/
structure Lp where
  head : Nat
  mid : Nat
  ret : Nat
  exit : Nat
  c : Nat
  o : Nat
  sz : Nat
  opt : Bool := false

/-- The registers of a loop. -/
abbrev lpR : List (Reg64 × Nat) := [(.rbp, 18), (.rbx, 19)]
abbrev Lp.regs (l : Lp) : List (Reg64 × Sym) := vr lpR ++ [(.r15, .ptr 1 (l.c : Int)), (.r14, .var 22)]
/-- A tagged capacity is none, or 0. -/
abbrev noneC (v : Sym) : SBool := .or (.not (.beq (.msb .W64 v) (.cmp .subV .W64 v (.lit 0)))) (isE v (.lit 0))
abbrev Lp.cond (l : Lp) : SBool := if l.opt then noneC (.var 20) else isE (.var 20) (.lit 0)
abbrev lastC : SBool := isE (pred (.var 22)) (.lit 0)

abbrev Lp.at (l : Lp) (i ret o : Nat) : Cut2 := tm i ret l.regs [⟨1, o, 8, .var 20⟩, ⟨1, o + 8, 8, .var 21⟩, gotW 2] [(23, l.sz), (24, 8)] [1, 2] [(gotLabel "free", 2)]
abbrev Lp.fst (l : Lp) : Cut2 := l.at l.head l.mid 0
abbrev Lp.fstE (l : Lp) : List Exp := [here l.mid [(isE (.var 20) (.lit 0), true)] l.regs [] [], into "free" l.mid [(isE (.var 20) (.lit 0), false)] (l.regs ++ [(.rdi, .var 21)]) [] []]
abbrev Lp.snd (l : Lp) : Cut2 := l.at l.mid l.ret l.o
abbrev Lp.sndE (l : Lp) : List Exp := [here l.exit [(l.cond, true), (lastC, true)] (vr lpR) [] [],
  here l.head [(l.cond, true), (lastC, false)] (vr lpR ++ [(.r15, .ptr 1 ((l.c + l.sz : Nat) : Int)), (.r14, pred (.var 22))]) [] [],
  into "free" l.ret [(l.cond, false)] (l.regs ++ [(.rdi, .var 21)]) [] []]
abbrev Lp.nxt (l : Lp) : Cut2 := tm l.ret 0 (vr lpR ++ [(.r15, .var 23), (.r14, .var 22)]) []
abbrev Lp.nxtE (l : Lp) : List Exp := [here l.exit [(lastC, true)] (vr lpR) [] [], here l.head [(lastC, false)] (vr lpR ++ [(.r15, ad (.lit l.sz) (.var 23)), (.r14, pred (.var 22))]) [] []]

abbrev lRing (b : Bool) : Lp := ⟨at2 b 6472 6529, at2 b 6477 6535, at2 b 6482 6541, at2 b 6542 6663, 32, 24, 48, true⟩
abbrev lClaims (b : Bool) : Lp := ⟨at2 b 6558 6680, at2 b 6558 6680, at2 b 6563 6686, at2 b 6564 6687, 8, 0, 56, false⟩
abbrev lTables (b : Bool) : Lp := ⟨at2 b 6595 6722, at2 b 6600 6728, at2 b 6605 6734, at2 b 6606 6735, 32, 24, 48, false⟩
abbrev lOpenings : Lp := ⟨6652, 6652, 6657, 6658, 8, 0, 24, false⟩

/-- The directives where a walk stops. -/
def tailCuts : List Nat := [6472, 6477, 6483, 6492, 6529, 6535, 6542, 6547, 6558, 6564, 6569, 6574, 6579, 6584, 6595, 6600, 6606, 6611, 6617, 6626, 6631, 6636, 6641, 6652, 6658, 6663, 6669, 6680, 6687, 6693, 6699, 6705, 6711, 6722, 6728, 6735, 6741, 6748, 6758,
  6763, 6769]

end

end ProverX64V3Clmul.Shim.ProveJoin.LateTail
