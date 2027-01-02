module

public import ProverAsm.Verifier.X64.WeightsOf.Cuts
public import ProverAsm.Verifier.X64.WeightsOf.Arith
public import ProverAsm.Bus.X64.Sret.Cut
public import ProverAsm.Bus.X64.Sret.Prod
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Verifier.X64.WeightsOf.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.KeccakWeightsOf

/-!
# `verifier::keccak::weights_of`: the walks and their edges

One walk from each cut, and the checks of its leaves: the ghosts of each edge (`σ…`), and what the words compute (`…_check`).
-/

namespace ProverAsm.Verifier.X64.WeightsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Sret
open ProverX64V3Clmul.Verifier.KeccakWeightsOf (code)
open ProverAsm.Bus.X64.LayoutTables.Clmul (revL swapL fuse)
open ProverAsm.Bus.X64.BalanceCallees.FoldHalves (laneOf)

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wPm := run code (jumpTable code) cuts pm.i pm.S
sym_walk wZ8 := run code (jumpTable code) cuts z8.i z8.S
sym_walk wZ1 := run code (jumpTable code) cuts z1.i z1.S
sym_walk wTl := run code (jumpTable code) cuts tl.i tl.S
sym_walk wHd := run code (jumpTable code) cuts hd.i hd.S
sym_walk wAc := run code (jumpTable code) cuts ac.i ac.S
sym_walk wNx := run code (jumpTable code) cuts nx.i nx.S
sym_walk wRv := run code (jumpTable code) cuts rv.i rv.S
sym_walk wWh := run code (jumpTable code) cuts wh.i wh.S
sym_walk wBh := run code (jumpTable code) cuts bh.i bh.S
sym_walk wMt := run code (jumpTable code) cuts mt.i mt.S
sym_walk_shared wRt := run code (jumpTable code) cuts rt.i rt.S
sym_walk wMd := run code (jumpTable code) cuts md.i md.S
sym_walk wSb := run code (jumpTable code) cuts sb.i sb.S
sym_walk_shared wRd := run code (jumpTable code) cuts rd.i rd.S

@[expose] public section

/-- The value of `o(%rsp)` at a leaf. -/
def frameW (S : SState) (o : Nat) : Sym := ((findWrite 0 (o + 8) S.mem).map (·.1)).getD (.lit 0)

/-- The left and the right operand. -/
def lhs : Sym → Sym
  | .bin _ _ a _ => a
  | s => s

def rhs : Sym → Sym
  | .bin _ _ _ b => b
  | s => s

def σPm (S : SState) : List (Nat × Sym) := [(41, .var 29), (31, (S.reg .rcx).getD (.lit 0)), (32, (S.reg .rdx).getD (.lit 0))]
def σZ8 : List (Nat × Sym) := [(41, .ptr 13 192), (32, .bin .add .W64 (.lit 0xfffffffffffffff8) (.var 32))]
def σZ8' (S : SState) : List (Nat × Sym) := [(41, .ptr 13 192), (33, .ptr 13 192), (31, .lit 0), (32, (S.reg .rdx).getD (.lit 0))]
def σZ1 : List (Nat × Sym) := [(41, .bin .add .W64 (.var 41) (.lit 24)), (31, .bin .add .W64 (.lit 24) (.var 31))]
def σZ1' (S : SState) : List (Nat × Sym) := [(41, (S.reg .rax).getD (.lit 0))]
def σTl (S : SState) : List (Nat × Sym) := [(40, .var 3), (35, .lit 0), (36, frameW S 128)]
def σHd : List (Nat × Sym) := [(40, .ptr 13 0), (30, .load 13 0 8), (31, .load 13 8 8), (34, .load 13 16 8)]
def σAc : List (Nat × Sym) := [(45, .bin .add .W64 (.var 43) (.bin .shl .W64 (.var 44) (.lit 5))), (50, vlaneAt (revL (.var 30) (.var 31)) 0),
  (51, vlaneAt (revL (.var 30) (.var 31)) 1)]
def σNx : List (Nat × Sym) := [(35, .bin .add .W64 (.var 35) (.lit 1)), (40, .bin .add .W64 (.lit 24) (.var 40))]
def σRv (S : SState) : List (Nat × Sym) := [(42, .var 43), (52, lhs (frameW S 200)), (55, lhs (frameW S 496))]
def σWn : List (Nat × Sym) := [(42, .ptr 13 32)]
def σWb : List (Nat × Sym) := [(46, .lit 0), (47, .load 13 16 8)]
def σBh (S : SState) : List (Nat × Sym) := [(48, (S.reg .rax).getD (.lit 0)), (49, (S.reg .rdi).getD (.lit 0)), (54, frameW S 40)]
def σMt (S : SState) : List (Nat × Sym) := [(53, (S.reg .r14).getD (.lit 0))]
def σRt (S : SState) : List (Nat × Sym) :=
  [(60, laneOf S .mm3 0), (61, laneOf S .mm3 1), (62, laneOf S .mm2 0), (63, laneOf S .mm2 1)] ++
    (List.range 4).map (fun j ↦ (64 + j, lhs (laneOf S .mm0 j))) ++ (List.range 4).map (fun j ↦ (68 + j, lhs (laneOf S .mm1 j))) ++
    [(72, frameW S 320), (73, lhs (lhs (frameW S 312))), (77, lhs (rhs (frameW S 312))), (74, frameW S 64)]
def σMd (S : SState) : List (Nat × Sym) := [(75, laneOf S .mm2 0), (76, laneOf S .mm2 1)]
def σSb : List (Nat × Sym) := [(41, outS), (80, vlaneAt (revN (.var 75) (.var 76)) 0), (81, vlaneAt (revN (.var 75) (.var 76)) 1), (82, vlaneAt (revHi (.var 75) (.var 76)) 0),
  (83, vlaneAt (revHi (.var 75) (.var 76)) 1)]
def σRdB : List (Nat × Sym) := [(46, .var 54)]

/-! ## What the words compute -/

def orS (a b : Sym) : Sym := .bin .or .W64 a b

/-- The low word of the product by limb 0, in a leaf's lanes. -/
def lo0S : Sym := orS (orS (an 68 m1) (an 69 m2)) (orS (an 70 m8) (an 71 m4))

/-- By limb 1. -/
def lo1S : Sym := orS (orS (an 64 m1) (an 65 m2)) (orS (an 66 m8) (an 67 m4))

/-- By limb 2, in the frame's words. -/
def lo2S : Sym := orS (orS (an 72 m4) (orS (an 73 m2) (an 77 m1))) (an 74 m8)

/-- The reversed high word by limb 0, by limb 1. -/
def hi0S : Sym := orS (.var 60) (an 62 m8)
def hi1S : Sym := orS (.var 61) (an 63 m8)

/-- Both limbs' words by the ghost of the limb itself. -/
def sub55 : List (Nat × Sym) := [(55, .var 31)]

/-- The output's old words, from the variable 90. -/
def newS (old lo hi : Sym) : Sym := .bin .xor .W64 old (Lin.reduceShortS lo (.bin .shr .W64 hi (.lit 1)))

/-- The first lookup's lanes by the whole reversal's. -/
def sub82 : List (Nat × Sym) := [(82, .bin .and .W64 (.var 80) (.lit hnib)), (83, .bin .and .W64 (.var 81) (.lit hnib))]

/-- The word stored at offset `o` of the output. -/
def outW (S : SState) (o : Nat) : Sym := ((findWrite 14 o S.mem).map (·.1)).getD (.lit 0)

/-- The ghosts that no edge of a scalar changes. -/
def sameLow (σ : List (Nat × Sym)) : Prop := ∀ j < 30, (σ.lookup j).isNone = true

/-- The ghosts `l` are the cut's after the edge `σ`. -/
def keepsL (σ : List (Nat × Sym)) (l : List Nat) : Bool := l.all fun j ↦ (σ.lookup j).isNone

/-- The ghosts of a word. -/
def wordL : List Nat := [30, 31, 34, 35, 36, 40]

/-- And of its windows. -/
def winL : List Nat := wordL ++ [45, 50, 51, 52, 55]

/-- The ghosts of a bit. -/
def bitL : List Nat := winL ++ [29, 42, 46, 47, 48, 49, 54]

/-- The index, as the code computes it. -/
def ixS : Sym := .bin .add .W64 (.var 46) (.bin .add .W64 (.load 13 8 8) (.bin .shl .W64 (.load 13 0 8) (.lit 6)))

end

public section

theorem okEntry : callOk2 [] [(.rax, 29)] [] entry pm pm.rs.length wEntry.S0 dirt [] [] = true := by decide +kernel
theorem ckEntry : callCk fsz 24 entry pm wEntry.S0 dirt = true := by decide +kernel
theorem rdiEntry : wEntry.S0.reg .rdi = some (.bin .add .W64 (.bin .mul .W64 (.var 8) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 8) (.lit 8)) (.lit 2))) := by decide +kernel
theorem rdiPm : wPm.S0.reg .rdi = some (.lit 8) := by decide +kernel
theorem okPm : edgeOk2 (σPm wPm.S1) pm z8 2 wPm.S1 [] = true := by decide +kernel
theorem okZ8 : edgeOk2 σZ8 z8 z8 2 wZ8.S0 [(13, 0, 192)] = true := by decide +kernel
theorem okZ8' : edgeOk2 (σZ8' wZ8.S2) z8 z1 2 wZ8.S2 [(13, 0, 192), (0, 0, 624)] = true := by decide +kernel
theorem okZ1 : edgeOk2 σZ1 z1 z1 2 wZ1.S0 [(13, 0, 24)] = true := by decide +kernel
theorem okZ1' : edgeOk2 (σZ1' wZ1.S1) z1 tl 2 wZ1.S1 [(13, 0, 24)] = true := by decide +kernel
theorem okTl : edgeOk2 (σTl wTl.S0) tl hd 2 wTl.S0 [(13, 0, 24), (0, 0, 624)] = true := by decide +kernel
theorem okHd : callOk2 σHd [(.rax, 43), (.rdx, 44)] [] hd ac ac.rs.length wHd.S0 dirt [] [] = true := by decide +kernel
theorem ckHd : callCk fsz 24 hd ac wHd.S0 dirt = true := by decide +kernel
theorem okAcN : edgeOk2 [] ac nx 2 wAc.S0 dirt = true := by decide +kernel
theorem okAc : edgeOk2 σAc ac rv 2 wAc.S1 dirt = true := by decide +kernel
theorem okNx : edgeOk2 σNx nx hd 2 wNx.S1 [] = true := by decide +kernel
theorem okNxR : exitOk fsz nx.toCut wNx.S0 (.var 16) [(1, 0, 24)] = true := by decide +kernel
theorem okRv : edgeOk2 (σRv wRv.S0) rv wh 2 wRv.S0 dirt = true := by decide +kernel
theorem okWhN : edgeOk2 [] wh nx 2 wWh.S0 dirt = true := by decide +kernel
theorem okWhW : edgeOk2 σWn wh wh 2 wWh.S0 dirt = true := by decide +kernel
theorem okWhB : edgeOk2 σWb wh bh 2 wWh.S1 dirt = true := by decide +kernel
theorem okBh : edgeOk2 (σBh wBh.S1) bh mt 2 wBh.S1 dirt = true := by decide +kernel
theorem okMt : edgeOk2 (σMt wMt.S0) mt rt 2 wMt.S0 dirt = true := by decide +kernel
theorem okRt : edgeOk2 (σRt wRt.S0) rt md 2 wRt.S0 dirt = true := by decide +kernel
theorem okMd : edgeOk2 (σMd wMd.S0) md sb 2 wMd.S0 dirt = true := by decide +kernel
theorem okSb : edgeOk2 σSb sb rd 2 wSb.S0 dirt = true := by decide +kernel

/-- The masks of the third limb's reversal and of the second limb in the other order. -/
theorem rv_checks : checkN [34] 0 (lhs (frameW wRv.S0 200)) (Lin.revS (.var 34)) = true ∧ checkN [31] 0 (lhs (frameW wRv.S0 496)) (.var 31) = true := by decide +kernel

/-- The power reversed. -/
theorem mt_checks : checkN [48] 0 ((wMt.S0.reg .r14).getD (.lit 0)) (Lin.revS (.var 48)) = true := by decide +kernel

/-- **The words of a product**, before the reversals. -/
theorem md_checks : checkN [50, 53] 0 (σS (σRt wRt.S0) hi0S) (Lin.clmulLowS (.var 50) (.var 53)) = true ∧
    checkN [51, 53] 0 (σS (σRt wRt.S0) hi1S) (Lin.clmulLowS (.var 51) (.var 53)) = true ∧
    checkN [30, 48] 0 (σS (σRt wRt.S0) lo0S) (Lin.clmulLowS (.var 30) (.var 48)) = true ∧
    checkN [31, 48] 0 (σS sub55 (σS (σRt wRt.S0) lo1S)) (Lin.clmulLowS (.var 31) (.var 48)) = true ∧
    checkN [34, 48] 0 (σS (σRt wRt.S0) lo2S) (Lin.clmulLowS (.var 34) (.var 48)) = true := by decide +kernel

/-- The swapped bytes of the high words: lane `j`. -/
@[expose] def swpS (j : Nat) : Sym := orS (vlaneAt (swapL (.var 60) (.var 61)) j) (.bin .and .W64 (vlaneAt (swapL (.var 62) (.var 63)) j) (.lit m8))

theorem sb_lanes : laneOf wMd.S0 .mm2 0 = swpS 0 ∧ laneOf wMd.S0 .mm2 1 = swpS 1 := by decide +kernel

/-- The ghosts of the last stage. -/
def rdL : List Nat := [52, 53, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 77, 80, 81]

/-! The scalar that is stored is the old one plus the product reduced. -/

theorem rd_checks0 : checkN rdL 14 (σS sub82 (outW wRd.S0 0)) (newS (.load 14 0 8) lo0S (.var 80)) = true := by decide +kernel
theorem rd_checks1 : checkN rdL 14 (σS sub82 (outW wRd.S0 8)) (newS (.load 14 8 8) lo1S (.var 81)) = true := by decide +kernel
theorem rd_checks2 : checkN rdL 14 (σS sub82 (outW wRd.S0 16)) (newS (.load 14 16 8) lo2S (Lin.revS (Lin.clmulLowS (.var 52) (.var 53)))) = true := by decide +kernel
theorem okRdB : edgeOk2 σRdB rd bh 2 wRd.S0 [(14, 0, 24), (0, 0, 624)] = true := by decide +kernel
theorem okRdN : edgeOk2 [] rd nx 2 wRd.S1 [(14, 0, 24), (0, 0, 624)] = true := by decide +kernel
theorem okRdW : edgeOk2 σWn rd wh 2 wRd.S1 [(14, 0, 24), (0, 0, 624)] = true := by decide +kernel

/-! ## Words of the leaves, and the ghosts that the edges keep -/

theorem rcxPm : (wPm.S1.reg .rcx).getD (.lit 0) = .bin .and .W32 (.un .trunc .W32 (.bin .add .W64 (.var 8) (.lit 0xffffffffffffffff))) (.lit 7) ∧
    (wPm.S1.reg .rdx).getD (.lit 0) = .bin .and .W64 (.bin .add .W64 (.var 8) (.lit 0xffffffffffffffff)) (.lit 0xfffffffffffffff8) := by decide +kernel

theorem stZ : storedW wZ8.S0 13 0 (List.replicate 24 (.lit 0)) = true ∧ storedW wZ8.S2 13 0 (List.replicate 24 (.lit 0)) = true ∧
    storedW wZ1.S0 13 0 (List.replicate 3 (.lit 0)) = true ∧ storedW wZ1.S1 13 0 (List.replicate 3 (.lit 0)) = true ∧ storedW wTl.S0 13 0 (List.replicate 3 (.lit 0)) = true := by
  decide +kernel

theorem lowZ : sameLow σZ8 ∧ sameLow (σZ8' wZ8.S2) ∧ sameLow σZ1 ∧ sameLow (σZ1' wZ1.S1) ∧ sameLow (σTl wTl.S0) := by unfold sameLow; decide +kernel

theorem stNx : storedW wNx.S0 1 0 [.var 8, .var 29, .var 8] = true ∧ wNx.S0.reg .rax = some (.ptr 1 0) := by decide +kernel

theorem bh_regs : (wBh.S1.reg .rdi).getD (.lit 0) = ixS ∧ (wBh.S1.reg .rax).getD (.lit 0) = .bin .shl .W64 (.lit 1) (.bin .add .W32 (.load 13 24 4) (.var 46)) ∧
    frameW wBh.S1 40 = .bin .add .W64 (.var 46) (.lit 1) := by decide +kernel

theorem ovS : onlyVars lo0S = true ∧ onlyVars lo1S = true ∧ onlyVars lo2S = true ∧ onlyVars hi0S = true ∧ onlyVars hi1S = true ∧ onlyVars (σS (σRt wRt.S0) lo1S) = true := by decide +kernel

theorem stRd : storedW wRd.S0 14 0 [outW wRd.S0 0, outW wRd.S0 8, outW wRd.S0 16] = true ∧ storedW wRd.S1 14 0 [outW wRd.S0 0, outW wRd.S0 8, outW wRd.S0 16] = true := by decide +kernel

theorem gPm : sameLow (σPm wPm.S1) ∧ True := by unfold sameLow; decide +kernel

theorem gRv : sameLow (σRv wRv.S0) ∧ keepsL (σRv wRv.S0) (wordL ++ [45, 50, 51]) = true := by unfold sameLow; decide +kernel

theorem gBh : sameLow (σBh wBh.S1) ∧ keepsL (σBh wBh.S1) (winL ++ [29, 42, 46, 47]) = true := by unfold sameLow; decide +kernel

theorem gMt : sameLow (σMt wMt.S0) ∧ keepsL (σMt wMt.S0) bitL = true := by unfold sameLow; decide +kernel

theorem gRt : sameLow (σRt wRt.S0) ∧ keepsL (σRt wRt.S0) (bitL ++ [53]) = true := by unfold sameLow; decide +kernel

theorem gMd : sameLow (σMd wMd.S0) ∧ keepsL (σMd wMd.S0) (bitL ++ [53]) = true := by unfold sameLow; decide +kernel

theorem regZ : (wZ8.S2.reg .rdx).getD (.lit 0) = .bin .add .W64 (.bin .shl .W32 (.var 31) (.lit 3)) (.bin .mul .W64 (.bin .shl .W32 (.var 31) (.lit 3)) (.lit 2)) ∧
    (wZ1.S1.reg .rax).getD (.lit 0) = .bin .add .W64 (.bin .add .W64 (.lit 24) (.var 31)) (.var 33) ∧
    frameW wTl.S0 128 = .bin .add .W64 (.var 3) (.bin .mul .W64 (.bin .add .W64 (.var 2) (.bin .mul .W64 (.var 2) (.lit 2))) (.lit 8)) := by decide +kernel

theorem rdiHd : wHd.S0.reg .rdi = some (.var 35) := by decide +kernel

theorem keepMd : σS (σMd wMd.S0) lo0S = lo0S ∧ σS (σMd wMd.S0) lo1S = lo1S ∧ σS (σMd wMd.S0) lo2S = lo2S := by decide +kernel

theorem keepSb : σS σSb lo0S = lo0S ∧ σS σSb lo1S = lo1S ∧ σS σSb lo2S = lo2S := by decide +kernel

end

end ProverAsm.Verifier.X64.WeightsOf
