module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure04

/-!
# `quicksort`'s walks: the entry and the halves' sorts

Every edge check is its own theorem, by the kernel on the walk's states. `PutOk r o vs S`: the leaf `S` writes
the four words `vs` at the bytes `o` to `o + 31` of region `r`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.FieldKClosure04

set_option Elab.async false

@[expose] public section

/-- The leaf `S` writes the words `vs` at the bytes `o` to `o + 31` of region `r`. -/
def PutOk (r o : Nat) (vs : List Sym) (S : SState) : Bool :=
  (List.range 4).all fun j => (List.range 8).all fun t =>
    findWrite r (o + 8 * j + t) S.mem == some (vs.getD j (.lit 0), t)

/-- An entry's four words at the byte `o` of region `r`. -/
def lds (r o : Nat) : List Sym := [ld r o, ld r (o + 8), ld r (o + 16), ld r (o + 24)]

/-- The words of region `r`'s entry when `c` holds, else of region `r'`'s. -/
def ites (c : SBool) (r r' : Nat) : List Sym :=
  [.ite c (ld r 0) (ld r' 0), .ite c (ld r 8) (ld r' 8), .ite c (ld r 16) (ld r' 16), .ite c (ld r 24) (ld r' 24)]

/-- An insertion's entry: its first three words, its key ghost 44. -/
def tmpS : List Sym := [ld 2 0, ld 2 8, ld 2 16, .var 44]

sym_walk wEn := run code (jumpTable code) cutsS entry.i entry.S

sym_walk wSs := run code (jumpTable code) cutsS ss.i ss.S

sym_walk wS1 := run code (jumpTable code) cutsS s1.i s1.S

sym_walk wS8 := run code (jumpTable code) cutsS s8.i s8.S

sym_walk wN1 := run code (jumpTable code) cutsS n1.i n1.S

sym_walk wN2 := run code (jumpTable code) cutsS n2.i n2.S

sym_walk wIa := run code (jumpTable code) cutsS ia.i ia.S

sym_walk wIb1 := run code (jumpTable code) cutsS ib1.i ib1.S

sym_walk wIb2 := run code (jumpTable code) cutsS ib2.i ib2.S

sym_walk wIh := run code (jumpTable code) cutsS ih.i ih.S

sym_walk wJa := run code (jumpTable code) cutsS ja.i ja.S

sym_walk wJb1 := run code (jumpTable code) cutsS jb1.i jb1.S

sym_walk wJb2 := run code (jumpTable code) cutsS jb2.i jb2.S

sym_walk wX := run code (jumpTable code) cutsS x.i x.S

theorem okEnSs : edgeOkF 18 σSs entry ss 2 wEn.S1 (writable entry) = true := by
  decide +kernel

theorem okSsX : edgeOkF 18 [] ss x 2 wSs.S0 (writable ss) = true := by
  decide +kernel

theorem okSsS1 : edgeOkF 18 σS1 ss s1 2 wSs.S1 (writable ss) = true := by
  decide +kernel

theorem okSsS8 : edgeOkF 18 σS8 ss s8 2 wSs.S1 (writable ss) = true := by
  decide +kernel

theorem okS8N1 : edgeOkF 18 σN1 s8 n1 2 wS8.S0 (writable s8) = true := by
  decide +kernel

theorem okN1N2 : edgeOkF 18 σN2 n1 n2 2 wN1.S0 (writable n1) = true := by
  decide +kernel

theorem okN2Ia : edgeOkF 18 (σFst 4 128 96) n2 ia 2 wN2.S0 (writable n2) = true := by
  decide +kernel

theorem okN2Ih : edgeOkF 18 (σIh 4) n2 ih 2 wN2.S1 (writable n2) = true := by
  decide +kernel

theorem okS1Ih : edgeOkF 18 (σIh 1) s1 ih 2 wS1.S0 (writable s1) = true := by
  decide +kernel

theorem okS1Ia : edgeOkF 18 (σFst 1 32 0) s1 ia 2 wS1.S1 (writable s1) = true := by
  decide +kernel

theorem okIaIh : edgeOkF 18 [] ia ih 2 wIa.S0 (writable ia) = true := by
  decide +kernel

theorem okIaIa : edgeOkF 18 σNxt ia ia 2 wIa.S0 (writable ia) = true := by
  decide +kernel

theorem okIaIb1 : edgeOkF 18 (σIb1 curS) ia ib1 2 wIa.S1 (writable ia) = true := by
  decide +kernel

theorem okIaIb2 : edgeOkF 18 (σIb2 curS) ia ib2 2 wIa.S1 (writable ia) = true := by
  decide +kernel

theorem okIb1Ih : edgeOkF 18 [] ib1 ih 2 wIb1.S0 (writable ib1) = true := by
  decide +kernel

theorem okIb1Ia : edgeOkF 18 σNxt ib1 ia 2 wIb1.S0 (writable ib1) = true := by
  decide +kernel

theorem okIb2Ib1 : edgeOkF 18 σHo1 ib2 ib1 2 wIb2.S1 (writable ib2) = true := by
  decide +kernel

theorem okIb2Ib2 : edgeOkF 18 σHo2 ib2 ib2 2 wIb2.S1 (writable ib2) = true := by
  decide +kernel

theorem okIb2Ih : edgeOkF 18 [] ib2 ih 2 wIb2.S2 (writable ib2) = true := by
  decide +kernel

theorem okIb2Ia : edgeOkF 18 σNxt ib2 ia 2 wIb2.S2 (writable ib2) = true := by
  decide +kernel

theorem okIhBm : edgeOkF 18 σBm ih bm 2 wIh.S0 (writable ih) = true := by
  decide +kernel

theorem okIhJa : edgeOkF 18 σJa ih ja 2 wIh.S1 (writable ih) = true := by
  decide +kernel

theorem okJaBm : edgeOkF 18 [] ja bm 2 wJa.S0 (writable ja) = true := by
  decide +kernel

theorem okJaJa : edgeOkF 18 σNxt ja ja 2 wJa.S0 (writable ja) = true := by
  decide +kernel

theorem okJaJb1 : edgeOkF 18 (σIb1 (.var 50)) ja jb1 2 wJa.S1 (writable ja) = true := by
  decide +kernel

theorem okJaJb2 : edgeOkF 18 (σIb2 (.var 50)) ja jb2 2 wJa.S1 (writable ja) = true := by
  decide +kernel

theorem okJb1Bm : edgeOkF 18 [] jb1 bm 2 wJb1.S0 (writable jb1) = true := by
  decide +kernel

theorem okJb1Ja : edgeOkF 18 σNxt jb1 ja 2 wJb1.S0 (writable jb1) = true := by
  decide +kernel

theorem okJb2Jb1 : edgeOkF 18 σHo1 jb2 jb1 2 wJb2.S1 (writable jb2) = true := by
  decide +kernel

theorem okJb2Jb2 : edgeOkF 18 σHo2 jb2 jb2 2 wJb2.S1 (writable jb2) = true := by
  decide +kernel

theorem okJb2Bm : edgeOkF 18 [] jb2 bm 2 wJb2.S2 (writable jb2) = true := by
  decide +kernel

theorem okJb2Ja : edgeOkF 18 σNxt jb2 ja 2 wJb2.S2 (writable jb2) = true := by
  decide +kernel

/-- These walks write only the frame. -/
theorem wFr : writesWithin wEn.S1 [(0, 0, F)] = true ∧
    writesWithin wSs.S0 [(0, 0, F)] = true ∧
    writesWithin wSs.S1 [(0, 0, F)] = true ∧
    writesWithin wS8.S0 [(0, 0, F)] = true ∧
    writesWithin wIh.S0 [(0, 0, F)] = true ∧
    writesWithin wIh.S1 [(0, 0, F)] = true := by
  decide +kernel

/-- The first half's least entry and the lesser of its middle two. -/
theorem wN1_put : PutOk 7 0 (lds 2 0) wN1.S0 = true ∧
    PutOk 7 32 (ites ltM 4 3) wN1.S0 = true ∧
    writesWithin wN1.S0 [(0, 0, F), (7, 0, 64)] = true := by
  decide +kernel

/-- The second half's third entry below its second. -/
def ltN : SBool := ltS (ld 5 24) (ld 4 24)

/-- The first half's last two entries and the second's four. -/
theorem wN2_put0 : PutOk 7 64 [.var 30, .var 31, .var 32, .var 33] wN2.S0 = true ∧
    PutOk 7 96 (lds 2 0) wN2.S0 = true ∧
    PutOk 8 0 (lds 3 0) wN2.S0 = true ∧
    PutOk 8 32 (ites ltN 5 4) wN2.S0 = true ∧
    PutOk 8 64 (ites ltN 4 5) wN2.S0 = true ∧
    PutOk 8 96 (lds 6 0) wN2.S0 = true ∧
    writesWithin wN2.S0 [(0, 0, F), (7, 64, 128), (8, 0, 128)] = true := by
  decide +kernel

/-- The first half's last two entries and the second's four. -/
theorem wN2_put1 : PutOk 7 64 [.var 30, .var 31, .var 32, .var 33] wN2.S1 = true ∧
    PutOk 7 96 (lds 2 0) wN2.S1 = true ∧
    PutOk 8 0 (lds 3 0) wN2.S1 = true ∧
    PutOk 8 32 (ites ltN 5 4) wN2.S1 = true ∧
    PutOk 8 64 (ites ltN 4 5) wN2.S1 = true ∧
    PutOk 8 96 (lds 6 0) wN2.S1 = true ∧
    writesWithin wN2.S1 [(0, 0, F), (7, 64, 128), (8, 0, 128)] = true := by
  decide +kernel

/-- Each half's first entry. -/
theorem wS1_put : PutOk 4 0 (lds 2 0) wS1.S0 = true ∧
    PutOk 5 0 (lds 3 0) wS1.S0 = true ∧
    writesWithin wS1.S0 [(0, 0, F), (4, 0, 32), (5, 0, 32)] = true ∧
    PutOk 4 0 (lds 2 0) wS1.S1 = true ∧
    PutOk 5 0 (lds 3 0) wS1.S1 = true ∧
    writesWithin wS1.S1 [(0, 0, F), (4, 0, 32), (5, 0, 32)] = true := by
  decide +kernel

/-- Entry `i` of the first half put after the sorted ones. -/
theorem wIa_put : PutOk 3 32 (lds 2 0) wIa.S0 = true ∧
    writesWithin wIa.S0 [(0, 0, F), (3, 32, 64)] = true ∧
    PutOk 3 32 (lds 2 0) wIa.S1 = true ∧
    writesWithin wIa.S1 [(0, 0, F), (3, 32, 64)] = true := by
  decide +kernel

/-- The first half's inner loop: an entry moved up; with the entry `i` put before it. -/
theorem wIb_put : PutOk 3 0 tmpS wIb1.S0 = true ∧
    PutOk 3 32 (lds 3 0) wIb1.S0 = true ∧
    writesWithin wIb1.S0 [(0, 0, F), (3, 0, 64)] = true ∧
    PutOk 3 64 (lds 3 32) wIb2.S1 = true ∧
    writesWithin wIb2.S1 [(0, 0, F), (3, 64, 96)] = true ∧
    PutOk 3 32 tmpS wIb2.S2 = true ∧
    PutOk 3 64 (lds 3 32) wIb2.S2 = true ∧
    writesWithin wIb2.S2 [(0, 0, F), (3, 32, 96)] = true := by
  decide +kernel

/-- Entry `i` of the second half put after the sorted ones. -/
theorem wJa_put : PutOk 3 32 (lds 2 0) wJa.S0 = true ∧
    writesWithin wJa.S0 [(0, 0, F), (3, 32, 64)] = true ∧
    PutOk 3 32 (lds 2 0) wJa.S1 = true ∧
    writesWithin wJa.S1 [(0, 0, F), (3, 32, 64)] = true := by
  decide +kernel

/-- The second half's inner loop: an entry moved up; with the entry `i` put before it. -/
theorem wJb_put : PutOk 3 0 tmpS wJb1.S0 = true ∧
    PutOk 3 32 (lds 3 0) wJb1.S0 = true ∧
    writesWithin wJb1.S0 [(0, 0, F), (3, 0, 64)] = true ∧
    PutOk 3 64 (lds 3 32) wJb2.S1 = true ∧
    writesWithin wJb2.S1 [(0, 0, F), (3, 64, 96)] = true ∧
    PutOk 3 32 tmpS wJb2.S2 = true ∧
    PutOk 3 64 (lds 3 32) wJb2.S2 = true ∧
    writesWithin wJb2.S2 [(0, 0, F), (3, 32, 96)] = true := by
  decide +kernel

/-- The return. -/
theorem okX : exitOk F x.toCut wX.S0 (.var 16) [(0, 0, F)] = true := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
