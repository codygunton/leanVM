module

public import ProverX64V3Clmul.Hash.StepDef

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: what the proof takes of a copy's walks

`Walks C code jt`: from each cut, the walk's leaves (their conditions and stops, the same for every
copy but for `Copy`'s own values), and the checks the steps use: the edge of each leaf at a cut
(`eOk` under the ghosts `σA_B`), the bytes a leaf writes, the arguments at a call, the return
(`exitOk`). A leaf's state is the copy's own, so it is existential; a copy proves `Walks` by its
`sym_walk`s (`Hash/LinksWalks.lean`, `Hash/OverWalks.lean`, `Hash/CacheWalks.lean`).
-/

namespace ProverX64V3Clmul.Hash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable

@[expose] public section

/-! ## The values -/

/-- `test x, x`: `x` is zero. -/
abbrev tst (w : Width) (x : Sym) : SBool := .cmp .eq w (.bin .and w x x) (.lit 0)
/-- The mirror of bucket `x` less 16: `(x - 16) & m`. -/
abbrev mirS (x m : Sym) : Sym := .bin .and .W64 (.bin .add .W64 x (.lit 18446744073709551600)) m
/-- The hash's top 7 bits. -/
abbrev topS (x : Sym) : Sym := .bin .shr .W64 x (.lit 57)
/-- The special byte's bucket: `(p + tzcnt M) & m`. -/
abbrev hitS (p M m : Sym) : Sym := .bin .and .W64 (.bin .add .W64 p (.un .ctz .W32 M)) m
/-- The next group: `(st + p) & m`. -/
abbrev nextS (st p m : Sym) : Sym := .bin .and .W64 (.bin .add .W64 st p) m
/-- `x + c`, the window the code reaches at `x`, `c` past its base. -/
abbrev plusS (a x : Sym) (c : Nat) : Sym := .bin .add .W64 (.bin .add .W64 a x) (.lit c)
/-- `a + x`. -/
abbrev addS (a x : Sym) : Sym := .bin .add .W64 a x

/-- The old `bucket_mask` at the entry. -/
abbrev eM : Sym := .load 1 8 8
/-- The buckets. -/
abbrev eB : Sym := .bin .add .W64 eM (.lit 1)
/-- The capacity of 8 buckets or more. -/
abbrev eC : Sym :=
  .bin .sub .W64 (.bin .and .W64 eB (.lit 18446744073709551608)) (.bin .shr .W64 eB (.lit 3))
/-- Half the capacity. -/
abbrev eH : Sym := .bin .shr .W64 (.ite (.cmp .ult .W64 eM (.lit 8)) eM eC) (.lit 1)
/-- The items and one more. -/
abbrev eN : Sym := .bin .add .W64 (.load 1 24 8) (.lit 1)
/-- The items and one more are at most half the capacity: rehash in place. -/
abbrev eIn : SBool := .or (.cmp .ult .W64 eN eH) (.cmp .eq .W64 eN eH)
/-- The groups, rounded up. -/
abbrev eG : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 eB (.lit 4)) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.bin .and .W32 (.un .trunc .W32 eB) (.lit 15)) (.lit 1)) (.lit 1) (.lit 0))
/-- The capacity and one more. -/
abbrev eC1 : Sym := .ite (.cmp .ult .W64 eM (.lit 8)) eB (.bin .add .W64 eC (.lit 1))
/-- The capacity asked for: the larger of the capacity and one more, the items and one more. -/
abbrev eR : Sym := .ite (.or (.cmp .ult .W64 eC1 eN) (.cmp .eq .W64 eC1 eN)) eN eC1

/-- Qword `j` of a prepared group: `0x80` where the byte is full, `0xff` elsewhere. -/
def prepS (r o j : Nat) : Sym :=
  mkBin .or .W64 (assembleLane (cmpgtByteSym [.lit 0, .lit 0] [.load r o 8, .load r (o + 8) 8]) j)
    (.lit poolWord)

/-- Register `r` is `x`. -/
def rOk (S : SState) (r : Reg64) (x : Sym) : Bool := decide (S.reg r = some x)
/-- The byte at `o` of region `r` is written with `x`'s first. -/
def w1Ok (S : SState) (r o : Nat) (x : Sym) : Bool := decide (findWrite r o S.mem = some (x, 0))
/-- The header's word at `o` is written with `x`. -/
def w8Ok (S : SState) (o : Nat) (x : Sym) : Bool :=
  (List.range 8).all fun i => decide (findWrite 1 (o + i) S.mem = some (x, i))
/-- Region 5's first `n` bytes are written with their prepared groups. -/
def prepOk (S : SState) (n : Nat) : Bool := (List.range n).all fun i =>
  decide (findWrite 5 i S.mem = some (prepS 5 (i / 16 * 16) (i % 16 / 8), i % 8))
/-- The new table's header: `ctrl`, `bucket_mask`, `growth_left`. -/
def hdrOk (S : SState) : Bool :=
  w8Ok S 0 (v 24) && w8Ok S 8 (v 25) && w8Ok S 16 (.bin .sub .W64 (v 26) (v 23))

namespace Copy

variable (C : Copy)

/-- Bucket `x` of the table at `a`. -/
abbrev bkS (a x : Sym) : Sym := .bin .add .W64 a (C.mulS (.un .not .W64 x))
/-- The entry of bucket `x + tzcnt y` of the old table. -/
abbrev keyB (x y : Sym) : Sym := .bin .sub .W64 (C.keyA x y) (.lit C.esz)

/-! ## The ghosts after each edge -/

/-- Entry to links' 33. -/
def σE33 : List (Nat × Sym) := [(21, .load 1 0 8), (22, eM), (23, .load 1 24 8)]
/-- Entry to links' 173. -/
def σE173 : List (Nat × Sym) := σE33 ++ [(42, eC), (43, eB), (45, .lit 0), (31, addS (.load 1 0 8) (.lit 0))]
/-- Entry to links' 161. -/
def σE161 : List (Nat × Sym) := σE173 ++ [(44, eG), (46, .bin .and .W64 (.lit 2305843009213693950) eG)]
/-- 42 to 54. -/
def σ42_54 : List (Nat × Sym) :=
  [(27, .lit 0), (30, v 21), (29, v 23), (28, .un .not .W32 (msk 5)), (31, addS (v 21) (.lit 16))]
/-- 42 to 61. -/
def σ42_61 : List (Nat × Sym) :=
  [(27, .lit 0), (30, v 21), (29, v 23), (28, .un .not .W32 (msk 5)),
    (31, C.keyB (.lit 0) (.un .not .W32 (msk 5)))]
/-- 54 to 54. -/
def σ54_54 : List (Nat × Sym) :=
  [(27, addS (.lit 16) (v 27)), (30, addS (.lit 16) (v 30)), (31, addS (addS (.lit 16) (v 30)) (.lit 16))]
/-- The group's full buckets, `notw` of its mask. -/
abbrev notM : Sym := .bin .merge .W16 (msk 5) (.bin .xor .W16 (msk 5) (.lit 18446744073709551615))
/-- 54 to 61. -/
def σ54_61 : List (Nat × Sym) :=
  [(27, addS (.lit 16) (v 27)), (30, addS (.lit 16) (v 30)), (28, notM),
    (31, C.keyB (addS (.lit 16) (v 27)) notM)]
/-- 61 to 73. -/
def σ61_73 : List (Nat × Sym) :=
  [(39, addS (v 27) (.un .ctz .W32 (v 28))), (36, C.hashS), (34, .bin .and .W64 (v 25) C.hashS),
    (31, addS (v 24) (.bin .and .W64 (v 25) C.hashS))]
/-- 73 to 103. -/
def σ73_103 : List (Nat × Sym) := [(35, .lit 16), (31, addS (v 24) (nextS (.lit 16) (v 34) (v 25)))]
/-- 73 to 77. -/
def σ73_77 : List (Nat × Sym) := [(37, msk 5), (31, addS (v 24) (hitS (v 34) (msk 5) (v 25))), (24, v 24)]
/-- 103 to 103. -/
def σ103_103 : List (Nat × Sym) :=
  [(34, nextS (v 35) (v 34) (v 25)), (35, addS (.lit 16) (v 35)),
    (31, addS (v 24) (nextS (addS (.lit 16) (v 35)) (nextS (v 35) (v 34) (v 25)) (v 25)))]
/-- 103 to 77. -/
def σ103_77 : List (Nat × Sym) :=
  [(34, nextS (v 35) (v 34) (v 25)), (37, msk 5),
    (31, addS (v 24) (hitS (nextS (v 35) (v 34) (v 25)) (msk 5) (v 25))), (24, v 24)]
/-- 77 to 83, fixed up. -/
def σ77_83f : List (Nat × Sym) := [(38, .un .ctz .W32 (msk 6)), (31, addS (v 24) (.un .ctz .W32 (msk 6)))]
/-- 77 to 83. -/
def σ77_83 : List (Nat × Sym) := [(38, hitS (v 34) (v 37) (v 25)), (31, addS (v 24) (hitS (v 34) (v 37) (v 25)))]
/-- 83 to 90. -/
def σ83_90 : List (Nat × Sym) :=
  [(29, .bin .sub .W64 (v 29) (.lit 1)), (28, .bin .and .W32 (v 28) (.bin .sub .W32 (v 28) (.lit 1))),
    (41, topS (v 36)), (40, mirS (v 38) (v 25)), (31, plusS (v 24) (mirS (v 38) (v 25)) 16),
    (32, C.bkS (v 24) (v 38)), (33, C.bkS (v 21) (v 39))]
/-- 90 to 61. -/
def σ90_61 : List (Nat × Sym) := [(31, C.keyB (v 27) (v 28))]
/-- 90 to 54. -/
def σ90_54 : List (Nat × Sym) := [(31, addS (v 30) (.lit 16))]
/-- 161 to 161 and to 173. -/
def σ161 : List (Nat × Sym) :=
  [(45, addS (.lit 32) (v 45)), (46, addS (.lit 18446744073709551614) (v 46)), (31, addS (v 21) (addS (.lit 32) (v 45)))]
/-- 188 to 264. -/
def σ188_264 : List (Nat × Sym) := [(47, .lit 0), (31, addS (v 21) (.lit 0))]
/-- To 264, the next bucket. -/
def σnext : List (Nat × Sym) := [(47, addS (v 47) (.lit 1)), (31, addS (v 21) (addS (v 47) (.lit 1)))]
/-- 264 to 193. -/
def σ264_193 : List (Nat × Sym) :=
  [(48, C.bkS (v 21) (v 47)), (49, C.endS (v 47)), (31, .bin .sub .W64 (C.endS (v 47)) (.lit C.esz))]
/-- 193 to 199. -/
def σ193_199 : List (Nat × Sym) :=
  [(50, C.hashS), (51, .bin .and .W64 (v 22) C.hashS), (31, addS (v 21) (.bin .and .W64 (v 22) C.hashS))]
/-- 199 to 239. -/
def σ199_239 : List (Nat × Sym) := [(52, .lit 16), (53, v 51), (31, addS (v 21) (nextS (.lit 16) (v 51) (v 22)))]
/-- 199 to 204. -/
def σ199_204 : List (Nat × Sym) :=
  [(54, msk 5), (53, v 51), (31, addS (v 21) (hitS (v 51) (msk 5) (v 22))), (21, v 21)]
/-- 239 to 239. -/
def σ239_239 : List (Nat × Sym) :=
  [(52, addS (.lit 16) (v 52)), (53, nextS (v 52) (v 53) (v 22)),
    (31, addS (v 21) (nextS (addS (.lit 16) (v 52)) (nextS (v 52) (v 53) (v 22)) (v 22)))]
/-- 239 to 204. -/
def σ239_204 : List (Nat × Sym) :=
  [(54, msk 5), (53, nextS (v 52) (v 53) (v 22)),
    (31, addS (v 21) (hitS (nextS (v 52) (v 53) (v 22)) (msk 5) (v 22))), (21, v 21)]
/-- 204 to 210, fixed up. -/
def σ204_210f : List (Nat × Sym) := [(55, .un .ctz .W32 (msk 6)), (31, addS (v 21) (.un .ctz .W32 (msk 6)))]
/-- 204 to 210. -/
def σ204_210 : List (Nat × Sym) :=
  [(55, hitS (v 53) (v 54) (v 22)), (31, addS (v 21) (hitS (v 53) (v 54) (v 22)))]
/-- 210 to 254. -/
def σ210_254 : List (Nat × Sym) := [(31, addS (v 21) (v 47))]
/-- 210 to 228. -/
def σ210_228 : List (Nat × Sym) :=
  [(58, C.bkS (v 21) (v 55)), (56, mirS (v 55) (v 22)), (41, topS (v 50)),
    (57, .un (.zext .W8) .W32 (.load 5 0 1)), (31, plusS (v 21) (mirS (v 55) (v 22)) 16),
    (48, v 48), (60, addS (v 21) (v 47))]
/-- 254 to 259. -/
def σ254_259 : List (Nat × Sym) :=
  [(56, mirS (v 47) (v 22)), (41, topS (v 50)), (31, plusS (v 21) (mirS (v 47) (v 22)) 16)]
/-- 228 to 280. -/
def σ228_280 : List (Nat × Sym) :=
  [(59, mirS (v 47) (v 22)), (31, plusS (v 21) (mirS (v 47) (v 22)) 16), (48, v 48), (58, v 58)]
/-- 228 to 193. -/
def σ228_193 : List (Nat × Sym) := [(31, .bin .sub .W64 (v 49) (.lit C.esz))]

end Copy

/-- The two groups are the same: `((s - p) ^ (i - p)) & m < 16`. -/
abbrev sameS : SBool := .cmp .ult .W64
  (.bin .and .W64 (.bin .xor .W64 (.bin .sub .W64 (v 55) (v 51)) (.bin .sub .W64 (v 47) (v 51))) (v 22)) (.lit 16)
/-- The byte at region 5 is not full. -/
abbrev fullS : SBool := .not (.msb .W8 (.bin .sub .W8 (.load 5 0 1) (.lit 0)))
/-- The size check before `free`. -/
abbrev szS (C : Copy) : SBool := .cmp .eq .W64 (.bin .add .W64 C.offS (v 22)) (.lit 18446744073709551599)

/-- **What the proof takes of a copy's walks.** -/
structure Walks (C : Copy) (code : List Directive) (jt : List (Nat × Nat)) : Prop where
  /-- The entry: the items' overflow, the buckets' overflow, two rehashes in place, the resize. -/
  wE : ∃ S0 S1 S2 S3 S4, run code jt C.cuts C.entry.i C.entry.S = some
      [⟨[(.cmp .eq .W64 eN (.lit 0), true)], S0, .at (C.ix 302)⟩,
        ⟨[(tst .W64 eB, true), (eIn, true), (.cmp .eq .W64 eN (.lit 0), false)], S1, .ret (v 16)⟩,
        ⟨[(.not (.cmp .eq .W64 eG (.lit 1)), true), (tst .W64 eB, false), (eIn, true),
          (.cmp .eq .W64 eN (.lit 0), false)], S2, .at C.c161.i⟩,
        ⟨[(.not (.cmp .eq .W64 eG (.lit 1)), false), (tst .W64 eB, false), (eIn, true),
          (.cmp .eq .W64 eN (.lit 0), false)], S3, .at C.c173.i⟩,
        ⟨[(eIn, false), (.cmp .eq .W64 eN (.lit 0), false)], S4, .call fallibleCapLabel C.c33.i⟩] ∧
    (eOk Copy.σE161 C.entry C.c161 S2 [(0, (64, 112))] &&
      eOk Copy.σE173 C.entry C.c173 S3 [(0, (64, 112))]) = true ∧
    (rOk S4 .rsp (.ptr 0 0) && rOk S4 .rdi (.ptr 0 32) && rOk S4 .rsi (.lit C.esz) && rOk S4 .rdx eR) = true ∧
    callOk2 Copy.σE33 [] [(0, 32, 24), (0, 40, 25), (0, 48, 26)] C.entry C.c33 5 S4 [(0, (0, 112))]
      [(0, (32, 64))] [] = true
  w33 : ∃ S0 S1, run code jt C.cuts C.c33.i C.c33.S = some
      [⟨[(tst .W64 (v 24), true)], S0, .ret (v 16)⟩,
        ⟨[(tst .W64 (v 23), true), (tst .W64 (v 24), false)], S1, .at C.c131.i⟩,
        ⟨[(tst .W64 (v 23), false), (tst .W64 (v 24), false)], S1, .at C.c42.i⟩] ∧
    eOk [] C.c33 C.c131 S1 [(0, (24, 32))] = true ∧ eOk [(21, v 21)] C.c33 C.c42 S1 [(0, (24, 32))] = true
  w42 : ∃ S0, run code jt C.cuts C.c42.i C.c42.S = some
      [⟨[(.not (tst .W16 (.un .not .W32 (msk 5))), true)], S0, .at C.c61.i⟩,
        ⟨[(.not (tst .W16 (.un .not .W32 (msk 5))), false)], S0, .at C.c54.i⟩] ∧
    eOk C.σ42_61 C.c42 C.c61 S0 [] = true ∧ eOk Copy.σ42_54 C.c42 C.c54 S0 [] = true
  w54 : ∃ S0, run code jt C.cuts C.c54.i C.c54.S = some
      [⟨[(.cmp .eq .W16 (.bin .xor .W16 (msk 5) (.lit 18446744073709551615)) (.lit 0), true)], S0, .at C.c54.i⟩,
        ⟨[(.cmp .eq .W16 (.bin .xor .W16 (msk 5) (.lit 18446744073709551615)) (.lit 0), false)], S0,
          .at C.c61.i⟩] ∧
    eOk Copy.σ54_54 C.c54 C.c54 S0 [] = true ∧ eOk C.σ54_61 C.c54 C.c61 S0 [] = true
  w61 : ∃ S0, run code jt C.cuts C.c61.i C.c61.S = some [⟨[], S0, .at C.c73.i⟩] ∧
    eOk C.σ61_73 C.c61 C.c73 S0 [] = true
  w73 : ∃ S0 S1, run code jt C.cuts C.c73.i C.c73.S = some
      [⟨[(tst .W32 (msk 5), true)], S0, .at C.c103.i⟩, ⟨[(tst .W32 (msk 5), false)], S1, .at C.c77.i⟩] ∧
    eOk Copy.σ73_103 C.c73 C.c103 S0 [(0, (16, 24))] = true ∧ eOk Copy.σ73_77 C.c73 C.c77 S1 [] = true
  w103 : ∃ S0, run code jt C.cuts C.c103.i C.c103.S = some
      [⟨[(.not (tst .W32 (msk 5)), true)], S0, .at C.c77.i⟩,
        ⟨[(.not (tst .W32 (msk 5)), false)], S0, .at C.c103.i⟩] ∧
    eOk Copy.σ103_77 C.c103 C.c77 S0 [(0, (16, 24))] = true ∧
    eOk Copy.σ103_103 C.c103 C.c103 S0 [(0, (16, 24))] = true
  w77 : ∃ S0 S1, run code jt C.cuts C.c77.i C.c77.S = some
      [⟨[(fullS, true)], S0, .at C.c83.i⟩, ⟨[(fullS, false)], S1, .at C.c83.i⟩] ∧
    eOk Copy.σ77_83f C.c77 C.c83 S0 [] = true ∧ eOk Copy.σ77_83 C.c77 C.c83 S1 [] = true
  w83 : ∃ S0, run code jt C.cuts C.c83.i C.c83.S = some [⟨[], S0, .at C.c90.i⟩] ∧
    eOk C.σ83_90 C.c83 C.c90 S0 [(5, (0, 1))] = true ∧ w1Ok S0 5 0 (.un .trunc .W8 (topS (v 36))) = true
  w90 : ∃ S0 S1 S2, run code jt C.cuts C.c90.i C.c90.S = some
      [⟨[(.not (tst .W16 (v 28)), true), (.not (tst .W64 (v 29)), true)], S0, .at C.c61.i⟩,
        ⟨[(.not (tst .W16 (v 28)), false), (.not (tst .W64 (v 29)), true)], S1, .at C.c54.i⟩,
        ⟨[(.not (tst .W64 (v 29)), false)], S2, .at C.c131.i⟩] ∧
    (eOk C.σ90_61 C.c90 C.c61 S0 [(6, (0, C.esz)), (5, (0, 1))] && cpOk S0 6 7 C.esz &&
      w1Ok S0 5 0 (.un .trunc .W8 (v 41))) = true ∧
    (eOk Copy.σ90_54 C.c90 C.c54 S1 [(6, (0, C.esz)), (5, (0, 1))] && cpOk S1 6 7 C.esz &&
      w1Ok S1 5 0 (.un .trunc .W8 (v 41))) = true ∧
    (eOk [] C.c90 C.c131 S2 [(6, (0, C.esz)), (5, (0, 1))] && cpOk S2 6 7 C.esz &&
      w1Ok S2 5 0 (.un .trunc .W8 (v 41))) = true
  w131 : ∃ S0 S1 S2, run code jt C.cuts C.c131.i C.c131.S = some
      [⟨[(tst .W64 (v 22), true)], S0, .ret (v 16)⟩,
        ⟨[(szS C, true), (tst .W64 (v 22), false)], S1, .ret (v 16)⟩,
        ⟨[(szS C, false), (tst .W64 (v 22), false)], S2, .call "free" C.c150.i⟩] ∧
    (exitOk frameSize C.c131.toCut S0 (v 16) [(1, (0, 24))] && hdrOk S0) = true ∧
    (rOk S2 .rsp (.ptr 0 0) && rOk S2 .rdi (.bin .sub .W64 (v 21) C.offS) && hdrOk S2 &&
      callOk2 [] [] [] C.c131 C.c150 5 S2 [(0, (0, 8)), (1, (0, 24))] [] []) = true
  w150 : ∃ S0, run code jt C.cuts C.c150.i C.c150.S = some [⟨[], S0, .ret (v 16)⟩] ∧
    exitOk frameSize C.c150.toCut S0 (v 16) [] = true
  w161 : ∃ S0 S1, run code jt C.cuts C.c161.i C.c161.S = some
      [⟨[(.not (.cmp .eq .W64 (addS (.lit 18446744073709551614) (v 46)) (.lit 0)), true)], S0, .at C.c161.i⟩,
        ⟨[(.cmp .eq .W8 (.bin .and .W8 (v 44) (.lit 1)) (.lit 0), true),
          (.not (.cmp .eq .W64 (addS (.lit 18446744073709551614) (v 46)) (.lit 0)), false)], S1, .at C.c178.i⟩,
        ⟨[(.cmp .eq .W8 (.bin .and .W8 (v 44) (.lit 1)) (.lit 0), false),
          (.not (.cmp .eq .W64 (addS (.lit 18446744073709551614) (v 46)) (.lit 0)), false)], S1, .at C.c173.i⟩] ∧
    (eOk Copy.σ161 C.c161 C.c161 S0 [(5, (0, 32))] && prepOk S0 32) = true ∧
    (eOk [] C.c161 C.c178 S1 [(5, (0, 32))] && eOk Copy.σ161 C.c161 C.c173 S1 [(5, (0, 32))] &&
      prepOk S1 32) = true
  w173 : ∃ S0, run code jt C.cuts C.c173.i C.c173.S = some [⟨[], S0, .at C.c178.i⟩] ∧
    (eOk [] C.c173 C.c178 S0 [(5, (0, 16))] && prepOk S0 16) = true
  w178 : ∃ S0, run code jt C.cuts C.c178.i C.c178.S = some [⟨[], S0, .call "memmove" C.c188.i⟩] ∧
    (rOk S0 .rsp (.ptr 0 0) && rOk S0 .rdi (addS (v 21)
        (.ite (.not (.cmp .ult .W64 (v 43) (.lit 17))) (v 43) (.lit 16))) && rOk S0 .rsi (v 21) &&
      rOk S0 .rdx (.ite (.cmp .ult .W64 (v 43) (.lit 16)) (v 43) (.lit 16)) &&
      callOk2 [] [] [] C.c178 C.c188 5 S0 [(0, (0, 8))] [] []) = true
  w188 : ∃ S0, run code jt C.cuts C.c188.i C.c188.S = some [⟨[], S0, .at C.c264.i⟩] ∧
    eOk Copy.σ188_264 C.c188 C.c264 S0 [] = true
  w264 : ∃ S0 S1, run code jt C.cuts C.c264.i C.c264.S = some
      [⟨[(.cmp .eq .W64 (v 47) (v 22), true), (.not (.cmp .subV .W8 (.lit 0) (.load 5 0 1)), true)], S0,
          .at C.c284.i⟩,
        ⟨[(.cmp .eq .W64 (v 47) (v 22), false), (.not (.cmp .subV .W8 (.lit 0) (.load 5 0 1)), true)], S0,
          .at C.c264.i⟩,
        ⟨[(.not (.cmp .subV .W8 (.lit 0) (.load 5 0 1)), false)], S1, .at C.c193.i⟩] ∧
    eOk [] C.c264 C.c284 S0 [] = true ∧ eOk Copy.σnext C.c264 C.c264 S0 [] = true ∧
    eOk C.σ264_193 C.c264 C.c193 S1 [] = true
  w193 : ∃ S0, run code jt C.cuts C.c193.i C.c193.S = some [⟨[], S0, .at C.c199.i⟩] ∧
    eOk C.σ193_199 C.c193 C.c199 S0 [] = true
  w199 : ∃ S0 S1, run code jt C.cuts C.c199.i C.c199.S = some
      [⟨[(tst .W32 (msk 5), true)], S0, .at C.c239.i⟩, ⟨[(tst .W32 (msk 5), false)], S1, .at C.c204.i⟩] ∧
    eOk Copy.σ199_239 C.c199 C.c239 S0 [] = true ∧ eOk Copy.σ199_204 C.c199 C.c204 S1 [] = true
  w239 : ∃ S0, run code jt C.cuts C.c239.i C.c239.S = some
      [⟨[(.not (tst .W32 (msk 5)), true)], S0, .at C.c204.i⟩,
        ⟨[(.not (tst .W32 (msk 5)), false)], S0, .at C.c239.i⟩] ∧
    eOk Copy.σ239_204 C.c239 C.c204 S0 [] = true ∧ eOk Copy.σ239_239 C.c239 C.c239 S0 [] = true
  w204 : ∃ S0 S1, run code jt C.cuts C.c204.i C.c204.S = some
      [⟨[(fullS, true)], S0, .at C.c210.i⟩, ⟨[(fullS, false)], S1, .at C.c210.i⟩] ∧
    eOk Copy.σ204_210f C.c204 C.c210 S0 [] = true ∧ eOk Copy.σ204_210 C.c204 C.c210 S1 [] = true
  w210 : ∃ S0 S1, run code jt C.cuts C.c210.i C.c210.S = some
      [⟨[(sameS, true)], S0, .at C.c254.i⟩, ⟨[(sameS, false)], S1, .at C.c228.i⟩] ∧
    eOk Copy.σ210_254 C.c210 C.c254 S0 [] = true ∧
    (eOk C.σ210_228 C.c210 C.c228 S1 [(5, (0, 1))] && w1Ok S1 5 0 (.un .trunc .W8 (topS (v 50)))) = true
  w254 : ∃ S0, run code jt C.cuts C.c254.i C.c254.S = some [⟨[], S0, .at C.c259.i⟩] ∧
    (eOk Copy.σ254_259 C.c254 C.c259 S0 [(5, (0, 1))] && w1Ok S0 5 0 (.un .trunc .W8 (topS (v 50)))) = true
  w259 : ∃ S0, run code jt C.cuts C.c259.i C.c259.S = some
      [⟨[(.cmp .eq .W64 (v 47) (v 22), true)], S0, .at C.c284.i⟩,
        ⟨[(.cmp .eq .W64 (v 47) (v 22), false)], S0, .at C.c264.i⟩] ∧
    (eOk [] C.c259 C.c284 S0 [(5, (0, 1))] && eOk Copy.σnext C.c259 C.c264 S0 [(5, (0, 1))] &&
      w1Ok S0 5 0 (.un .trunc .W8 (v 41))) = true
  w228 : ∃ S0 S1, run code jt C.cuts C.c228.i C.c228.S = some
      [⟨[(.cmp .eq .W8 (v 57) (.lit 18446744073709551615), true)], S0, .at C.c280.i⟩,
        ⟨[(.cmp .eq .W8 (v 57) (.lit 18446744073709551615), false)], S1, .at C.c193.i⟩] ∧
    (eOk Copy.σ228_280 C.c228 C.c280 S0 [(8, (0, 1)), (5, (0, 1))] &&
      w1Ok S0 5 0 (.un .trunc .W8 (v 41)) && w1Ok S0 8 0 (.lit 255)) = true ∧
    (eOk C.σ228_193 C.c228 C.c193 S1 [(7, (0, C.esz)), (6, (0, C.esz)), (5, (0, 1))] &&
      w1Ok S1 5 0 (.un .trunc .W8 (v 41)) && cpOk S1 7 6 C.esz && cpOk S1 6 7 C.esz) = true
  w280 : ∃ S0, run code jt C.cuts C.c280.i C.c280.S = some
      [⟨[(.cmp .eq .W64 (v 47) (v 22), true)], S0, .at C.c284.i⟩,
        ⟨[(.cmp .eq .W64 (v 47) (v 22), false)], S0, .at C.c264.i⟩] ∧
    (eOk [] C.c280 C.c284 S0 [(7, (0, C.esz)), (5, (0, 1))] &&
      eOk Copy.σnext C.c280 C.c264 S0 [(7, (0, C.esz)), (5, (0, 1))] &&
      w1Ok S0 5 0 (.lit 255) && cpOk S0 7 6 C.esz) = true
  w284 : ∃ S0, run code jt C.cuts C.c284.i C.c284.S = some [⟨[], S0, .ret (v 16)⟩] ∧
    (exitOk frameSize C.c284.toCut S0 (v 16) [(1, (16, 24))] &&
      w8Ok S0 16 (.bin .sub .W64 (.ite (.cmp .ult .W64 (v 22) (.lit 8)) (v 22) (v 42)) (v 23))) = true

end

end ProverX64V3Clmul.Hash
