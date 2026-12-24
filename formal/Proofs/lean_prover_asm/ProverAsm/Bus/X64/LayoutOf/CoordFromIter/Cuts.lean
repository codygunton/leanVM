module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafCoordFromIter

/-!
# `spec_from_iter_nested`'s `coords`: the cuts

`from_iter(out, start, end)` of the pinned assembly (`ProverX64V3Clmul.Bus.LeafCoordFromIter.code`, 672
directives). The frame (region 0) is the six pushes, 216 bytes of locals and the callees' return slot: 272
bytes below the return address, so the body's RSP is the frame's offset 8 and a local at `n(%rsp)` is the
frame's `n + 8`. Region 1 is the result's 24 bytes (RDI), regions 2, 3 and 4 the GOT slots of `malloc`,
`realloc` and `posix_memalign` (read-only).

Ghosts: 3, 4, 5 the entry's RDX (`end`), RSI (`start`), RDI (`out`); 16 the return address; 17 the frame;
18, 19, 20 the GOT slots; 21 the tuples' count `n`; 22 the outer buffer; 23 the tuple's index `i`; 24 its
length; 25 its forms; 26 its buffer; 27 the form's index `j`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.LeafCoordFromIter

set_option Elab.async false

@[expose] public section

/-- The frame's size below the return address. -/
abbrev F : Nat := 272

/-- The GOT slots the function calls through. -/
def gots : List Label := ["malloc", "realloc", "posix_memalign"]

/-- The entry: the frame, the result's 24 bytes, the GOT slots. -/
def entry : Cut2 := Cut2.entryGot F [(5, 24)] gots 23

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 272, 8, .var 16⟩, ⟨0, 264, 8, .var 7⟩, ⟨0, 256, 8, .var 15⟩, ⟨0, 248, 8, .var 14⟩,
    ⟨0, 240, 8, .var 13⟩, ⟨0, 232, 8, .var 12⟩, ⟨0, 224, 8, .var 1⟩]

/-- The GOT slots' words. -/
def gotW : List Write := gotWords 1 gots

/-- The regions every cut has: the frame, the result, the GOT slots. -/
def rs0 : List (Nat × Nat) := [(17, 280), (5, 24), (18, 8), (19, 8), (20, 8)]

/-- The 16-byte aligned locals `vmovaps` reads and writes: `16(%rsp)` and `48(%rsp)`. -/
def aligned : List (Sym × Nat) := [alignFactAt 0 24 16, alignFactAt 0 56 16]

/-- `3 · x` as the code computes it (`leaq (%r,%r,2)`). -/
def three (x : Sym) : Sym := mkAdd64 x (mkBin .mul .W64 x (.lit 2))

/-- `b + 8 · (3 · x)`, an element of 24 bytes. -/
def at24 (b x : Sym) : Sym := mkAdd64 b (mkBin .mul .W64 (three x) (.lit 8))

/-- A cut at `i`: the regions `rs0` then `more` (born as `born`, read-only as `ro`), the registers `regs`,
the words `pushW ++ gotW ++ ws`. -/
def mk (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write)
    (born ro : List Nat := []) (al : List (Sym × Nat × Int) := []) (ret : Nat := 0)
    (bd : List (Sym × Nat) := aligned) : Cut2 where
  i := i
  rs := rs0 ++ more
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ gotW ++ ws
  dirty := [(0, 0, 272)] ++ born.map fun r => (r, 0, ((rs0 ++ more)[r]?.map (·.2)).getD 0)
  born := born
  labels := [(gotLabel "malloc", 2), (gotLabel "realloc", 3), (gotLabel "posix_memalign", 4)]
  ro := [2, 3, 4] ++ ro
  aliases := al
  bounds := bd
  ret := ret

/-! ## The outer loop -/

/-- After the outer buffer's `malloc` (`24 n` bytes, ghost 21): RAX its result (22). -/
def mo : Cut2 :=
  mk 23 [] [(.rax, .var 22), (.r14, .var 4), (.rbx, .ptr 1 0), (.r12, .var 21)] [] (ret := 592)

/-- `realloc`'s ceiling on a capacity, `isize::MAX / 32`, at `160(%rsp)`. -/
def capW : Write := ⟨0, 168, 8, .lit 288230376151711743⟩

/-- The tuple `i`'s header (region 5, read-only, ghost 30) and the outer buffer's slot `i` (region 6, born,
ghost 31). -/
def ohRs : List (Nat × Nat) := [(30, 24), (31, 24)]

/-- Their addresses as the code computes them: `start + 8 · (3 i)`, `ob + 8 · (3 i)`. -/
def ohAl : List (Sym × Nat × Int) := [(at24 (.var 4) (.var 23), 5, 0), (at24 (.var 22) (.var 23), 6, 0)]

/-- The outer loop's head before tuple `i` (23): the slice (4), the count (28), the outer buffer (22). -/
def oh : Cut2 :=
  mk 68 ohRs [(.rax, .var 4), (.rcx, .lit 9223372036854775800), (.rdx, .var 28), (.rdi, .ptr 1 0),
    (.r12, .var 23), (.r13, .var 22)] [capW] (born := [6]) (ro := [5]) (al := ohAl) (ret := 84)

/-- The outer loop's words kept across a tuple: the outer buffer at `8(%rsp)`, the forms at `72`, the
count at `136`, the slice at `144`, the result at `152`, the tuple's length at `168`. -/
def tupW : List Write :=
  [⟨0, 16, 8, .var 22⟩, ⟨0, 80, 8, .var 25⟩, ⟨0, 144, 8, .var 28⟩, ⟨0, 152, 8, .var 4⟩,
    ⟨0, 160, 8, .ptr 1 0⟩, capW, ⟨0, 176, 8, .var 24⟩]

/-- After the tuple's `malloc` (`32 L` bytes): RAX its result (26), R14 the length (24). -/
def mt : Cut2 :=
  mk 84 ohRs [(.rax, .var 26), (.r14, .var 24), (.r12, .var 23), (.r13, .var 22)] tupW
    (born := [6]) (ro := [5]) (al := ohAl)

/-- The tuple's buffer: its pointer at `176(%rsp)`, its `Vec`'s capacity, pointer and length `0` at
`184(%rsp)`. -/
def bufW : List Write :=
  [⟨0, 184, 8, .var 26⟩, ⟨0, 192, 8, .var 24⟩, ⟨0, 200, 8, .var 26⟩, ⟨0, 208, 8, .lit 0⟩]

/-- The form `j`'s header (region 5, read-only, ghost 32). -/
def fhRs : List (Nat × Nat) := [(32, 24)]

/-- The form's head (27), the tuple's forms in R11 (25). -/
def fh : Cut2 :=
  mk 129 fhRs [(.r11, .var 25), (.rbp, .var 27), (.r12, .var 23), (.r14, .var 24)] (tupW ++ bufW)
    (ro := [5])
    (al := [(at24 (.var 25) (.var 27), 5, 0)])

/-! ## A form's terms -/

/-- The registers a form's cuts keep: the forms (R11), the form's index (RBP), the tuple's index (R12),
the tuple's length (R14). -/
def formR : List (Reg64 × Sym) := [(.r11, .var 25), (.rbp, .var 27), (.r12, .var 23), (.r14, .var 24)]

/-- The words a form's cuts keep. -/
def formW : List Write := tupW ++ bufW

/-- The iterator's front is set: the byte at `7(%rsp)`. -/
def flagW : Write := ⟨0, 15, 1, .lit 1⟩

/-- An entry's index's bound: `3 · idx < 31`, so its value's words lie in the node's 544 bytes. -/
def idxB (x : Sym) : List (Sym × Nat) := aligned ++ [(three x, 31)]

/-! ### The first phase: no term with a nonzero coefficient yet -/

/-- The head, the front the lazy root (R13 `0`): the root (33), the height (34), the entries left (35),
RDI the flag (36). -/
def p1L : Cut2 :=
  mk 159 [] (formR ++ [(.rax, .var 33), (.rbx, .var 34), (.r13, .lit 0), (.r15, .var 35), (.rdi, .var 36)])
    formW (ret := 577)

/-- The head, the front at the leaf edge `idx` (38) of the leaf (region 5, ghost 37). -/
def p1N : Cut2 :=
  mk 159 [(37, 544)] (formR ++ [(.rax, .lit 0), (.r13, .ptr 5 0), (.rbx, .var 38), (.r15, .var 35),
    (.rdi, .var 36)]) (formW ++ [flagW]) (ro := [5]) (ret := 577)

/-- The lazy root's descent, a step at a time: the node (region 5), the steps done (39), the height's low
three bits (40), the height (34). -/
def ld : Cut2 :=
  mk 184 [(37, 552)] (formR ++ [(.r13, .ptr 5 0), (.rdx, .var 39), (.rcx, .var 40), (.rbx, .var 34),
    (.r15, .var 35)]) (formW ++ [flagW]) (ro := [5])

/-- The lazy root's descent by 8, at its `j`th load: the node (region 5), the steps left (41). -/
def lx (j : Nat) : Cut2 :=
  mk (203 + j) [(37, 552)] (formR ++ [(if j = 0 then .r13 else .rcx, .ptr 5 0), (.rax, .var 41),
    (.r15, .var 35)]) (formW ++ [flagW]) (ro := [5])

/-- The first leaf (region 5). -/
def lf : Cut2 :=
  mk 213 [(37, 544)] (formR ++ [(.r13, .ptr 5 0), (.r15, .var 35)]) (formW ++ [flagW]) (ro := [5])

/-- The climb: the node (region 5), its height (39). -/
def c1 : Cut2 :=
  mk 220 [(37, 544)] (formR ++ [(.r13, .ptr 5 0), (.rax, .var 39), (.r15, .var 35)]) (formW ++ [flagW])
    (ro := [5]) (ret := 558)

/-- The climb at the parent (region 5): the edge's index (41), the parent's height (39). -/
def c1m : Cut2 :=
  mk 227 [(37, 544)] (formR ++ [(.rcx, .ptr 5 0), (.r13, .ptr 5 0), (.rdx, .var 41), (.rax, .var 39),
    (.r15, .var 35)]) (formW ++ [flagW]) (ro := [5])

/-- The descent to the next leaf edge, a step at a time: the entry's node (region 5) and index (41), the
edge word (region 6, ghost 42), the height (39), its low three bits (43), the steps done (44). -/
def d1 : Cut2 :=
  mk 239 [(37, 544), (42, 8)] (formR ++ [(.rcx, .ptr 5 0), (.rdx, .var 41), (.rsi, .ptr 6 0),
    (.rax, .var 39), (.rdi, .var 43), (.r8, .var 44), (.r15, .var 35)]) (formW ++ [flagW]) (ro := [5, 6])
    (bd := idxB (.var 41))

/-- The descent by 8, at its `j`th load: the entry's node (region 5) and index (41); the edge word (region
6) at the first, else the node; the steps left (43). -/
def dx (j : Nat) : Cut2 :=
  mk (251 + j) [(37, 544), (42, if j = 0 then 8 else 552)] (formR ++ [(.rcx, .ptr 5 0), (.rdx, .var 41),
    (if j = 0 then .rsi else .rax, .ptr 6 0), (.rdi, .var 43), (.r15, .var 35)]) (formW ++ [flagW])
    (ro := [5, 6]) (bd := idxB (.var 41))

/-- An entry: its node (region 5) and index (41); the front after it at the leaf edge `idx` (38) of the
leaf (region 6, ghost 69). -/
def k1 : Cut2 :=
  mk 147 [(37, 544), (69, 544)] (formR ++ [(.rcx, .ptr 5 0), (.rdx, .var 41), (.r13, .ptr 6 0),
    (.rbx, .var 38), (.r15, .var 35)]) (formW ++ [flagW]) (ro := [5, 6]) (bd := idxB (.var 41))

/-- The key's address less 8 as the code computes it: the node (47) plus `8 · (3 idx)` (48). -/
def keyAt (node idx3 : Sym) : Sym := mkAdd64 node (mkBin .mul .W64 idx3 (.lit 8))

/-- An entry with a nonzero coefficient, its key of length `len` (region 5, ghost 45; its buffer region 6,
ghost 46, for a nonempty key): the node (47), `3 idx` (48), the coefficient's words (49, 50, 51); the front
after it (37, 38). -/
def kv1 (len : Nat) : Cut2 :=
  mk 272 ([(45, 24)] ++ if len = 0 then [] else [(46, 8 * len)])
    (formR ++ [(.rcx, .var 47), (.rsi, .var 48), (.rdx, .var 49), (.r8, .var 50), (.r9, .var 51),
      (.r13, .var 37), (.rbx, .var 38), (.r15, .var 35)])
    (formW ++ [flagW, ⟨5, 16, 8, .lit len⟩] ++ if len = 0 then [] else [⟨5, 8, 8, .ptr 6 0⟩])
    (ro := if len = 0 then [5] else [5, 6]) (al := [(keyAt (.var 47) (.var 48), 5, -8)]) (ret := 313)

/-- The coordinate's fields at `48(%rsp)`. -/
def crdW : List Write := [⟨0, 56, 8, .var 54⟩, ⟨0, 64, 8, .var 55⟩, ⟨0, 72, 8, .var 56⟩]

/-- After the `Vec`'s `malloc(128)`: RAX its result (52), the coordinate's tag in R14 (53) and fields. -/
def m1 : Cut2 :=
  mk 313 [] (formR.take 3 ++ [(.rax, .var 52), (.r14, .var 53), (.r13, .var 37), (.rbx, .var 38),
    (.r15, .var 35)]) (formW ++ [flagW] ++ crdW) (ret := 587)

/-- The `Vec`'s buffer `malloc` handed out (region 5, born, 128 bytes). -/
def mb : Cut2 :=
  mk 315 [(52, 128)] (formR.take 3 ++ [(.rax, .ptr 5 0), (.r14, .var 53), (.r13, .var 37), (.rbx, .var 38),
    (.r15, .var 35)]) (formW ++ [flagW] ++ crdW) (born := [5])

/-! ### The second phase: the `Vec` of the coordinates so far -/

/-- The `Vec` on the frame: its capacity (57) at `80(%rsp)` and `96`, its length (58) at `88` and `112`, its
buffer (59) at `104`. -/
def vecW : List Write :=
  [⟨0, 88, 8, .var 57⟩, ⟨0, 96, 8, .var 58⟩, ⟨0, 104, 8, .var 57⟩, ⟨0, 112, 8, .var 59⟩, ⟨0, 120, 8, .var 58⟩]

/-- The words the second phase keeps. -/
def p2W : List Write := formW ++ [flagW] ++ vecW

/-- The head, the front at the leaf edge `idx` (38) of the leaf (region 5); the `Vec`'s first slot (region
6, born). -/
def p2 : Cut2 :=
  mk 349 [(37, 544), (59, 32)] (formR ++ [(.r13, .ptr 5 0), (.rbx, .var 38), (.r15, .var 35),
    (.rsi, .var 36)]) p2W (born := [6]) (ro := [5]) (al := [(.var 59, 6, 0)]) (ret := 582)

/-- The climb: the node (region 5), the climbs so far (39), R8 one more in its low byte (60). -/
def c2 : Cut2 :=
  mk 359 [(37, 544), (59, 32)] (formR ++ [(.r13, .ptr 5 0), (.rsi, .var 39), (.r8, .var 60),
    (.r15, .var 35)]) p2W (born := [6]) (ro := [5]) (ret := 562)

/-- The climb at the parent (region 5): the edge's index (41), the climbs (39), RDI one fewer (61), R9 (62)
and R8 (60). -/
def c2m : Cut2 :=
  mk 369 [(37, 544), (59, 32)] (formR ++ [(.rcx, .ptr 5 0), (.r13, .ptr 5 0), (.rdx, .var 41),
    (.rsi, .var 39), (.rdi, .var 61), (.r9, .var 62), (.r8, .var 60), (.r15, .var 35)]) p2W
    (born := [6]) (ro := [5])

/-- The descent a step at a time: the entry's node (region 5) and index (41), the edge word (region 7,
ghost 42), the steps (39), RDI (61), the low three bits (63), the steps done (64). -/
def d2 : Cut2 :=
  mk 381 [(37, 544), (59, 32), (42, 8)] (formR ++ [(.rcx, .ptr 5 0), (.rdx, .var 41), (.r8, .ptr 7 0),
    (.rsi, .var 39), (.rdi, .var 61), (.r9, .var 63), (.r10, .var 64), (.r15, .var 35)]) p2W
    (born := [6]) (ro := [5, 7]) (bd := idxB (.var 41))

/-- The descent by 8, at its `j`th load: the edge word (region 7) at the first, else the node; the steps
left (39). -/
def d2x (j : Nat) : Cut2 :=
  mk (392 + j) [(37, 544), (59, 32), (42, if j = 0 then 8 else 552)] (formR ++ [(.rcx, .ptr 5 0),
    (.rdx, .var 41), (if j = 0 then .r8 else .rdi, .ptr 7 0), (.rsi, .var 39), (.r15, .var 35)]) p2W
    (born := [6]) (ro := [5, 7]) (bd := idxB (.var 41))

/-- An entry: its node (region 5) and index (41); the front after it at the leaf edge `idx` (38) of the
leaf (region 7, ghost 69). -/
def k2 : Cut2 :=
  mk 338 [(37, 544), (59, 32), (69, 544)] (formR ++ [(.rcx, .ptr 5 0), (.rdx, .var 41), (.r13, .ptr 7 0),
    (.rbx, .var 38), (.r15, .var 35)]) p2W (born := [6]) (ro := [5, 7]) (bd := idxB (.var 41))

/-- An entry with a nonzero coefficient in the second phase, as `kv1`. -/
def kv2 (len : Nat) : Cut2 :=
  mk 414 ([(45, 24)] ++ if len = 0 then [] else [(46, 8 * len)])
    (formR ++ [(.rcx, .var 47), (.rdi, .var 48), (.rdx, .var 49), (.r8, .var 50), (.r9, .var 51),
      (.r13, .var 37), (.rbx, .var 38), (.r15, .var 35)])
    (p2W ++ [⟨5, 16, 8, .lit len⟩] ++ if len = 0 then [] else [⟨5, 8, 8, .ptr 6 0⟩])
    (ro := if len = 0 then [5] else [5, 6]) (al := [(keyAt (.var 47) (.var 48), 5, -8)]) (ret := 554)

/-- The `Vec` full: before `realloc` to the new capacity (66). -/
def rc : Cut2 :=
  mk 467 [] (formR ++ [(.rcx, .var 66), (.r13, .var 37), (.rbx, .var 38), (.r15, .var 35)])
    (p2W ++ crdW ++ [⟨0, 128, 8, .var 27⟩]) (ret := 473)

/-- After `realloc`: RAX its result (65), the new capacity (66) at `80(%rsp)`. -/
def ra : Cut2 :=
  mk 473 [] (formR.take 3 ++ [(.rax, .var 65), (.r14, .var 53), (.r13, .var 37), (.rbx, .var 38),
    (.r15, .var 35)])
    (formW ++ [flagW] ++ crdW ++ [⟨0, 88, 8, .var 66⟩, ⟨0, 96, 8, .var 58⟩, ⟨0, 104, 8, .var 57⟩,
      ⟨0, 112, 8, .var 59⟩, ⟨0, 120, 8, .var 58⟩, ⟨0, 128, 8, .var 27⟩]) (ret := 538)

/-- The push: the buffer (59) with room, its slot `len` (region 5, born, ghost 67). -/
def pu : Cut2 :=
  mk 481 [(67, 32)] (formR.take 3 ++ [(.rax, .var 59), (.rsi, .var 58), (.r14, .var 53), (.r13, .var 37),
    (.rbx, .var 38), (.r15, .var 35)]) (p2W ++ crdW) (born := [5])
    (al := [(mkAdd64 (.var 59) (mkBin .shl .W64 (.var 58) (.lit 5)), 5, 0)])

/-! ## The coordinate's store -/

/-- The one coordinate copied out: before its `Vec`'s drop, the coordinate's tag (53) in RBX, the `Vec`
at `16(%rsp)` with length `0`. -/
def dc : Cut2 :=
  mk 508 [] [(.rbx, .var 53), (.rbp, .var 27), (.r12, .var 23), (.r14, .var 24)]
    (formW ++ crdW ++ [⟨0, 24, 8, .var 57⟩, ⟨0, 32, 8, .var 59⟩, ⟨0, 40, 8, .lit 0⟩]) (ret := 511)

/-- After the drop: the coordinate's tag (53) in RBX. -/
def dr : Cut2 :=
  mk 511 [] [(.rbx, .var 53), (.rbp, .var 27), (.r12, .var 23), (.r14, .var 24), (.r13, .var 22)]
    (formW ++ crdW)

/-- The coordinate's store into the tuple's slot `j` (region 5, born, ghost 68); the outer buffer's slot `i`
(region 6, born, ghost 31). -/
def st : Cut2 :=
  mk 117 [(68, 32), (31, 24)] [(.rbx, .var 53), (.rbp, .var 27), (.r14, .var 24), (.r13, .var 22),
    (.r11, .var 25), (.r12, .var 23)] (formW ++ crdW) (born := [5, 6])
    (al := [(mkAdd64 (.var 26) (mkBin .shl .W64 (.var 27) (.lit 5)), 5, 0), (at24 (.var 22) (.var 23), 6, 0)])

/-- A failed allocation's `handle_error` (`.LBB462_113`), a stop. -/
def se : Cut2 := mk 594 [] [] [] (ret := 598)

/-- The cuts' directives: the cuts', and the starts of the unreachable `capacity_overflow` (13),
`posix_memalign` (43) and the panic of a coefficient outside `K` (539), at which no walk goes on. -/
def cuts : List Nat :=
  [23, 68, 84, 117, 129, 147, 159, 184] ++ (List.range 8).map (203 + ·) ++ [213, 220, 227, 239] ++
    (List.range 8).map (251 + ·) ++ [272, 313, 315, 338, 349, 359, 369, 381] ++ (List.range 8).map (392 + ·) ++
    [414, 467, 473, 481, 508, 511, 13, 43, 539, 594]

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
