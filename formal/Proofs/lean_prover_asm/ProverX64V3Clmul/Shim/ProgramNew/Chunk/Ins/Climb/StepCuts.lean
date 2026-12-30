module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Cuts

/-!
# A level of the climb: its cuts

From `Cl` (`.LBB188_171`): the left node `L` (region `11`) was split; the middle entry and the right
half `R` (region `13`) go into `L`'s parent `P` (region `12`), `L` at `P`'s edge `pi`, `P` of `n`
entries. The walks know `pi` and `n` (`Clk pi n`: known words; its calls return to `K1` or `FM`),
so that every offset is a literal.

A non-full parent (`n < 11`), the regions `P` (`11`, ghost `89`) and `R` (`12`, ghost `95`):

- `K1 pi n`, `K2 pi n`, `K3 pi n` (`.LBB188_171 + 29`, `+ 39`, `+ 58`): after `memmove` moved
  `P`'s keys, values and edges from `pi` on one slot up (`pi < n`).
- `KL pi n` (`.LBB188_178`): `P` ready for the middle entry's key and `R` at `pi + 1`; the children
  of `P` that move up (edges `pi + 2` to `n + 1`) are regions `13` on (ghosts `101` on), each
  the word at its edge (an alias). Its walk reparents `R` and them, to the key's entry `PG`.

A full parent (`n = 11`), split at `smid pi` (`4`, `5` or `6`), the middle entry going into the
half `sxr pi` (`P` or the new node `N`, region `13`, ghost `96`) at `sidx pi`:

- `FM pi` (`.LBB188_193 + 4`): `malloc(464)` returned (RAX ghost `96`); `FB pi` (`+ 6`): `N` a
  region.
- `F1 pi`, `F2 pi`, `F3 pi` (`+ 37`, `+ 45`, `+ 62`): after `memcpy` copied `P`'s keys, values and
  edges past the middle to `N`; the middle entry (`P`'s at `smid pi`) in the frame (ghosts `97`
  capacity, `98` buffer, `99` length, `100` key).
- `FL pi` (`.LBB188_199`): `N`'s children (regions `14` on, ghosts `101` on) to reparent.
- `G1 pi`, `G2 pi`, `G3 pi` (`.LBB188_203 + 20`, `+ 29`, `+ 43`): after `memmove` moved the half's
  keys, values and edges from `sidx pi` on (the key not at the half's end).
- `XL pi` (`.LBB188_206`): the half ready for the key and `R`; its children that move up are
  regions `14` on. Its walk reparents them, to `Cl` (the parent's parent) or `NR` (`P` the root).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The known words -/

/-- A node's length (region `r`) as a known word. -/
def lenW (r n : Nat) : Write := ⟨r, 362, 2, .lit n⟩

/-- **`Cl` knowing `pi` and `n`**: `L`'s `parent_idx`, `P`'s length. -/
def Clk (pi n : Nat) : Cut2 :=
  let ws : List Write := [⟨11, 360, 2, .lit pi⟩, lenW 12 n] ++ Cl.words
  { Cl with words := ws, ret := if n < 11 then label_171Offset + 29 else label_193Offset + 4 }

/-! ## A non-full parent -/

/-- The parent (`11`) and the right half (`12`). -/
def pR : List (Nat × Nat) := [(89, 464), (95, 368)]

/-- The words both paths to `.LBB188_178` store: the middle entry's capacity, the parent. -/
def kW0 : List Write := clW ++ [slotW 56 (.var 91), slotW 16 (.ptr 11 0)]

/-- The words past the first `memmove`: the right half, `8 (pi + 1)`, the height, the key. -/
def kW (pi : Nat) : List Write :=
  kW0 ++ [slotW 112 (.ptr 12 0), slotW 120 (.lit (8 * (pi + 1))), slotW 160 (.var 90),
    slotW 200 (.var 94)]

/-- The registers past the first `memmove`. -/
def kR (pi n : Nat) : List (Reg64 × Sym) :=
  [(.r13, .lit pi), (.r14, .lit n), (.r15, .lit (pi + 1)), (.r12, .lit (8 * (n - pi))),
    (.rbx, .var 69), (.rbp, .var 74)]

/-- **The keys moved** (`.LBB188_171 + 29`). -/
def K1 (pi n : Nat) : Cut2 :=
  mk (label_171Offset + 29) (kR pi n) (kW pi) (extra := pR) (born := [11, 12])
    (ret := label_171Offset + 39)

/-- **The values moved** (`.LBB188_171 + 39`). -/
def K2 (pi n : Nat) : Cut2 :=
  mk (label_171Offset + 39) (kR pi n) (kW pi) (extra := pR) (born := [11, 12])
    (ret := label_171Offset + 58)

/-- **The edges moved** (`.LBB188_171 + 58`). -/
def K3 (pi n : Nat) : Cut2 :=
  mk (label_171Offset + 58) (kR pi n) (kW pi) (extra := pR) (born := [11, 12])

/-- `count` children from edge `e0` of the node in region `rn`, regions from `r0` on (ghosts `101`
on), each the word at its edge. -/
def chRs (count : Nat) : List (Nat × Nat) := (List.range count).map fun j ↦ (101 + j, 368)

/-- The children's aliases: region `r0 + j` the word at edge `e0 + j` of region `rn`. -/
def chAl (rn r0 e0 : Nat) : Nat → List (Sym × Nat × Int)
  | 0 => []
  | c + 1 => (.load rn (368 + 8 * (e0 + c)) 8, r0 + c, 0) :: chAl rn r0 e0 c

theorem mem_chAl {rn r0 e0 : Nat} : ∀ {c : Nat} {q : Sym × Nat × Int}, q ∈ chAl rn r0 e0 c →
    ∃ j < c, q = (.load rn (368 + 8 * (e0 + j)) 8, r0 + j, 0)
  | 0, _, h => by cases h
  | c + 1, q, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨c, by omega, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := mem_chAl h
      exact ⟨j, by omega, rfl⟩

theorem lookup_chAl (rn r0 e0 : Nat) : ∀ c, ∀ j < c,
    (chAl rn r0 e0 c).lookup (.load rn (368 + 8 * (e0 + j)) 8) = some (r0 + j, 0)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | c + 1, j, hj => by
    simp only [chAl, List.lookup_cons]
    by_cases hjc : j = c
    · subst hjc; simp
    · rw [show (Sym.load rn (368 + 8 * (e0 + j)) 8 == Sym.load rn (368 + 8 * (e0 + c)) 8) = false
        from by simp; omega]
      exact lookup_chAl rn r0 e0 c j (by omega)

/-- **The parent ready for the key and `R`** (`.LBB188_178`): its children from edge `pi + 2` on,
regions `13` on. -/
def KL (pi n : Nat) : Cut2 :=
  mk label_178Offset [(.r8, .var 94), (.r12, .ptr 12 0), (.r9, .ptr 11 0), (.r11, .var 90),
    (.r10, .var 79), (.r13, .lit pi), (.r14, .lit n), (.r15, .lit (pi + 1)), (.rbx, .var 69),
    (.rbp, .var 74)] kW0 (extra := pR ++ chRs (n - pi)) (aliases := chAl 11 13 (pi + 2) (n - pi))
    (born := List.range' 11 (2 + (n - pi)))

/-! ## A full parent -/

/-- The split's middle entry for `L` at `pi` (`splitpoint`). -/
def smid (pi : Nat) : Nat := if pi < 5 then 4 else if pi ≤ 6 then 5 else 6

/-- `L`'s index in its half. -/
def sidx (pi : Nat) : Nat := if pi < 5 then pi else if pi = 5 then 5 else if pi = 6 then 0 else pi - 7

/-- The middle entry goes into the new node. -/
def sgt (pi : Nat) : Bool := decide (6 ≤ pi)

/-- The half's region: the new node's `13`, the parent's `11`. -/
def sxr (pi : Nat) : Nat := if sgt pi then 13 else 11

/-- The half's length before the insert. -/
def sxlen (pi : Nat) : Nat := if sgt pi then 10 - smid pi else smid pi

/-- R13 past the side's choice: `L`'s index, less `7` past the middle `6`. -/
def r13f (pi : Nat) : Nat := if pi < 7 then pi else pi - 7

/-- `120(%rsp)`: `0` for the parent; for the new node, `RAX` (ghost `125`) with its low byte `1`. -/
def sideW (pi : Nat) : Write :=
  ⟨0, slot 120, 4, if sgt pi then .un .trunc .W32 (.bin .merge .W8 (.var 125) (.lit 1)) else .lit 0⟩

/-- The words the split keeps: `K`'s, the right half, `L`'s index in its half, the side. -/
def fW (pi : Nat) : List Write :=
  kW0 ++ [slotW 160 (.var 90), slotW 112 (.ptr 12 0), slotW 200 (.var 94),
    slotW 136 (.lit (sidx pi)), sideW pi]

/-- The registers at `malloc`'s return. -/
def fR (pi : Nat) : List (Reg64 × Sym) :=
  [(.r15, .lit (smid pi)), (.r14, .lit 11), (.r13, .lit (r13f pi)), (.r12, .ptr 12 0),
    (.rbx, .var 69), (.rbp, .var 74)]

/-- **`malloc(464)` returned** (`.LBB188_193 + 4`). -/
def FM (pi : Nat) : Cut2 :=
  mk (label_193Offset + 4) ((.rax, .var 96) :: fR pi) (fW pi ++ [lenW 11 11]) (extra := pR)
    (born := [11, 12])

/-- The parent, the right half, the new node (`13`). -/
def nR3 : List (Nat × Nat) := pR ++ [(96, 464)]

/-- **The new node** (`.LBB188_193 + 6`), region `13`. -/
def FB (pi : Nat) : Cut2 :=
  mk (label_193Offset + 6) ((.rax, .ptr 13 0) :: fR pi) (fW pi ++ [lenW 11 11]) (extra := nR3)
    (born := [11, 12, 13]) (ret := label_193Offset + 37)

/-- The copies' words: the split's, `11`, the middle entry, the values' address, the new node's
`parent` and length. -/
def cW (pi : Nat) (v80 : Sym) : List Write :=
  fW pi ++ [slotW 216 (.lit 11), slotW 40 (.var 97), slotW 176 (.var 98), slotW 240 (.var 99),
    slotW 168 (.var 100), slotW 80 v80, ⟨13, 0, 8, .lit 0⟩, lenW 13 (10 - smid pi)]

/-- The copies' registers. -/
def cR (pi : Nat) (r14 : Nat) : List (Reg64 × Sym) :=
  [(.r15, .lit (smid pi)), (.r14, .lit r14), (.r13, .ptr 13 0), (.rbx, .var 69), (.rbp, .var 74)]

/-- **The keys copied** (`.LBB188_193 + 37`). -/
def F1 (pi : Nat) : Cut2 :=
  mk (label_193Offset + 37) ((.r12, .ptr 13 0) :: cR pi (8 * (10 - smid pi)))
    (cW pi (.ptr 11 96) ++ [lenW 11 11]) (extra := nR3) (born := [11, 12, 13])
    (ret := label_193Offset + 45)

/-- **The values copied** (`.LBB188_193 + 45`). -/
def F2 (pi : Nat) : Cut2 :=
  mk (label_193Offset + 45) ((.r12, .ptr 13 0) :: cR pi (8 * (10 - smid pi)))
    (cW pi (.ptr 13 0) ++ [lenW 11 11]) (extra := nR3) (born := [11, 12, 13])
    (ret := label_193Offset + 62)

/-- **The edges copied** (`.LBB188_193 + 62`): the parent's length the middle. -/
def F3 (pi : Nat) : Cut2 :=
  mk (label_193Offset + 62) ((.r12, .lit (10 - smid pi)) :: cR pi (11 - smid pi))
    (cW pi (.ptr 13 0) ++ [lenW 11 (smid pi)]) (extra := nR3) (born := [11, 12, 13])

/-- **The new node's children** (`.LBB188_199`): regions `14` on. -/
def FL (pi : Nat) : Cut2 :=
  mk label_199Offset ((.r8, .lit (11 - smid pi)) :: (.rax, .lit ((11 - smid pi) % 4)) ::
      cR pi (11 - smid pi)) (cW pi (.ptr 13 0) ++ [lenW 11 (smid pi)])
    (extra := nR3 ++ chRs (11 - smid pi)) (aliases := chAl 13 14 0 (11 - smid pi))
    (born := List.range' 11 (3 + (11 - smid pi)))

/-- The words past the new node's children: the split's, the middle entry, the new node, the
lengths. -/
def xW (pi : Nat) : List Write :=
  fW pi ++ [slotW 40 (.var 97), slotW 176 (.var 98), slotW 240 (.var 99), slotW 168 (.var 100),
    slotW 80 (.ptr 13 0), lenW 11 (smid pi), lenW 13 (10 - smid pi)]

/-- **The half chosen** (`.LBB188_203 + 4`): R12 the half. -/
def FX (pi : Nat) : Cut2 :=
  mk (label_203Offset + 4) [(.r12, .ptr (sxr pi) 0), (.r8, .ptr 11 0), (.rbx, .var 69),
    (.rbp, .var 74)] (xW pi) (extra := nR3) (born := [11, 12, 13]) (ret := label_203Offset + 20)

/-- The insert's words: the split's, the middle entry, the new node, the half's lengths. -/
def gW (pi : Nat) : List Write :=
  kW0 ++ [slotW 160 (.var 90), slotW 112 (.ptr 12 0), slotW 200 (.var 94),
    slotW 136 (.lit (sidx pi)), slotW 40 (.var 97), slotW 176 (.var 98), slotW 240 (.var 99),
    slotW 168 (.var 100), slotW 80 (.ptr 13 0), slotW 216 (.lit (sxlen pi - sidx pi)),
    lenW 11 (smid pi), lenW 13 (10 - smid pi)]

/-- The insert's registers. -/
def gR (pi : Nat) : List (Reg64 × Sym) :=
  [(.r12, .ptr (sxr pi) 0), (.r13, .lit (sidx pi)), (.r14, .lit (sidx pi + 1)),
    (.r15, .lit (sxlen pi)), (.rbx, .var 69), (.rbp, .var 74)]

/-- **The half's keys moved** (`.LBB188_203 + 20`). -/
def G1 (pi : Nat) : Cut2 :=
  mk (label_203Offset + 20) (gR pi) (gW pi ++ [slotW 120 (.lit (8 * (sxlen pi - sidx pi)))])
    (extra := nR3) (born := [11, 12, 13]) (ret := label_203Offset + 29)

/-- **The half's values moved** (`.LBB188_203 + 29`). -/
def G2 (pi : Nat) : Cut2 :=
  mk (label_203Offset + 29) (gR pi) (gW pi ++ [slotW 120 (.lit (8 * (sxlen pi - sidx pi)))])
    (extra := nR3) (born := [11, 12, 13]) (ret := label_203Offset + 43)

/-- **The half's edges moved** (`.LBB188_203 + 43`). -/
def G3 (pi : Nat) : Cut2 :=
  mk (label_203Offset + 43) (gR pi) (gW pi ++ [slotW 120 (.lit (8 * (sxlen pi - sidx pi)))])
    (extra := nR3) (born := [11, 12, 13])

/-- **The half ready for the key and `R`** (`.LBB188_206`): its children from edge `sidx pi + 2`
on, regions `14` on. -/
def XL (pi : Nat) : Cut2 :=
  mk label_206Offset ((.r8, .ptr 11 0) :: gR pi) (gW pi)
    (extra := nR3 ++ chRs (sxlen pi - sidx pi))
    (aliases := chAl (sxr pi) 14 (sidx pi + 2) (sxlen pi - sidx pi))
    (born := List.range' 11 (3 + (sxlen pi - sidx pi)))

/-- `handle_alloc_error(8, 464)` for the split's new node. -/
def splitStop : Nat := label_334Offset

/-- The level's walks' cuts. -/
def lcuts : List Nat :=
  cuts ++ [label_171Offset, label_218Offset, label_330Offset, label_334Offset, label_193Offset + 6,
    label_178Offset, label_199Offset, label_203Offset + 4, label_206Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
