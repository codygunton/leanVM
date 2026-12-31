module

public import ProverAsm.Keccak.X64.HashMany.TailLoop
public meta import ProverAsm.Keccak.X64.HashMany.TailLoop
public import ProverAsm.Keccak.X64.HashMany.CallFast

/-!
# The tail's partial word: its walks and closed checks

From the partial word's head (`.LBB203_49`, `pcW w` with `w` the tail's whole words, R13 the literal
`32 w` that the first load indexes by) the code loads lane `w` of the four states (`p1C`), then
copies the tail's last `part = len % 136 % 8` bytes of each of the four inputs into the frame's word
at `1280` by `memcpy` (four calls through the GOT; `mcC j` after the `j`th, the word copied a memory
result, ghost `79 + j`), gathers them in YMM0 and XORs them into the lanes, then reaches the
padding's head (`padC`, `.LBB203_65`). With `part = 0` it goes there at once.

The cuts after the head have the frame's regions and the slot of a call's return address just below
the frame (region 10, born: it is in the outer memory).

- `pc_ok`: the head's load, each word;
- `p1_ok`, `mc1_ok` to `mc4_ok`: the walks from `p1C` and after each call, their panics refuted,
  their calls' and the padding's edges, the gathered lanes.
-/

namespace ProverAsm.Keccak.X64.HashMany

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Statement ProverAsm.Statement.Keccak
open ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit
open ProverAsm.Model.Keccak.Sponge

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The base of group `G`'s inputs, `rdi + 4 len G` (R13 across the partial word's calls). -/
def grpS : Sym := .bin .add .W64 (.var 5) (.bin .shl .W64 (.bin .mul .W64 (.var 30) (.var 3)) (.lit 2))

/-- The regions of the partial word's cuts: the frame's and the return address's slot below it. -/
def pwRs : List (Nat × Nat) := frameC.rs ++ [(64, 8)]

/-- The tail's words without the states' lanes. -/
def baseWords : List Write := frameC.words ++ slotWords ++ splatWords ++ groupWords

/-- Lane `w` of the four states (ghosts 94 to 97), saved at `0(%rsp)`. -/
def savedW : List Write := (List.range 4).map fun j => ⟨9, 8 * j, 8, .var (94 + j)⟩

/-- Four words at `o` in the frame. -/
def quad (o : Nat) (vs : List Sym) : List Write :=
  (List.range 4).map fun j => ⟨9, o + 8 * j, 8, vs.getD j (.lit 0)⟩

/-- A cut of the partial word at directive `i`, its registers and words. -/
def pwCut (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write)
    (vregs : List (RegMm × List Sym) := []) : Cut2 where
  i := i
  ret := ret
  rs := pwRs
  regs := regs
  vregs := vregs
  words := words
  bounds := frameC.bounds
  aliases := [(.ptr 9 (-8), 10, 0)]
  dirty := [(0, 0, 48), (9, 0, 3136), (10, 0, 8)]
  labels := frameC.labels
  ro := frameC.ro
  born := [10]

/-- The words at `32(%rsp)` before the last call, as ghosts 84 to 86 (the code's blend), and R13,
the last input's tail (ghost 87). -/
def σ4 (S : SState) : List (Nat × Sym) :=
  (List.range 3).map (fun i => (84 + i, loadSym S.mem 9 (32 + 8 * i) 8)) ++ [(87, (S.reg .r13).getD (.lit 0))]

/-- The registers the calls keep; ghost 88 is the lanes' offset `32 w`. -/
def mcRegs : List (Reg64 × Sym) :=
  [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, .bin .mul .W64 (.var 3) (.lit 4)), (.r12, slotV 1136),
    (.r13, grpS), (.r14, .var 88), (.r15, .var 32)]

/-- The partial word's head, word `w` (`.LBB203_49`): `partC` with R13 the literal `32 w`, which the
first load indexes by. -/
def pcW (w : Nat) : Cut2 :=
  { partC with regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, .bin .mul .W64 (.var 3) (.lit 4)),
    (.r11, .var 31), (.r13, .lit (32 * w)), (.r14, .var 32)] }

/-- **After the head's load** (lane `w` of the four states in YMM0, ghosts 94 to 97), any word. -/
def p1C : Cut2 :=
  pwCut 287 308 [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, .bin .mul .W64 (.var 3) (.lit 4)),
    (.r11, .var 31), (.r13, .var 88), (.r14, .var 32)] (baseWords ++ stWords)
    [(.mm0, [.var 94, .var 95, .var 96, .var 97])]

/-- **After the `j`th call** (`j` from 1). -/
def mcC : Nat → Cut2
  | 1 => pwCut 308 321 mcRegs (baseWords ++ stWords ++ savedW ++ [⟨9, 1280, 8, .var 80⟩])
  | 2 => pwCut 321 335 mcRegs (baseWords ++ stWords ++ savedW ++ quad 32 [.var 80] ++
      [⟨9, 1280, 8, .var 81⟩])
  | 3 => pwCut 335 352 mcRegs (baseWords ++ stWords ++ savedW ++ quad 32 [.var 80] ++
      quad 64 [.var 80, .var 81] ++ [⟨9, 1280, 8, .var 82⟩])
  | _ => pwCut 352 0 (mcRegs.map fun q => if q.1 == .r13 then (.r13, .var 87) else q)
      (baseWords ++ stWords ++ savedW ++ quad 32 [.var 84, .var 85, .var 86] ++ [⟨9, 1280, 8, .var 83⟩])

/-- **The padding's head** (`.LBB203_65`): the lanes `w` of the four states with the partial words
XORed in, in YMM0 (ghosts 90 to 93). -/
def padC : Cut2 :=
  pwCut 994 0 [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, .bin .mul .W64 (.var 3) (.lit 4)),
    (.rsi, .var 4), (.r11, .var 31), (.r13, .var 88), (.r14, .var 32)] (baseWords ++ stWords)
    [(.mm0, [.var 90, .var 91, .var 92, .var 93])]

/-- The padding's head, word `w`: R13 the literal `32 w`, which the store indexes by. -/
def padW (w : Nat) : Cut2 :=
  { padC with regs := [(.rsp, .ptr 9 0), (.rbp, .ptr 0 40), (.rbx, .bin .mul .W64 (.var 3) (.lit 4)),
    (.rsi, .var 4), (.r11, .var 31), (.r13, .lit (32 * w)), (.r14, .var 32)] }

/-- The bounds checks' values: `X` is the tail's whole words' end, `blk + 8 w`. -/
def pwAtom (s : Sym) : Option Lin :=
  if s = .var 3 then some ⟨1, 0, 0⟩
  else if s = slotV 1088 then some ⟨0, 1, 0⟩
  else if s = slotV 1072 then some ⟨1, 1, 0⟩
  else if s = slotV 1064 then some ⟨2, 1, 0⟩
  else if s = slotV 1056 then some ⟨3, 1, 0⟩
  else if s = slotV 1080 then some ⟨4, -1, 0⟩
  else if s = slotV 648 then some ⟨3, -1, 0⟩
  else if s = slotV 640 then some ⟨2, -1, 0⟩
  else if s = slotV 632 then some ⟨1, -1, 0⟩
  else if s = slotV 1136 then some ⟨1, -1, 0⟩
  else none

/-- The panics' calls, cuts so that the walks stop there. -/
def pwCuts : List Nat := [994, 2035, 2048, 2055, 2063]

/-- The walk from a cut of the partial word. -/
def pwWalk (A : Cut2) : Option (List Leaf) := run code (jumpTable code) pwCuts A.i A.S

/-- The state of the leaf of `lv` at stop `st`. -/
def leafSt (lv : List Leaf) (st : Stop) : SState := ((lv.find? (·.stop == st)).map (·.S)).getD tailC.S

/-- A stop whose return address is `r`'s, if a call. -/
def retIs (r : Nat) : Stop → Bool
  | .call _ i => i == r
  | .callAt _ _ => false
  | _ => true

/-- A leaf of `lv`: refuted, or at one of the stops `good`, with its state. -/
def pwLeaf (lv : List Leaf) (good : List Stop) (lf : Leaf) : Bool :=
  refutes pwAtom 0 lf || good.any fun st => lf.stop == st && lf.S == leafSt lv st

/-- The writes' ranges. -/
def pwLim : List (Nat × Nat × Nat) := [(9, 0, 3136), (10, 0, 8)]

/-- The return address's slot, the offset and lane `w` from the head, word `w`. -/
def σpc (w : Nat) : List (Nat × Sym) :=
  [(64, .bin .sub .W64 (.var 40) (.lit 8)), (88, .lit (32 * w))] ++
    (List.range 4).map fun j => (94 + j, .var (200 + 4 * w + j))

/-- The head's one-load walk `l`, word `w`. -/
def pcOk (w : Nat) (l : List Leaf) : Bool :=
  l.all (fun lf => lf.stop == .at 287 && lf.S == leafSt l (.at 287)) &&
    edgeOkF 64 (σpc w) (pcW w) p1C 10 (leafSt l (.at 287)) pwLim

/-- The lanes at the padding's head with no partial word. -/
def σpz : List (Nat × Sym) := (List.range 4).map fun j => (90 + j, .var (94 + j))

/-- The lanes at the padding's head after the last call. -/
def σpd (S : SState) : List (Nat × Sym) := (List.range 4).map fun j => (90 + j, vlaneAt ((S.vreg .mm0).getD []) j)

/-- No partial word: the head's test. -/
def partZero : SBool := .cmp .eq .W64 (.bin .and .W64 (slotV 1136) (slotV 1136)) (.lit 0)

/-- Call `j`'s source (from 0): input `j`'s bytes after its whole words. -/
def srcS : Nat → Sym
  | 0 => .bin .add .W64 grpS (slotV 1088)
  | 1 => .bin .add .W64 (slotV 1072) grpS
  | 2 => .bin .add .W64 (slotV 1064) grpS
  | _ => .bin .add .W64 (slotV 1056) grpS

/-- The arguments of call `j` at its leaf `S`: the frame's word at `1280`, zeroed, the source, the
partial word's bytes; RSP the return address's slot. -/
def argsOk (j : Nat) (S : SState) : Bool :=
  S.reg .rdi == some (.ptr 9 1280) && S.reg .rsi == some (srcS j) && S.reg .rdx == some (slotV 1136) &&
    S.reg .rsp == some (.ptr 9 (-8)) &&
    (List.range 8).all fun t => findWrite 9 (1280 + t) S.mem == some (.lit 0, t)

/-- The walk `l0` after the head's load: to the padding's head with no partial word, or to the
first call. -/
def pwOk0 (l0 : List Leaf) : Bool :=
  l0.all (fun lf => retIs 308 lf.stop) && l0.all (pwLeaf l0 [.at 994, .call "memcpy" 308]) &&
    l0.all (fun lf => lf.stop != .at 994 || lf.conds.head? == some (partZero, true)) &&
    edgeOkF 90 σpz p1C padC 11 (leafSt l0 (.at 994)) pwLim &&
    callOkF [] [] [(9, 1280, 80)] p1C (mcC 1) 11 (leafSt l0 (.call "memcpy" 308)) pwLim
      [(9, 1280, 1288)] [] && argsOk 0 (leafSt l0 (.call "memcpy" 308))

/-- The walk `l` after call `j` (1 to 3) to the next call, returning to `r`. -/
def pwOkC (j r : Nat) (σ : List (Nat × Sym)) (l : List Leaf) : Bool :=
  l.all (fun lf => retIs r lf.stop) && l.all (pwLeaf l [.call "memcpy" r]) &&
    callOkF σ [] [(9, 1280, 79 + j + 1)] (mcC j) (mcC (j + 1)) 11 (leafSt l (.call "memcpy" r))
      pwLim [(9, 1280, 1288)] [] && argsOk j (leafSt l (.call "memcpy" r))

/-- The last call's leaf: the blended words are the partial words. -/
def pwOk3 (l3 : List Leaf) : Bool :=
  (List.range 3).all fun i => unblend (sv (σ4 (leafSt l3 (.call "memcpy" 352))) (84 + i)) == .var (80 + i)

/-- The walk `l4` after the last call, to the padding's head, the gathered lanes. -/
def pwOk4 (l4 : List Leaf) : Bool :=
  l4.all (fun lf => retIs 0 lf.stop) && l4.all (pwLeaf l4 [.at 994]) &&
    edgeOkF 90 (σpd (leafSt l4 (.at 994))) (mcC 4) padC 11 (leafSt l4 (.at 994)) pwLim &&
    (List.range 4).all (fun j => unblend (vlaneAt (((leafSt l4 (.at 994)).vreg .mm0).getD []) j) ==
      .bin .xor .W64 (.var (if j < 3 then 84 + j else 83)) (.var (94 + j)))

/-- The head's walk, word `w`: one load. -/
def pcWalk (w : Nat) : Option (List Leaf) := run code (jumpTable code) [287] 285 (pcW w).S

end

end ProverAsm.Keccak.X64.HashMany
