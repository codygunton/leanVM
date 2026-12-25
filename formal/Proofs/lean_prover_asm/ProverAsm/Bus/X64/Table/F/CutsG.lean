module

public import ProverAsm.Bus.X64.Table.F.CutsE
public import ProverAsm.Bus.X64.Table.WalkOk

/-!
# `table_sumcheck::prove`, phase `F`: the cuts of the cover's degrees and argmax

Each round of the greedy cover (`.LBB336_49`) allocates the degrees (`calloc(n_cols, 8)`), counts each
edge's ends, then takes the column of the greatest degree, the last on a tie: from eight columns a
vector loop over eight lanes, then a scalar loop over the rest.

- `g0` (378, `.LBB336_49`): the round's head, RBX `n_cols`, R12 the groups' length (ghost 80), R15
  the edges' length, the groups' `Vec` at 1152 (capacity 81, pointer 82, length 80), the argmax's
  bounds at 160 (`n_cols - 1`, 84), 1120 (`n_cols - 2`, 85), 1312 (`(n_cols - 1) & -8`, 86) and 152
  (`(n_cols - 1) & -8` plus one, 87); `calloc` returns to 383;
- `gc` (383): after `calloc`, RAX the degrees (83);
- `dl` (391, `.LBB336_51`): the edge (region 24, read-only) at RDX (88), RCX the edges' end (89);
- `ds1` (396): the degree of its first end `a` (RDI, 90; region 24, born, at `deg + 8 a`), RAX its
  second end `b` (91);
- `ds2` (400): the degree of `b` (region 24, born, at `deg + 8 b`);
- `d0` (419): the degree of column 0 (region 24, read-only);
- `av` (441, `.LBB336_60`): the vector loop at `8 t` (RAX, 94): the degrees of the columns `8 t + 1`
  to `8 t + 8` (region 24, read-only, 64 bytes at `deg + 8 + 8 · 8 t`); YMM1, YMM2 the lanes'
  greatest degrees (104 to 111), YMM0, YMM3 their columns (100 to 103, 112 to 115), YMM4 the columns
  `8 t + 1` to `8 t + 4` (116 to 119), YMM11, YMM12, YMM13 the broadcasts `4`, `2^63`, `8`;
- `asc` (496, `.LBB336_62`): the scalar loop at the column `c` (RCX, 97; region 24, read-only, at
  `deg + 8 c`), RAX the greatest degree so far (95), R8 its last column (96);
- `ag` (505, `.LBB336_63`): R8 the column `left` (96).
-/

namespace ProverAsm.Bus.X64.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace F

/-- The groups' `Vec` at 1152 and the argmax's bounds. -/
def wG : List Write :=
  wE ++ [⟨9, 1152, 8, .var 81⟩, ⟨9, 1160, 8, .var 82⟩, ⟨9, 1168, 8, .var 80⟩, ⟨9, 160, 8, .var 84⟩,
    ⟨9, 1120, 8, .var 85⟩, ⟨9, 1312, 8, .var 86⟩, ⟨9, 152, 8, .var 87⟩]

/-- The round's registers. -/
def gRegs : List (Reg64 × Sym) := [(.rbx, .var 36), (.r12, .var 80), (.r15, .var 58), (.r14, .var 47)]

/-- **The round's head** (`.LBB336_49`). -/
def g0 : Cut2 := cutF 378 gRegs wG (rs := inR) (al := inA) (ro := [23]) (born := [22]) (ret := 383)

/-- **After `calloc`**: RAX the degrees. -/
def gc : Cut2 := cutF 383 ((.rax, .var 83) :: gRegs) wG (rs := inR) (al := inA) (ro := [23]) (born := [22])

/-- The degrees at 192, the edges' pointer at 224. -/
def wD : List Write := wG ++ [⟨9, 192, 8, .var 83⟩, ⟨9, 224, 8, .var 56⟩]

/-- The degrees' loop's registers: RDX the edge, RCX the edges' end. -/
def dRegs : List (Reg64 × Sym) := (.rdx, .var 88) :: (.rcx, .var 89) :: gRegs

/-- **The degrees' loop** (`.LBB336_51`): the edge (region 24, read-only). -/
def dl : Cut2 :=
  cutF 391 dRegs wD (rs := inR ++ [(88, 40)]) (al := inA ++ [(.var 88, 24, 0)]) (ro := [23, 24])
    (born := [22])

/-- A degree's slot, `deg + 8 x`. -/
def degAt (x : Nat) : Sym := .bin .add .W64 (.var 83) (.bin .mul .W64 (.var x) (.lit 8))

/-- **The first end's degree**: RDI `a`, RAX `b`, the slot `deg + 8 a` (region 24, born). -/
def ds1 : Cut2 :=
  cutF 396 ((.rdi, .var 90) :: (.rax, .var 91) :: dRegs) wD (rs := inR ++ [(92, 8)])
    (al := inA ++ [(degAt 90, 24, 0)]) (ro := [23]) (born := [22, 24])

/-- **The second end's degree**: R8 the degrees, the slot `deg + 8 b` (region 24, born). -/
def ds2 : Cut2 :=
  cutF 400 ((.rdi, .var 90) :: (.rax, .var 91) :: (.r8, .var 83) :: dRegs) wD (rs := inR ++ [(93, 8)])
    (al := inA ++ [(degAt 91, 24, 0)]) (ro := [23]) (born := [22, 24])

/-- The argmax's words: the round's, the groups' length at 32, the edges' at 384. -/
def wM : List Write := wD ++ [⟨9, 32, 8, .var 80⟩, ⟨9, 384, 8, .var 58⟩]

/-- The argmax's registers: RSI `n_cols - 1`, RDI `(n_cols - 1) & -8`. -/
def mRegs : List (Reg64 × Sym) := [(.rsi, .var 84), (.rdi, .var 86), (.rbx, .var 36)]

/-- **The degree of column 0** (region 24, read-only). -/
def d0 : Cut2 :=
  cutF 419 mRegs wM (rs := inR ++ [(83, 8)]) (al := inA ++ [(.var 83, 24, 0)]) (ro := [23, 24])
    (born := [22])

/-- Four lanes over the ghosts from `g`. -/
def lanes4 (g : Nat) : List Sym := (List.range 4).map fun j => .var (g + j)

/-- The degrees of the vector loop's round are 8 past `deg + 8 · 8 t`, as the code computes it. -/
def degV : Sym := .bin .add .W64 (.var 83) (.bin .mul .W64 (.var 94) (.lit 8))

/-- **The vector loop** (`.LBB336_60`). -/
def av : Cut2 :=
  { cutF 441 ((.rax, .var 94) :: (.rdx, .var 83) :: mRegs) wM (rs := inR ++ [(98, 64)])
      (al := inA ++ [(degV, 24, -8)]) (ro := [23, 24]) (born := [22]) with
    vregs := [(.mm0, lanes4 100), (.mm1, lanes4 104), (.mm2, lanes4 108), (.mm3, lanes4 112),
      (.mm4, lanes4 116), (.mm11, (List.range 4).map fun _ => .lit 4),
      (.mm12, (List.range 4).map fun _ => .lit 9223372036854775808),
      (.mm13, (List.range 4).map fun _ => .lit 8)] }

/-- The degree of the column `c`, `deg + 8 c`. -/
def degC : Sym := .bin .add .W64 (.var 83) (.bin .mul .W64 (.var 97) (.lit 8))

/-- **The scalar loop** (`.LBB336_62`): the column `c`'s degree (region 24, read-only). -/
def asc : Cut2 :=
  cutF 496 [(.rax, .var 95), (.r8, .var 96), (.rcx, .var 97), (.rsi, .var 83), (.rbx, .var 36)] wM
    (rs := inR ++ [(99, 8)]) (al := inA ++ [(degC, 24, 0)]) (ro := [23, 24]) (born := [22])

/-- **The column of the greatest degree** (`.LBB336_63`): R8 `left`. -/
def ag : Cut2 := cutF 505 [(.r8, .var 96), (.rbx, .var 36)] wM (rs := inR) (al := inA) (ro := [23]) (born := [22])

/-- **No group** (`.LBB336_33`): `used`'s build from `lin` alone, R14 `lin`'s length. -/
def u0 : Cut2 :=
  cutF 277 [(.r14, .var 47)]
    (wArgs ++ wTab ++ wInB ++ wL ++
      [⟨9, 1536, 8, .var 57⟩, ⟨9, 1544, 8, .var 56⟩, ⟨9, 1552, 8, .var 58⟩, ⟨9, 1152, 8, .lit 0⟩,
        ⟨9, 1160, 8, .lit 8⟩, ⟨9, 1168, 8, .lit 0⟩])
    (rs := inR) (al := inA) (ro := [23]) (born := [22])

/-- The cuts of the edges and the degrees. -/
def egCuts : List Nat := [204, 239, 277, 315, 330, 378, 391, 396, 400, 419, 441, 496, 505, 1002, 1007]

/-- The panics these walks reach: the calls of `panic_bounds_check` (`.LBB336_624`, `_641`, `_654`: a
degree's index, the argmax's tail) and `.LBB336_653` (no column, edges left: the first edge's degree
out of bounds), which the invariant refutes. -/
def panicsG : List Nat := [5562, 5639, 5731, 5740]

/-- The callees' results and ranges, by the directive they return to: `malloc`'s block (34, 122), the
`lin`'s `do_reserve_and_handle` (160), the edges' `grow_one` (259), `calloc`'s degrees (383). -/
def calleeF : Nat → Callee
  | 34 => { res := [(.rax, 28)] }
  | 122 => { res := [(.rax, 44)] }
  | 160 => { resM := [(9, 704, 45), (9, 712, 46)], clim := [(9, 704, 720)] }
  | 259 => { resM := [(9, 1536, 57), (9, 1544, 56)], clim := [(9, 1536, 1552)] }
  | 383 => { res := [(.rax, 83)] }
  | _ => {}

/-- The ghosts a leaf gives the lanes of `B`'s vector registers that are a ghost (which `σOf` does not
read). -/
def σVec (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.vregs.flatMap fun (r, ls) => match S.vreg r with
    | some vs => (ls.zipIdx.filterMap fun (l, i) => match l with
      | .var j => some (j, vlaneAt vs i)
      | _ => none)
    | none => []

/-- The ghosts of an edge from `A` to `B` with vector registers. -/
def σV (A B : Cut2) (S : SState) : List (Nat × Sym) := σVec B S ++ σOf [] A B S

/-- The stops of the walks of `F/CutsE` and `F/CutsG`. -/
def stopsEG : List Nat := linCuts ++ egCuts ++ [5619, 5729, 5769] ++ panicsG

end F

end

end ProverAsm.Bus.X64.Table
