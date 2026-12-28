module

public import ProverX64V3Clmul.Shim.ProgramNew.Cuts

/-!
# The encode loop's inner cuts

From `arm j` (`Cuts.lean`) instruction `pc` goes through, per arm `j`:

- `ini j`: the call of `TABLES`' `OnceLock::initialize` (`.LBB188_24`, `_32`, `_37`, `_44`, `_51`,
  `_324`), when its `Once` word is not `0`; `rin j`, its return;
- `tab j b`: `TABLES` built (`.LBB188_20`, `_28`, `_35`, `_40`, `_47`, `_61`), its first table's buffer
  region `12` (base ghost `74`, its first 48 bytes, read-only, aliased by the load of `TABLES + 8`);
  born iff `TABLES` was not built at the entry (`b = false`), its buffer then the runtime's at the
  entry or not data memory;
- `aft j t`: the return of the arm's `t`th call of `g_pow` (`t ≥ 1`), RAX its result (ghost
  `80 + resIdx j t`);
- `st`: the twelve stores (`.LBB188_73`), the tuple's words in ghosts `80` to `91`, the twelve words
  the stores write as regions `12` to `23` (base ghosts `92` to `103`, born: the stacked buffer);
- `nx`: the next instruction (`.LBB188_73 + 85`, past `je .LBB188_90`), region `11` the next
  instruction, before the dispatch on its tag.

Ghosts: `32` `pc`, `34` `48 (n - pc)` (`88(%rsp)` in an arm), `35` the instruction; `100 + s` the
arm's `s`th offset (`opnds`), `80 + i` the tuple's word `i` (`tupOf`), `74` `TABLES`' first buffer,
`92 + k` the address of the stacked word `(3 + k) n + pc`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

/-- A word of the frame: the 4-byte local at `X(%rsp)` holding `v`'s low bytes. -/
def slotW4 (X : Nat) (v : Sym) : Write := ⟨0, slot X, 4, v⟩

/-- An inner cut of the encode loop at directive `i`: R13 `pc`, region `11` the instruction (base
ghost `35`, read-only), `88(%rsp)` ghost `34`, `encW` and `words`. -/
def ecut (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0)
    (extra : List (Nat × Nat) := []) (aliases : List (Sym × Nat × Int) := []) (ro : List Nat := [])
    (dirty : List (Nat × Nat × Nat) := []) (born : List Nat := []) : Cut2 :=
  mk i ((.r13, .var 32) :: regs) (encW ++ slotW 88 (.var 34) :: words) ((35, 48) :: extra)
    aliases [] (11 :: ro) dirty born ret

/-! ## Each arm's layout -/

/-- The start of the arm's `TABLES` check that falls through to its read (`.LBB188_20`, …). -/
def tabAt : List Nat :=
  [label_20Offset, label_28Offset, label_35Offset, label_40Offset, label_47Offset, label_61Offset]

/-- The call of `OnceLock::initialize`'s block (`.LBB188_24`, …): the call at `+ 1`. -/
def iniAt : List Nat :=
  [label_24Offset, label_32Offset, label_37Offset, label_44Offset, label_51Offset, label_324Offset]

/-- The directive after the arm's `t`th call of `g_pow` (`t ≥ 1`), from the arm's read. -/
def callRet (j t : Nat) : Nat :=
  tabAt.getD j 0 + match j with
    | 0 => [0, 8, 11, 15].getD t 0
    | 1 | 3 | 4 => [0, 9, 12, 16].getD t 0
    | 2 => [0, 10].getD t 0
    | _ => 6 + 3 * t

/-- The calls of `g_pow` an arm makes: its offsets' count. -/
def nCalls (j : Nat) : Nat := [3, 3, 1, 3, 3, 10].getD j 0

/-- The tuple word the arm's `t`th call gives (`t ≥ 1`). -/
def resIdx (j t : Nat) : Nat := if j = 2 then 1 else t

/-- The registers that hold the arm's offsets still to hand `g_pow`, after `t` calls, and its
other callee-saved registers. -/
def armRegs (j t : Nat) : List (Reg64 × Sym) :=
  match j with
  | 0 | 1 | 4 =>
    (.r15, .ptr 11 48) ::
      ([(.r14, .var 100), (.rbx, .var 101), (.rbp, .var 102)].drop t ++
        if t = 3 then [(.rbx, .lit 0)] else [])
  | 3 =>
    (.r15, .ptr 11 48) ::
      ([(.r14, .var 100), (.rbx, .var 101), (.rbp, .var 102)].drop t ++
        if t = 3 then [(.rbx, .lit 0)] else [])
  | 2 => (.r14, .ptr 11 48) :: (if t = 0 then [(.rbp, .var 100)] else [(.rbx, .lit 0)])
  | _ =>
    (.r15, .var 91) ::
      ([(.rbp, .var 100), (.r14, .var 101), (.r12, .var 102), (.rbx, .var 103)].drop t ++
        [(.r12, .var 86), (.rbp, .var 87), (.rbx, .var 88), (.r14, .var 89)].take (t - 6))

/-- The frame slots of `KECCAK`'s offsets `4` to `9` (`144(%rsp)` …), 4 bytes each. -/
def kSlots : List Nat := [144, 184, 248, 200, 112, 176]

/-- The tuple words in the frame: word `i` at `X(%rsp)`. -/
def tupSlots : List (Nat × Nat) := [(0, 104), (1, 96), (2, 32), (3, 64), (4, 16), (5, 144)]

/-- The words an arm keeps in the frame after `t` calls: the tuple's words known so far (`known`),
and `KECCAK`'s pending offsets and next instruction. -/
def armWords (j t : Nat) (known : List Nat) : List Write :=
  (tupSlots.filter fun q ↦ known.contains q.1).map (fun q ↦ slotW q.2 (.var (80 + q.1))) ++
    if j = 5 then
      slotW 240 (.ptr 11 48) ::
        ((kSlots.zipIdx.filter fun q ↦ t ≤ q.2 + 4).map fun q ↦ slotW4 q.1 (.var (104 + q.2)))
    else []

/-- The tuple words known before any call: `SET`'s constant's limbs, `DEREF`'s flags, `KECCAK`'s
flag word. -/
def known0 (j : Nat) : List Nat :=
  match j with
  | 2 => [2, 3, 4]
  | 3 => [4, 5]
  | 5 => [11]
  | _ => []

/-- The tuple words known after `t ≥ 1` calls: word `0` (the opcode, read before the first call),
the results so far. -/
def knownAt (j t : Nat) : List Nat :=
  known0 j ++ 0 :: (List.range t).map fun s ↦ resIdx j (s + 1)

/-! ## The cuts -/

/-- **`TABLES`' initializer's call** of arm `j`: its block, before the call (the walk's leaf is the
call, back at `+ 2`). -/
def ini (j : Nat) : Cut2 :=
  ecut (iniAt.getD j 0) (armRegs j 0) (armWords j 0 (known0 j)) (ret := iniAt.getD j 0 + 2)

/-- **Back from `TABLES`' initializer** in arm `j`. -/
def rin (j : Nat) : Cut2 :=
  ecut (iniAt.getD j 0 + 2) (armRegs j 0) (armWords j 0 (known0 j))

/-- **`TABLES` built**, arm `j`: region `12` its first table's buffer (48 bytes, read-only, the
value at `TABLES + 8` its base), born unless `TABLES` was built at the entry (`b`). -/
def tab (j : Nat) (b : Bool) : Cut2 :=
  ecut (tabAt.getD j 0) (armRegs j 0) (armWords j 0 (known0 j)) (ret := callRet j 1)
    (extra := [(74, 48)]) (aliases := [(.load 8 8 8, 12, 0)]) (ro := [12])
    (born := if b then [] else [12])

/-- **Back from the arm's `t`th call of `g_pow`**: RAX its result. -/
def aft (j t : Nat) : Cut2 :=
  ecut (callRet j t) ((.rax, .var (80 + resIdx j t)) :: armRegs j t)
    (armWords j t (knownAt j (t - 1))) (ret := if t < nCalls j then callRet j (t + 1) else 0)

/-- RDX in the stores after `k` additions of `80(%rsp)` (`8 n`) to `128(%rsp) + 8 pc` (the buffer
plus `24 n + 8 pc`). -/
def stRdx : Nat → Sym
  | 0 => .bin .add .W64 (.var 48) (.bin .mul .W64 (.var 32) (.lit 8))
  | k + 1 => .bin .add .W64 (.var 46) (stRdx k)

/-- The address of the stacked word `(3 + k) n + pc`, as the stores compute it. -/
def stAddr : Nat → Sym
  | 0 => stRdx 0
  | k + 1 => .bin .add .W64 (stRdx k) (.var 46)

/-- **The twelve stores** (`.LBB188_73`): RCX the next instruction's address, the tuple's words in
ghosts `80` to `91` (six in the frame, six in registers); the stacked words they write as regions
`12` to `23`, born. -/
def st : Cut2 :=
  ecut label_73Offset
    [(.rcx, .ptr 11 48), (.r12, .var 86), (.rbp, .var 87), (.rbx, .var 88), (.r14, .var 89),
      (.rax, .var 90), (.r15, .var 91)]
    (tupSlots.map fun q ↦ slotW q.2 (.var (80 + q.1)))
    (extra := (List.range 12).map fun k ↦ (92 + k, 8))
    (aliases := (List.range 12).map fun k ↦ (stAddr k, 12 + k, 0))
    (dirty := (List.range 12).map fun k ↦ (12 + k, 0, 8))
    (born := (List.range 12).map (12 + ·))

/-- The directive past `je .LBB188_90`, the loop's back edge. -/
def nxAt : Nat := label_73Offset + 85

/-- The next instruction's tag, as the dispatch reads it. -/
def tagSym : Sym := .un (.zext .W8) .W32 (.load 11 0 1)

/-- **The next instruction** (past `je .LBB188_90`): region `11` the next instruction, RCX its
address, R13 `pc`, R9 `48 (n - pc - 1)` (ghost `34`); its tag below `6`. -/
def nx : Cut2 :=
  mk nxAt [(.rcx, .ptr 11 0), (.r13, .var 32), (.r9, .var 34)] encW (extra := [(35, 48)])
    (bounds := [(tagSym, 6)]) (ro := [11])

/-- The directive indices the walks stop at: the boundary and inner cuts (`ini`'s too: an arm's
walk stops before the initializer's call, which returns to `rin`, not to the arm's cut), and the
panics' blocks (`.LBB188_26`, `_327`), which the walks show unreachable. -/
def encCuts : List Nat :=
  armAt ++ tabAt ++ iniAt ++ iniAt.map (· + 2) ++
    ((List.range 6).flatMap fun j ↦ (List.range (nCalls j)).map fun t ↦ callRet j (t + 1)) ++
    [label_73Offset, nxAt, label_87Offset, label_90Offset, label_26Offset, label_327Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
