module

public import ProverAsm.Bus.X64.Products.RL.B.WinOk
public import ProverAsm.Bus.X64.Products.RL.Z

/-!
# `RL`'s scalar message (part b): the checks of the slots' walks

The walks from `TOPOLOGY` ready (6632) to the tags cleared (6765), which the walks' modules decide:

- from 6632 (`tiOk`): the slots' `posix_memalign` (`pmOk`), no slot to 6765, the overflow branch
  (8829) only past `2^57 - 1` slots (`ovfP`), the tags' loops not reached without the call (no slot
  and no byte, `cT`, `cS`);
- from 6658 (`winOk`, `lkOk` with `paSp`): the tags' loops' entries, their facts from `TOPOLOGY`'s
  count (`thr`): four slots or more to `z4` (6744), else `z1` (6760);
- the loops' walks (`zOk` with the window `bWs` places at 6760, `zLk` with `z4Sp`, `z1Sp`): each
  writes its window and changes only the loops' ghosts (1162 to 1167, `zKeep`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ### The tags' loops -/

/-- The window part b's alias places: into `z1` (6760) its tag's window (1165) at the slot (1166)
plus the offset (1167). -/
def bWs : List ZWin := [(6760, 1165, 1166, 1167)]

/-- The ghosts the tags' loops keep: all but theirs (1162 to 1167). -/
def zKeep (j : Nat) : Bool := !(decide (1162 ≤ j) && decide (j ≤ 1167))

/-- The regions a leaf of the tags' loops writes: the window (own region 1). -/
def zHs (i : Nat) : List Nat := if i == 6744 || i == 6760 then [own 1] else []

/-- Four tags or more to go: the slots done (1162) plus four not those to do so (1163). -/
def cz4 : SBool := .not (.cmp .eq .W64 (.var 1163) (.bin .add .W64 (.lit 4) (.var 1162)))

/-- No slot left over (1164). -/
def c64 : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 1164) (.var 1164)) (.lit 0)

/-- One tag more to go: the offset (1167) past the next slot not the end (1164). -/
def cz1 : SBool := .not (.cmp .eq .W64 (.var 1164) (.bin .sub .W64 (.var 1167) (.lit 18446744073709551488)))

/-- `z4`'s leaves: four slots more (the window 512 bytes on), or to `z1` the slots left over's
bytes from the next slot. -/
def z4Sp (t : Nat) : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym)) :=
  [(cutAt t 6744, [(cz4, true)], [(1162, some (.bin .add .W64 (.lit 4) (.var 1162))),
      (1165, some (.bin .sub .W64 (.ptr 26 896) (.lit 384))), (1163, none), (1164, none)]),
    (cutAt t 6760, [(c64, false), (cz4, false)], [(1164, some (.bin .shl .W32 (.var 1164) (.lit 7))),
      (1167, some (.lit 0)),
      (1166, some (.bin .add .W64 (.var 1158) (.bin .shl .W64 (.bin .add .W64 (.lit 4) (.var 1162)) (.lit 7))))])]

/-- `z1`'s leaf to itself: the next slot. -/
def z1Sp (t : Nat) : List (Cut2 × List (SBool × Bool) × List (Nat × Option Sym)) :=
  [(cutAt t 6760, [(cz1, true)], [(1167, some (.bin .sub .W64 (.var 1167) (.lit 18446744073709551488))),
      (1164, none), (1166, none)])]

/-! ### The loops' entry after `posix_memalign` (6658) -/

/-- At least four slots: the threads less one at least `3`. -/
def cz3 : SBool := .not (.cmp .ult .W64 (.bin .sub .W64 thr (.lit 1)) (.lit 3))

/-- No slot. -/
def cT0 : SBool := .cmp .eq .W64 (.bin .and .W64 thr thr) (.lit 0)

/-- The slots' block's address `0`. -/
def cP0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 1158) (.var 1158)) (.lit 0)

/-- The slots left over: the threads' low two bits. -/
def s3t : Sym := .bin .and .W32 (.un .trunc .W32 thr) (.lit 3)

/-- 6658's leaves into the loops: to `z4` none done, the threads' multiple of four to do, the rest
left over, the window at the block; to `z1` the rest's bytes from the block. -/
def paSp : List (Nat × List (SBool × Bool) × List (Nat × Option Sym)) :=
  [(6744, [(cz3, true), (cT0, false), (cP0, false)],
      [(1165, some (.bin .sub .W64 (.bin .add .W64 (.var 1158) (.lit 384)) (.lit 384))), (1193, some thr),
        (1164, some s3t), (1163, some (.bin .and .W64 thr (.lit 144115188075855868))), (1162, some (.lit 0)),
        (1158, none)]),
    (6760, [(cz3, false), (cT0, false), (cP0, false)],
      [(1165, some (.bin .add .W64 (.var 1158) (.lit 0))), (1193, some thr),
        (1164, some (.bin .shl .W32 s3t (.lit 7))), (1167, some (.lit 0)), (1166, some (.var 1158)),
        (1158, none)])]

/-! ### The walk from `TOPOLOGY` ready (6632) -/

/-- `TOPOLOGY`'s two counts' sum (constant region 21), the threads. -/
def sT : Sym := .bin .add .W64 (.load 21 8 8) (.load 21 0 8)

/-- No thread. -/
def cT : SBool := .cmp .eq .W64 (.bin .and .W64 sT sT) (.lit 0)

/-- The slots' bytes `0`. -/
def cS : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 sT (.lit 7)) (.bin .shl .W64 sT (.lit 7))) (.lit 0)

/-- A leaf of tree `t`'s walk from `A` (6632): the stack written; to 6765 a `Plain` cut, every region
and `PR`'s ghosts kept; to the tags' loops with no thread and no byte (`cT`, `cS`); the overflow
branch (8829) taken (`ovfP`); `posix_memalign` returning to 6658 (`pmOk`), RSP 8 below the local
area's base, `PR`'s ghosts kept and none a result. -/
def tiLeaf (t : Nat) (A : Cut2) (l : Leaf) : Bool :=
  (limOf l.S).all StackLim && match l.stop with
  | .at n => match (tgts t).find? (·.i == n) with
    | some B =>
      (n == 6765 && isPlain B && decide (26 ≤ pOf (σOf [] A B l.S) [] A B) &&
        prgFree ((σOf [] A B l.S).map (·.1))) ||
      ((n == 6744 || n == 6760) && l.conds.contains (cT, false) && l.conds.contains (cS, true))
    | none => n == 8829 && l.conds.contains (ovfP sT, true)
  | .call lb n => match (tgts t).find? (·.i == n) with
    | some B =>
      let ex := exOf (callee t n).res (callee t n).resM
      lb == "posix_memalign" && n == 6658 && pmOk A B l && decide (26 ≤ pOf (σOf ex A B l.S) ex A B) &&
        prgFree ((σOf ex A B l.S).map (·.1)) && prgFree ex
    | none => false
  | _ => false

/-- `A` is `Plain`, born only the local area's regions, and every leaf of its walk is `tiLeaf`'s. -/
def tiOk (t : Nat) (A : Cut2) : Option (List Leaf) → Bool
  | some lv => isPlain A && A.born.all (fun r => r == 8 || r == 9) && lv.all (tiLeaf t A)
  | none => false

theorem tiOk_parts {t : Nat} {A : Cut2} {lv : List Leaf} (h : tiOk t A (some lv) = true) :
    Plain A ∧ (∀ r ∈ A.born, r = 8 ∨ r = 9) ∧ ∀ l ∈ lv, tiLeaf t A l = true := by
  simp only [tiOk, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨isPlain_plain h1, fun r hr => by simpa using List.all_eq_true.mp h2 r hr, List.all_eq_true.mp h3⟩

end

end ProverAsm.Bus.X64.Products.RL.B
