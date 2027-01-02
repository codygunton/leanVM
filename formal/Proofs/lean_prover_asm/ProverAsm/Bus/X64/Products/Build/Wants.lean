module

public import ProverAsm.Bus.X64.Products.Build.Cuts
public import ProverAsm.Bus.X64.Products.Defs
import ProverAsm.Heavy

/-!
# A tree's levels: what the walks give

For each template of `Build/Cuts.lean` the leaves that its proof reads, and the check that they are all leaves of its walk (`walkOk`), that they write the ranges `wrB` of the frame alone and that RBP stays (`staysB`).
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The ranges of the frame that the code for a tree writes, but the tree's own place. -/
def wrB : List (Nat × Nat) :=
  [(40, 64), (80, 88), (96, 104), (128, 136), (160, 176), (216, 240), (296, 312), (336, 344), (352, 360), (384, 392), (464, 472), (512, 520), (992, 1000), (1440, 1448), (1472, 1496), (1728, 1744), (1808, 1832), (2336, 2352),
    (2944, 2952)]

/-- Those of them that it writes once the `Vec` of levels is there, up to its last level. -/
def wrC : List (Nat × Nat) :=
  [(40, 64), (96, 104), (160, 176), (216, 240), (304, 312), (336, 344), (384, 392), (992, 1000), (1440, 1448), (1728, 1744), (1808, 1832), (2336, 2352), (2944, 2952)]

/-- `wrB` and the place of the tree `t`. -/
def wrT (t : Nat) : List (Nat × Nat) := (672 + 24 * t, 696 + 24 * t) :: wrB

/-- The function that stops at a refused allocation. -/
abbrev errL : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- Whether `a` is zero, as the code tests it. -/
abbrev zero (a : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 a a) (.lit 0)

/-- `a > b`, as the code tests it. -/
abbrev above (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))

/-- Whether `a` is the mark `-1` of no `Vec`. -/
abbrev none1 (a : Sym) : SBool := .cmp .eq .W64 a (.lit 18446744073709551615)

/-- Registers that stay. -/
abbrev stay (rs : List Reg64) : List (Reg64 × Sym) := rs.map fun r ↦ (r, .reg r)

def wGot : List Want :=
  let w : Want := { wr := [(464, 472)], words := [(464, .var 20)] }
  [{ w with call := true, stop := some (.call errL 8917), conds := [(zero (.var 20), true)], regs := [(.rdi, .lit 8), bpK] },
    { w with stop := some (.at 342), conds := [(zero (.var 20), false)], regs := bpK :: stay [.rbx, .r13, .r14, .r15] }]

def wFill (D : Nat) : List Want :=
  [{ dead := true, conds := [(.cmp .ult .W64 (.var 23) (.lit 2), true)] },
    { stop := some (.at 510), regs := [(.r13, .ptr 1 0), (.r12, .reg .r13), bpK] ++ stay [.rbx, .r14, .r15], wr := [(1472, 1496)], words := [(1472, .lit (D + 1)), (1480, .ptr 1 0), (1488, .lit (D + 1))]
      wrR := [(1, 0, 24 * (D + 1))], wordsR := (List.range (D + 1)).flatMap fun i ↦ [(1, 24 * i, .lit 0), (1, 24 * i + 8, .lit 8), (1, 24 * i + 16, .lit 0)] }]

/-- The `Vec` with the fields `v`, `v + 1` and `v + 2` is at the offset `o` of region 1. -/
abbrev vecW (o v : Nat) : List (Nat × Nat × Sym) := [(1, o, .var v), (1, o + 8, .var (v + 1)), (1, o + 16, .var (v + 2))]

def wPlace (D : Nat) : List Want :=
  let w : Want := { regs := [(.r12, .var 26), (.r15, c59), bpK] }
  [{ dead := true, conds := [(none1 (.var 23), true)] }, { dead := true, conds := [(none1 (.var 26), true)] }, { dead := true, conds := [(.not (none1 (.var 26)), false)] }] ++
    if D = 1 then
      [{ w with stop := some (.at 566), conds := [(zero (.var 23), true)], regs := (.rax, .lit D) :: (.r14, .lit 0) :: w.regs, wrR := [(1, 0, 24)], wordsR := vecW 0 20 },
        { w with call := true, stop := some (.call "free" 528), conds := [(zero (.var 23), false)], regs := (.rdi, .var 24) :: w.regs, wrR := [(1, 0, 24)], wordsR := vecW 0 20 }]
    else [{ w with stop := some (.at 566), regs := (.rax, .lit D) :: (.r14, .lit 2) :: w.regs, wrR := [(1, 0, 24), (1, 48, 72)], wordsR := vecW 0 20 ++ vecW 48 23 }]

def wFirst : List Want :=
  [{ dead := true, conds := [(.not (none1 (.var 26)), false)] }, { stop := some (.at 566), regs := [(.rax, .lit 1), (.r12, .var 26), (.r14, .lit 0), bpK] ++ stay [.r15] }]

/-- The level that `place4` starts from in a small tree. -/
def lowOf (D : Nat) : Nat := if D = 1 then 0 else 2

def wPlace4 (D : Nat) : List Want :=
  if D < 4 then
    [{ stop := some (.at 603), conds := [(zero (.var 26), true)], regs := [(.r14, .lit (lowOf D)), (.rax, .lit D), bpK] ++ stay [.r15], wr := [(224, 232)] },
      { call := true, stop := some (.call "free" 574), conds := [(zero (.var 26), false)], regs := [(.rdi, .var 27), (.r14, .lit (lowOf D)), bpK] ++ stay [.r15] }]
  else [{ stop := some (.at (if D < 6 then 603 else 641)), regs := [(.r14, .lit 4), (.rax, .lit D), bpK] ++ stay [.r15], wr := [(224, 232)], words := [(224, .lit 6)], wrR := [(1, 96, 120)], wordsR := vecW 96 26 }]

def wSmall (D : Nat) : List Want := [{ stop := some (.at 603), regs := [(.r14, .lit (lowOf D)), (.rax, .lit D), bpK] ++ stay [.r15], wr := [(224, 232)] }]

/-- The full rows of `v` scalars, the scalars after them, whether there are some, and the capacity for the next level. -/
def fullS (v : Nat) : Sym := .bin .shr .W64 (.var v) (.lit 2)
@[inherit_doc fullS] def restS (v : Nat) : Sym := .bin .and .W64 (.var v) (.lit 3)
@[inherit_doc fullS] def moreS (v : Nat) : Sym := .bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (restS v) (.lit 0))) (.lit 1) (.lit 0))
@[inherit_doc fullS] def capS (v : Nat) : Sym := .bin .and .W64 (.bin .add .W64 (.lit 3) (.bin .add .W64 (fullS v) (moreS v))) m59

/-- The bytes of that capacity. -/
def bytesS (v : Nat) : Sym := .bin .add .W64 (.bin .mul .W64 (capS v) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (capS v) (.lit 8)) (.lit 2))

def wClimb : List Want :=
  [{ dead := true, conds := [(above (.var 20) (.var 21), true)] }, { dead := true, conds := [(.cmp .eq .W64 (capS 24) (.lit 0), true)] },
    { call := true, stop := some (.call "malloc" 670), regs := [(.rdi, bytesS 24), (.r12, moreS 24), (.r13, .var 24), (.r14, .var 22), (.r15, bytesS 24), bpK]
      wr := [(40, 64), (96, 104), (1440, 1448)], words := [(40, .var 23), (48, fullS 24), (56, restS 24), (96, capS 24), (1440, m59)] }]

/-- The length of the next level, as the code bounds it by the capacity. -/
def lenS : Sym := .ite (.not (.cmp .ult .W64 (.bin .add .W64 (.var 22) (.var 24)) (.var 23))) (.var 23) (.bin .add .W64 (.var 22) (.var 24))

/-- At most 8191 scalars. -/
def fewC : SBool := .or (.cmp .ult .W64 (.var 21) (.lit 8191)) (.cmp .eq .W64 (.var 21) (.lit 8191))

def wBlock : List Want :=
  let w : Want := { wr := [(160, 168)], words := [(160, .var 20)] }
  [{ dead := true, conds := [(.cmp .ult .W64 (.var 23) (.var 22), true)] },
    { w with stop := some (.at 8859), conds := [(.not (zero (.var 20)), false)], regs := [bpK] },
    { w with
      call := true, stop := some (.call ProverAsm.Statement.Bus.X64.productsIntoLabel 737), conds := [(.not (zero (.var 20)), true), (fewC, true)]
      regs := [(.rdi, .var 26), (.rsi, .bin .and .W32 (.un .trunc .W32 (.var 21)) (.lit 8188)), (.rdx, .var 20), (.rcx, .var 22), (.rbx, .var 22), (.r12, lenS), (.r13, .var 21), (.r14, .var 25), (.r15, .var 26), bpK] },
    { w with
      stop := some (.at 706), conds := [(.not (zero (.var 20)), true), (fewC, false)], regs := [(.rax, .ptr 1 0), (.r12, lenS), (.r13, .var 21), (.r14, .var 25), bpK]
      wr := [(160, 168), (992, 1000), (1728, 1744), (1808, 1832), (2336, 2352), (2944, 2952)]
      words := [(160, .var 20), (992, .ptr 0 ((2336 + 8 : Nat) : Int)), (1728, .var 26), (1736, .var 21), (1808, .var 20), (1816, .lit 512), (1824, .var 22), (2336, .ptr 0 ((2944 + 8 : Nat) : Int)),
        (2344, .ptr 0 ((1808 + 8 : Nat) : Int)), (2944, .ptr 0 ((1728 + 8 : Nat) : Int))] }]

def wNil : List Want := [{ call := true, stop := some (.call errL 8863), regs := [(.rdi, .lit 8), bpK] }]

/-- The number of the tasks. -/
def tasksS : Sym := .bin .shr .W64 (.bin .add .W64 (.var 22) (.lit 511)) (.lit 9)

def wEnter : List Want :=
  let w : Want := { wrR := [(1, 0, 1)] }
  let two : SBool := .not (.cmp .ult .W64 (.bin .add .W64 (.var 31) (.var 30)) (.lit 2))
  [{ w with
      call := true, stop := some (.call (ProverAsm.Bus.X64.Products.trampoline 5) 723), conds := [(two, false)], regs := [(.rdi, .ptr 0 ((992 + 8 : Nat) : Int)), (.rsi, .lit 0), (.rdx, tasksS), bpK] ++ stay [.r12, .r13, .r14] },
    { w with stop := some (.at 743), conds := [(two, true)], regs := [(.r15, tasksS), bpK] ++ stay [.r12, .r13, .r14] }]

def wRan : List Want := [{ stop := some (.at 856), regs := bpK :: stay [.r12, .r13, .r14], wrR := [(1, 0, 1)] }]

def wCalled (one : Bool) : List Want :=
  let w : Want := { regs := [(.rbx, .var 22), (.r12, .var 24), (.r13, .var 21), (.r14, .var 25), (.r15, .var 26), (.r10, .var 27), bpK] }
  let c (z : Bool) : List (SBool × Bool) := if one then [(.not (zero (.var 27)), !z)] else [(zero (.var 27), z)]
  [{ w with stop := some (.at 992), conds := c true }, { w with stop := some (.at 861), conds := c false }]

/-- Limb `j` of scalar `i` of a last row of `n` scalars, which the identity fills. -/
def limS (n i j : Nat) : Sym := if i < n then .var (30 + 3 * i + j) else if j = 0 then .lit 1 else .lit 0

def wRow (n : Nat) : List Want :=
  let off3 : Sym := .bin .and .W64 (.var 21) m59
  let c : SBool := .cmp .ult .W64 (.var 22) (.var 24)
  let bad : SBool × Bool := if n = 1 then (.not c, true) else (c, false)
  [{ dead := true, conds := [bad] },
    { stop := some (.at 892)
      regs := [(.rax, .bin .add .W64 off3 (.bin .mul .W64 off3 (.lit 2))), (.r8, limS n 1 0), (.rsi, limS n 1 1), (.rdi, limS n 1 2), (.r10, limS n 2 0), (.rcx, limS n 2 1), (.rdx, limS n 2 2), (.rbx, .var 22), (.r12, .var 24),
        (.r14, .var 25), (.r15, .var 26), bpK] }]

def wStore : List Want :=
  let n : Sym := .bin .add .W64 (.lit 2) (.var 20)
  let w : Want := { regs := [(.r14, .var 20), (.rax, .var 21), (.r15, c59), bpK], wr := [(224, 232)], words := [(224, n)], wrR := [(1, 0, 24)], wordsR := vecW 0 23 }
  [{ w with stop := some (.at 603), conds := [(above n (.var 21), true)] }, { w with stop := some (.at 641), conds := [(above n (.var 21), false)] }]

def wEven : List Want := [{ stop := some (.at 1196), regs := (.r15, c59) :: [bpK] }]

def wRoot (n : Nat) : List Want :=
  if n = 1 then [{ call := true, stop := some (.call "malloc" 616), regs := [(.rdi, .lit 24), (.r12, c59), (.r14, .ptr 2 0), bpK] }]
  else [{ call := true, stop := some (.call "malloc" 1130), regs := [(.rdi, .lit 24), (.r12, c59), (.r14, .var 26), (.r15, .var 23), bpK], wr := [(160, 176), (224, 240)]
          words := [(224, .var 21), (232, .var 22), (160, .var 24), (168, .var 25)] }]

def wAsked (i : Nat) : List Want :=
  [{ call := true, stop := some (.call errL 8944), conds := [(zero (.var 20), true)], regs := [(.rdi, .lit 8), bpK] },
    { stop := some (.at (i + 2)), conds := [(zero (.var 20), false)], regs := [(.rax, .var 20), bpK] ++ stay [.r12, .r14, .r15] }]

def wOne : List Want := [{ stop := some (.at 1183), regs := [(.rbx, .ptr 2 0), bpK] ++ stay [.r12], wrR := [(2, 0, 24)], wordsR := [(2, 0, .var 21), (2, 8, .var 22), (2, 16, .var 23)] }]

def wRooted (D : Nat) : List Want :=
  [{ stop := some (.at 1196), regs := [(.r15, c59), bpK], wrR := [(1, 24 * D, 24 * D + 24)], wordsR := [(1, 24 * D, .lit 1), (1, 24 * D + 8, .var 20), (1, 24 * D + 16, .lit 1)] }]

def wLast : List Want :=
  let w : Want := { wr := [(1808, 1832)], words := [(1808, .var 20), (1816, .var 21), (1824, .var 22)], regs := bpK :: stay [.r15] }
  let c : SBool := .cmp .eq .W64 (.var 23) (.lit 0)
  [{ w with stop := some (.at 297), conds := [(c, true)] }, { w with call := true, stop := some (.call "free" 1206), conds := [(c, false)], regs := (.rdi, .var 24) :: w.regs }]

def wNext (t : Nat) : List Want :=
  [{ stop := some (.at (if t = 2 then 1207 else 310)), regs := [(.rax, .lit (96 * (t + 1))), bpK] ++ stay [.r15], wr := [(672 + 24 * t, 696 + 24 * t), (128, 136), (1488, 1496)]
     words := [(128, .lit (t + 1)), (672 + 24 * t, .var 20), (680 + 24 * t, .var 21), (688 + 24 * t, .var 22)] }]

/-- The depths. -/
abbrev Dep (D : Nat) : Prop := D < 57

end

public section

theorem head_ok : ∀ t < 3, walkOk code jumpTargets [] (head t) (wHead t) = true ∧ staysB wrB (wHead t) = true := by decide +kernel

theorem got_ok : walkOk code jumpTargets [342] got wGot = true ∧ staysB wrB wGot = true := by decide +kernel

theorem fill_ok1 : ∀ D < 20, 0 < D → walkOk code jumpTargets [510] (fill D) (wFill D) = true ∧ staysB wrB (wFill D) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem fill_ok2 : ∀ D < 40, 20 ≤ D → walkOk code jumpTargets [510] (fill D) (wFill D) = true ∧ staysB wrB (wFill D) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem fill_ok3 : ∀ D < 57, 40 ≤ D → walkOk code jumpTargets [510] (fill D) (wFill D) = true ∧ staysB wrB (wFill D) = true := by decide +kernel

theorem fill_ok {D : Nat} (h0 : 0 < D) (h : D < 57) : walkOk code jumpTargets [510] (fill D) (wFill D) = true ∧ staysB wrB (wFill D) = true := by
  by_cases h1 : D < 20
  · exact fill_ok1 D h1 h0
  by_cases h2 : D < 40
  · exact fill_ok2 D h2 (by omega)
  · exact fill_ok3 D h (by omega)

theorem place_ok : ∀ D < 57, 0 < D → walkOk code jumpTargets [536, 566, 576] (place D) (wPlace D) = true ∧ staysB wrC (wPlace D) = true := by decide +kernel

theorem first_ok : walkOk code jumpTargets [566, 576] first wFirst = true ∧ staysB wrC wFirst = true := by decide +kernel

theorem place4_ok : ∀ D < 57, 0 < D → walkOk code jumpTargets [603, 641] (place4 D) (wPlace4 D) = true ∧ staysB wrC (wPlace4 D) = true := by decide +kernel

theorem small_ok : ∀ D < 4, 0 < D → walkOk code jumpTargets [603, 641] (small D) (wSmall D) = true ∧ staysB wrC (wSmall D) = true := by decide +kernel

theorem climb_ok : walkOk code jumpTargets [675, 8852] climb wClimb = true ∧ staysB wrC wClimb = true := by decide +kernel

theorem block_ok : walkOk code jumpTargets [706, 8663, 8667, 8859] block wBlock = true ∧ staysB wrC wBlock = true := by decide +kernel

theorem nil_ok : walkOk code jumpTargets [] nil wNil = true ∧ staysB wrC wNil = true := by decide +kernel

theorem enter_ok : walkOk code jumpTargets [743] enter wEnter = true := by decide +kernel

theorem ran_ok : ∀ i ∈ [723, 853], walkOk code jumpTargets [856] (ran i) wRan = true := by decide +kernel

theorem called_ok : walkOk code jumpTargets [861, 992] called (wCalled true) = true ∧ staysB wrC (wCalled true) = true := by decide +kernel

theorem cleared_ok : walkOk code jumpTargets [861, 992] cleared (wCalled false) = true ∧ staysB wrC (wCalled false) = true := by decide +kernel

theorem row_ok : ∀ n < 4, 0 < n → walkOk code jumpTargets [892, 8864] (row n) (wRow n) = true ∧ staysB wrC (wRow n) = true := by decide +kernel

theorem store_ok : walkOk code jumpTargets [603, 641] store wStore = true ∧ staysB wrC wStore = true := by decide +kernel

theorem even_ok : ∀ D < 57, 0 < D → walkOk code jumpTargets [1196] (even D) wEven = true ∧ staysB wrC wEven = true := by decide +kernel

theorem root_ok : ∀ D < 57, D % 2 = 1 → ∀ n < 3, 0 < n → walkOk code jumpTargets [1196] (root D n) (wRoot n) = true ∧ staysB wrC (wRoot n) = true := by decide +kernel

theorem asked_ok : ∀ i ∈ [616, 1130], walkOk code jumpTargets [618, 1132] (asked i) (wAsked i) = true ∧ staysB wrC (wAsked i) = true := by decide +kernel

theorem one_ok : walkOk code jumpTargets [1183] one wOne = true ∧ staysB wrC wOne = true := by decide +kernel

theorem rooted_ok : ∀ D < 57, D % 2 = 1 → walkOk code jumpTargets [1196] (rooted D) (wRooted D) = true ∧ staysB wrC (wRooted D) = true := by decide +kernel

theorem last_ok : walkOk code jumpTargets [297] last wLast = true ∧ staysB wrB wLast = true := by decide +kernel

theorem next_ok : ∀ t < 3, ∀ i ∈ [297, 1206], walkOk code jumpTargets [310, 1207] (next i t) (wNext t) = true ∧ staysB (wrT t) (wNext t) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Build
