module

public import ProverX64V3Clmul.KeccakGkr.StepSums.Cuts
public import ProverX64V3Clmul.KeccakGkr.FoldGroup.Contract
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Div

/-!
# `step_sums`' sums trampoline: what its proof takes of the code

`TrampCode L code`: the walks of `Cuts`' cuts through `code` at the layout `L`, with the checks of their leaves. The two instances
(`Code1`, `Code2`) give it by computation; the proof (`Steps`) is one for both.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- An edge's checks: `edgeOkF`, and the dirty ranges covered. -/
abbrev EdgeOk (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) (lim lim' : List (Nat × Nat × Nat)) : Prop :=
  edgeOkF 18 σ A B 11 S lim = true ∧ (A.dirty ++ lim').all (covered σ [] A B) = true

/-- A call's checks. -/
abbrev CallOk (L : Lay) (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) : Prop :=
  callOk2 σ [] [] A B 11 S (limF L) (climOut L) [] = true ∧ (A.dirty ++ limF L ++ climOut L).all (covered σ [] A B) = true ∧
    S.reg .rsp = some (.ptr 0 0)

/-- A leaf's registers and words of the frame, over its cut's ghosts. -/
def argsOk (A : Cut2) (S : SState) (rs : List (Reg64 × Sym)) (ws : List Write) : Bool :=
  rs.all (fun q ↦ S.reg q.1 == some q.2) && ws.all (wordOk [] [] A.toCut A.toCut S)

/-- `fold_group`'s first four arguments. -/
def foldArgs : List (Reg64 × Sym) := [(.rdi, .var 49), (.rsi, .var 33), (.rdx, .var 34), (.rcx, .var 32)]

/-- Limb `i` of row `q`, XORed into the block's element at step `stepOf q`. -/
def xorW (L : Lay) (q i : Nat) : Write :=
  ⟨11, 24 * L.K * ProverAsm.Model.KeccakGkr.stepOf q + 8 * i, 8, .bin .xor .W64 (.load 11 (24 * L.K * ProverAsm.Model.KeccakGkr.stepOf q + 8 * i) 8)
    (.load 0 (128 + L.d + 24 * q + 8 * i) 8)⟩

/-- The block's writes: the frame below `out`, the rows' elements. -/
def limQ (L : Lay) : List (Nat × Nat × Nat) :=
  (0, 0, 128) :: (List.range 64).map fun s ↦ (11, 24 * L.K * s, 24 * L.K * s + 24)

/-- The XORs' checks: every row's limbs, and no other write. -/
def xorOk (L : Lay) (S : SState) : Bool :=
  ((List.range 64).all fun q ↦ (List.range 3).all fun i ↦ decide ((xorW L q i).off + 8 ≤ sizeAt (c170 L).toCut 11) &&
    (List.range 8).all fun j ↦ findWrite 11 ((xorW L q i).off + j) (S.mem ++ S.known) == some ((xorW L q i).v, j)) &&
    writesWithin S (limQ L)

/-- **What the proof takes of the code.** -/
structure TrampCode (L : Lay) (code : List Directive) where
  jt : List (Nat × Nat)
  /-- The states at the leaves. -/
  E0 : SState
  E1 : SState
  S15 : SState
  S21p : SState
  S21a : SState
  S21b : SState
  S35 : SState
  S41e : SState
  S41 : SState
  S69a : SState
  S69b : SState
  S69 : SState
  S98b : SState
  S98 : SState
  S8 : SState
  S16 : SState
  S32 : SState
  C32 : SState
  R32 : SState
  C16 : SState
  R16 : SState
  C8 : SState
  R8 : SState
  C64 : SState
  S164 : SState
  X0 : SState
  X1 : SState
  S192 : SState
  /-- The conditions of the test of a group's table; the first ones have no table below `K`. -/
  cnBad : List (SBool × Bool)
  cnGood : List (SBool × Bool)
  bad : ∀ [Kraken.Labels] (env : Env), ((Sym.load 11 0 8).eval env).toNat < L.K → ¬ CondsOk env cnBad
  /-- The walks. -/
  wE : run code jt (cuts L) (entry L).i (entry L).S = some [⟨[(.not (.cmp .ult .W64 (.var 4) (.var 3)), true)], E0, .at L.iE⟩,
    ⟨[(.not (.cmp .ult .W64 (.var 4) (.var 3)), false)], E1, .at 21⟩]
  w15 : run code jt (cuts L) (c15 L).i (c15 L).S = some [⟨[(.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 3), true)], S15, .at L.iE⟩,
    ⟨[(.cmp .eq .W64 (.bin .add .W64 (.var 50) (.lit 1)) (.var 3), false)], S15, .at 21⟩]
  w21 : run code jt (cuts L) (c21 L).i (c21 L).S = some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 31) (.var 31)) (.lit 0), true)], S21p, .at L.iP⟩,
    ⟨[(.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 32) (.var 31)) (.lit 32)) (.lit 0), true), (.cmp .eq .W64 (.bin .and .W64 (.var 31) (.var 31)) (.lit 0), false)], S21a, .at 40⟩,
    ⟨[(.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.var 32) (.var 31)) (.lit 32)) (.lit 0), false), (.cmp .eq .W64 (.bin .and .W64 (.var 31) (.var 31)) (.lit 0), false)], S21b, .at 34⟩]
  w35 : run code jt (cuts L) (c35 L).i (c35 L).S = some [⟨[], S35, .at 41⟩]
  w41 : run code jt (cuts L) (c41 L).i (c41 L).S = some [⟨[(.not (.cmp .ult .W64 (.var 50) (.bin .sub .W64 (.bin .sub .W64 (.var 60) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 61) (.lit 1)) (.lit 1) (.lit 0)))), true)], S41e, .call "memset" 69⟩,
    ⟨[(.not (.cmp .ult .W64 (.var 50) (.bin .sub .W64 (.bin .sub .W64 (.var 60) (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 61) (.lit 1)) (.lit 1) (.lit 0)))), false)], S41, .call "memset" 69⟩]
  w69 : run code jt (cuts L) (c69 L).i (c69 L).S = some [⟨[(.cmp .eq .W64 (.bin .and .W64 groupsS groupsS) (.lit 0), true)], S69a, .at 15⟩,
    ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 51) (.var 51)) (.lit 0), true), (.cmp .eq .W64 (.bin .and .W64 groupsS groupsS) (.lit 0), false)], S69b, .at 15⟩,
    ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 51) (.var 51)) (.lit 0), false), (.cmp .eq .W64 (.bin .and .W64 groupsS groupsS) (.lit 0), false)], S69, .at 98⟩]
  w98 : run code jt (cuts L) (c98 L).i (c98 L).S = some [⟨cnBad, S98b, .at L.iBad⟩,
    ⟨cnGood, S98, .at L.iB⟩]
  w115 : run code jt (cuts L) (c115 L).i (c115 L).S = some [⟨[(.cmp .eq .W64 (.var 47) (.lit 1), true)], S8, .at L.i8⟩,
    ⟨[(.cmp .eq .W64 (.var 47) (.lit 2), true), (.cmp .eq .W64 (.var 47) (.lit 1), false)], S16, .at L.i16⟩,
    ⟨[(.not (.cmp .eq .W64 (.var 47) (.lit 4)), true), (.cmp .eq .W64 (.var 47) (.lit 2), false), (.cmp .eq .W64 (.var 47) (.lit 1), false)], S32, .at L.i64⟩,
    ⟨[(.not (.cmp .eq .W64 (.var 47) (.lit 4)), false), (.cmp .eq .W64 (.var 47) (.lit 2), false), (.cmp .eq .W64 (.var 47) (.lit 1), false)], S32, .at L.i32⟩]
  w127 : run code jt (cuts L) (c127 L).i (c127 L).S = some [⟨[], C32, .call (FoldGroup.label 32) L.r32⟩]
  w133 : run code jt (cuts L) (c133 L).i (c133 L).S = some [⟨[], R32, .at L.r64⟩]
  w135 : run code jt (cuts L) (c135 L).i (c135 L).S = some [⟨[], C16, .call (FoldGroup.label 16) L.r16⟩]
  w142 : run code jt (cuts L) (c142 L).i (c142 L).S = some [⟨[], R16, .at L.r64⟩]
  w144 : run code jt (cuts L) (c144 L).i (c144 L).S = some [⟨[], C8, .call (FoldGroup.label 8) L.r8⟩]
  w153 : run code jt (cuts L) (c153 L).i (c153 L).S = some [⟨[], R8, .at L.r64⟩]
  w155 : run code jt (cuts L) (c155 L).i (c155 L).S = some [⟨[], C64, .call (FoldGroup.label 64) L.r64⟩]
  w164 : run code jt (cuts L) (c164 L).i (c164 L).S = some [⟨[], S164, .at L.iX⟩]
  w170 : run code jt (cuts L) (c170 L).i (c170 L).S = some [⟨[(.not (.cmp .eq .W64 (.var 57) (.var 54)), true)], X0, .at L.iB⟩,
    ⟨[(.not (.cmp .eq .W64 (.var 48) (.var 53)), true), (.not (.cmp .eq .W64 (.var 57) (.var 54)), false)], X1, .at 98⟩,
    ⟨[(.not (.cmp .eq .W64 (.var 48) (.var 53)), false), (.not (.cmp .eq .W64 (.var 57) (.var 54)), false)], X1, .at 15⟩]
  w192 : run code jt (cuts L) (c192 L).i (c192 L).S = some [⟨[], S192, .ret (.var 16)⟩]
  /-- The edges. -/
  ok_wE : EdgeOk σE (entry L) (c21 L) E1 (limE L) (limE L)
  ok_w15_end : EdgeOk [] (c15 L) (c192 L) S15 (limF L) (limF L)
  ok_w15 : EdgeOk σNextT (c15 L) (c21 L) S15 (limF L) (limF L)
  ok_w21_32 : EdgeOk [] (c21 L) (c40 L) S21a (limF L) (limF L)
  ok_w21_64 : EdgeOk [] (c21 L) (c34 L) S21b (limF L) (limF L)
  ok_w35 : EdgeOk [] (c35 L) (c41 L) S35 (limF L) (limF L)
  ok_w69_none : EdgeOk [] (c69 L) (c15 L) S69a (limF L) (limF L)
  ok_w69 : EdgeOk (σGroups L) (c69 L) (c98 L) S69 (limF L) (limF L)
  ok_w98 : EdgeOk σGroup (c98 L) (c115 L) S98 (limF L) (limF L)
  ok_w115_8 : EdgeOk σCall (c115 L) (c144 L) S8 (limF L) (limF L)
  ok_w115_16 : EdgeOk σCall (c115 L) (c135 L) S16 (limF L) (limF L)
  ok_w115_64 : EdgeOk σCall (c115 L) (c155 L) S32 (limF L) (limF L)
  ok_w115_32 : EdgeOk σCall (c115 L) (c127 L) S32 (limF L) (limF L)
  ok_w133 : EdgeOk [] (c133 L) (c164 L) R32 (limF L) (limF L)
  ok_w142 : EdgeOk [] (c142 L) (c164 L) R16 (limF L) (limF L)
  ok_w153 : EdgeOk [] (c153 L) (c164 L) R8 (limF L) (limF L)
  ok_w164 : EdgeOk (σXor L) (c164 L) (c170 L) S164 (limF L) (limF L)
  ok_w170_block : EdgeOk [] (c170 L) (c115 L) X0 (limX L) (limF L)
  ok_w170_group : EdgeOk σNextG (c170 L) (c98 L) X1 (limX L) (limF L)
  ok_w170_task : EdgeOk [] (c170 L) (c15 L) X1 (limX L) (limF L)
  /-- The calls. -/
  ok_w41 : CallOk L (σChunk L) (c41 L) (c69 L) S41
  ok_w127 : CallOk L [] (c127 L) (c133 L) C32
  ok_w135 : CallOk L [] (c135 L) (c142 L) C16
  ok_w144 : CallOk L [] (c144 L) (c153 L) C8
  ok_w155 : CallOk L [] (c155 L) (c164 L) C64
  ok_w192 : exitOk (fsz L) (c192 L).toCut S192 (.var 16) [] = true
  /-- The divisions. -/
  d34 : code[34]? = some (divDir .W64 .rdi)
  d40 : code[40]? = some (divDir .W32 .rdi)
  /-- The calls' arguments. -/
  a41 : argsOk (c41 L) S41 [(.rdi, .ptr 0 (128 + L.d : Nat)), (.rsi, .lit 0), (.rdx, .lit 1536)] [] = true
  a127 : argsOk (c127 L) C32 (foldArgs ++ [(.r8, .var 46), (.r9, .var 59)]) [⟨0, 8, 8, .ptr 0 (128 + L.d : Nat)⟩] = true
  a135 : argsOk (c135 L) C16 (foldArgs ++ [(.r8, .var 46), (.r9, .var 59)]) [⟨0, 8, 8, .ptr 0 (128 + L.d : Nat)⟩] = true
  a144 : argsOk (c144 L) C8 (foldArgs ++ [(.r8, .load 11 0 8), (.r9, .var 59)]) [⟨0, 8, 8, .ptr 0 (128 + L.d : Nat)⟩] = true
  a155 : argsOk (c155 L) C64 (foldArgs ++ [(.r8, .var 46), (.r9, .var 47)]) [⟨0, 8, 8, .var 59⟩, ⟨0, 16, 8, .ptr 0 (128 + L.d : Nat)⟩] = true
  /-- The steps between a call and the XORs write nothing. -/
  q133 : writesWithin R32 [] = true
  q142 : writesWithin R16 [] = true
  q153 : writesWithin R8 [] = true
  q164 : writesWithin S164 [] = true
  /-- The block's XORs. -/
  xor0 : xorOk L X0 = true
  xor1 : xorOk L X1 = true

end

end ProverX64V3Clmul.KeccakGkr.StepSums
