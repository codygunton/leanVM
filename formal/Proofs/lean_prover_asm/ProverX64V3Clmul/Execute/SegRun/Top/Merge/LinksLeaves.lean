module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksWalks
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.ProbeVal
import all ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksWalks

/-!
# `merge`'s links in `segments::run` (x86-64): the leaves of an item's walks

For each walk of an item from `2882` on (`Merge.LinksWalks`), its leaves' registers and writes, in the order of the
walk's leaves (`2924`'s two leaves, and `2949`'s last two, have one state):

- `LeafQ S rs`: a leaf without writes, with the registers `rs`; `LeafC S rs`: one at a call. Both keep the
  iterator's registers;
- `hitL`, `emptyL`, `emptyW`, `specL`, `bktL`, `byteL`: the values the leaves compute.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

open ProverX64V3Clmul.Execute.WalkMem.Spread (onesL grpL)

@[expose] public section

/-- The group's bytes (region `16`) equal to the ghost `v`'s. -/
def hitL (v : Nat) : Sym := movmskB 16 (cmpeqBLanes 2 (grpL 16) [.var v, .var v])

/-- The `EMPTY` bytes of the group (region `16`), or of the ghosts `86`, `87`. -/
def emptyL : Sym := movmskB 16 (cmpeqBLanes 2 (grpL 16) onesL)

def emptyW : Sym := movmskB 16 (cmpeqBLanes 2 [.var 86, .var 87] onesL)

/-- The group's special bytes (region `16`). -/
def specL : Sym := movmskB 16 (grpL 16)

/-- Bucket `I`'s end. -/
def bktL (I : Sym) : Sym := .bin .sub .W64 mlCtrl (.bin .shl .W64 I (.lit 5))

/-- The byte of region `16`. -/
def byteL : Sym := .un (.zext .W8) .W32 (.load 16 0 1)

/-- The old control byte's low bit (ghost `83`): `growth_left` less it. -/
def lowBitL : Sym := .un (.zext .W8) .W32 (.bin .merge .W8 (.var 83) (.bin .and .W8 (.var 83) (.lit 1)))

/-- The value of the register `r` in a list of registers. -/
def lookR : List (Reg64 × Sym) → Reg64 → Option Sym
  | [], _ => none
  | p :: l, r => match Nat.beq p.1.idx r.idx with
    | true => some p.2
    | false => lookR l r

/-- The registers `rs` hold, RSP `R - 8 + o`, the iterator's registers kept. -/
def LeafR (S : SState) (o : Int) (rs : List (Reg64 × Sym)) : Prop :=
  S.reg .rsp = some (.ptr 0 o) ∧ S.reg .r12 = some (.var 70) ∧ S.reg .rbx = some (.var 71) ∧
    S.reg .r15 = some (.var 72) ∧ ∀ p ∈ rs, S.reg p.1 = some p.2

/-- **A leaf without writes** with the registers `rs`. -/
def LeafQ (S : SState) (rs : List (Reg64 × Sym)) : Prop := S.mem = [] ∧ LeafR S 8 rs

/-- **A leaf at a call** with the registers `rs`: it writes the return address. -/
def LeafC (S : SState) (rs : List (Reg64 × Sym)) : Prop := S.mem = [⟨0, 0, 8, .retAddr⟩] ∧ LeafR S 0 rs

instance (S : SState) (o : Int) (rs : List (Reg64 × Sym)) : Decidable (LeafR S o rs) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (S : SState) (rs : List (Reg64 × Sym)) : Decidable (LeafQ S rs) := inferInstanceAs (Decidable (_ ∧ _))

instance (S : SState) (rs : List (Reg64 × Sym)) : Decidable (LeafC S rs) := inferInstanceAs (Decidable (_ ∧ _))

end

public section

/-- A register is its index. -/
theorem idx_inj {r r' : Reg64} (h : r.idx = r'.idx) : r = r' := by
  have key : ∀ r : Reg64, allRegs[r.idx]? = some r := fun r ↦ by cases r <;> rfl
  exact Option.some.inj ((key r).symm.trans ((congrArg (allRegs[·]?) h).trans (key r')))

theorem lookR_mem : ∀ {l : List (Reg64 × Sym)} {r : Reg64} {v : Sym}, lookR l r = some v → (r, v) ∈ l
  | [], _, _, h => by cases h
  | p :: l, r, v, h => by
    unfold lookR at h
    split at h
    · next e =>
      obtain rfl := Option.some.inj h
      rw [← idx_inj (Nat.eq_of_beq_eq_true e)]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookR_mem h)

/-- The next group from `2882` and `2894`: the position and the stride. -/
theorem wMlProbe_leaf :
    LeafC wMlProbe.S0 [(.rdi, .ptr 3 696), (.rbp, .var 76), (.r14, .var 80)] ∧
    LeafQ wMlProbe.S1 [(.rax, .var 90), (.rcx, .var 91), (.rbp, .var 76), (.r14, .var 80)] ∧
    (LeafQ wMlProbe.S2 [(.rax, .var 90), (.rcx, .var 91), (.rbp, .var 76), (.r14, .var 80),
        (.rdx, .bin .add .W64 (.lit 16) (.var 75)),
        (.rsi, .bin .and .W64 (.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 75) (.var 74))) (.var 91))] ∧
      wMlProbe.S2.vreg .mm0 = some [.var 81, .var 81]) ∧
    LeafQ wMlProbe.S3 [(.rax, .var 90), (.rcx, .var 91), (.rbp, .var 76), (.r14, .var 80), (.rdx, .var 75),
        (.rsi, .var 74), (.rdi, hitL 81), (.r13, bktL (idxS (.var 74) (hitL 81) (.var 91)))] ∧
      wMlProbe.S3.vreg .mm0 = some [.var 81, .var 81] ∧ wMlProbe.S3.vreg .mm1 = some (grpL 16) := by
  decide +kernel

theorem wMlCand_leaf :
    LeafQ wMlCand.S0 [(.r13, .var 77), (.r14, .var 80)] ∧
    (LeafQ wMlCand.S1 [(.rax, .var 90), (.rcx, .var 91), (.rbp, .var 76), (.r14, .var 80), (.rdx, .var 75),
        (.rsi, .var 74), (.rdi, clrS 82), (.r13, bktL (idxS (.var 74) (clrS 82) (.var 91)))] ∧
      wMlCand.S1.vreg .mm0 = some [.var 81, .var 81] ∧ wMlCand.S1.vreg .mm1 = some [.var 86, .var 87]) ∧
    LeafC wMlCand.S2 [(.rdi, .ptr 3 696), (.rbp, .var 76), (.r14, .var 80)] ∧
    LeafQ wMlCand.S3 [(.rax, .var 90), (.rcx, .var 91), (.rbp, .var 76), (.r14, .var 80)] ∧
    LeafQ wMlCand.S4 [(.rax, .var 90), (.rcx, .var 91), (.rbp, .var 76), (.r14, .var 80),
        (.rdx, .bin .add .W64 (.lit 16) (.var 75)),
        (.rsi, .bin .and .W64 (.bin .add .W64 (.lit 16) (.bin .add .W64 (.var 75) (.var 74))) (.var 91))] ∧
      wMlCand.S4.vreg .mm0 = some [.var 81, .var 81] := by
  decide +kernel

theorem wInsProbe0_leaf : LeafQ wInsProbe0.S0 [(.rax, .var 90), (.rcx, .var 91), (.r14, .var 80),
    (.rbp, .bin .and .W64 (.var 76) (.var 91))] := by
  decide +kernel

theorem wInsProbe_leaf :
    LeafQ wInsProbe.S0 [(.rax, .var 90), (.rcx, .var 91), (.r14, .var 80), (.rsi, .lit 16),
      (.rbp, .bin .and .W64 (.bin .add .W64 (.lit 16) (.var 78)) (.var 91))] ∧
    LeafQ wInsProbe.S1 [(.rax, .var 90), (.rcx, .var 91), (.r14, .var 80), (.rbp, .var 78),
      (.rdx, idxS (.var 78) specL (.var 91))] := by
  decide +kernel

theorem wInsProbeN_leaf :
    LeafQ wInsProbeN.S0 [(.rax, .var 90), (.rcx, .var 91), (.r14, .var 80), (.rbp, .var 78),
      (.rdx, idxS (.var 78) specL (.var 91))] ∧
    LeafQ wInsProbeN.S1 [(.rax, .var 90), (.rcx, .var 91), (.r14, .var 80),
      (.rsi, .bin .add .W64 (.lit 16) (.var 85)),
      (.rbp, .bin .and .W64 (.bin .add .W64 (.bin .add .W64 (.lit 16) (.var 85)) (.var 78)) (.var 91))] := by
  decide +kernel

theorem wInsFirst_leaf : LeafQ wInsFirst.S0 [(.rax, .var 90), (.rcx, .var 91), (.r14, .var 80), (.rbp, .var 78),
    (.rdx, .un .ctz .W32 specL)] := by
  decide +kernel

theorem wInsSlot_leaf :
    LeafQ wInsSlot.S0 [(.rax, .var 90), (.rcx, .var 91), (.r14, .var 80), (.rbp, .var 78), (.rdx, .var 79),
      (.rsi, byteL)] ∧
    LeafQ wInsSlot2.S0 [(.rax, .var 90), (.rcx, .var 91), (.r14, .var 80), (.rbp, .var 78), (.rdx, .var 79),
      (.rsi, byteL)] := by
  decide +kernel

theorem wEntry_leaf :
    LeafC wEntry.S0 [(.rdi, .bin .add .W64 (.var 77) (.lit 18446744073709551592)), (.rsi, .load 16 24 8),
      (.rdx, .load 0 176 8), (.rcx, .lit 4), (.r8, .lit 4), (.r13, .var 77)] ∧
    LeafQ wEntry.S1 [(.r13, .var 77), (.r14, .load 16 24 8)] := by
  decide +kernel

theorem wReserved_leaf : LeafQ wReserved.S0 [(.r13, .var 77), (.r14, .load 16 24 8)] := by decide +kernel

theorem wCopy_leaf : LeafC wCopy.S0 [(.rdi, .bin .add .W64 (.load 16 16 8) (.bin .mul .W64 (.var 84) (.lit 4))),
    (.rsi, .load 0 304 8), (.rdx, .bin .mul .W64 (.load 0 176 8) (.lit 4)), (.r13, .var 77), (.r14, .var 84)] := by
  decide +kernel

theorem wCopied_leaf : LeafR wCopied.S0 8 [] ∧
    wCopied.S0.mem = [⟨16, 24, 8, .bin .add .W64 (.load 0 176 8) (.var 84)⟩] := by
  decide +kernel

theorem wRehashed_leaf : LeafQ wRehashed.S0 [(.rax, .var 90), (.rcx, .var 91), (.rbp, .var 76), (.r14, .var 80)] := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
