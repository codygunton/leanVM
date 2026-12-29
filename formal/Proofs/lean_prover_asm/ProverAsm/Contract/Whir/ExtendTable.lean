module

public import ProverAsm.Contract.Whir.Layout
public import Bridge.ProverAsm.Statement.RawVec
public import Bridge.ProverAsm.Statement.Tables
public import Bridge.ProverAsm.Statement.Whir.X64
public import ProverAsm.Runtime.X64.AllocStop
public import ProverAsm.Model.Whir.StackOpen.Table

/-!
# `stack_open::basis::extend_table`'s contract

`extend_table(out: &mut Vec<F192>, factors: &[Factor])`: RDI the `Vec`, RSI and RDX the factors. It appends the product
table of the factors, `2^n` entries for `n` factors. `initial_basis` calls it five times.

`ExtendTablePre`: the `Vec` with its live block, the factors, less than 64 of them, the two constants that the code
reads,
and `fits`: the new block has less than `2^63` bytes, also when `reserve` doubles the capacity. `ExtendTablePost` says
that
the `Vec` holds the model's `extendTable`, and bounds the new capacity, so that a caller can show `fits` for its next
call.

`ExtendTableSpec`: the call returns as `ExtendTablePost`, or stops at a failed allocation (`AllocStop`). The bounds
checks of the loops, the growth in the loop and the capacity overflow are not reached.
-/

namespace ProverAsm.Contract.Whir

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Model.Whir.StackOpen
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverAsm.Statement.Commit ProverAsm.Statement.Whir
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- `stack_open::basis::extend_table`. -/
def extendTableLabel : Label := "_RNvNtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basis12extend_table"

/-- `F192::ONE`'s label. -/
def f192OneLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51"

/-- The read-only data of `extend_table`: `F192::ONE`, and the byte shuffle of the reduction. Both are among the
opening's (`Statement.Whir.X64.openTables`). -/
def extendTables : List (Label × List UInt8) :=
  [(f192OneLabel, [1, 0, 0].flatMap wordBytes), (".LCPI656_0", Statement.Whir.X64.shuffleA)]

/-- The capacity after `extend_table`, at most: `reserve`'s for `n` more elements. -/
def capBound (len add cap : Nat) : Nat := max cap (max (len + add) (max (2 * cap) 4))

section
variable [Kraken.Labels]

/-- **`extend_table`'s precondition**, with the runtime at `σ` and `S` bytes of stack: the `Vec` at RDI with the header
`h`, its elements `xs`; the factors `fs` at RSI, RDX of them. The `Vec`, the factors, the stack and the block are
pairwise
apart. The `Vec`, the factors and the read-only data are none of the runtime's memory. The code writes neither the
factors nor the read-only data: the old block, which `realloc` may take back, is apart from both. -/
structure ExtendTablePre (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (xs : List E) (fs : List Factor)
    (m : MachineData) : Prop where
  rtPre : RtPre rt S σ m
  df : m.df = false
  raw : RawVecAt m.dmem (reg m .rdi) h
  len : UsizeAt m.dmem (off (reg m .rdi) 16) xs.length
  le : xs.length ≤ h.cap.toNat
  elems : EsAt m.dmem h.ptr xs
  live : BlocksLive σ m.dmem (h.block 24)
  ptr0 : h.ptr ≠ 0
  ptr8 : h.ptr.toNat % 8 = 0
  facs : ∀ i (hi : i < fs.length), FactorAt m.dmem (off (reg m .rsi) (32 * i)) fs[i]
  facsMap : Mapped m.dmem (reg m .rsi) (32 * fs.length)
  n : (reg m .rdx).toNat = fs.length
  n64 : fs.length < 64
  fits : 24 * capBound xs.length (2 ^ fs.length) h.cap.toNat + 8 ≤ 2 ^ 63
  apart : Disjoint ((reg m .rdi, 24) :: (reg m .rsi, 32 * fs.length) :: stackRegion m S :: h.block 24)
  own : NotOwned σ [(reg m .rdi, 24), (reg m .rsi, 32 * fs.length)]
  got : GotApart (reg m .rdi) 24
  tabs : Statement.TablesAt m S extendTables
  tabsOwn : ∀ t ∈ Statement.tableRegions extendTables, ∀ i < t.2, ¬ σ.own (t.1 + BitVec.ofNat 64 i)
  tabsOut : Statement.ApartTables (reg m .rdi) 24 extendTables
  tabsBlk : ∀ b ∈ h.block 24, Statement.ApartTables b.1 b.2 extendTables

/-- **`extend_table`'s postcondition**: the `Vec` holds `extendTable xs fs` in the block `h'`, which replaces the old
one among the live blocks. Memory changes only in the `Vec`, in its old block and where the runtime may write. The next
call's facts on the `Vec` hold again. -/
def ExtendTablePost (rt : Runtime) (S : Nat) (σ : RtState) (h : VecHdr) (xs : List E) (fs : List Factor)
    (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let ys := (extendTable xs.toArray fs).toList
  ∃ σ' h', RtPostRel rt S σ σ' (fun p ↦ InRange out 24 p ∨ InRegions (h.block 24) p) (InRegions (h.block 24)) m m' ∧
    RawVecAt m'.dmem out h' ∧ UsizeAt m'.dmem (off out 16) ys.length ∧ EsAt m'.dmem h'.ptr ys ∧
    ys.length = xs.length + 2 ^ fs.length ∧ ys.length ≤ h'.cap.toNat ∧
    h'.cap.toNat ≤ capBound xs.length (2 ^ fs.length) h.cap.toNat ∧ h'.ptr ≠ 0 ∧ h'.ptr.toNat % 8 = 0 ∧
    BlocksLive σ' m'.dmem (h'.block 24) ∧ σ'.live.Perm (h'.block 24 ++ (h.block 24).foldl List.erase σ.live) ∧
    Moved S σ σ' m m' (h.block 24) (h'.block 24) ∧ NotOwned σ' [(out, 24)] ∧
    Disjoint ((out, 24) :: stackRegion m S :: h'.block 24) ∧ HoleKept m m' ∧ m'.df = false

end

/-- **`extend_table`'s contract**, with `S` bytes of stack. -/
def ExtendTableSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ h xs fs m, ExtendTablePre rt S σ h xs fs m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ExtendTablePost rt S σ h xs fs m st.data) ∨
      AllocStop st) ⟨m, Kraken.label! extendTableLabel⟩

end

end ProverAsm.Contract.Whir
