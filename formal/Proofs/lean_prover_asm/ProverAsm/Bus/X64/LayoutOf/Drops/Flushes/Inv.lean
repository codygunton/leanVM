module

public import ProverAsm.Bus.X64.LayoutOf.Drops.Entry
public import ProverAsm.Bus.X64.LayoutOf.Drops.Flushes.Cuts

/-!
# `drop_glue::<Flushes>`: the facts its cuts carry

A side `sd` (`0` push, `1` pull) is a `Vec<Vec<Form>>` (`side`, holding `rows`). At its row `i` the
rows before it are freed (`liveRow`: the rows from `i` on, the side's buffer, and for `push` all of
`pull`); after the row's forms' drop its buffer is left (`PDr`); after its `free`, the next row's
live blocks (`PFr`). `push`'s buffer's `free` (`PPb`) leaves `pull` (`PQ`).

The measure: a block of `2^70` per phase (the entry's, `push`'s rows, `push`'s buffer, `pull`'s
rows), in a row loop three per row left (ghost 20) and the cut's place.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Drops.Flushes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Frame
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- A side's `Vec<Vec<Form>>`: `push` (`0`), `pull`. -/
def side (s : FlushesShape) (sd : Nat) : FormssShape := if sd = 0 then s.push else s.pull

/-- A side's rows. -/
def rows (f : FlushesRs) (sd : Nat) : List (List FormRs) := if sd = 0 then f.push else f.pull

/-- What is left after a side: for `push`, all of `pull`. -/
def after (s : FlushesShape) (sd : Nat) : List (BitVec 64 × Nat) := if sd = 0 then s.pull.blocks else []

/-- The live blocks at a side's row `i`. -/
def liveRow (s : FlushesShape) (sd i : Nat) : List (BitVec 64 × Nat) :=
  ((side s sd).rows.drop i).flatMap FormsShape.blocks ++ (side s sd).buf.block 24 ++ after s sd

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (f : FlushesRs) (s : FlushesShape)

/-- The row `i` of side `sd`: its address (ghost 19), the rows left (20), the side's buffer (21). -/
def Row (sd i : Nat) (g : Nat → BitVec 64) : Prop :=
  i < (rows f sd).length ∧ g 19 = off (side s sd).buf.ptr (24 * i) ∧
    g 20 = BitVec.ofNat 64 ((rows f sd).length - i) ∧ g 21 = (side s sd).buf.ptr

/-- `st`: every block live. -/
def PSt (_ : Nat → BitVec 64) (d : MachineData) : Prop := Mem rt σ0 m0 s.blocks s.blocks d

/-- `hd sd`: at the row `i`, the rows before it freed. -/
def PHd (sd : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, Row f s sd i g ∧ Mem rt σ0 m0 s.blocks (liveRow s sd i) d

/-- `dr sd`: the row `i`'s forms dropped, its buffer (22) left. -/
def PDr (sd : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, ∃ hi : i < (side s sd).rows.length, Row f s sd i g ∧ g 22 = ((side s sd).rows[i]).buf.ptr ∧
    Mem rt σ0 m0 s.blocks (((side s sd).rows[i]).buf.block 24 ++ liveRow s sd (i + 1)) d

/-- `fr sd`: the row `i` freed. -/
def PFr (sd : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ i, Row f s sd i g ∧ Mem rt σ0 m0 s.blocks (liveRow s sd (i + 1)) d

/-- `pb`: `push`'s rows freed, its buffer (21) to free. -/
def PPb (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 21 = s.push.buf.ptr ∧ s.push.buf.cap ≠ 0 ∧ Mem rt σ0 m0 s.blocks (s.push.buf.block 24 ++ s.pull.blocks) d

/-- `q`: `push` freed. -/
def PQ (_ : Nat → BitVec 64) (d : MachineData) : Prop := Mem rt σ0 m0 s.blocks s.pull.blocks d

/-- The cuts' facts. -/
def fact : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PSt rt σ0 m0 s
  | 1 => PHd rt σ0 m0 f s 0
  | 2 => PDr rt σ0 m0 f s 0
  | 3 => PFr rt σ0 m0 f s 0
  | 4 => PPb rt σ0 m0 s
  | 5 => PQ rt σ0 m0 s
  | 6 => PHd rt σ0 m0 f s 1
  | 7 => PDr rt σ0 m0 f s 1
  | 8 => PFr rt σ0 m0 f s 1
  | _ => fun _ _ => False

end

/-- The cuts after the entry. -/
def node : Nat → Cut2
  | 0 => st | 1 => hd 0 | 2 => dr 0 | 3 => fr 0 | 4 => pb | 5 => q | 6 => hd 1 | 7 => dr 1 | _ => fr 1

/-- A phase's block. -/
def blk : Nat := 2 ^ 70

/-- **The measure.** -/
def μ (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  match j with
  | 0 => 3 * blk
  | 4 => blk + 1
  | 5 => blk
  | j => (2 - (j - 1) / 5) * blk + 3 * (g 20).toNat + (2 - (j - 1) % 5)

/-- The row loop's cut `0`, `1`, `2` (head, after the drop, after the `free`) of side `sd`. -/
def rowNode (sd c : Nat) : Nat := 1 + 5 * sd + c

/-! ## The run's end -/

section
variable [Host]

/-- An `At2` of the function. -/
abbrev AtF (k : Nat) (m0 : MachineData) (S : Nat) (σ0 : RtState) (s : FlushesShape) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 64 (Out 64 s.blocks σ0 S m0) (Hp σ0 m0) c P g st

/-- **From cut `j`**, the run returns or reaches a cut of smaller measure. -/
def Next (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (f : FlushesRs) (s : FlushesShape)
    (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' => Done rt S σ0 s.blocks m0 st' ∨ ∃ j' g',
    AtF k m0 S σ0 s (node j') (fact rt σ0 m0 f s j') g' st' ∧ μ j' g' st'.data < μ j g st.data) st

end

end

end ProverAsm.Bus.X64.LayoutOf.Drops.Flushes
