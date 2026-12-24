module

public import ProverAsm.Bus.X64.LayoutOf.CoordFromIter.Kit

/-!
# `coords`' cuts as a table

`node j` the cut, `fact j` its facts, `μ` the measure each step decreases: a block per tuple left (`n - i`,
ghosts 28 and 23), in it a block per form left (`L - j`, ghosts 24 and 27), in it a block per entry left (`e`,
ghost 35) below the form's head and above its store; in an entry's block the phases in the order the run
takes them (the head, the lazy root's descent, the first leaf, the climb, the descent to the next leaf edge,
the entry, its coordinate); in a phase the steps left (a descent's height left, a climb's height `2^64` minus
it).

`Next j g st`: from cut `j`, the run returns or stops (`Done`), or reaches a cut of smaller measure.
-/

namespace ProverAsm.Bus.X64.LayoutOf.CoordFromIter

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Model.Layout.Verifier (FormRs)

set_option Elab.async false

@[expose] public section

/-- The cuts after the entry. -/
def node (j : Nat) : Cut2 :=
  if j < 7 then [mo, oh, mt, fh, p1L, p1N, p2].getD j mo
  else if j = 7 then ld
  else if j < 16 then lx (j - 8)
  else if j < 20 then [lf, c1, c1m, d1].getD (j - 16) lf
  else if j < 28 then dx (j - 20)
  else if j < 32 then [k1, kv1 0, kv1 1, kv1 2].getD (j - 28) k1
  else if j < 37 then [m1, mb, c2, c2m, d2].getD (j - 32) m1
  else if j < 45 then d2x (j - 37)
  else [k2, kv2 0, kv2 1, kv2 2, rc, ra, pu, dc, dr, st, se].getD (j - 45) k2

/-- A descent's measure: `16` per step left, then the place in the loop by 8. -/
def desc (left ph : Nat) : Nat := 16 * left + ph

/-- A phase's block. -/
def phB : Nat := 2 ^ 80

/-- An entry's block. -/
def entB : Nat := 2 ^ 100

/-- A form's block. -/
def formB : Nat := 2 ^ 150

/-- A tuple's block. -/
def tupB : Nat := 2 ^ 200

/-- A cut's measure in the tuple's block: the tuples left (`n - i`). -/
def tupM (g : Nat → BitVec 64) (x : Nat) : Nat := ((g 28).toNat - (g 23).toNat) * tupB + x

/-- A cut's measure in the form's block: the forms left (`L - j`). -/
def formM (g : Nat → BitVec 64) (x : Nat) : Nat := tupM g (((g 24).toNat - (g 27).toNat) * formB + x)

/-- A tree cut's measure: `e` entries left, the phase. -/
def treeM (g : Nat → BitVec 64) (e ph : Nat) : Nat := formM g (16 + e * entB + ph)

/-- **The measure.** -/
def μ (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  let e := (g 35).toNat
  let e1 := (g 35).toNat + 1
  if j = 0 then 2 ^ 300
  else if j = 1 then tupM g (tupB - 1)
  else if j = 2 then tupM g (tupB - 2)
  else if j = 3 then formM g (formB - 1)
  else if j = 4 then formM g (formB - 2)
  else if j = 5 ∨ j = 6 then treeM g e (9 * phB)
  else if j = 7 then treeM g e (8 * phB + desc ((g 34).toNat - (g 39).toNat) 9)
  else if j < 16 then treeM g e (8 * phB + desc ((g 41).toNat - (j - 8)) (8 - (j - 8)))
  else if j = 16 then treeM g e (7 * phB)
  else if j = 17 ∨ j = 34 then treeM g e (5 * phB + 4 * (2 ^ 64 - (g 39).toNat) + 2)
  else if j = 18 ∨ j = 35 then treeM g e (5 * phB + 4 * (2 ^ 64 - (g 39).toNat) + 3)
  else if j = 19 then treeM g e (3 * phB + desc ((g 39).toNat - (g 44).toNat) 9)
  else if j < 28 then treeM g e (3 * phB + desc ((g 43).toNat - (j - 20)) (8 - (j - 20)))
  else if j = 28 ∨ j = 45 then treeM g e (2 * phB)
  else if j < 32 then treeM g e1 (phB + 5)
  else if j = 32 then treeM g e1 (phB + 4)
  else if j = 33 then treeM g e1 (phB + 3)
  else if j = 36 then treeM g e (3 * phB + desc ((g 39).toNat - (g 64).toNat) 9)
  else if j < 45 then treeM g e (3 * phB + desc ((g 39).toNat - (j - 37)) (8 - (j - 37)))
  else if j < 49 then treeM g e1 (phB + 5)
  else if j = 49 then treeM g e1 (phB + 4)
  else if j = 50 then treeM g e1 (phB + 3)
  else if j = 51 then treeM g e1 (phB + 2)
  else if j = 52 then formM g 3
  else if j = 53 then formM g 2
  else if j = 54 then formM g 1
  else 0

section
variable [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (fss : List (List FormRs)) (rows : List FormsShape)
  (m0 : MachineData)

/-- The cuts' facts. -/
def fact (j : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  if j < 7 then
    [PMo rt σ0 fss m0, POh rt σ0 fss m0, PMt rt σ0 fss rows m0, PFh rt σ0 fss rows m0,
      PP1L rt σ0 fss rows m0, PHead rt σ0 fss rows m0 false, PHead rt σ0 fss rows m0 true].getD j
      (PMo rt σ0 fss m0)
  else if j = 7 then PLd rt σ0 fss rows m0
  else if j < 16 then PLx rt σ0 fss rows m0 (j - 8)
  else if j < 20 then
    [PLf rt σ0 fss rows m0, PCl rt σ0 fss rows m0 false, PClm rt σ0 fss rows m0 false,
      PD rt σ0 fss rows m0 false].getD (j - 16) (PLf rt σ0 fss rows m0)
  else if j < 28 then PDx rt σ0 fss rows m0 false (j - 20)
  else if j < 32 then
    [PK rt σ0 fss rows m0 false, PKv rt σ0 fss rows m0 false 0, PKv rt σ0 fss rows m0 false 1,
      PKv rt σ0 fss rows m0 false 2].getD (j - 28) (PK rt σ0 fss rows m0 false)
  else if j < 37 then
    [PM1 rt σ0 fss rows m0, PMb rt σ0 fss rows m0, PCl rt σ0 fss rows m0 true,
      PClm rt σ0 fss rows m0 true, PD rt σ0 fss rows m0 true].getD (j - 32) (PM1 rt σ0 fss rows m0)
  else if j < 45 then PDx rt σ0 fss rows m0 true (j - 37)
  else if j < 56 then
    [PK rt σ0 fss rows m0 true, PKv rt σ0 fss rows m0 true 0, PKv rt σ0 fss rows m0 true 1,
      PKv rt σ0 fss rows m0 true 2, PRc rt σ0 fss rows m0, PRa rt σ0 fss rows m0,
      PPu rt σ0 fss rows m0, PDc rt σ0 fss rows m0, PDr rt σ0 fss rows m0,
      PSt rt σ0 fss rows m0, fun _ _ => True].getD (j - 45) (PK rt σ0 fss rows m0 true)
  else fun _ _ => False

/-- Past the table, no cut holds. -/
theorem fact_past {j : Nat} (hj : 56 ≤ j) (g : Nat → BitVec 64) (d : MachineData) :
    ¬fact rt σ0 fss rows m0 j g d := by
  unfold fact
  repeat rw [ite_eq_right (by omega)]
  exact id

end

section
variable [Host]

/-- Where a run ends: the return with `CoordFromIterPost`, or a stop entry. -/
def Done (rt : Runtime) (S : Nat) (σ0 : RtState) (fss : List (List FormRs)) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ CoordFromIterPost rt S σ0 fss m0 st.data) ∨
    AtStop st

/-- **From cut `j`**, the run ends or reaches a cut of smaller measure. -/
def Next (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (fss : List (List FormRs))
    (rows : List FormsShape) (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' => Done rt S σ0 fss m0 st' ∨ ∃ j' g',
    At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) (node j') (fact rt σ0 fss rows m0 j') g' st' ∧
      μ j' g' st'.data < μ j g st.data) st

/-- **A cut of the table**, by its node and facts. -/
theorem at_node {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {fss : List (List FormRs)}
    {rows : List FormsShape} {m0 : MachineData} {j : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hn : node j = c) (hf : fact rt σ0 fss rows m0 j = P)
    (h : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) c P g st) :
    At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) (node j) (fact rt σ0 fss rows m0 j) g st := by
  rw [hn, hf]; exact h

end

end

end ProverAsm.Bus.X64.LayoutOf.CoordFromIter
