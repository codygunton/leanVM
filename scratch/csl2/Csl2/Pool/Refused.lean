import Csl2.Pool.Isa
import Csl2.Pool.Logic

/-!
# A wrong handover, refused: a join before the flush of the entry word's store

If the entry word is OPEN in memory at the site's start (the last dispatch not closed), the worker can join, claim
and run the claim while thread 0's store to the claim's input is still in thread 0's buffer: it reads the old byte,
and the claim runs on a view without `Pre`, though thread 0's view has it. The statement refuses this start
(`Start.closed`); the invariant would have the worker own bytes that are dirty in another thread's buffer.
-/

namespace Csl2.Pool

open ProverAsm.Threads

/-- A site whose claim copies its input byte (16) to its output byte (17). -/
def rs : Site where
  ctr := 0
  exi := 1
  ent := 2
  gen := 3
  c0 := 20
  c1 := 21
  rd a := a = 16
  wr a := a = 17
  step _ r m := (21, r, [⟨[(17, some (get m 16))], false, false⟩])
  Pre m := get m 16 = 1
  Post m := get m 17 = get m 16

/-- Thread 0 at the opening, its store of `1` to the claim's input still buffered; the worker at its spin; the entry
word OPEN in memory. -/
def S0' : Sys TL Mem Ent Unit :=
  ⟨fun _ => some 0,
   fun k => if k = 0 then some ⟨⟨false, 0, fun _ => 0⟩, 0, .run⟩ else
     if k = 1 then some ⟨⟨true, 0, fun _ => 0⟩, 0, .run⟩ else none,
   fun k => if k = 0 then [[⟨[(16, some 1)], false, false⟩]] else [], ()⟩

theorem nogive' {i : Nat} {St : Sys TL Mem Ent Unit} :
    ∀ j, j ≠ i → ∀ e ∈ (St.buf j).flatten, ¬ (arch rs).gives St.lib () e := fun _ _ _ _ h => h

theorem refused :
    ¬ Start rs S0' ∧ rs.Pre (S0'.view (arch rs) 0) ∧
    ∃ St, Reach (arch rs) S0' St ∧ (St.thr 1).map (·.st.pc) = some rs.c0 ∧ get St.mem rs.ent = 1 ∧
      St.buf 0 = [[⟨[(16, some 1)], false, false⟩]] ∧ ¬ rs.Pre (St.view (arch rs) 1) := by
  refine ⟨fun h => h.closed (by decide), by show get _ 16 = 1; decide, ?_⟩
  have r1 := Reach.tail 1 (.refl S0') (Step.exec (A := arch rs) rfl rfl rfl rfl trivial
    (by simp only [arch]; decide) (moves_of (by decide)) nogive')
  have r2 := Reach.tail 1 r1 (Step.exec (A := arch rs) rfl rfl rfl rfl trivial
    (by simp only [arch]; decide) (moves_of (by decide)) nogive')
  have r3 := Reach.tail 1 r2 (Step.exec (A := arch rs) rfl rfl rfl rfl trivial
    (by simp only [arch]; decide) (moves_of (by decide)) nogive')
  have r4 := Reach.tail 1 r3 (Step.execD (A := arch rs) rfl rfl rfl (by simp [arch]) (by decide)
    (by simp only [arch]; decide) (moves_of (by decide)) rfl)
  have r5 := Reach.tail 1 r4 (Step.exec (A := arch rs) rfl rfl rfl rfl trivial
    (by simp only [arch]; decide) (moves_of (by decide)) nogive')
  have r6 := Reach.tail 1 r5 (Step.execD (A := arch rs) rfl rfl rfl (by simp [arch]) (by decide)
    (by simp only [arch]; decide) (moves_of (by decide)) rfl)
  have r7 := Reach.tail 1 r6 (Step.exec (A := arch rs) rfl rfl rfl rfl trivial
    (by simp only [arch]; decide) (moves_of (by decide)) nogive')
  exact ⟨_, r7, by decide, by decide, by decide, by show ¬ get _ 16 = 1; decide⟩

end Csl2.Pool
