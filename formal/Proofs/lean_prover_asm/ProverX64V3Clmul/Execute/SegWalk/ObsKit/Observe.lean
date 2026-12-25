module

public import ProverX64V3Clmul.Execute.SegWalk.GetKit.Leaves

/-!
# An inlined `Segment::observe` of a bit or limb hint (x86-64): the path from the own test

A copy of `observe` runs the own test (an own cell's page slot, or `Segment::over`), reaches the
slot's cell (`PutKit.PCb` over the entry's machine), decides on its state (kept, given up, an
event), pushes the event if any, and ends with the observe done (`GetKit.OD`). Each copy proves
its walks' leaves with `PutKit`'s and `GetKit`'s leaf lemmas (`PutKit.pg_leaf`, `pgCell_leaf`,
`pgCell_leafA`, `over_leaf`, `cell_move`; `GetKit.keep_leaf`, `abandon_leaf`, `event_leaf`,
`room_leaf`, `grow_leaf`, `evSlot_leaf`, `push_leaf`); `obs_run` chains them.

- `obs_run`: from the own test to the observe done, or a stop entry;
- `sl_next`: the slot keeps the next segment's first frame (for a cut after `over`, which states
  none of the segment's words);
- `belowL_eval`, `atLeastL_eval`: the own tests against a bound the code reads;
- `flag2_low`, `eq1_eval`: the second own range's not-own flag as rustc's `setae`/`setb`/`orb`
  compute it (`merge (merge R A) (or (merge R A) (merge X B))`, `A` the cell at or past the range's
  end, `B` below its start), and its test against `1`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx AtP)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (ODAt OEAt OGAt OVAt)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (below_eval atLeast_eval)

public section

section
variable [Kraken.Labels] {env : Env}

/-- **The second own range's not-own flag**, rustc's form: `1` exactly when the cell `c` is not in
`[lo, hi)` (ghosts `42`, `43`). -/
theorem flag2_low {c lo hi : Nat} (R X : Sym) (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (h42 : env.vars 42 = BitVec.ofNat 64 lo) (h43 : env.vars 43 = BitVec.ofNat 64 hi)
    (hc : c < 2 ^ 32) (hlo : lo < 2 ^ 32) (hhi : hi < 2 ^ 32) :
    low .W8 ((Sym.bin .merge .W8 (.bin .merge .W8 R
      (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1) (.lit 0)))
      (.bin .or .W8 (.bin .merge .W8 R
        (.ite (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 43))).not (.lit 1)
          (.lit 0)))
        (.bin .merge .W8 X (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 42))
          (.var 33)).not.and (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).not)
          (.lit 1) (.lit 0))))).eval env) =
      if decide (lo ≤ c) && decide (c < hi) then 0#8 else 1#8 := by
  rw [Arith.Put.flagOr_low, atLeast_eval h33 h43 hc hhi, below_eval h33 h42 hc hlo]
  by_cases h1 : lo ≤ c <;> by_cases h2 : c < hi
  · simp [h1, h2, show ¬ hi ≤ c by omega, show ¬ c < lo by omega]
  · simp [h1, h2, show hi ≤ c by omega]
  · simp [h1, h2, show c < lo by omega]
  · simp [h1, h2, show c < lo by omega]

/-- **`c < o`** as the code tests it, `o` any value the code reads (`L`). -/
theorem belowL_eval {c o : Nat} {L : Sym} (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (hL : L.eval env = BitVec.ofNat 64 o) (hc : c < 2 ^ 32) (ho : o < 2 ^ 32) :
    ((SBool.cmp .ult .W32 L (.var 33)).not.and (SBool.cmp .eq .W32 L (.var 33)).not).eval env =
      decide (c < o) := by
  show (!(CmpOp.apply .ult .W32 (L.eval env) (env.vars 33)) &&
    !(CmpOp.apply .eq .W32 (L.eval env) (env.vars 33))) = _
  rw [hL, h33, Arith.Put.ult32 ho hc, Arith.Put.eq32 ho hc]
  by_cases h1 : o < c
  · simp [h1, show ¬ c < o by omega]
  · by_cases h2 : o = c
    · simp [h2]
    · simp [h1, h2, show c < o by omega]

/-- **`o ≤ c`** as the code tests it, `o` any value the code reads (`L`). -/
theorem atLeastL_eval {c o : Nat} {L : Sym} (h33 : env.vars 33 = BitVec.ofNat 64 c)
    (hL : L.eval env = BitVec.ofNat 64 o) (hc : c < 2 ^ 32) (ho : o < 2 ^ 32) :
    (SBool.cmp .ult .W32 (.var 33) L).not.eval env = decide (o ≤ c) := by
  show (!(CmpOp.apply .ult .W32 (env.vars 33) (L.eval env))) = _
  rw [hL, h33, Arith.Put.ult32 hc ho]
  by_cases h : c < o
  · simp [h, show ¬ o ≤ c by omega]
  · simp [h, show o ≤ c by omega]

/-- **A flag's test against `1`**, its low byte `0` or `1`. -/
theorem eq1_eval {s : Sym} {b : Bool} (h : low .W8 (s.eval env) = if b then 0#8 else 1#8) :
    (SBool.cmp .eq .W8 s (.lit 1)).eval env = !b := by
  show (low .W8 (s.eval env) == low .W8 (BitVec.ofNat 64 1)) = _
  rw [h]
  cases b <;> decide

end

/-- **The slot's machine's next segment's first frame** is the observed machine's (`slot` keeps
it). -/
theorem sl_next {X : PCtx} {b : SegMem GPow} : (GetKit.slAt b X).2.seg.next = b.seg.next := by
  unfold GetKit.slAt
  cases hc : b.own X.t
  · rw [Arith.slot_over_eq hc]; exact (Arith.Back.over_fields b X.t).2.1
  · rw [Arith.slot_own_eq hc]

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {b : SegMem GPow}

/-- **An inlined `observe`, from the own test**: the own test reaches a cut `C` of `cs` over the
slot's cell, with the copy's facts `Pc C` there (`PutKit.PCb` and what the copy's path to `C`
knows, as the cell own) (`hOwn`); from there the observe is done at `obs`, or an event is to push at `ev` (`hCell`);
the events' `Vec` has room at `evR`, through `grow_one<Event>` if full (`hEv`); the event's slot
at `evS` (`hRoom`); the event pushed, the observe done at `obs` (`hPush`). -/
theorem obs_run {obs ev evR evS : Cut2} {cs : List Cut2}
    {Pc : Cut2 → (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hOwn : Eventually (step1 Host.exe)
      (fun st' ↦ (∃ C ∈ cs, AtP k X C (Pc C) st') ∨ AtStop st') st)
    (hCell : ∀ C ∈ cs, ∀ st, AtP k X C (Pc C) st → Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X obs (ODAt b X fr) st' ∨ AtP k X ev (OEAt b X fr) st') st)
    (hEv : ∀ st, AtP k X ev (OEAt b X fr) st → Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X evR (OGAt b X fr) st' ∨ AtStop st') st)
    (hRoom : ∀ st, AtP k X evR (OGAt b X fr) st →
      Eventually (step1 Host.exe) (AtP k X evS (OVAt b X fr)) st)
    (hPush : ∀ st, AtP k X evS (OVAt b X fr) st →
      Eventually (step1 Host.exe) (AtP k X obs (ODAt b X fr)) st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X obs (ODAt b X fr) st' ∨ AtStop st') st := by
  refine hOwn.bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨C, hC, h1⟩ | h1
  · refine (hCell C hC st1 h1).bind fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · exact .done _ (.inl h2)
    · refine (hEv st2 h2).bind fun st3 h3 ↦ ?_
      rcases h3 with h3 | h3
      · exact (hRoom st3 h3).bind fun st4 h4 ↦ (hPush st4 h4).mono fun _ h ↦ .inl h
      · exact .done _ (.inr h3)
  · exact .done _ (.inr h1)

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
