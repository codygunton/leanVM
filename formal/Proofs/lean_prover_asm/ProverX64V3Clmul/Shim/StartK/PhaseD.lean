module

public import ProverX64V3Clmul.Shim.StartK.PhaseC
public import ProverX64V3Clmul.Shim.StartK.Run

/-!
# `start`'s phases D and E: the `pc`s' check and the hint map, in the model and at the cuts

On the model's side, `start` past the instructions (`progRest`) checks the hint records' `pc`s
(`checkPcs`), one record at a time (`checkPcs_ok`, `checkPcs_err`), then reserves the map:
`leads_pcs_err` (a `pc` refused), `leads_map_fail` (the map refused), `leads_group'` (granted, to
phase F's loop head).

On the machine's side, the facts of phases D and E's cuts (`Shim/StartK/EntryCuts.lean`):

- `PD0`: record `0`'s first word to check (region 6);
- `PD73`: the loop at record `i ≥ 1`, the records before it checked, `lists` counted;
- `PE65`: every `pc` checked, `lists` counted (R13).
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.Shim ProverAsm.Model.Execute ProverAsm.Model.End ProverAsm.Model.End.Repr

@[expose] public section

/-! ## The model -/

theorem checkPcs_nil (len : Nat) (last : Option Nat) (lists : Nat) :
    checkPcs len [] last lists = pure lists := by
  simp only [checkPcs]

/-- A record whose `pc` passes: the rest from it. -/
theorem checkPcs_ok {len : Nat} {r : List Nat} {rs : List (List Nat)} {last : Option Nat}
    {lists : Nat} (h : ¬ (len ≤ r.getD 0 0 ∨ last.elim false (r.getD 0 0 < ·))) :
    checkPcs len (r :: rs) last lists =
      checkPcs len rs (some (r.getD 0 0)) (lists + if last = some (r.getD 0 0) then 0 else 1) := by
  simp only [checkPcs, h, ↓reduceIte]

/-- A record whose `pc` fails: `BAD_INPUT`. -/
theorem checkPcs_err {len : Nat} {r : List Nat} {rs : List (List Nat)} {last : Option Nat}
    {lists : Nat} (h : len ≤ r.getD 0 0 ∨ last.elim false (r.getD 0 0 < ·)) :
    checkPcs len (r :: rs) last lists = fail badInput := by
  simp only [checkPcs, h, ↓reduceIte]
  rfl

section
variable [Host] {c : SC}

/-- **The instructions decoded**: `start` leads to `progRest`. -/
theorem leads_pcs (h : SHyp c) {prog : List Op} (hd : c.A.instructions.mapM decodeOp = .ok prog) :
    Leads (start c.hd c.ct) [true, true] (progRest c.hd c.ct c.A.names prog) := by
  have := (leads_ops h).trans (Leads.of_eq (decodeRest_ok (hd := c.hd) (names := c.A.names)
    (ct := c.ct) hd))
  rwa [List.append_nil] at this

/-- **A `pc` refused**: `start` fails with the check's status. -/
theorem leads_pcs_err (h : SHyp c) {prog : List Op} (hd : c.A.instructions.mapM decodeOp = .ok prog)
    {s : Nat} (hc : checkPcs prog.length c.ct.hints none 0 = fail s) :
    Leads (start c.hd c.ct) [true, true] (fail s) := by
  have := (leads_pcs h hd).trans (Leads.of_eq (show progRest c.hd c.ct c.A.names prog = fail s by
    unfold progRest
    rw [hc]
    rfl))
  rwa [List.append_nil] at this

/-- **The `pc`s checked, the map refused**: `start` fails with `ALLOC_FAILED`. -/
theorem leads_map_fail (h : SHyp c) {prog : List Op}
    (hd : c.A.instructions.mapM decodeOp = .ok prog) {lists : Nat}
    (hc : checkPcs prog.length c.ct.hints none 0 = pure lists) :
    Leads (start c.hd c.ct) [true, true, false] (fail allocFailed) := by
  have h2 : Leads (progRest c.hd c.ct c.A.names prog) [false] (fail allocFailed) := fun rest ↦ by
    unfold progRest
    rw [hc]
    exact (Consumes.bind_error (f := fun _ ↦ groupHints c.A.names [] c.ct.hints c.ct.armSizes
      c.ct.hints.length >>= restF c.hd c.ct c.A.names prog) Consumes.reserve_false) rest
  exact (leads_pcs h hd).trans h2

/-- **The `pc`s checked, the map granted**: `start` leads to phase F's loop head on the empty map. -/
theorem leads_group' (h : SHyp c) {prog : List Op}
    (hd : c.A.instructions.mapM decodeOp = .ok prog) {lists : Nat}
    (hc : checkPcs prog.length c.ct.hints none 0 = pure lists) :
    Leads (start c.hd c.ct) [true, true, true]
      (hintsAt c.A.names [] c.ct.hints c.ct.armSizes >>= restF c.hd c.ct c.A.names prog) := by
  have h2 : Leads (progRest c.hd c.ct c.A.names prog) [true]
      (hintsAt c.A.names [] c.ct.hints c.ct.armSizes >>= restF c.hd c.ct c.A.names prog) := by
    unfold progRest
    simp only [hc, pure_bind]
    exact Leads.bind Consumes.reserve_true
  exact (leads_pcs h hd).trans h2

end

/-! ## The cuts' facts -/

section
variable [Host] {c : SC}

/-- **Record `0`'s `pc` to check** (`d0`): every instruction decoded, some hint record, region 6
record `0`'s first word. -/
def PD0 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC63 c g d ∧ c.A.hints ≠ [] ∧ g 147 = BitVec.ofNat 64 c.pH

/-- **The `pc`s' loop at record `i ≥ 1`** (`d73`): the records before it checked (the check from
record `i` on, after record `i - 1`'s `pc` with `lists` counted, is the whole), `88 i` and `88 n`,
the last `pc`, record `i`'s first word (region 6). -/
def PD73 (c : SC) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC63 c g d ∧ 1 ≤ i ∧ i < c.A.hints.length ∧ ∃ lists, lists ≤ i ∧
    checkPcs c.A.instructions.length c.A.hints none 0 =
      checkPcs c.A.instructions.length (c.A.hints.drop i) (some (pcOf (c.A.hints.getD (i - 1) [])))
        lists ∧
    g 140 = BitVec.ofNat 64 lists ∧ g 141 = BitVec.ofNat 64 (88 * i) ∧
    g 142 = BitVec.ofNat 64 (88 * c.A.hints.length) ∧
    g 143 = BitVec.ofNat 64 (pcOf (c.A.hints.getD (i - 1) [])) ∧
    g 147 = BitVec.ofNat 64 (c.pH + 88 * i)

/-- **The `pc`s checked** (`e65`, also `kR`): `lists` lists counted (R13). -/
def PE65 (c : SC) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PC63 c g d ∧ ∃ lists, lists ≤ c.A.hints.length ∧
    checkPcs c.A.instructions.length c.A.hints none 0 = pure lists ∧ g 140 = BitVec.ofNat 64 lists

end

end

end ProverX64V3Clmul.Shim.StartK
