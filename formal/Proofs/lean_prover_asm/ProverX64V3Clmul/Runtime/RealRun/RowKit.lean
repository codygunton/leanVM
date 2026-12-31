module

public import ProverX64V3Clmul.Runtime.RealRun.Kinds
public import ProverX64V3Clmul.Runtime.RealRun.Code
public import ProverX64V3Clmul.Runtime.RealRun.Fast

/-!
# Premises that many rows have

- `codeAt sym stop`: the bytes of the pinned function `sym` in the memory at the stop are its code (`codeErr`). `Placed` alone holds on the record's host by construction, as the host is made of the
  pinned code: a row that has a `Placed` premise has this one too.
- `atStop`, `atHost`: a check at one stop, and one that also reads labels or the program.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

@[expose] public section

/-- A premise on the state at one stop: its check, and the values to print when it fails. -/
def atStop (id name : String) (f : Stop → Bool) (values : Stop → String) (ghosts : String := "") : Premise :=
  { name, stops := [id], check := fun c ↦ c.at id fun s ↦ (verdictOf (f s) (values s), ghosts) }

/-- A premise on the state at one stop and the host's labels or program. -/
def atHost (id name : String) (f : Host → Stop → Bool) (values : Host → Stop → String) (ghosts : String := "") : Premise :=
  { name, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ (verdictOf (f h s) (values h s), ghosts) }

/-- The code of `sym` in the memory at the stop `id` is the pinned code. -/
def codeAt (sym id : String) : Premise :=
  { name := "the code in memory", stops := [id]
    check := fun c ↦ c.at id fun s ↦
      match c.rcd.fns.find? (·.1.1 == sym) with
      | none => (.notChecked "not a pinned function of the image", "")
      | some fn =>
        let tab : Std.HashMap Label Nat := c.rcd.labelTab.foldl (fun m (l, a) ↦ if m.contains l then m else m.insert l a) {}
        match codeErr c.rcd s (fun l ↦ tab.get? l) fn with
        | none => (.holds, "")
        | some e => (.fails e, "") }

/-- `∃ k, Placed code k` on the record's host. -/
def placedPremise (name : String) (code : List Directive) : Premise :=
  { name, check := fun c ↦ c.onHost fun h ↦ letI : Host := h
      (verdictOf (placedB code) "the code is not placed", s!"k = {placeOf code}") }

end

end ProverX64V3Clmul.Runtime.RealRun
