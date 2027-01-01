module

public import ProverX64V3Clmul.Runtime.RealRun.Record
public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverAsm.Runtime.X64.CallRule

/-!
# The checks of a record's state premises, and the rows

A row names a theorem, the stops it needs (`StopReq`, the recorder's places) and its premises, each a check of the
recorded state (`Premise`). A check answers `holds`, `FAILS` with the values, `not checked` with the reason, or `not
reached` for a stop that the run missed; it also says which values it chose for the theorem's ghosts. This is evidence
on one run, not a proof: the checks are evaluated, compiled.

Each check of a kind of premise has a lemma: the check's `true` gives the premise, of the stop's Kraken state
(`Stop.data`) or of the record's host (`Rec.host`).

- `dfB` (`df_of`), `stackB` (`stack_of`): the direction flag clear, `StackOk`.
- `mappedB` (`Mem.lean`, `mapped_of`), `bytesB` (`bytes_of`): `Mapped`, `BytesAt`.
- `noWrapB`, `apartB`: `NoWrap`, `Apart`, by `decide`.
- `regionsApartB` (`regionsApart_of`): `RegionsApart`, each pair `Apart` and no region wrapping around.
- `placedB` (`placed_of`): `Placed`, on the record's host, at the directive of the function's first label.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (RegionsApart InRegions)

@[expose] public section

/-! ## Rows, premises, verdicts -/

/-- **A check's answer.** -/
inductive Verdict where
  | holds
  | fails (values : String)
  | notChecked (reason : String)
  | notReached (ids : List String)
  deriving Inhabited, BEq

/-- **A stop that a row needs**: before the directive (or at the offset) of `sym`, at the `nth` arrival after the stop
`after`, of all threads or of that stop's thread; or (`ret`) the return of the call entered at `after`. `alone`: the other
threads stand still from `after` to this stop, for a check that no other byte changed between them. -/
structure StopReq where
  id : String
  sym : Option String := none
  directive : Option Nat := none
  off : Option Nat := none
  nth : Nat := 1
  after : Option String := none
  sameThread : Bool := false
  ret : Bool := false
  alone : Bool := false
  deriving Inhabited

/-- What a check sees: the record, its host, its stops by id. -/
structure Ctx where
  rcd : Rec
  host : Option Host
  stop : String → Option Stop

/-- **A premise**: its key (`cli/Premises.lean`), or several with ` & ` between them, or `+ ` and a text for a check that is no premise of the theorem; the stops it reads, and its check, which answers with the ghosts that it
chose (empty when none). -/
structure Premise where
  name : String
  stops : List String := []
  check : Ctx → Verdict × String
  /-- The check has a lemma that its `true` gives the premise. Without one a `true` is `not checked`; a `FAILS` stays. -/
  proved : Bool := true
  /-- The state is not recorded at this premise's place: a theorem gives the premise there, and the check is of that theorem's entry premises. Its name, and what is not covered. -/
  byThm : Option (String × String) := none

/-- **A row**: its id, the theorem, the stops it needs, its premises. -/
structure Row where
  id : String
  thm : String
  stops : List StopReq
  premises : List Premise
  /-- No module has the theorem yet: `thm` is its name in a draft. A row without the mark that names no theorem of the tree is an error, and so is one with the mark whose theorem has landed. -/
  draft : Bool := false
  /-- The catalog's work IDs that the row is for; empty: `id`. -/
  work : List String := []
  /-- The traces that the row is judged on; empty: the standard ones. For a theorem on a state that no standard trace has (a second call in one process). -/
  traces : List String := []

/-- A premise that a run cannot decide (a contract over all states, a fact of no state). -/
def Premise.notChecked (name reason : String) : Premise := { name, check := fun _ ↦ (.notChecked reason, "") }

/-- A premise that nobody has looked at yet: `run.py complete` reports it as an error. -/
def Premise.todo (name : String) : Premise := .notChecked name "TODO"

/-- A premise that the theorem `thm` gives, where its entry premises `entry` hold on the record; `note` says what that leaves (`first dispatch only`). It never counts as `holds`. -/
def Premise.byTheorem (name thm note : String) (entry : List Premise) : Premise :=
  { name, stops := (entry.flatMap (·.stops)).eraseDups, byThm := some (thm, note), check := fun c ↦
      match (entry.map fun p ↦ (p.name, p.check c)).find? fun r ↦ match r.2.1 with | .holds => false | _ => true with
      | none => (.holds, "; ".intercalate ((entry.map fun p ↦ (p.check c).2).filter (!·.isEmpty)))
      | some r => (match r.2.1 with
        | .fails v => .fails s!"{thm}'s premise {r.1}: {v}"
        | .notChecked w => .notChecked s!"open: {thm}'s premise {r.1}: {w}"
        | v => v, r.2.2) }

/-- The host is missing: the reason that `Ctx.onHost` gives. -/
def noHost : String := "the layout fails structuralOkExt: no host"

/-- The check at a stop, `not reached` when the run missed it. -/
def Ctx.at (c : Ctx) (id : String) (k : Stop → Verdict × String) : Verdict × String :=
  match c.stop id with
  | some s => k s
  | none => (.notReached [id], "")

/-- The check on the host, `not checked` without one. -/
def Ctx.onHost (c : Ctx) (k : Host → Verdict × String) : Verdict × String :=
  match c.host with
  | some h => k h
  | none => (.notChecked noHost, "")

/-- A `Bool` as a verdict, with the values to print when it fails. -/
def verdictOf (b : Bool) (values : String) : Verdict := if b then .holds else .fails values

/-- One TSV field: no tab, no newline. -/
def tsvField (s : String) : String := (s.replace "\t" " ").replace "\n" " "

/-- The key is one of `RtPre` as a whole, whose clause `rt.Inv` no check reads: the output has a line of its own for it. -/
def invIn (key : String) : Bool := !key.contains '&' && ["RtPre", "rt"].contains ((key.splitOn ".").getLastD "")

/-- The recorded stop is what the request asks for: the place, the arrival, the stop before it, and the other threads still if it asks for that. -/
def StopReq.madeFor (q : StopReq) (s : Stop) : Bool :=
  (if q.ret then s.ret else !s.ret && s.sym.any (fun n ↦ q.sym.any fun m ↦ n.contains m) && (match q.directive, q.off with
    | some d, _ => s.directive == some d
    | none, o => s.off == some (o.getD 0))) &&
    s.nth == q.nth && s.after == q.after && s.sameThread == q.sameThread && (!q.alone || s.alone)

/-- The stop `id` of the record, and each one that it comes after, is what the row asks for. -/
def Row.madeFor (r : Row) (c : Ctx) : Nat → String → Bool
  | 0, _ => false
  | n + 1, id => match r.stops.find? (·.id == id) with
    | none => true
    | some q => (c.stop id).any q.madeFor && q.after.all (r.madeFor c n)

/-- The record as the row may read it. A stop that was recorded for another request with the same id (an older text of the row) is `not recorded`. -/
def Row.ctx (r : Row) (c : Ctx) : Ctx := { c with stop := fun id ↦ if r.madeFor c (r.stops.length + 1) id then c.stop id else none }

/-- **The output**: one TSV line per premise: row id, trace, premise, verdict, reason or values, the chosen ghosts. -/
def Row.lines (r : Row) (trace : String) (c : Ctx) : List String :=
  let c := r.ctx c
  r.premises.flatMap fun p ↦
    let (v, ghosts) := p.check c
    let (word, why) := match v with
      | .holds => match p.byThm with
        | some (t, note) => ("not checked", s!"by theorem {t}" ++ if note.isEmpty then "" else s!"; {note}")
        | none => if p.proved then ("holds", "") else ("not checked", "the check says true, and no lemma shows yet that this gives the premise")
      | .fails vs => ("FAILS", vs)
      | .notChecked why => ("not checked", why)
      | .notReached ids => (if ids.all c.rcd.missed.contains then "not reached" else "not recorded", ", ".intercalate ids)
    let line := fun (l : List String) ↦ "\t".intercalate (l.map tsvField)
    line [r.id, trace, p.name, word, why, ghosts] :: if word == "holds" && invIn p.name && !r.premises.any (·.name == p.name ++ ".Inv") then [line [r.id, trace, s!"+ {p.name}: rt.Inv", "not checked", "free: rt.Inv, a free predicate", ""]] else []

/-- The reason of a premise that no run decides: what its check answers with no record at all. -/
def Premise.openReason (p : Premise) : Option String :=
  if let some (t, _) := p.byThm then some s!"by theorem {t}" else match (p.check { rcd := default, host := none, stop := fun _ ↦ none }).1 with
  | .notChecked why => if why == noHost then none else some why
  | _ => none

/-- What `run.py complete` compares with the theorem: one TSV line per premise: row id, theorem, work IDs, the number of stops, the premise, the reason if no run decides it, the row's own traces, and `draft` for
a draft's row. -/
def Row.keys (r : Row) : List String :=
  r.premises.map fun p ↦ "\t".intercalate ([r.id, r.thm, ",".intercalate (if r.work.isEmpty then [r.id] else r.work), toString r.stops.length, p.name, (p.openReason).getD "", ",".intercalate r.traces, if r.draft then "draft" else ""].map tsvField)

/-- A stop request as the recorder reads it: one JSON object. -/
def StopReq.json (q : StopReq) : String :=
  let str := fun (s : String) ↦ "\"" ++ s ++ "\""
  let opt := fun (o : Option String) ↦ o.elim "null" str
  let place := match q.directive, q.off with
    | some d, _ => s!",\"directive\":{d}"
    | none, some o => s!",\"off\":{o}"
    | none, none => ""
  s!"\{\"id\":{str q.id},\"sym\":{opt q.sym}{place},\"nth\":{q.nth},\"after\":{opt q.after}," ++
    s!"\"same_thread\":{q.sameThread},\"ret\":{q.ret}" ++ (if q.alone then ",\"alone\":true}" else "}")

/-! ## The checks of the kinds of premise -/

/-- The direction flag is clear. -/
def dfB (s : Stop) : Bool := !s.df

/-- `CallRule` at the stop: RSP is `8` modulo `16`, and the direction flag is clear. -/
def callRuleB (s : Stop) : Bool := decide ((s.reg .rsp).toNat % 16 = 8) && dfB s

/-- `StackOk` at the stop, for `n` bytes below RSP. -/
def stackB (s : Stop) (n : Nat) : Bool :=
  fits s.dataRegions && decide (n ≤ (s.reg .rsp).toNat) && decide ((s.reg .rsp).toNat + 8 ≤ 2 ^ 64) &&
    mappedB s.dataRegions (s.reg .rsp - BitVec.ofNat 64 n) (n + 8)

/-- `Mapped` at the stop. -/
def mappedAtB (s : Stop) (a : BitVec 64) (n : Nat) : Bool := fits s.dataRegions && mappedB s.dataRegions a n

/-- `BytesAt` at the stop. -/
def bytesB (s : Stop) (a : BitVec 64) (bs : List UInt8) : Bool :=
  fits s.dataRegions && bytesAll s.dataRegions a 0 bs

/-- `NoWrap`. -/
def noWrapB (a : BitVec 64) (n : Nat) : Bool := decide (a.toNat + n ≤ 2 ^ 64)

/-- `Apart`. -/
def apartB (a : BitVec 64) (n : Nat) (a' : BitVec 64) (n' : Nat) : Bool :=
  decide (a.toNat + n ≤ a'.toNat) || decide (a'.toNat + n' ≤ a.toNat)

/-- `RegionsApart`: no region wraps around and each pair is apart. -/
def regionsApartB (rs rs' : List (BitVec 64 × Nat)) : Bool :=
  (rs ++ rs').all (fun r ↦ noWrapB r.1 r.2) && rs.all fun r ↦ rs'.all fun r' ↦ apartB r.1 r.2 r'.1 r'.2

/-- The directive of the first label of `F`, where it is placed if anywhere. -/
def placeOf [Host] (F : List Directive) : Option Nat :=
  match F.head? with
  | some (.label l) => Host.prog.findIdx? (· = .label l)
  | _ => none

/-- `∃ k, Placed F k`, checked at the directive of `F`'s first label. -/
def placedB [Host] (F : List Directive) : Bool :=
  match placeOf F with
  | some k => decide (Placed F k)
  | none => false

end

/-! ## The lemmas -/

public section

theorem df_of {s : Stop} (h : dfB s = true) : s.data.df = false := by simpa [dfB, Stop.df_data] using h

/-- `callRuleB` is the calling rule. -/
theorem callRule_of {s : Stop} (h : callRuleB s = true) : ProverAsm.Runtime.CallRule s.data := by
  rw [callRuleB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨by rw [Stop.rsp_data]; exact h.1, df_of h.2⟩

theorem mappedAt_of {s : Stop} {a : BitVec 64} {n : Nat} (h : mappedAtB s a n = true) : Mapped s.data.dmem a n := by
  simp only [mappedAtB, Bool.and_eq_true] at h
  exact mapped_of h.1 h.2

theorem stack_of {s : Stop} {n : Nat} (h : stackB s n = true) : StackOk s.data n := by
  simp only [stackB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [StackOk, Stop.rsp_data, Stop.dmem_data]
  exact ⟨h.1.1.2, h.1.2, mapped_of h.1.1.1 h.2⟩

theorem bytes_of {s : Stop} {a : BitVec 64} {bs : List UInt8} (h : bytesB s a bs = true) : BytesAt s.data.dmem a bs := by
  rw [bytesB, Bool.and_eq_true] at h
  intro i hi
  have := bytesAll_of h.2 i hi
  rw [Nat.zero_add] at this
  show (toMem s.dataRegions).get? _ = _
  rw [toMem_get? h.1, this]

theorem noWrap_of {a : BitVec 64} {n : Nat} (h : noWrapB a n = true) : NoWrap a n := by
  simpa [noWrapB, NoWrap] using h

theorem apart_of {a a' : BitVec 64} {n n' : Nat} (h : apartB a n a' n' = true) : Apart a n a' n' := by
  simpa [apartB, Apart] using h

/-- A byte of a range that does not wrap around is between its ends. -/
theorem inRange_toNat {a p : BitVec 64} {n : Nat} (hw : NoWrap a n) (h : InRange a n p) :
    a.toNat ≤ p.toNat ∧ p.toNat < a.toNat + n := by
  unfold InRange at h
  unfold NoWrap at hw
  rw [BitVec.toNat_sub] at h
  have hp := p.isLt
  have ha := a.isLt
  by_cases hap : a.toNat ≤ p.toNat
  · rw [show 2 ^ 64 - a.toNat + p.toNat = (p.toNat - a.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem regionsApart_of {rs rs' : List (BitVec 64 × Nat)} (h : regionsApartB rs rs' = true) : RegionsApart rs rs' := by
  simp only [regionsApartB, Bool.and_eq_true, List.all_eq_true] at h
  rintro p ⟨r, hr, hp⟩ ⟨r', hr', hp'⟩
  have w := noWrap_of (h.1 r (List.mem_append_left _ hr))
  have w' := noWrap_of (h.1 r' (List.mem_append_right _ hr'))
  have := apart_of (h.2 r hr r' hr')
  have e := inRange_toNat w hp
  have e' := inRange_toNat w' hp'
  unfold Apart at this
  omega

theorem placed_of [Host] {F : List Directive} (h : placedB F = true) : ∃ k, Placed F k := by
  unfold placedB at h
  split at h
  · exact ⟨_, of_decide_eq_true h⟩
  · exact absurd h Bool.false_ne_true

end

end ProverX64V3Clmul.Runtime.RealRun
