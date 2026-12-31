module

public import ProverX64V3Clmul.Runtime.RealRun.Record
public import Bridge.ProverAsm.Statement.Commit.X64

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
`after`, of all threads or of that stop's thread; or (`ret`) the return of the call entered at `after`. -/
structure StopReq where
  id : String
  sym : Option String := none
  directive : Option Nat := none
  off : Option Nat := none
  nth : Nat := 1
  after : Option String := none
  sameThread : Bool := false
  ret : Bool := false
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

/-- **A row**: its id, the theorem, the stops it needs, its premises. -/
structure Row where
  id : String
  thm : String
  stops : List StopReq
  premises : List Premise
  /-- The catalog's work IDs that the row is for; empty: `id`. -/
  work : List String := []

/-- A premise that a run cannot decide (a contract over all states, a fact of no state). -/
def Premise.notChecked (name reason : String) : Premise := ⟨name, [], fun _ ↦ (.notChecked reason, "")⟩

/-- A premise that nobody has looked at yet: `run.py complete` reports it as an error. -/
def Premise.todo (name : String) : Premise := .notChecked name "TODO"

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

/-- **The output**: one TSV line per premise: row id, trace, premise, verdict, reason or values, the chosen ghosts. -/
def Row.lines (r : Row) (trace : String) (c : Ctx) : List String :=
  r.premises.map fun p ↦
    let (v, ghosts) := p.check c
    let (word, why) := match v with
      | .holds => ("holds", "")
      | .fails vs => ("FAILS", vs)
      | .notChecked why => ("not checked", why)
      | .notReached ids => (if ids.all c.rcd.missed.contains then "not reached" else "not recorded", ", ".intercalate ids)
    "\t".intercalate ([r.id, trace, p.name, word, why, ghosts].map tsvField)

/-- The reason of a premise that no run decides: what its check answers with no record at all. -/
def Premise.openReason (p : Premise) : Option String :=
  match (p.check { rcd := default, host := none, stop := fun _ ↦ none }).1 with
  | .notChecked why => if why == noHost then none else some why
  | _ => none

/-- What `run.py complete` compares with the theorem: one TSV line per premise: row id, theorem, work IDs, the number of stops, the premise, and the reason if no run decides it. -/
def Row.keys (r : Row) : List String :=
  r.premises.map fun p ↦ "\t".intercalate ([r.id, r.thm, ",".intercalate (if r.work.isEmpty then [r.id] else r.work), toString r.stops.length, p.name, (p.openReason).getD ""].map tsvField)

/-- A stop request as the recorder reads it: one JSON object. -/
def StopReq.json (q : StopReq) : String :=
  let str := fun (s : String) ↦ "\"" ++ s ++ "\""
  let opt := fun (o : Option String) ↦ o.elim "null" str
  let place := match q.directive, q.off with
    | some d, _ => s!",\"directive\":{d}"
    | none, some o => s!",\"off\":{o}"
    | none, none => ""
  s!"\{\"id\":{str q.id},\"sym\":{opt q.sym}{place},\"nth\":{q.nth},\"after\":{opt q.after}," ++
    s!"\"same_thread\":{q.sameThread},\"ret\":{q.ret}}"

/-! ## The checks of the kinds of premise -/

/-- The direction flag is clear. -/
def dfB (s : Stop) : Bool := !s.df

/-- `StackOk` at the stop, for `n` bytes below RSP. -/
def stackB (s : Stop) (n : Nat) : Bool :=
  fits s.dataRegions && decide (n ≤ (s.reg .rsp).toNat) && decide ((s.reg .rsp).toNat + 8 ≤ 2 ^ 64) &&
    mappedB s.dataRegions (s.reg .rsp - BitVec.ofNat 64 n) (n + 8)

/-- `Mapped` at the stop. -/
def mappedAtB (s : Stop) (a : BitVec 64) (n : Nat) : Bool := fits s.dataRegions && mappedB s.dataRegions a n

/-- `BytesAt` at the stop. -/
def bytesB (s : Stop) (a : BitVec 64) (bs : List UInt8) : Bool :=
  fits s.dataRegions && bytesFrom s.dataRegions a 0 bs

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

/-- `bytesB`'s comparison from the `k`-th byte, walking the list once (`bytesB` indexes it at each byte). -/
def bytesGo (rs : List Region) (a : BitVec 64) : List UInt8 → Nat → Bool
  | [], _ => true
  | b :: t, k => (byteAt rs (a + BitVec.ofNat 64 k).toNat == some b) && bytesGo rs a t (k + 1)

/-- `bytesB`, compiled: the data regions filtered once, the bytes walked once. -/
def bytesFast (s : Stop) (a : BitVec 64) (bs : List UInt8) : Bool :=
  let rs := s.dataRegions
  fits rs && bytesGo rs a bs 0

end

public section

theorem bytesGo_eq (rs : List Region) (a : BitVec 64) : ∀ (bs : List UInt8) (k : Nat),
    bytesGo rs a bs k = (List.range bs.length).all fun i ↦ byteAt rs (a + BitVec.ofNat 64 (k + i)).toNat == bs[i]?
  | [], _ => by simp [bytesGo]
  | b :: t, k => by
    rw [bytesGo, bytesGo_eq rs a t (k + 1), List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]
    have hf : ((fun i ↦ byteAt rs (a + BitVec.ofNat 64 (k + i)).toNat == (b :: t)[i]?) ∘ Nat.succ) =
        fun i ↦ byteAt rs (a + BitVec.ofNat 64 (k + 1 + i)).toNat == t[i]? := by
      funext i
      simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getElem?_cons_succ]
      rw [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hf, List.getElem?_cons_zero]
    simp only [Nat.add_zero]

@[csimp] theorem bytes_csimp : @bytesB = @bytesFast := by
  funext s a bs
  rw [bytesFast, bytesGo_eq]
  simp [bytesB]

end

/-! ## The lemmas -/

public section

theorem df_of {s : Stop} (h : dfB s = true) : s.data.df = false := by simpa [dfB, Stop.df_data] using h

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
  have := bytesFrom_of h.2 i hi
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
