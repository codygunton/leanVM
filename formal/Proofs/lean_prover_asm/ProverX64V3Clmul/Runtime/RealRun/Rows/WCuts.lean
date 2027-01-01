module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3C10Kit
public import ProverAsm.Model.Whir.Recursive.LevelAt
public import ProverAsm.Model.Whir.Recursive.Level
public import ProverAsm.Model.Whir.StackOpen.OpenEq

/-!
# The recursive prover's cuts on a record, against the specification's model

The rows of C10 from the recursive prover's entry (`L0SixRounds` to `TerminalBehavior`) say what the machine holds at inner cuts and at the return. Here one run is stopped at each cut: level `0`, a
middle level and the last one. The model runs from the arguments at the entry (`recStart`: the stack, the basis as its terms, the transcript), and each cut compares the memory with the model's state there: the
sponge, the proof's bytes and the openings; the folded polynomial, the weight, the challenges; the queries, `λ`, its powers, the equality table, the rows; the new and the opened codeword; the frame's
words for the return.

These are conclusions, not premises: a `FAILS` is a wrong text or a wrong directive. What is not compared: the pool and the runtime after the dispatches (`DispatchRt`), what may have changed (`SameOutside`),
the NTT's tables and the trees' nodes (their roots are in the proof).
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverX64V3Clmul.Runtime.RealRun.Rows.W3
open ProverAsm.Statement.Commit (off)
open ProverAsm.Model.Whir.Recursive (LevelState play)
open ProverAsm.Model.Whir.StackOpen (Terms InitialBasis Pattern Ring)

@[expose] public section

/-! ## The model's start -/

/-- The `Terms` at `a`, as far as the weight reads them: `γ`, the claims' ranges, each pattern's claims and table, each ring's tables. -/
def termsOf (s : Stop) (a : BitVec 64) : Terms where
  laneVars := wAt s a 120
  lowVars := wAt s a 128
  gamma := (esOf s (vecPtr s a) (vLen s a)).toArray
  ranges := (List.range (vLen s (off a 24))).map fun _ ↦ (0, 0)
  patterns := (List.range (vLen s (off a 48))).map fun i ↦ let p := off (vecPtr s (off a 48)) (120 * i)
    ⟨[], usizesOf s (vecPtr s (off p 24)) (vLen s (off p 24)), lowOf s (off p 48), #[]⟩
  rings := (List.range (vLen s (off a 72))).map fun i ↦ let r := off (vecPtr s (off a 72)) (120 * i)
    ⟨foldOf s r, (esOf s (vecPtr s (off r 56)) (vLen s (off r 56))).toArray, [], wAt s r 104, wAt s r 112⟩
  repeats := #[]

/-- The arguments at the recursive prover's entry. -/
def rcMu (e : Stop) : Nat := (e.reg .rsi).toNat
def rcPs (e : Stop) : BitVec 64 := pAt e (e.reg .rsp) 8
def rcStack (e : Stop) : List K := ksOf e (vecPtr e (e.reg .rdx)) (vLen e (e.reg .rdx))
def rcLanes (e : Stop) : Nat := lanesOf (vLen e (e.reg .rdx)) (rcMu e)

/-- The weight that the basis at the entry stands for (`InitialBasis.Represents`). -/
def rcWeight (e : Stop) : Array E :=
  let b := e.reg .rcx
  let B : InitialBasis := ⟨(esOf e (vecPtr e b) (vLen e b)).toArray, termsOf e (off b 24)⟩
  Array.ofFn (n := 2 ^ rcMu e) fun i ↦ B.weight (i.val % 64) (i.val / 64)

/-- `recStart` on the entry's arguments. -/
def rcStart (e : Stop) : Option LevelState := (psOf e (rcPs e)).map fun v ↦
  let sp := fsOf e (rcPs e)
  ⟨rcMu e, rcWeight e, stackTableA (rcMu e) (rcStack e).toArray, [], ⟨⟨duplexInput sp, sp.pending.length, sp.ground⟩, v.proof, v.openings⟩,
    [(ProverAsm.Statement.Whir.stackTree (rcMu e) (dataRho e (e.reg .r9)) (rcStack e), rcLanes e)]⟩

/-! ## The comparisons -/

abbrev Cmp := List (String × Bool)

/-- Word `o` of the body's frame, for the call entered at `e`. -/
def rcFr (e : Stop) (o : Nat) : BitVec 64 := e.reg .rsp - BitVec.ofNat 64 7816 + BitVec.ofNat 64 o

/-- The `n` bytes from `p` are in a live block that begins at `p` (`Held`). -/
def heldB (s : Stop) (p : BitVec 64) (n : Nat) : Bool := n == 0 || ((s.liveBV).getD []).any fun b ↦ b.1 == p && decide (n ≤ b.2)

def vecHeldB (s : Stop) (a : BitVec 64) (xs : List E) : Bool := vLen s a == xs.length && vecAtB s a (vecPtr s a) xs.length && esAtB s (vecPtr s a) xs && heldB s (vecPtr s a) (24 * xs.length)
def queriesHeldB (s : Stop) (a : BitVec 64) (qs : List Nat) : Bool := vLen s a == qs.length && vecAtB s a (vecPtr s a) qs.length && usizesOf s (vecPtr s a) qs.length == qs && heldB s (vecPtr s a) (8 * qs.length)

/-- `TranscriptAt`. -/
def transcriptCmp (s : Stop) (ps : BitVec 64) (m : ProverAsm.Model.Transcript.ProverState) : Cmp :=
  let sp := fsOf s ps
  [("sponge", fsAtB s ps && duplexInput sp == m.fs.state && sp.pending.length == m.fs.nPending && decide (sp.ground = m.fs.ground))] ++
  match psOf s ps with
  | none => [("ProverState", false)]
  | some v => [("proof", v.proof == m.proof), ("openings", v.openings == m.openings), ("blocks live", v.heap.blocks.all fun b ↦ heldB s b.1 b.2)]

/-- `RecKept` without the runtime and the changed memory: RSP, the direction flag, the saved registers, the return address. -/
def keptCmp (e s : Stop) : Cmp :=
  [("rsp", s.reg .rsp == e.reg .rsp - 7816#64), ("df", dfB s),
   ("saved", [(Reg64.rbx, 7768), (.r12, 7776), (.r13, 7784), (.r14, 7792), (.r15, 7800), (.rbp, 7808)].all fun (r, o) ↦ wAt s (rcFr e o) 0 == (e.reg r).toNat),
   ("return address", wAt s (e.reg .rsp) 0 == wAt e (e.reg .rsp) 0)]

/-- `TablesHeld`. -/
def tablesCmp (e s : Stop) (m : LevelState) : Cmp :=
  let w := pAt s (rcFr e 464) 0
  [("p", vecHeldB s (rcFr e 496) m.p.toList), ("rs", vecHeldB s (rcFr e 688) m.rs), ("w", esAtB s w m.w.toList && heldB s w (24 * m.w.size))]

/-- The codeword of the polynomial `p` at `a`, of the geometry of `level`: its header and, where it is whole, its words. -/
def codewordCmp (name : String) (s : Stop) (a : BitVec 64) (p : Array E) (mu : Nat) (level : Whir.Level) : Cmp :=
  let cols := mu - level.fold; let N := cols + level.logInvRate; let width := 3 * 2 ^ level.fold
  let tag := wAt s a 0; let buf := off a 48
  let codes := levelCodes cols level.fold level.logInvRate p
  [(s!"{name}: header", wAt s a 8 == N && wAt s a 16 == width && wAt s a 24 == level.logInvRate && tag < 2),
   (s!"{name}: block", heldB s (vecPtr s buf) (8 * wAt s buf 0)),
   (s!"{name}: words", tag == 1 || ksAtB s (vecPtr s buf) ((List.range (2 ^ N)).flatMap fun q ↦ (List.range width).map fun c ↦ (codes.getD c #[]).getD q 0))]

/-- `OpenedHeld` at a level after the first. -/
def openedCmp (e s : Stop) (l : Nat) (level : Whir.Level) (before : LevelState) : Cmp :=
  if l = 0 then [("stack's ProverData", wAt s (e.reg .r9) 8 == wAt e (e.reg .r9) 8 && ((vecPtr e (e.reg .rdx)) == vecPtr s (e.reg .rdx)))]
  else codewordCmp "opened" s (rcFr e 1680) before.p before.mu level

/-- `QueriedHeld`. -/
def queriedCmp (e s : Stop) (m : LevelState) (z : List E) (qs : List Nat) (lam : E) (next : Whir.Level) : Cmp :=
  [("queries", queriesHeldB s (rcFr e 1856) qs), ("lambda", esAtB s (rcFr e 2656) [lam]), ("powers", vecHeldB s (rcFr e 2152) (powers lam qs.length)),
   ("eq table", vecHeldB s (rcFr e 2104) (eqTable z).toList)] ++ codewordCmp "new" s (rcFr e 2688) m.p m.mu next

/-! ## The cuts -/

/-- **All the cuts of a run with three levels**: each with its name and its comparisons; the model's own failure is a cut that fails. -/
def cutsOf (at_ : String → Stop) : List (String × Cmp) := Id.run do
  let π := LeanVM.Semantics.keccakF1600
  let e := at_ "entry"
  let levels := levelsOf e (e.reg .rdi)
  let some start := rcStart e | return [("start", [("ProverState at the entry", false)])]
  let mut out : List (String × Cmp) := [("levels", [("ladder", Whir.ladder (rcMu e) (dataRho e (e.reg .r9)) == some levels), ("three levels", levels.length == 3)])]
  let mut s := start
  for l in [0, 1] do
    let some level := levels[l]? | return out ++ [(s!"level {l}", [("model", false)])]
    let some next := levels[l + 1]? | return out ++ [(s!"level {l + 1}", [("model", false)])]
    let before := s
    let some r := s.rounds π level.fold | return out ++ [(s!"rounds {l}", [("model", false)])]
    if l = 0 then
      let m := at_ "b343"
      out := out ++ [("C10.05 level 0, block 343", keptCmp e m ++ transcriptCmp m (rcPs e) r.ps ++ tablesCmp e m r ++ openedCmp e m 0 level before)]
    let some (c, z) := r.commit π next | return out ++ [(s!"commit {l}", [("model", false)])]
    let m := at_ s!"grind{l}"
    out := out ++ [(s!"C10.06 level {l}, grind", keptCmp e m ++ [("rdi", m.reg .rdi == rcPs e), ("level", wAt m (rcFr e 48) 0 == l)] ++ transcriptCmp m (rcPs e) c.ps ++ tablesCmp e m c ++
      [("eq table", vecHeldB m (rcFr e 2104) (eqTable z).toList)] ++ openedCmp e m l level before ++ codewordCmp "new" m (rcFr e 2688) c.p c.mu next)]
    let some ((qs, lam), ps) := c.queries π level | return out ++ [(s!"queries {l}", [("model", false)])]
    let q := { c with ps := ps }
    let m := at_ s!"powers{l}"
    out := out ++ [(s!"C10.07 level {l}, powers", keptCmp e m ++ [("level", wAt m (rcFr e 48) 0 == l)] ++ transcriptCmp m (rcPs e) q.ps ++ tablesCmp e m q ++ openedCmp e m l level before ++
      queriedCmp e m q z qs lam next)]
    let some o := q.opened l qs | return out ++ [(s!"opening {l}", [("model", false)])]
    let some t := o.cs[l]? | return out ++ [(s!"tree {l}", [("model", false)])]
    let m := at_ s!"rows{l}"
    let rows := if l = 0 then qs.flatMap fun q ↦ ProverAsm.Model.Whir.Recursive.rowLanes0 (rcLanes e) 64 (t.1.word q) else qs.flatMap fun q ↦ extRow (t.1.word q)
    let p := pAt m (rcFr e 224) 0
    out := out ++ [(s!"C10.0{8 + l} level {l}, block 712", keptCmp e m ++ transcriptCmp m (rcPs e) o.ps ++ tablesCmp e m o ++ queriedCmp e m o z qs lam next ++
      [("rows", rows.length == 2 ^ level.fold * qs.length && esAtB m p rows && heldB m p (24 * rows.length))] ++ if l = 0 then [] else openedCmp e m l level before)]
    let some g := c.glued l z qs lam ps | return out ++ [(s!"glue {l}", [("model", false)])]
    let m := at_ s!"head{l + 1}"
    out := out ++ [(s!"C10.10 level {l + 1}, block 339", keptCmp e m ++ [("level", wAt m (rcFr e 48) 0 == l + 1)] ++ transcriptCmp m (rcPs e) g.ps ++ tablesCmp e m g ++ openedCmp e m (l + 1) next g)]
    s := g
  let some level := levels[2]? | return out ++ [("last", [("model", false)])]
  let before := s
  let some r := s.rounds π level.fold | return out ++ [("last rounds", [("model", false)])]
  let some (qs, ps) := play π ((Script.sendList r.p.toList).bind fun _ ↦ (Script.grindBits Whir.queryGrindingBits).bind fun _ ↦ Script.follow (sampleQueries (r.mu + level.logInvRate) level.queries)) r.ps
    | return out ++ [("last queries", [("model", false)])]
  let q := { r with ps := ps }
  let m := at_ "lastQueries"
  out := out ++ [("C10.07 last level, queries", keptCmp e m ++ transcriptCmp m (rcPs e) q.ps ++ tablesCmp e m q ++ openedCmp e m 2 level before ++ [("queries", queriesHeldB m (rcFr e 136) qs)])]
  let some o := q.opened 2 qs | return out ++ [("last opening", [("model", false)])]
  let some t := o.cs[2]? | return out ++ [("last tree", [("model", false)])]
  let m := at_ "lastOpened"
  out := out ++ [("C10.09 last level, opening added", keptCmp e m ++ transcriptCmp m (rcPs e) o.ps ++ tablesCmp e m o ++ openedCmp e m 2 level before ++
    [("rows", vecHeldB m (rcFr e 3136) (qs.flatMap fun q ↦ extRow (t.1.word q)))])]
  let some (_, ps) := play π (foldRoundsA o.mu o.w o.p) o.ps | return out ++ [("tail", [("model", false)])]
  let m := at_ "ret"
  out := out ++ [("C10.11 the return", [("rsp", m.reg .rsp == e.reg .rsp + 8#64), ("al", (m.reg .rax).toNat % 256 == 0), ("df", dfB m),
    ("saved", [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].all fun r ↦ m.reg r == e.reg r)] ++ transcriptCmp m (rcPs e) ps)]
  return out

def cutIds : List String := ["entry", "b343", "grind0", "powers0", "rows0", "head1", "grind1", "powers1", "rows1", "head2", "lastQueries", "lastOpened", "ret"]

/-- All cuts in one check: the model runs once. -/
def cutsPremise : Premise :=
  { name := "+ the memory is the model's at each cut", stops := cutIds
    check := fun c ↦ match cutIds.filter fun i ↦ (c.stop i).isNone with
      | i :: is => (.notChecked s!"not recorded: {i :: is}", "")
      | [] =>
        let cuts := cutsOf fun i ↦ (c.stop i).getD default
        let text := ", ".intercalate (cuts.map fun (n, cs) ↦ match cs.filter (!·.2) with
          | [] => s!"{n}: {cs.length} equal"
          | bad => s!"{n}: FAILS {bad.map (·.1)}")
        (verdictOf (cuts.all fun (_, cs) ↦ cs.all (·.2)) text, text) }

/-- The `n`-th arrival at directive `d` of the recursive prover. -/
def recNth (id : String) (d n : Nat) : StopReq := { atD id recCode d with nth := n }

/-- The cuts of C10.05(b) to C10.11 on one run. -/
def wcuts : Row where
  id := "test:wcuts"
  thm := "ProverAsm.Model.Whir.Recursive.finalAt_moves"
  traces := ["plain", "keccak"]
  stops := [recNth "entry" 0 1, recNth "b343" (labelIdx recCode (recBlock 343)) 1] ++
    ([0, 1].flatMap fun l ↦ [recNth s!"grind{l}" (callIdx recCode grindSym 0) (l + 1), recNth s!"powers{l}" (callIdx recCode queryPowersSym 0 + 1) (l + 1),
      recNth s!"rows{l}" (labelIdx recCode (recBlock 712)) (l + 1), recNth s!"head{l + 1}" (labelIdx recCode (recBlock 339)) (l + 1)]) ++
    [recNth "lastQueries" (callIdx recCode "_RNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir22sample_queries_ordered" 1 + 1) 1,
      recNth "lastOpened" (callIdx recCode "_RNvMNtCsfJm4CibwiLm_29fiat_shamir_prover_x86v3clmul10transcriptNtB2_11ProverState18add_merkle_opening" 2 + 1) 1,
      { id := "ret", after := some "entry", sameThread := true, ret := true }]
  premises := [cutsPremise]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
