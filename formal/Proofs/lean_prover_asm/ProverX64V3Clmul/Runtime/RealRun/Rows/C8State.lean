module

public import ProverX64V3Clmul.Runtime.RealRun.SpecFast
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W3Kit
public import ProverX64V3Clmul.Runtime.RealRun.Transcript
public import ProverX64V3Clmul.Runtime.RealRun.Layouts
public import ProverX64V3Clmul.Runtime.RealRun.Input
public import ProverAsm.Bus.X64.Balance.Stages
public import ProverAsm.Model.Gkr.Products.Rounds
public import ProverAsm.Model.OrchA.Pcs

/-!
# C8 on a record: the states at the cuts are the specification's

The rows of C8 say what the machine holds at a cut: the state that the specification's own prover has there (`Model/Bus/Stages.lean`, `Bus/X64/Balance/Stages.lean`). These checks compute that state from the input alone, as
it lies in memory at Prove's entry, and compare it with the memory at the cut.

- `expect`: the input's execution, its witness, and the state where the bus starts (`opened`), with the whole commitment.
- From there `transcriptRun` gives each later state: the sponge, the bytes that the proof got, and the values.
- `fitsNot`: a control. The state of the next round must not fit.
- `sameTranscript`: the `ProverState` at an address has this sponge (its lanes and its number of waiting scalars, with no challenge of a grind) and a proof of these bytes.

They are computed for a stack of at most `2 ^ stackBound` words. Nothing here checks the premises of the rows, what a cut keeps (the runtime, the pool, the saved registers), nor who owns a block.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

namespace C8State

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Bus.Balance
open ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Model.Bus.Balance ProverX64V3Clmul.Runtime.RealRun.Rows.W3
open LeanVM.Protocol.Compile LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

def stackBound : Nat := 18

/-! ## The specification's state -/

structure Expect where
  W : Witness
  z : List E
  value : E
  ps : ProverAsm.Model.Transcript.ProverState

/-- The arguments of `prove_balance` that its states depend on. -/
def Expect.args (e : Expect) : BalanceArgs := ⟨e.W.layout, e.W.cols.toList.map (·.toList), [], fun _ ↦ False, ⟨⟨Vector.replicate 25 0, [], none⟩, [], [], ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩⟩⟩

/-- **The state where the bus starts** (C8.01), from the input at RDI at Prove's entry. -/
def expect (call : Stop) : Except String Expect := do
  let D ← decodeInput call (call.reg .rdi)
  let some W := (match D.x.execution with | .ok t => witness? D.x.prog D.x.input t | .error _ => none) | throw "the input has no execution or no witness"
  match opened keccakF1600 W D.x.rho (W.layout.stackLog - 6 + D.x.rho) (.new keccakF1600 (LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords D.x.prog)) (LeanVM.publicInputDigest D.x.input)) with
  | some ((z, v), ps) => pure ⟨W, z, v, ps⟩
  | none => throw "the specification's prover does not come to the bus"

/-- The sponge that the state holds: the waiting scalars are the rate's lanes, four each, as `fsOf` reads them from a memory. -/
def Expect.sponge (e : Expect) : Sponge :=
  let lane := fun j ↦ Keccak.lane e.ps.fs.state j
  { state := e.ps.fs.state
    pending := (List.range e.ps.fs.nPending).map fun i ↦ (E.ofLimbs (K.ofLane (lane (4 * i))) (K.ofLane (lane (4 * i + 1))) (K.ofLane (lane (4 * i + 2))), (lane (4 * i + 3)).toNat)
    ground := e.ps.fs.ground }

/-! ## The memory -/

def eAt (s : Stop) (a : BitVec 64) : E :=
  let k := fun i ↦ K.ofLane (UInt64.ofNat (wordVal s (a + BitVec.ofNat 64 (8 * i)) 8))
  E.ofLimbs (k 0) (k 1) (k 2)
def esFrom (s : Stop) (a : BitVec 64) (n : Nat) : Array E := Array.ofFn (n := n) fun i ↦ eAt s (a + BitVec.ofNat 64 (24 * i.1))
/-- The `Vec<F192>` at `a`; no value beyond the bound. -/
def vecEs (s : Stop) (a : BitVec 64) : Array E := esFrom s (vecPtr s a) (min (lenOf s a) (2 ^ 22))
def word (s : Stop) (a : BitVec 64) : Nat := wordVal s a 8

/-- The `ProverState` at `p` has the sponge `sp` and the proof `proof`, and no openings. -/
def sameTranscript (s : Stop) (p : BitVec 64) (sp : Sponge) (proof : List UInt8) : List (String × Bool) :=
  let m := fsOf s p
  [("the sponge's lanes", decide (duplexInput m = duplexInput sp)), ("the waiting scalars", m.pending.length == sp.pending.length),
    ("no challenge waits", m.ground.isNone && sp.ground.isNone), ("the proof's bytes", match psOf s p with | some v => v.proof == proof && v.openings.isEmpty | none => false)]

/-- A layer is the stored prefix and then ones. -/
def storesB (vs t : Array E) : Bool := decide (vs.size ≤ t.size) && allBelow (fun i ↦ decide (t.getD i 0 = vs.getD i 1)) t.size

/-- The `QuaternaryLayerState` at `p` as the table that it stores. -/
def layerOf (s : Stop) (p : BitVec 64) : Array E :=
  let at' := fun o ↦ p + BitVec.ofNat 64 o
  let n := word s (at' 40)
  if n = 0 then vecEs s p else
  let ones := (List.range (word s (at' 88))).map fun i ↦ let q := vecPtr s (at' 72) + BitVec.ofNat 64 (16 * i); (word s q, word s (q + 8#64))
  let g := vecPtr s (at' 24)
  let lane := fun (a : BitVec 64) (i : Nat) ↦
    let k := fun j ↦ K.ofLane (UInt64.ofNat (wordVal s (a + BitVec.ofNat 64 (96 * (i / 4) + 32 * j + 8 * (i % 4))) 8)); E.ofLimbs (k 0) (k 1) (k 2)
  let groups : Array (Option ProverAsm.Model.Gkr.Vertical.Group) := Array.ofFn (n := n) fun i ↦
    if ProverAsm.Model.Gkr.Vertical.covered ones (16 * i.1) (16 * i.1 + 16) then none else
    let vs := Array.ofFn (n := 64) fun j ↦ lane (g + BitVec.ofNat 64 (1536 * i.1 + 192 * (j.1 / 8))) (j.1 % 8)
    some fun a b ↦ vs.getD (8 * a.1 + b.1) 0
  let rows := ProverAsm.Model.Gkr.Vertical.toRows groups ones
  rows

/-- The `BusForm` (or the form of a `TableInput`) at `p`. -/
def formOf (s : Stop) (p : BitVec 64) : Array E × List (Nat × Nat × E) × E :=
  let q := vecPtr s (p + 24#64)
  (vecEs s p, (List.range (min (word s (p + 40#64)) 65536)).map (fun i ↦ let r := q + BitVec.ofNat 64 (40 * i); (word s r, word s (r + 8#64), eAt s (r + 16#64))), eAt s (p + 48#64))

def sameForms (s : Stop) (p : BitVec 64) (fs : Array BusForm) : Bool :=
  let q := vecPtr s p
  word s (p + 16#64) == fs.size && (List.range fs.size).all fun t ↦ let f := fs.getD t ⟨#[], [], 0⟩; decide (formOf s (q + BitVec.ofNat 64 (72 * t)) = (f.coeffs, f.prods, f.constant))

def sameClaims (s : Stop) (p : BitVec 64) (cs : List LeanVM.Protocol.Verifier.ColumnClaim) : Bool :=
  let q := vecPtr s p
  word s (p + 16#64) == cs.length && cs.zipIdx.all fun (c, i) ↦ let r := q + BitVec.ofNat 64 (56 * i); decide ((vecEs s r).toList = c.point) && word s (r + 24#64) == c.column && decide (eAt s (r + 32#64) = c.value)

def sameEs (s : Stop) (a : BitVec 64) (xs : List E) : Bool := decide ((vecEs s a).toList = xs)

/-! ## The checks -/

/-- Word `o` of the frame of `prove_execution` and of `prove_balance`, from the stop `b` at the entry of `prove_balance`. -/
def xF (b : Stop) (o : Nat) : BitVec 64 := b.reg .rsp + 8#64 + BitVec.ofNat 64 o
def bF (b : Stop) (o : Nat) : BitVec 64 := b.reg .rsp - 2456#64 + BitVec.ofNat 64 o

/-- A check at `x` of the specification's state, from the input at Prove's entry and the stop at the entry of `prove_balance`. -/
def onState (key x : String) (f : Expect → (call b x : Stop) → List (String × Bool)) (more : List String := []) : Premise :=
  { name := s!"+ {key}", stops := ["call", "b", x] ++ more, proved := false, check := fun c ↦ c.at "call" fun call ↦ c.at "b" fun b ↦ c.at x fun s ↦
      let n := word b (xF b 1840)
      if n > 2 ^ stackBound then (.notChecked s!"free: the stack has {n} words, more than 2^{stackBound}", "") else
      match expect call with
      | .error e => (.fails e, "")
      | .ok e =>
        let r := f e call b s
        let bad := r.filterMap fun p ↦ if p.2 then none else some p.1
        (verdictOf bad.isEmpty (", ".intercalate bad), s!"{r.length} facts; depth {busDepth e.W.layout}, {n} words in the stack") }

/-- The control: of the facts about another state, those at the places `at'` are all false here. -/
def fitsNot (what : String) (at' : List Nat) (facts : List (String × Bool)) : String × Bool := (s!"control: {what} does not fit", at'.all fun i ↦ (facts[i]?).any fun f ↦ !f.2)

/-- A run of a script from the bus's start, on the memory's sponge there. -/
def run {α : Type} (e : Expect) (p : Script α) (k : α → Sponge → List UInt8 → List (String × Bool)) : List (String × Bool) :=
  match transcriptRun p e.sponge with
  | some (a, sp, bytes) => k a sp (e.ps.proof ++ bytes)
  | none => [("the script grinds or commits", false)]

/-- **C8.01 and C7.09 at the call**: the transcript, the whole stack, each committed column at its placement and each column's words, the bytecode, the sizes of the sides, and the out-of-domain claim. -/
def busStart : Premise := onState "the state at the bus's start" "b" fun e _ b _ ↦
  let L := e.W.layout; let q := vecPtr b (xF b 1824); let stack := (ksOf b q (word b (xF b 1840))).toArray
  let cols := BitVec.ofNat 64 (word b (b.reg .rsp + 16#64)); let col := fun i ↦ cols + BitVec.ofNat 64 (16 * i)
  sameTranscript b (xF b 960) e.sponge e.ps.proof ++
  [("the address of the transcript", word b (b.reg .rsp + 64#64) == (xF b 960).toNat), ("the stack", stack.size % 2 ^ (L.stackLog - 6) == 0 && decide (stack.size ≤ 64 * 2 ^ (L.stackLog - 6)) &&
      allBelow (fun i ↦ decide (e.W.stack.getD i 0 = stack.getD i 0)) (max stack.size e.W.stack.size)),
    ("the number of columns", word b (b.reg .rsp + 24#64) == L.placements.length && e.W.cols.size == L.placements.length),
    ("the columns' addresses", L.placements.zipIdx.all fun | (some p, i) => word b (col i) == (q + BitVec.ofNat 64 (8 * p.index)).toNat | (none, _) => true),
    ("the columns' words", (List.range e.W.cols.size).all fun i ↦ let c := e.W.cols.getD i #[]; word b (col i + 8#64) == c.size && decide ((ksOf b (BitVec.ofNat 64 (word b (col i))) c.size).toArray = c)),
    ("the bytecode", word b (b.reg .rsp + 40#64) == L.bytecode.length && decide (ksOf b (BitVec.ofNat 64 (word b (b.reg .rsp + 32#64))) L.bytecode.length = L.bytecode)),
    ("the sides' blocks", (b.reg .rdx).toNat == (sidesOf L).1.length && (b.reg .r8).toNat == (sidesOf L).2.1.length && word b (b.reg .rsp + 8#64) == (sidesOf L).2.2.length),
    ("the out-of-domain claim", sameEs b (xF b (2192 + 168)) e.z && decide (eAt b (xF b (2192 + 200)) = e.value)), ("the size and the rate", word b (xF b (2192 + 224)) == L.stackLog)]

/-- **C8.02 at the call of the products**: the draws, and the three trees' leaves with their products of four and of sixteen. -/
def leavesAt : Premise := onState "the leaves at the products' call" "p" fun e _ b s ↦ run e (busAt e.W.layout e.W.cols 0) fun st sp proof ↦
  let D := busDepth e.W.layout; let P := sideLeaves e.W.layout e.W.cols st.w st.beta; let tree := fun t ↦ s.reg .rsi + BitVec.ofNat 64 (96 * t)
  sameTranscript s (s.reg .rdx) sp proof ++
  [("the weights", decide ((esFrom s (BitVec.ofNat 64 (word s (bF b 592))) st.w.length).toList = st.w)), ("β", decide (eAt s (bF b 1720) = st.beta)), ("the transcript's address", s.reg .rdx == xF b 960),
    ("the depth", decide (LeanVM.log2Ceil (word s (tree 0 + 16#64)) = D ∧ 0 < D)),
    ("the roots", let r := fun t ↦ ((treeLayers D (P t)).getD D #[]).getD 0 0; decide (r 0 = r 1))] ++
  (List.finRange 3).flatMap fun t ↦ let ls := treeLayers D (P t)
    [(s!"the leaves of tree {t}", storesB (vecEs s (tree t.1)) (P t)), (s!"the products of four of tree {t}", storesB (vecEs s (tree t.1 + 24#64)) (ls.getD 2 #[])),
      (s!"the products of sixteen of tree {t}", storesB (vecEs s (tree t.1 + 48#64)) (ls.getD 4 #[]))]

/-- The step and the round of the `n`-th arrival at the head of the loop over the rounds. -/
def roundNo (D n : Nat) : Option (Nat × Nat) := ((List.range (D + 1)).flatMap fun j ↦ if 2 ≤ leftAt D j ∧ leftAt D j % 2 = 0 then (List.range (D - leftAt D j)).map fun r ↦ (j, r) else [])[n - 1]?

/-- **C8.04 at the `n`-th arrival at the loop's head**: the step and the round that the count gives, the transcript, the challenges, and the three folded layers. -/
def roundFacts (e : Expect) (b s : Stop) (n : Nat) : List (String × Bool) :=
  let L := e.W.layout; let D := busDepth L
  match roundNo D n with
  | none => [("the number of the arrival", false)]
  | some (j, r) => run e ((busAt L e.W.cols 0).bind fun st ↦ let P := sideLeaves L e.W.cols st.w st.beta
      gkrRoundsAt (treeLayers D (P 0)) (treeLayers D (P 1)) (treeLayers D (P 2)) D j r) fun st sp proof ↦
    let g := fun o ↦ s.reg .rsp + BitVec.ofNat 64 o
    sameTranscript s (xF b 960) sp proof ++ [(s!"RBX is the round {r}", s.reg .rbx == BitVec.ofNat 64 r), ("the challenges", sameEs s (g 2184) st.rs),
      (s!"the push layer (step {j})", storesB (layerOf s (g 1808)) st.fold.t₀), ("the pull layer", storesB (layerOf s (g 1912)) st.fold.t₁), ("the count layer", storesB (layerOf s (g 2016)) st.fold.t₂)]

/-- Whether the last fold leaves the layers in groups at the arrival `n`: it folded at least `verticalRows` rows. -/
def inGroups (D n : Nat) : Bool := (roundNo D n).any fun (j, r) ↦ decide (1 ≤ r ∧ ProverAsm.Model.Gkr.verticalRows ≤ 2 ^ (D - leftAt D j - (r - 1)))

/-- The state at the arrival `n`, and as a control that at the next arrival: its lanes, its proof and its three layers are other ones. Also whether the layers are kept in groups or in rows. -/
def roundAt (x : String) (n : Nat) : Premise := onState s!"the state at arrival {n} at the rounds' loop" x (more := ["p"]) fun e _ b s ↦
  let g := inGroups (busDepth e.W.layout) n
  (if g then "the layers are in groups" else "the layers are in rows", (List.range 3).all fun t ↦ (word s (s.reg .rsp + BitVec.ofNat 64 (1848 + 104 * t)) != 0) == g) :: roundFacts e b s n ++
    [fitsNot "the state at the next arrival" [0, 3, 6, 7, 8] (roundFacts e b s (n + 1))]

/-- **C8.05 at the return**: the transcript, the point and the three values. -/
def productsReturn : Premise := onState "the state at the products' return" "p=ret" (more := ["p"]) fun e _ b s ↦ run e (busAt e.W.layout e.W.cols 1) fun st sp proof ↦
  sameTranscript s (xF b 960) sp proof ++ [("the three values", st.values.length == 3)]

/-- The result of `prove_products_with`, whose address the call has in RDI. -/
def productsResult : Premise :=
  { name := "+ the products' result", stops := ["call", "b", "p", "p=ret"], proved := false, check := fun c ↦ c.at "p" fun p ↦
      (onState "" "p=ret" fun e _ _ s ↦ run e (busAt e.W.layout e.W.cols 1) fun st _ _ ↦ [("the point", sameEs s (p.reg .rdi) st.point), ("the values", decide ((esFrom s (p.reg .rdi + 24#64) 3).toList = st.values))]).check c }

/-- **C8.06 at the end of the loop over the sides**: the transcript, the draws, the point, the five claims, the three sides' forms. -/
def sidesEnd : Premise := onState "the state after the three sides" "d" fun e _ b s ↦ run e (busAt e.W.layout e.W.cols 2) fun st sp proof ↦
  sameTranscript s (xF b 960) sp proof ++ [("the weights", decide ((esFrom s (BitVec.ofNat 64 (word s (bF b 592))) st.w.length).toList = st.w)), ("β", decide (eAt s (bF b 1720) = st.beta)),
    ("the point", sameEs s (bF b 1392) st.point), ("the claims", sameClaims s (bF b 248) (busProofOf e.args st).claims)] ++
  (List.range 3).map fun l ↦ (s!"the forms of side {l}", sameForms s (bF b (1888 + 24 * l)) (sideForms e.args st l))

/-- **C8.07 at the return of `prove_balance`**, and what `prove_execution` still holds of it at the call of the table sumcheck. -/
def busResult (s b : Stop) (e : Expect) (st : BusState) (forms : Bool) : List (String × Bool) :=
  [("the bus's claims", sameClaims s (xF b 480) (busProofOf e.args st).claims), ("the bus's point", sameEs s (xF b 504) st.point)] ++
    if forms then (List.range 3).map fun l ↦ (s!"the forms of side {l}", sameForms s (xF b (528 + 24 * l)) (sideForms e.args st l)) else []

def balanceReturn : Premise := onState "the state at the bus's return" "b=ret" fun e _ b s ↦ run e (busAt e.W.layout e.W.cols 3) fun st sp proof ↦
  ("the address of the result", b.reg .rdi == xF b 480) :: sameTranscript s (xF b 960) sp proof ++ busResult s b e st true

/-- **C8.08 at the call of the table sumcheck**: the transcript after the draw of `ξ`, the point, the six inputs with their columns' addresses, and what the opening needs. -/
def tableCallAt : Premise := onState "the state at the table sumcheck's call" "t" fun e _ b s ↦ run e (tableStart e.W.layout e.W.cols) fun (st, xi) sp proof ↦
  let ins := busInputs e.args st xi; let inp := fun t ↦ s.reg .rsi + BitVec.ofNat 64 (96 * t)
  let cols := BitVec.ofNat 64 (word b (b.reg .rsp + 16#64))
  sameTranscript s (s.reg .r8) sp proof ++ busResult s b e st false ++
  [("the address of the transcript", s.reg .r8 == xF b 960), ("the address of the result", s.reg .rdi == xF b 1712), ("the point", decide ((esFrom s (s.reg .rdx) (s.reg .rcx).toNat).toList = st.point)),
    ("six tables", ins.length == 6), ("the stack stays", vecPtr s (xF b 1824) == vecPtr b (xF b 1824) && word s (xF b 1840) == word b (xF b 1840)), ("the out-of-domain claim", sameEs s (xF b (2192 + 168)) e.z)] ++
  ins.zipIdx.flatMap fun (i, t) ↦
    [(s!"the form of table {t}", decide (formOf s (inp t) = (i.form.coeffs.toArray, i.form.prods, i.form.constant))), (s!"the height of table {t}", word s (inp t + 88#64) == i.tau),
      (s!"the columns of table {t}", word s (inp t + 80#64) == i.cols.length && (List.range i.cols.length).all fun c ↦
        let y := BitVec.ofNat 64 (word s (inp t + 72#64)) + BitVec.ofNat 64 (16 * c); let g := cols + BitVec.ofNat 64 (16 * (LeanVM.Protocol.Verifier.globalColumnBases.getD t 0 + c))
        word s y == word b g && word s (y + 8#64) == word b (g + 8#64))]

/-- The table inputs of the specification's run, as the statement writes them. -/
def inputsOf (e : Expect) (st : BusState) (xi : E) : List TableInputData := (busInputs e.args st xi).map fun i ↦ ⟨i.tau, i.cols.map (·.toList), i.form.coeffs, i.form.prods, i.form.constant⟩

def tableRun (e : Expect) (r : Nat) : Script (List E × Nat) := (tableStart e.W.layout e.W.cols).bind fun y ↦ let ts := inputsOf e y.1 y.2
  (roundsAt ⟨ts, [], y.1.point, ⟨⟨Vector.replicate 25 0, [], none⟩, [], [], ⟨⟨0, 0⟩, ⟨0, 0⟩, []⟩⟩⟩ r).bind fun x ↦ .ret (x.1, (ts.map (·.tau)).foldl max 0)

/-- **C8.09 after `r` rounds**, at the loop's head, or (`last`) at the place after the last round: the transcript and the point's buffer; the six inputs as they were. -/
def tableFacts (e : Expect) (b s : Stop) (r : Nat) (last : Bool) : List (String × Bool) :=
  run e (tableRun e r) fun (rs, n) sp proof ↦
    let f := fun o ↦ s.reg .rsp + BitVec.ofNat 64 o
    sameTranscript s (xF b 960) sp proof ++ [("the point's buffer", decide ((esFrom s (BitVec.ofNat 64 (word s (f 312))) n).toList = chiOf n rs))] ++
    if last then [] else [("the round", s.reg .rdx == BitVec.ofNat 64 r),
      ("the weights of the next round", run e ((tableStart e.W.layout e.W.cols)) (fun y _ _ ↦ [("", decide (vecEs s (f 1280) = LeanVM.Prover.eqTable (y.1.point.take (n - 1 - r))))]) |>.all (·.2))]

/-- The state after `r` rounds, and as a control that after one round more or less: its lanes, its proof and its point are other ones. -/
def tableRoundAt (x : String) (r : Nat) (last : Bool) : Premise := onState (if last then "the state after the table sumcheck's rounds" else s!"the state after {r} rounds of the table sumcheck") x (more := ["t"]) fun e _ b s ↦
  let n := (e.W.layout.tableLogHeights).foldl max 0; let r := if last then n else r
  tableFacts e b s r last ++ [fitsNot "the state of another round" [0, 3, 4] (tableFacts e b s (if last then r - 1 else r + 1) last)]

/-- **C8.10 at the return, in `prove_execution`**: the transcript, the six tables' claims, and the bus's claims still there. -/
def tableReturn : Premise := onState "the state at the table sumcheck's return" "t=ret" (more := ["t"]) fun e _ b s ↦
  run e ((tableStart e.W.layout e.W.cols).bind fun y ↦ let ts := inputsOf e y.1 y.2; (tableSumcheckA y.1.point ts).bind fun c ↦ .ret (y.1, ts, c)) fun (st, ts, chi, evals) sp proof ↦
    let q := vecPtr s (xF b 1712)
    sameTranscript s (xF b 960) sp proof ++ busResult s b e st false ++ [("the values sent", decide (evals = ts.flatMap fun t ↦ (tableClaim chi t).2)), ("six claims", word s (xF b (1712 + 16)) == 6)] ++
    ts.zipIdx.map fun (t, i) ↦ (s!"the claims of table {i}", let c := tableClaim chi t; let p := q + BitVec.ofNat 64 (48 * i); sameEs s p c.1 && sameEs s (p + 24#64) c.2)

def atCall : StopReq := { id := "call", sym := some "leanvm_prover_prove", directive := some 0 }
def atBalance : StopReq := atD "b" leafCode 0
def retOf (id : String) : StopReq := { id := s!"{id}=ret", after := some id, sameThread := true, ret := true }

end

end C8State

@[expose] public section

open C8State W3

/-- The states of C8 at the cuts, on the records whose stack is small. The theorem named is one of the model alone: the rows themselves are not in the repository yet. -/
def rowC8States : Row := W3.Row.gid {
  id := "C8.01:states"
  thm := "ProverAsm.Bus.X64.Stages.sidesRun_eq"
  work := ["C8.01", "C8.02", "C8.04", "C8.05", "C8.06", "C8.07", "C8.08", "C8.09", "C8.10"]
  stops := [atCall, atBalance, atD "p" productsCode 0, afterDn "r1" productsCode 5159 "p" 1, afterDn "r2" productsCode 5159 "p" 2, afterDn "r9" productsCode 5159 "p" 9, afterDn "r22" productsCode 5159 "p" 22, afterDn "r28" productsCode 5159 "p" 28, afterDn "r40" productsCode 5159 "p" 40, retOf "p",
    atD "d" leafCode 5321, retOf "b", atD "t" tableCode 0, afterDn "t0" tableCode 1303 "t" 1, afterDn "t5" tableCode 1303 "t" 6, atD "t9" tableCode 5066, retOf "t"]
  premises := [busStart, leavesAt, roundAt "r1" 1, roundAt "r2" 2, roundAt "r9" 9, roundAt "r22" 22, roundAt "r28" 28, roundAt "r40" 40, productsReturn, productsResult, sidesEnd, balanceReturn, tableCallAt, tableRoundAt "t0" 0 false, tableRoundAt "t5" 5 false,
    tableRoundAt "t9" 0 true, tableReturn] }

/-- The same on a run whose trees have the even depth 16. -/
def rowC8StatesEven : Row := { rowC8States with id := "C8.01:statesEven", traces := ["plain160"] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
