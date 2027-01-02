module

public import ProverX64V3Clmul.Runtime.RealRun.SpecFast
public import ProverX64V3Clmul.Runtime.RealRun.Check
public import ProverAsm.Model.Shim.Decode
public import ProverAsm.Model.Execute.Decode
public import Bridge.ProverAsm.Statement.Prove

/-!
# Prove's input on a record: `inputAtB`, `validInputB`

`decodeInput` reads the input's 24 words at RDI and its eight areas from the stop's recorded bytes and decodes them into an
input `x`, the areas' contents `A`, the pointers and the regions they span. It is not trusted: `inputAtB` checks every
conjunct of `InputAt` on what it gives, and `inputAt_of` turns the check's `true` into `InputAt (InRegions regs) d inp x`.

- `opRecB` (`opRec_of`): an instruction record, its offsets' g-powers recomputed; `hintRecB` (`hintRec_of`): a hint record,
  its fields recomputed from the hint (a stream's index the record's own word, its name checked).
- `encodesB` (`encodes_of`): `Encodes x A`, the hints' lists `x.adv.hints` themselves (nonempty, their pcs ascending).
- `wordsInB` (`wordsIn_of`): `WordsAt` with every byte in one of the regions; `wordAreaB`, `byteAreaB`: `WordArea`,
  `ByteArea`.
- `validInputB` (`validInput_of`): `ValidInput x`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Prover ProverAsm.Statement
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Model.Shim (kOf eOf decodeOp decodeHint)
open ProverAsm.Model.Execute (RHint)

@[expose] public section

/-! ## The decoder (not trusted) -/

/-- The little-endian word in the 8 bytes from `a` of the regions `rs`; `none` where one is not recorded. -/
def readWord (rs : List Region) (a : Nat) : Option Nat :=
  (List.range 8).foldrM (fun j acc ↦ (byteAt rs ((a + j) % 2 ^ 64)).map fun b ↦ acc * 256 + b.toNat) 0

/-- The `n` words from `a`. -/
def readWords (rs : List Region) (a n : Nat) : Option (List Nat) :=
  (List.range n).mapM fun i ↦ readWord rs (a + 8 * i)

/-- The `n` bytes from `a`. -/
def readBytes (rs : List Region) (a n : Nat) : Option (List UInt8) :=
  (List.range n).mapM fun i ↦ byteAt rs ((a + i) % 2 ^ 64)

/-- The words as records of `k`. -/
def chunks (k : Nat) (ws : List Nat) : List (List Nat) :=
  let arr := ws.toArray
  (List.range (ws.length / k)).map fun i ↦ (arr.extract (k * i) (k * i + k)).toList

/-- The names: the bytes split by the byte counts, each valid UTF-8, all used. -/
def splitNames (acc : List String) : List Nat → List UInt8 → Option (List String)
  | [], [] => some acc.reverse
  | [], _ :: _ => none
  | n :: ns, bs =>
    if n ≤ bs.length then
      match String.fromUTF8? ⟨(bs.take n).toArray⟩ with
      | some s => splitNames (s :: acc) ns (bs.drop n)
      | none => none
    else none

/-- `xs` cut into runs of the counts, and what is left. -/
def takeRuns {α : Type} (acc : List (List α)) : List Nat → List α → Option (List (List α) × List α)
  | [], xs => some (acc.reverse, xs)
  | c :: cs, xs => if c ≤ xs.length then takeRuns (xs.take c :: acc) cs (xs.drop c) else none

/-- The streams: each record's name, its entries' value counts, their values; all used. -/
def decodeStreams (names : List String) (acc : List (String × List (List E))) :
    List (Nat × Nat) → List Nat → List E → Option (List (String × List (List E)))
  | [], [], [] => some acc.reverse
  | (i, c) :: rs, es, vs =>
    match names[i]?, takeRuns [] (es.take c) vs with
    | some n, some (entries, vs') =>
      if c ≤ es.length then decodeStreams names ((n, entries) :: acc) rs (es.drop c) vs' else none
    | _, _ => none
  | _, _, _ => none

/-- The hint records, each its pc and its hint, `AllocArm`'s sizes taken in turn; all used. -/
def decodeHintRecs (names : List String) (acc : List (Nat × Exec.Hint)) :
    List (List Nat) → List Nat → Option (List (Nat × Exec.Hint))
  | [], [] => some acc.reverse
  | [], _ :: _ => none
  | rec :: rs, arm =>
    match (decodeHint rec names arm).run [] with
    | .ok ((rh, arm'), _) =>
      match RHint.toExec rh with
      | some h => decodeHintRecs names ((rec.getD 0 0, h) :: acc) rs arm'
      | none => none
    | .error _ => none

/-- The hints grouped into one list a run of one pc. -/
def groupHints (l : List (Nat × Exec.Hint)) : List (Nat × List Exec.Hint) :=
  ((l.foldl (fun acc e ↦ match acc with
      | (pc, hs) :: g => if e.1 = pc then (pc, e.2 :: hs) :: g else (e.1, [e.2]) :: acc
      | [] => [(e.1, [e.2])]) []).map fun e ↦ (e.1, e.2.reverse)).reverse

/-- The program: its records decoded (`decodeOp`, `Op.toIsa`), a power of two of them. -/
def decodeProgram (recs : List (List Nat)) : Except String LeanIsaProgram := do
  let k := recs.length.log2
  if hk : k ≤ maxLogBytecode then
    let ops ← recs.mapM fun r ↦ match decodeOp r with
      | .ok op => pure op.toIsa
      | .error e => throw s!"instruction record {r}: status {e}"
    let arr := ops.toArray
    if h : arr.size = 2 ^ k then pure ⟨k, hk, fun i ↦ arr[i.val]'(by have := i.isLt; omega)⟩
    else throw s!"{recs.length} instructions, not a power of two"
  else throw s!"{recs.length} instructions, too many"

/-- What `decodeInput` gives: the input, the areas' contents, the eight pointers, the regions the struct and the areas
span. -/
structure InputDec where
  x : Input
  A : Areas
  pI : Nat
  pH : Nat
  pA : Nat
  pNB : Nat
  pNL : Nat
  pS : Nat
  pE : Nat
  pV : Nat
  regs : List (BitVec 64 × Nat)

/-- **The input at `inp`**, decoded from the stop's recorded bytes. -/
def decodeInput (s : Stop) (inp : BitVec 64) : Except String InputDec := do
  let rs := s.dataRegions
  let some h := readWords rs inp.toNat 24 | throw "the input's 24 words are not all recorded"
  let w := fun i ↦ h.getD i 0
  let area := fun (i size : Nat) ↦
    if w (i + 1) < 2 ^ 32 then
      match readWords rs (w i) (size * w (i + 1)) with
      | some ws => (pure ws : Except String (List Nat))
      | none => throw s!"area at word {i} ({w i}, {w (i + 1)}) not all recorded"
    else throw s!"area at word {i}: count {w (i + 1)}"
  let iw ← area 0 12
  let hw ← area 2 11
  let arm ← area 4 1
  let nb ← if w 7 < 2 ^ 32 then
      match readBytes rs (w 6) (w 7) with
      | some bs => pure bs
      | none => throw "the names' bytes not all recorded"
    else throw "the names' byte count"
  let nl ← area 8 1
  let sw ← area 10 2
  let ew ← area 12 1
  let vw ← area 14 3
  let some names := splitNames [] nl nb | throw "the names do not split"
  let prog ← decodeProgram (chunks 12 iw)
  let some hl := decodeHintRecs names [] (chunks 11 hw) arm | throw "a hint record does not decode"
  let streams := (chunks 2 sw).map fun r ↦ (r.getD 0 0, r.getD 1 0)
  let values := (chunks 3 vw).map eOf
  let some st := decodeStreams names [] streams ew values | throw "the streams do not decode"
  let lane := fun (i : Fin 4) ↦ kOf (w ([17, 18, 20, 21].getD i.val 0))
  pure {
    x := { prog, adv := ⟨w 16, groupHints hl, st⟩, input := ⟨lane⟩, rho := w 23 }
    A := ⟨chunks 12 iw, chunks 11 hw, arm, names, streams, ew, values⟩
    pI := w 0, pH := w 2, pA := w 4, pNB := w 6, pNL := w 8, pS := w 10, pE := w 12, pV := w 14
    regs := [(inp, 192), (BitVec.ofNat 64 (w 0), 8 * iw.length), (BitVec.ofNat 64 (w 2), 8 * hw.length),
      (BitVec.ofNat 64 (w 4), 8 * arm.length), (BitVec.ofNat 64 (w 6), nb.length),
      (BitVec.ofNat 64 (w 8), 8 * nl.length), (BitVec.ofNat 64 (w 10), 8 * sw.length),
      (BitVec.ofNat 64 (w 12), 8 * ew.length), (BitVec.ofNat 64 (w 14), 8 * vw.length)] }

/-! ## The check -/

/-- `OffWord`. -/
def offB (n : Nat) (o : K) : Bool := decide (n < 2 ^ 32) && g ^ n == o

/-- `OpRec`: the record's words, its offsets' g-powers. -/
def opRecB (rec : List Nat) : LeanIsaInstruction → Bool
  | .xor a b c =>
    let r := fun i ↦ rec.getD i 0
    rec == [0, r 1, r 2, r 3] ++ zeros 8 && offB (r 1) a && offB (r 2) b && offB (r 3) c
  | .mulNative a b c =>
    let r := fun i ↦ rec.getD i 0
    rec == [1, r 1, r 2, r 3] ++ zeros 8 && offB (r 1) a && offB (r 2) b && offB (r 3) c
  | .setConstant o k =>
    let r := fun i ↦ rec.getD i 0
    rec == [2, r 1] ++ limbWords k ++ zeros 7 && offB (r 1) o
  | .deref o1 o2 o3 mode =>
    let r := fun i ↦ rec.getD i 0
    rec == [3, r 1, r 2, r 3, derefModeWord mode] ++ zeros 7 && offB (r 1) o1 && offB (r 2) o2 && offB (r 3) o3
  | .jump oc od of =>
    let r := fun i ↦ rec.getD i 0
    rec == [4, r 1, r 2, r 3] ++ zeros 8 && offB (r 1) oc && offB (r 2) od && offB (r 3) of
  | .keccak om otail ob8 ocap oout ox flags =>
    let r := fun i ↦ rec.getD i 0
    rec == [5, r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10, (keccakFlagWord flags).lane.toNat] &&
      offB (r 1) (om 0) && offB (r 2) (om 1) && offB (r 3) (om 2) && offB (r 4) (om 3) && offB (r 5) otail &&
      offB (r 6) ob8 && offB (r 7) ocap && offB (r 8) oout && offB (r 9) (ox 0) && offB (r 10) (ox 1)

/-- A hint's fields as `HintFields` has them, a stream's index `i`. -/
def hintP (i : Nat) : Exec.Hint → List Nat
  | .frameAddress offset => [offset]
  | .allocFrames ptr size stop startInverse tail => [ptr, size, stop, startInverse.lane.toNat, tail]
  | .alloc ptr size => [ptr, size]
  | .allocDyn ptr size => [ptr, size]
  | .allocArm ptr sel sizes => [ptr, sel, sizes.length]
  | .cellAddress ptr cell => [ptr, cell]
  | .witnessStack _ base len => [i, base, len]
  | .witnessHeap _ ptr lo len => [i, ptr, lo, len]
  | .log2Ceil bits dst nbits floor => bitsDestWords bits ++ [dst, nbits, floor]
  | .bitDecompose value bits nbits => [value] ++ bitsDestWords bits ++ [nbits]
  | .bitDecomposeExp value bits nbits => [value] ++ bitsDestWords bits ++ [nbits]
  | .digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
      [value] ++ bitsDestWords dst ++ [nbits, ndigits, digitBits, start] ++
        (match startCell with
          | none => [0, 0]
          | some c => [1, c])
  | .windowsExp value dest pos start width count => [value] ++ bitsDestWords dest ++ [pos, start, width, count]
  | .fieldLimbs value base len => [value, base, len]
  | .inverse value dst => [value, dst]

/-- A stream's name is the `i`-th. -/
def nameOkB (names : List String) (i : Nat) : Exec.Hint → Bool
  | .witnessStack st .. => names[i]? == some st
  | .witnessHeap st .. => names[i]? == some st
  | _ => true

/-- `HintRec`: the record's words, the fields recomputed from the hint. -/
def hintRecB (names : List String) (rec : List Nat) (pc : Nat) (h : Exec.Hint) : Bool :=
  let i := rec.getD 2 0
  let p := hintP i h
  nameOkB names i h && decide (p.length ≤ 9) &&
    (List.range p.length).all (fun j ↦ hintWideField h == some j || decide (p[j]?.getD 0 < 2 ^ 32)) &&
    rec == pc :: hintKind h :: p ++ zeros (9 - p.length)

/-- `AllPairs`. -/
def allPairsB {α β : Type} (r : α → β → Bool) (as : List α) (bs : List β) : Bool :=
  as.length == bs.length && (as.zip bs).all fun p ↦ r p.1 p.2

/-- The list ascends strictly. -/
def ascB : List Nat → Bool
  | a :: b :: t => decide (a < b) && ascB (b :: t)
  | _ => true

/-- **`Encodes x A`**, the hints' lists `x.adv.hints` themselves. -/
def encodesB (x : Input) (A : Areas) : Bool :=
  allPairsB opRecB A.instructions ((List.finRange (2 ^ x.prog.logSize)).map x.prog.instructions) &&
    x.adv.hints.all (fun e ↦ !e.2.isEmpty) && ascB (x.adv.hints.map (·.1)) &&
    allPairsB (fun rec e ↦ hintRecB A.names rec e.1 e.2) A.hints (hintList x.adv.hints) &&
    A.armSizes == (hintList x.adv.hints).flatMap (hintArmSizes ·.2) &&
    A.armSizes.all (· < 2 ^ 32) &&
    allPairsB (fun r s ↦ A.names[r.1]? == some s.1 && r.2 == s.2.length) A.streams x.adv.streams &&
    A.entries == x.adv.streams.flatMap (·.2.map List.length) &&
    A.values == x.adv.streams.flatMap (·.2.flatten)

/-- `WordsAt (InRegions rs)`: the words' bytes recorded, the words' span one of the regions. -/
def wordsInB (s : Stop) (rs : List (BitVec 64 × Nat)) (a : BitVec 64) (ws : List Nat) : Bool :=
  decide (a.toNat + 8 * ws.length ≤ 2 ^ 64) && rs.contains (a, 8 * ws.length) && ws.all (· < 2 ^ 64) &&
    bytesB s a (ws.flatMap (leBytes 8))

/-- `WordArea (InRegions rs)`. -/
def wordAreaB (s : Stop) (rs : List (BitVec 64 × Nat)) (ptr count : Nat) (ws : List Nat) : Bool :=
  decide (count < 2 ^ 32) &&
    (count == 0 || (ptr != 0 && ptr % 8 == 0 && decide (ptr < 2 ^ 64) && wordsInB s rs (BitVec.ofNat 64 ptr) ws))

/-- `ByteArea (InRegions rs)`. -/
def byteAreaB (s : Stop) (rs : List (BitVec 64 × Nat)) (ptr : Nat) (bs : List UInt8) : Bool :=
  decide (bs.length < 2 ^ 32) &&
    (bs.isEmpty || (ptr != 0 && decide (ptr + bs.length ≤ 2 ^ 64) && rs.contains (BitVec.ofNat 64 ptr, bs.length) &&
      bytesB s (BitVec.ofNat 64 ptr) bs))

/-- The input struct's 24 words. -/
def inputWords (D : InputDec) : List Nat :=
  [D.pI, D.A.instructions.length, D.pH, D.A.hints.length, D.pA, D.A.armSizes.length,
    D.pNB, (nameBytes D.A.names).length, D.pNL, D.A.names.length, D.pS, D.A.streams.length,
    D.pE, D.A.entries.length, D.pV, D.A.values.length, D.x.adv.mainFrame] ++
    publicInputWords D.x.input ++ [D.x.rho]

/-- **`InputAt (InRegions D.regs) d inp D.x`** at the stop. -/
def inputAtB (s : Stop) (inp : BitVec 64) (D : InputDec) : Bool :=
  let rs := D.regs
  let A := D.A
  inp != 0 && inp.toNat % 8 == 0 && decide (D.x.adv.mainFrame < 2 ^ 32) && encodesB D.x A &&
    wordsInB s rs inp (inputWords D) &&
    wordAreaB s rs D.pI A.instructions.length A.instructions.flatten &&
    wordAreaB s rs D.pH A.hints.length A.hints.flatten &&
    wordAreaB s rs D.pA A.armSizes.length A.armSizes &&
    byteAreaB s rs D.pNB (nameBytes A.names) &&
    wordAreaB s rs D.pNL A.names.length (A.names.map (·.toUTF8.size)) &&
    wordAreaB s rs D.pS A.streams.length (A.streams.flatMap fun r ↦ [r.1, r.2]) &&
    wordAreaB s rs D.pE A.entries.length A.entries &&
    wordAreaB s rs D.pV A.values.length (A.values.flatMap limbWords)

/-- `Hint.Shaped`. -/
def shapedB : Exec.Hint → Bool
  | .log2Ceil _ _ nbits _ => decide (nbits ≤ 64)
  | .bitDecompose _ _ nbits => decide (nbits ≤ 192)
  | .bitDecomposeExp _ _ nbits => decide (nbits ≤ 64)
  | .digitDecomposeExp _ _ nbits _ digitBits _ _ => decide (nbits ≤ 64) && decide (digitBits ≤ 64)
  | .windowsExp _ _ _ start width count => decide (width ≤ 64) && decide (start + width * count ≤ 192)
  | .fieldLimbs _ _ len => decide (1 ≤ len) && decide (len ≤ 3)
  | _ => true

/-- **`ValidInput x`**: the hints' pcs checked ascending (so distinct). -/
def validInputB (x : Input) : Bool :=
  decide (x.prog.logSize < 30) &&
    (List.finRange (2 ^ x.prog.logSize)).all (fun i ↦ (Exec.decode (x.prog.instructions i)).isSome) &&
    x.adv.hints.all (fun e ↦ decide (e.1 < 2 ^ x.prog.logSize) && e.2.all shapedB) &&
    ascB (x.adv.hints.map (·.1)) && decide ((x.adv.streams.map (·.1)).Nodup)

end

/-! ## The lemmas -/

public section

theorem off_of {n : Nat} {o : K} (h : offB n o = true) : OffWord n o := by
  simp only [offB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1, h.2.symm⟩

theorem opRec_of {rec : List Nat} : ∀ {i : LeanIsaInstruction}, opRecB rec i = true → OpRec rec i
  | .xor .., h => by
    simp only [opRecB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨he, h1⟩, h2⟩, h3⟩ := h
    exact ⟨_, _, _, off_of h1, off_of h2, off_of h3, he⟩
  | .mulNative .., h => by
    simp only [opRecB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨he, h1⟩, h2⟩, h3⟩ := h
    exact ⟨_, _, _, off_of h1, off_of h2, off_of h3, he⟩
  | .setConstant .., h => by
    simp only [opRecB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨_, off_of h.2, h.1⟩
  | .deref .., h => by
    simp only [opRecB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨he, h1⟩, h2⟩, h3⟩ := h
    exact ⟨_, _, _, off_of h1, off_of h2, off_of h3, he⟩
  | .jump .., h => by
    simp only [opRecB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨he, h1⟩, h2⟩, h3⟩ := h
    exact ⟨_, _, _, off_of h1, off_of h2, off_of h3, he⟩
  | .keccak om .., h => by
    simp only [opRecB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨he, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := h
    refine ⟨fun j ↦ rec.getD (1 + j.val) 0, _, _, _, _, fun j ↦ rec.getD (9 + j.val) 0, fun j ↦ ?_,
      off_of h5, off_of h6, off_of h7, off_of h8, fun j ↦ ?_, he⟩
    · match j with
      | ⟨0, _⟩ => exact off_of h1
      | ⟨1, _⟩ => exact off_of h2
      | ⟨2, _⟩ => exact off_of h3
      | ⟨3, _⟩ => exact off_of h4
    · match j with
      | ⟨0, _⟩ => exact off_of h9
      | ⟨1, _⟩ => exact off_of h10

theorem hintFields_of {names : List String} {i : Nat} :
    ∀ {h : Exec.Hint}, nameOkB names i h = true → HintFields names (hintP i h) h
  | .frameAddress .., _ | .allocFrames .., _ | .alloc .., _ | .allocDyn .., _ | .allocArm .., _
  | .cellAddress .., _ | .log2Ceil .., _ | .bitDecompose .., _ | .bitDecomposeExp .., _
  | .digitDecomposeExp .., _ | .windowsExp .., _ | .fieldLimbs .., _ | .inverse .., _ => rfl
  | .witnessStack .., h => ⟨i, by simpa only [nameOkB, beq_iff_eq] using h, rfl⟩
  | .witnessHeap .., h => ⟨i, by simpa only [nameOkB, beq_iff_eq] using h, rfl⟩

theorem hintRec_of {names : List String} {rec : List Nat} {pc : Nat} {h : Exec.Hint}
    (hb : hintRecB names rec pc h = true) : HintRec names rec pc h := by
  simp only [hintRecB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hb
  obtain ⟨⟨⟨hn, hl⟩, hw⟩, he⟩ := hb
  refine ⟨_, hintFields_of hn, hl, fun j hj ↦ ?_, he⟩
  rcases hw j hj with h1 | h1
  · exact .inl h1
  · rw [List.getElem?_eq_getElem hj, Option.getD_some] at h1
    exact .inr h1

theorem allPairs_of {α β : Type} {r : α → β → Bool} {P : α → β → Prop} (hr : ∀ a b, r a b = true → P a b)
    {as : List α} {bs : List β} (h : allPairsB r as bs = true) : AllPairs P as bs := by
  simp only [allPairsB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun i hi hi' ↦ hr _ _ ?_⟩
  have := h.2 _ (List.getElem_mem (l := as.zip bs) (n := i) (by simp [List.length_zip]; omega))
  simpa only [List.getElem_zip] using this

theorem asc_pairwise : ∀ {l : List Nat}, ascB l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [ascB, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := asc_pairwise h.2
    refine List.Pairwise.cons (fun c hc ↦ ?_) ih
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp ih).1 c hc)

theorem encodes_of {x : Input} {A : Areas} (h : encodesB x A = true) : Encodes x A := by
  simp only [encodesB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi, hne⟩, has⟩, hh⟩, harm⟩, harm32⟩, hs⟩, he⟩, hv⟩ := h
  have hf : x.adv.hints.filter (fun e ↦ !e.2.isEmpty) = x.adv.hints := List.filter_eq_self.mpr hne
  refine ⟨allPairs_of (fun _ _ ↦ opRec_of) hi,
    ⟨x.adv.hints, by simp only [hf]; exact List.Perm.refl _, asc_pairwise has, allPairs_of (fun _ _ ↦ hintRec_of) hh, harm⟩,
    fun s hs' ↦ by simpa using harm32 s hs', allPairs_of (fun r s h' ↦ ?_) hs, he, hv⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at h'
  exact h'

/-- A byte of `(a, n) ∈ rs` lies in `rs`. -/
theorem inRegions_at {rs : List (BitVec 64 × Nat)} {a : BitVec 64} {n k : Nat} (hr : (a, n) ∈ rs)
    (hn : n ≤ 2 ^ 64) (hk : k < n) : InRegions rs (at' a k) := by
  refine ⟨(a, n), hr, ?_⟩
  show ((a + BitVec.ofNat 64 k) - a).toNat < n
  have : (a + BitVec.ofNat 64 k) - a = BitVec.ofNat 64 k := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_comm a, BitVec.add_assoc, BitVec.add_neg_eq_sub, BitVec.sub_self,
      BitVec.add_zero]
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hk

theorem bytesAt_append {d : DataMem} {a : BitVec 64} {l1 l2 : List UInt8} (h : BytesAt d a (l1 ++ l2)) :
    BytesAt d a l1 ∧ BytesAt d (a + BitVec.ofNat 64 l1.length) l2 := by
  constructor
  · intro i hi
    have := h i (by simp; omega)
    rwa [List.getElem_append_left hi] at this
  · intro i hi
    have := h (l1.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simpa only [BitVec.ofNat_add, BitVec.add_assoc, Nat.add_sub_cancel_left] using this

theorem length_leBytes (n v : Nat) : (leBytes n v).length = n := by simp [leBytes]

theorem bytesAt_words {d : DataMem} : ∀ {ws : List Nat} {a : BitVec 64}, BytesAt d a (ws.flatMap (leBytes 8)) →
    ∀ i (h : i < ws.length), BytesAt d (a + BitVec.ofNat 64 (8 * i)) (leBytes 8 ws[i])
  | [], _, _, i, h => absurd h (Nat.not_lt_zero _)
  | w :: t, a, hb, i, hi => by
    rw [List.flatMap_cons] at hb
    obtain ⟨h1, h2⟩ := bytesAt_append hb
    rw [length_leBytes] at h2
    match i, hi with
    | 0, _ => simpa using h1
    | i + 1, hi =>
      have := bytesAt_words h2 i (by simp at hi; omega)
      have e : a + BitVec.ofNat 64 (8 * (i + 1)) = a + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i) := by
        rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (8 * i))]
      rw [e]
      simpa using this

theorem wordsIn_of {s : Stop} {rs : List (BitVec 64 × Nat)} {a : BitVec 64} {ws : List Nat}
    (h : wordsInB s rs a ws = true) : WordsAt (InRegions rs) s.data.dmem a ws := by
  simp only [wordsInB, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.all_eq_true] at h
  obtain ⟨⟨⟨hw, hr⟩, hlt⟩, hb⟩ := h
  refine ⟨hw, fun i hi ↦ ⟨by have := hlt _ (List.getElem_mem hi); simpa using this, bytesAt_words (bytes_of hb) i hi,
    fun j hj ↦ ?_⟩⟩
  rw [length_leBytes] at hj
  have e : at' (at' a (8 * i)) j = at' a (8 * i + j) := by
    simp only [at', BitVec.ofNat_add, BitVec.add_assoc]
  rw [e]
  exact inRegions_at hr (by omega) (by omega)

theorem wordArea_of {s : Stop} {rs : List (BitVec 64 × Nat)} {ptr count : Nat} {ws : List Nat}
    (h : wordAreaB s rs ptr count ws = true) : WordArea (InRegions rs) s.data.dmem ptr count ws := by
  simp only [wordAreaB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun hc ↦ ?_⟩
  rcases h.2 with h0 | ⟨⟨⟨hp, h8⟩, -⟩, hw⟩
  · exact absurd h0 hc
  · exact ⟨hp, h8, wordsIn_of hw⟩

theorem byteArea_of {s : Stop} {rs : List (BitVec 64 × Nat)} {ptr : Nat} {bs : List UInt8}
    (h : byteAreaB s rs ptr bs = true) : ByteArea (InRegions rs) s.data.dmem ptr bs := by
  simp only [byteAreaB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    List.contains_iff_mem, List.isEmpty_iff] at h
  refine ⟨h.1, fun hne ↦ ?_⟩
  rcases h.2 with h0 | ⟨⟨⟨hp, hw⟩, hr⟩, hb⟩
  · exact absurd h0 hne
  · refine ⟨hp, hw, bytes_of hb, fun i hi ↦ inRegions_at hr (by omega) hi⟩

/-- **`inputAtB`'s `true` gives `InputAt`.** -/
theorem inputAt_of {s : Stop} {inp : BitVec 64} {D : InputDec} (h : inputAtB s inp D = true) :
    InputAt (InRegions D.regs) s.data.dmem inp D.x := by
  simp only [inputAtB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h8⟩, hmf⟩, he⟩, hw⟩, hI⟩, hH⟩, hA⟩, hNB⟩, hNL⟩, hS⟩, hE⟩, hV⟩ := h
  exact ⟨h0, h8, hmf, D.A, D.pI, D.pH, D.pA, D.pNB, D.pNL, D.pS, D.pE, D.pV, encodes_of he, wordsIn_of hw,
    wordArea_of hI, wordArea_of hH, wordArea_of hA, byteArea_of hNB, wordArea_of hNL, wordArea_of hS,
    wordArea_of hE, wordArea_of hV⟩

theorem shaped_of : ∀ {h : Exec.Hint}, shapedB h = true → Hint.Shaped h
  | .log2Ceil .., h | .bitDecompose .., h | .bitDecomposeExp .., h => by simpa [shapedB, Hint.Shaped] using h
  | .digitDecomposeExp .., h | .windowsExp .., h | .fieldLimbs .., h => by simpa [shapedB, Hint.Shaped] using h
  | .frameAddress .., _ | .allocFrames .., _ | .alloc .., _ | .allocDyn .., _ | .allocArm .., _
  | .cellAddress .., _ | .witnessStack .., _ | .witnessHeap .., _ | .inverse .., _ => trivial

/-- **`validInputB`'s `true` gives `ValidInput`.** -/
theorem validInput_of {x : Input} (h : validInputB x = true) : ValidInput x := by
  simp only [validInputB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  obtain ⟨⟨⟨⟨hl, hd⟩, hh⟩, has⟩, hn⟩ := h
  refine ⟨hl, hd, fun e he ↦ ⟨(hh e he).1, fun k hk ↦ shaped_of ((hh e he).2 k hk)⟩,
    (asc_pairwise has).imp Nat.ne_of_lt, hn⟩

end

end ProverX64V3Clmul.Runtime.RealRun
