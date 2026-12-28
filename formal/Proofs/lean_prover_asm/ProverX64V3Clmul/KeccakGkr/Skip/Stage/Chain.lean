module

public import ProverX64V3Clmul.KeccakGkr.Skip.Cut
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Embed
public import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Cut
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Embed

/-!
# The staging's walks: cuts, and the embedding's packs as variables (x86-64)

`SkipBlock::run`'s staging (`skip_clmul.rs:116-128`, blocks `b51` to `b89` and the loop backs
`b124` to `b126`) is walked from cut to cut as `run_group` is (`Cut.lean`), in the layout `slay`:
the frame (`RSP`), the box (`R15`, its sums, packs, cofactors, factors and the weights' headers),
the three weight vectors and the task's block (regions at the variables `wbVar c` and `blkVar`,
read-only) and the constants `.LCPI236_1` to `.LCPI236_15`.

A walk of the embedding's body (`b57`) leaves each pack's value as `avx2::embed`'s on loads of the
block: too big to carry. The step `SStep.emb p x s` checks each of the 32 values is `packAt p q`
(`embOk`) and puts the variable `packVar x q s` in its place (`embWords`); the variables are the
packs' values (`EmbV`, by `packAt_eval`). `runStage` runs a list of steps; `stage_ok` takes the
machine through them, the regions where they were, the memory outside them and the read-only
regions kept (`Keeps`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip.Stage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Runtime (WordAt)

@[expose] public section

/-! ## The layout -/

/-- The variables: word `t` of weight vector `c`, the vectors' and the block's addresses, the
packs. The frame's and the box's words are `stackVar` and `boxVar`'s. -/
def wVar (c t : Nat) : Nat := 5000 + 1600 * c + t
def wbVar (c : Nat) : Nat := 9900 + c
def blkVar : Nat := 9903
def packVar (x q s : Nat) : Nat := 20000 + 128 * x + 4 * q + s

/-- Pack `q` of position `x` at slice `s`: `packs[x][q][s]`, at this byte of the box. -/
def packOff (x q s : Nat) : Nat := 16640 + 1024 * x + 32 * q + 8 * s

def lcpiSize (n : Nat) : Nat := (lcpiBytes n).length

/-- **The staging's layout**: the frame, the box (with the weights' headers), the weights, the
block, the constants (region `5 + n` for `.LCPI236_<n>`). -/
def slay : Layout where
  regions := [(.reg .rsp, 6304), (.reg .r15, 30112), (.var (wbVar 0), 12800), (.var (wbVar 1), 12800),
    (.var (wbVar 2), 12800), (.var blkVar, 102400)] ++ lcpiNs.map fun n ↦ (.label (lcpi n), lcpiSize n)
  ro := [2, 3, 4, 5] ++ (List.range 15).map (· + 6)
  aligns := [(0, 32), (1, 32)] ++ (lcpiNs.filter (lcpiSize · = 32)).map fun n ↦ (5 + n, 32)
  cands := (List.range 788).map (fun i ↦ (0, 8 * i, 8)) ++ (List.range 3764).map (fun i ↦ (1, 8 * i, 8)) ++
    (List.range 3).flatMap (fun c ↦ (List.range 1600).map fun t ↦ (2 + c, 8 * t, 8)) ++
    lcpiNs.zipIdx.flatMap fun p ↦ if lcpiSize p.1 = 32 then (List.range 4).map fun t ↦ (6 + p.2, 8 * t, 8)
      else [(6 + p.2, 0, lcpiSize p.1)]

/-! ## The steps -/

/-- A step of the staging: a walk to a cut, or the walk of the embedding's body for position `p`,
its packs at `x` and slice `s`. -/
inductive SStep
  | at
  | emb (p x s : Nat)
  deriving DecidableEq

/-- The packs' words of an embedding, their variables. -/
def embWords (x s : Nat) : List Write :=
  (List.range 32).map fun q ↦ ⟨1, packOff x q s, 8, .var (packVar x q s)⟩

/-- The leaf's packs at `x`, `s` are `avx2::embed`'s of position `p`. -/
def embOk (S : SState) (p x s : Nat) : Bool :=
  let hA := embHalfS (blockLanes p false)
  let hB := embHalfS (blockLanes p true)
  (List.range 32).all fun q ↦ loadSym (S.mem ++ S.known) 1 (packOff x q s) 8 == packH hA hB q

/-- The order of a template's words. -/
def wordLe (a b : Write) : Bool := a.r < b.r || (a.r == b.r && decide (a.off ≤ b.off))

/-- A template with more words, in order. -/
def addWords (T : CutT) (ws : List Write) : CutT := { T with words := (T.words ++ ws).mergeSort wordLe }

/-- **The staging's walks** from template `T` at directive `i`. -/
def runStage (code : List Directive) (jt : List (Nat × Nat)) (cuts : List Nat) :
    CutT → Nat → List SStep → Option (CutT × Nat)
  | T, i, [] => some (T, i)
  | T, i, s :: ss =>
    match run code jt cuts i (slay.S T) with
    | some [lf] =>
      if edgeOk slay lf.S (proj slay lf.S) && leafOk slay lf.S then
        match lf.stop, s with
        | .at j, .at => runStage code jt cuts (proj slay lf.S) j ss
        | .at j, .emb p x sl =>
          if embOk lf.S p x sl then runStage code jt cuts (addWords (proj slay lf.S) (embWords x sl)) j ss
          else none
        | _, _ => none
      else none
    | _ => none

/-- The packs' variables are `avx2::embed`'s on the block. -/
def EmbV (V : Nat → BitVec 64) (block : ℕ → BitVec 64) (ss : List SStep) : Prop :=
  ∀ s ∈ ss, match s with
    | .at => True
    | .emb p x sl => p < 1600 ∧ x < 5 ∧ sl < 4 ∧
      ∀ q < 32, V (packVar x q sl) = (embedR (words block p) q).setWidth 64

/-- The block at its variable's address. -/
def BlockAt (V : Nat → BitVec 64) (block : ℕ → BitVec 64) (m : MachineData) : Prop :=
  ∀ i < 12800, WordAt m.dmem (V blkVar + BitVec.ofNat 64 (8 * i)) 8 (block i).toNat

end

public section

section
variable [Host] {V : Nat → BitVec 64}

/-- The block's region is at its variable. -/
theorem slay_region5 (m : MachineData) : (slay.env m V).regions[5]? = some (V blkVar, 102400) := rfl

/-- The block where the read-only regions are kept. -/
theorem BlockAt.keep {block : ℕ → BitVec 64} {m m' : MachineData} (h : BlockAt V block m)
    (hk : Keeps slay V m m') : BlockAt V block m' := by
  intro i hi
  refine Skip.wordAt_congr (fun y hy ↦ ?_) (h i hi)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hk.2.2.1 5 _ _ (slay_region5 m) (by decide) _ (by omega)

end

section
variable [Host] {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
  {V : Nat → BitVec 64}

/-- **A walk to a cut**, its leaf's state at the machine. -/
theorem walk_leaf (hp : Placed code k) {T : CutT} {i j : Nat} {lf : Leaf}
    (hrun : run code jt cuts i (slay.S T) = some [lf]) (hstop : lf.stop = .at j)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hA : AtCut slay T V st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧
      Match (slay.env st.data V) lf.S st'.data) st := by
  refine walk_then hp hrun hA.1 ⟨show Stop.RetOk _ _ lf.stop by rw [hstop]; trivial, trivial⟩ hpc hA.2
    ⟨fun st' ⟨hm, _, hok⟩ ↦ .done _ ⟨?_, hm⟩, trivial⟩
  rw [hstop] at hok
  exact hok

/-- A template with more words that hold. -/
theorem AtCut.addWords {T : CutT} {m : MachineData} (h : AtCut slay T V m) {ws : List Write}
    (hw : ∀ w ∈ ws, ∀ i < w.n, m.dmem.get? ((slay.env m V).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (slay.env m V)) i)) : AtCut slay (Stage.addWords T ws) V m := by
  refine ⟨h.1, { h.2 with known := fun w hwm i hi ↦ ?_ }⟩
  have hwm' : w ∈ T.words ++ ws := List.mem_mergeSort.mp hwm
  rcases List.mem_append.mp hwm' with hT | hW
  · exact h.word hT hi
  · exact hw w hW i hi

/-- **The embedding's step**: at a leaf whose packs are `packAt`'s, the packs are their variables'. -/
theorem emb_edge {block : ℕ → BitVec 64} {T : CutT} {S : SState} {mA mB : MachineData}
    (hA : AtCut slay T V mA) (hB : BlockAt V block mA) (hm : Match (slay.env mA V) S mB)
    (hedge : edgeOk slay S (proj slay S) = true) {p x sl : Nat} (hok : embOk S p x sl = true)
    (hV : ∀ q < 32, V (packVar x q sl) = (embedR (words block p) q).setWidth 64)
    (hpb : p < 1600) (hx : x < 5) (hsl : sl < 4) :
    AtCut slay (Stage.addWords (proj slay S) (embWords x sl)) V mB := by
  have hP := hA.edge hm hedge
  simp only [edgeOk, Bool.and_eq_true] at hedge
  have hat := Layout.at_eq hm hedge.1.1.1 hedge.1.1.2
  refine Stage.AtCut.addWords hP fun w hw i hi ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
  simp only [List.mem_range] at hq
  simp only at hi ⊢
  have hR : (slay.env mA V).regions[1]? = some (reg mA .r15, 30112) := rfl
  have hbase : (slay.env mB V).base 1 = (slay.env mA V).base 1 := by
    simp only [Env.base, Layout.env_regions, hat]
  have hle : packOff x q sl + 8 ≤ 30112 := by unfold packOff; omega
  have hmK := hm.withKnownMemory
  rw [hbase, Env.base_eq hR, hmK.mem 1 _ 30112 hR (packOff x q sl + i) (by omega),
    memByte_eq_ro hA.1 hR (by omega), ← Match.byteOf_loadSym hmK hA.1 hR hle (by decide) hi]
  congr 2
  have hl := List.all_eq_true.mp hok q (List.mem_range.mpr hq)
  simp only [beq_iff_eq] at hl
  rw [show (Sym.var (packVar x q sl)).eval (slay.env mB V) = V (packVar x q sl) from rfl, hV q hq]
  change (loadSym (S.mem ++ S.known) 1 (packOff x q sl) 8).eval (slay.env mA V) = _
  rw [hl]
  refine packAt_eval hq fun t ht ↦ ?_
  rw [Sym.eval, ProverX64V3Clmul.Pool.load_eq_wordOf,
    show (slay.env mA V).base 5 = V blkVar from Env.base_eq (slay_region5 mA),
    show 64 * p + 8 * t = 8 * (8 * p + t) by ring, show (slay.env mA V).mem0 = mA.dmem from rfl,
    (hB (8 * p + t) (by omega)).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The staging's walks**: from template `T` at directive `i`, the block at its variable, the
machine reaches the last template at its directive, what the staging keeps kept. -/
theorem stage_ok (hp : Placed code k) {block : ℕ → BitVec 64} :
    ∀ (ss : List SStep) (T : CutT) (i : Nat) {Te : CutT} {ie : Nat} (st : MachineState),
      runStage code jt cuts T i ss = some (Te, ie) → EmbV V block ss →
      st.pc = Host.addrOf (k + i) → AtCut slay T V st.data → BlockAt V block st.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + ie) ∧
        AtCut slay Te V st'.data ∧ Keeps slay V st.data st'.data) st
  | [], T, i, Te, ie, st, h, _, hpc, hA, _ => by
    simp only [runStage, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .done _ ⟨hpc, hA, Keeps.refl _⟩
  | s :: ss, T, i, Te, ie, st, h, hE, hpc, hA, hB => by
    unfold runStage at h
    split at h
    · rename_i lf hrun
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hedge, hleaf⟩ := hc
        have hE' : EmbV V block ss := fun s hs ↦ hE s (List.mem_cons_of_mem _ hs)
        -- The rest of the chain from the leaf's machine at `j`.
        have hnext : ∀ (j : Nat) (T' : CutT), lf.stop = .at j →
            runStage code jt cuts T' j ss = some (Te, ie) →
            (∀ mB, Match (slay.env st.data V) lf.S mB → AtCut slay T' V mB) →
            Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + ie) ∧
              AtCut slay Te V st'.data ∧ Keeps slay V st.data st'.data) st := by
          intro j T' hstop hc hT'
          refine (walk_leaf hp hrun hstop hpc hA).bind fun st1 ⟨hpc1, hm1⟩ ↦ ?_
          have hk1 := leaf_keeps hA hm1 hedge hleaf
          exact (stage_ok hp ss T' j st1 hc hE' hpc1 (hT' _ hm1) (hB.keep hk1)).mono
            fun st2 ⟨h1, h2, hk2⟩ ↦ ⟨h1, h2, hk1.trans hk2⟩
        split at h
        · rename_i j hstop
          exact hnext j _ hstop h fun mB hm ↦ hA.edge hm hedge
        · rename_i j p x sl hstop
          split at h
          · rename_i hok
            obtain ⟨hpb, hx, hsl, hV⟩ := hE _ List.mem_cons_self
            exact hnext j _ hstop h fun mB hm ↦ emb_edge hA hB hm hedge hok hV hpb hx hsl
          · cases h
        · cases h
      · cases h
    · cases h

end

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
