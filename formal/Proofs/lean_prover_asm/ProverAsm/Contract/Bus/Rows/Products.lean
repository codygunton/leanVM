module

public import ProverAsm.Contract.Bus.Rows.Balance
public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Model.Gkr.Products.Rounds
import ProverAsm.Heavy

/-!
# C8.04 and C8.05: `gkr::prove_products_with`
-/

namespace ProverAsm.Contract.Bus.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

abbrev productsCode : List Directive := ProverX64V3Clmul.Bus.GkrProveProductsWith.code

/-- Word `o` of the body's frame, for the call entered at `m0`. -/
def gf (m0 : MachineData) (o : Nat) : BitVec 64 := areaAt m0 3072 o

/-- **What a cut in `prove_products_with` keeps of the call `g` entered at `m0`** (`BodyKept`). The call takes the leaves' blocks and may take the proof's. -/
abbrev ProductsKept [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  BodyKept rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) (g.regions m0) (gf m0 0) (rbpSlots m0) m0 σ' lines own m

/-- **The `QuaternaryLayerState` at `p` holds the layer `t`**, of four children a row: as a table of rows, or as the groups that the vertical fold wrote. It stores a prefix, and ones follow it; it also lists
runs of rows that are ones (`Rep`). Each of its four buffers is held: the rows, the groups, the spare groups and the runs. -/
def LayerHeld (own : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (t : Array E) : Prop :=
  ∃ (vp : BitVec 64) (vcap : Nat) (st : Layer), LayerAt d p vp vcap st ∧ ProverAsm.Model.Gkr.Rep st.rows st.ones st.logicalRows ∧ ProverAsm.Model.Gkr.Sorted st.ones ∧
    ProverAsm.Model.Gkr.fullT st.rows st.logicalRows = t ∧ Held own vp (24 * vcap) ∧
    (∃ q c, VecAt d (off p 24) q st.groups.size ∧ UsizeAt d (off p 24) c ∧ Held own q (1536 * c)) ∧ (∃ q c n, VecAt d (off p 48) q n ∧ UsizeAt d (off p 48) c ∧ n ≤ c ∧ Held own q (1536 * c)) ∧
    ∃ q c, VecAt d (off p 72) q st.ones.length ∧ UsizeAt d (off p 72) c ∧ Held own q (16 * c)

/-- **A row of `prove_products_with`**: from its entry, for each call with what `need` asks, the run comes to `Cut`, or an allocation was refused: of the function or of a function that it calls. Its jobs allocate
nothing. The two roots that the code asserts to be equal are equal (`ProductsCall`). -/
def FromProducts [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) (need : ProductsArgs → Prop)
    (Cut : (k S : Nat) → (σ : RtState) → (T : Nat) → (pool wp : BitVec 64) → (sc : Scratches) → (g : ProductsArgs) → (m0 : MachineData) → MachineState → Prop) : Prop :=
  BusCalls rt S0 Sw tb cell offS → ∀ k, Placed productsCode k → ∀ S σ T pool wp sc g m0, busStack S0 ≤ S + 2464 → rt.budget = S0 → sc.off = offS → need g → ProductsCall rt S σ T pool wp tb cell sc g m0 →
    Eventually (step1 Host.exe) (fun st ↦ Cut k S σ T pool wp sc g m0 st ∨ StageStop (stageOf productsCode k 0 productsCode.length) ⟨m0, Kraken.label! proveProductsLabel⟩ st) ⟨m0, Kraken.label! proveProductsLabel⟩

/-- **C8.04, the rounds of a layer of four children** (`gkr.rs`): from the entry of `prove_products_with` to the head of the loop over the rounds (5159), with `r` rounds of the step `j` done, for each step of two
levels and each round of it. At the head of the round `r` RBX is `r`.

There the prover holds the specification's state (`productsAt g j r`): the transcript after the step's combiner and `r` rounds; the challenges of those rounds, as the `Vec` at 2184; the three layers folded at
them, at 1808, 1912 and 2016 (`LayerHeld`). A layer is in rows or in groups, as the last fold left it. Two forms hold the same layer, and the next round reads either.

The next round's message is computed already and lies in the frame. It is a function of the state, so it is a fact of the proof's invariant and not of this row. So are the point, the three values and the layers below,
which the code reads after the step.

`layer_unique` shows that no other layer fits where the layer is kept in rows. For a layer in groups no such lemma is stated.

The one other end is a refused allocation. The run comes to the head many times: once for each step and round. That it comes here for the first time with `j` and `r` is the end theorem's. -/
def RoundLoopHead [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  ∀ j r, FromProducts rt S0 Sw tb cell offS (fun g ↦ 2 ≤ leftAt g.D j ∧ leftAt g.D j % 2 = 0 ∧ r < g.D - leftAt g.D j) fun k S σ T pool wp sc g m0 st ↦
    st.pc = Host.addrOf (k + 5159) ∧ reg st.data .rbx = BitVec.ofNat 64 r ∧
      ∃ σ' lines own x sp bytes, ProductsKept rt S σ T pool wp tb cell sc g m0 σ' lines own st.data ∧
        transcriptRun (productsAt g j r) g.ps.sponge = some (x, sp, bytes) ∧ TranscriptNow own σ' st.data.dmem (reg m0 .rdx) g.ps sp bytes ∧
        VecHeld own st.data.dmem (gf m0 2184) x.rs ∧
        LayerHeld own st.data.dmem (gf m0 1808) x.fold.t₀ ∧ LayerHeld own st.data.dmem (gf m0 1912) x.fold.t₁ ∧ LayerHeld own st.data.dmem (gf m0 2016) x.fold.t₂

/-- **C8.05, the three trees' proof**: the whole run of `prove_products_with`.

At the return the transcript is the specification's after the whole walk (`productsA`): the roots, and for each layer its rounds and its children. The result holds the point and the three trees' values there.
The caller then has two blocks of this call, the proof's `pv` and the point's `z`: each is in the list once, so they are apart.
An odd depth has one step of one level, and it is the first; each other step has two levels (`leftAt_succ`). The leaves' blocks are taken.

The one other end is a refused allocation. In particular the code's assertion that the push and the pull tree have one root does not fail. The cut is the return, so the run comes to it once. -/
def ProductsReturn [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  FromProducts rt S0 Sw tb cell offS (fun g ↦ 0 < g.D) fun _ S σ T pool wp sc g m0 st ↦
    ∃ σ' pv, ∃ z : TranscriptTier.VecHdr, ∃ point values sp bytes, Back rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ' (pv.block 1 ++ z.block 24) st ∧
      transcriptRun (productsA g.D g.P) g.ps.sponge = some ((point, values), sp, bytes) ∧
      sp.ground = none ∧ TranscriptTier.ProverStateAt σ' st.data.dmem (reg m0 .rdx) sp (g.ps.proof ++ bytes) g.ps.openings { g.ps.heap with proof := pv } ∧
      VecEAt st.data.dmem (reg m0 .rdi) z.ptr point ∧ UsizeAt st.data.dmem (reg m0 .rdi) z.cap.toNat ∧ values.length = 3 ∧ EsAt st.data.dmem (off (reg m0 .rdi) 24) values

end

/-! ## The checks -/

public section

/-- **`prove_products_with` calls no function in whose calls a claim registers a destructor**, so each of its ends is a refused allocation. -/
theorem products_dtors : dtorsOf productsCode 0 productsCode.length = [] := by decide +kernel

/-- The first and the last round that C8.04 speaks of, at an even and at an odd depth: depth 4 has the step `1` with two rounds, depth 5 the steps `1` and `2` with one and three. The step `0` has no round
of four children: its point has no coordinate. -/
example : (List.range 4).map (leftAt 4) = [4, 2, 0, 0] ∧ (List.range 4).map (leftAt 5) = [5, 4, 2, 0] := by decide

/-- The walk's ends: at step `0` all levels are left, and after `⌈D / 2⌉` steps none. -/
example (D : Nat) : leftAt D 0 = D ∧ leftAt D ((D + 1) / 2) = 0 := ⟨rfl, leftAt_eq_zero D |>.2 le_rfl⟩

/-- **Another state does not fit**: the sponge at the call fixes the state, the sponge and the bytes. -/
theorem round_unique {g : ProductsArgs} {j r : Nat} {x x' : RoundState} {sp sp' : Sponge} {b b' : List UInt8} (h : transcriptRun (productsAt g j r) g.ps.sponge = some (x, sp, b))
    (h' : transcriptRun (productsAt g j r) g.ps.sponge = some (x', sp', b')) : x = x' ∧ sp = sp' ∧ b = b' := by
  have := Option.some.inj (h.symm.trans h')
  simp only [Prod.mk.injEq] at this
  exact this

/-- **Another point does not fit** the result. -/
theorem result_unique {own own' : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {pt pt' vs vs' : List E} (h : VecHeld own d p pt ∧ vs.length = 3 ∧ EsAt d (off p 24) vs)
    (h' : VecHeld own' d p pt' ∧ vs'.length = 3 ∧ EsAt d (off p 24) vs') : pt = pt' ∧ vs = vs' :=
  ⟨vecHeld_unique h.1 h'.1, esAt_unique h.2.2 h'.2.2 (h.2.1.trans h'.2.1.symm)⟩

/-- **Another layer does not fit**, where the code keeps the layer in rows: the words at the state give the rows and their number. -/
theorem layer_unique {own own' : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {t t' : Array E} (h : LayerHeld own d p t) (h' : LayerHeld own' d p t') (hg : UsizeAt d (off p 40) 0) : t = t' := by
  obtain ⟨vp, c, st, ⟨h1, -, ⟨q, hq, -⟩, -, h5⟩, -, -, rfl, -⟩ := h
  obtain ⟨vp', c', st', ⟨h1', -, ⟨q', hq', -⟩, -, h5'⟩, -, -, rfl, -⟩ := h'
  have e : off (off p 24) 16 = off p 40 := by simp only [off]; rw [BitVec.add_assoc]; rfl
  obtain ⟨_, -, -, hq, -⟩ := hq
  obtain ⟨_, -, -, hq', -⟩ := hq'
  have g0 : st.groups.size = 0 := ProverAsm.Contract.Layout.usize_unique (e ▸ hq) hg
  have g0' : st'.groups.size = 0 := ProverAsm.Contract.Layout.usize_unique (e ▸ hq') hg
  have r1 : st.rows = st.values := by rw [ProverAsm.Model.Gkr.LayerState.rows, ite_eq_left (by simpa using g0)]
  have r2 : st'.rows = st'.values := by rw [ProverAsm.Model.Gkr.LayerState.rows, ite_eq_left (by simpa using g0')]
  obtain ⟨rfl, hl⟩ := ProverAsm.Contract.Layout.vec_unique h1.1 h1'.1
  rw [r1, r2, ProverAsm.Contract.Layout.usize_unique h5 h5', Array.ext' (esAt_unique h1.2 h1'.2 hl)]


#guard_axioms layer_unique
#guard_axioms result_unique

end

end ProverAsm.Contract.Bus.Rows
