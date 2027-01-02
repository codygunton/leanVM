module

public import ProverX64V3Clmul.KeccakGkr.Skip.Cut
public import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Embed
public import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Cut
public meta import ProverX64V3Clmul.KeccakGkr.Skip.Stage.Embed

/-!
# The staging's layout, and a walk to a cut (x86-64)

`SkipBlock::run`'s staging (`skip_clmul.rs:116-128`, blocks `b51` to `b89` and the loop backs `b124` to `b126`) is walked from cut to cut in the layout `slay`: the frame (`RSP`), the box (`R15`, its sums, packs, cofactors, factors and the weights' headers),
the three weight vectors and the task's block (regions at the variables `wbVar c` and `blkVar`, read-only) and the constants `.LCPI236_1` to `.LCPI236_15`.

The packs of an embedding are the variables `packVar x q s` (`embWords`). `walk_leaf` takes the machine through one walk; `Walk.lean` carries what a walk does not read.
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

/-- The packs' words of an embedding, their variables. -/
def embWords (x s : Nat) : List Write :=
  (List.range 32).map fun q ↦ ⟨1, packOff x q s, 8, .var (packVar x q s)⟩

/-- The order of a template's words. -/
def wordLe (a b : Write) : Bool := a.r < b.r || (a.r == b.r && decide (a.off ≤ b.off))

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
variable [Host] {C : Conf} {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
  {V : Nat → BitVec 64}

/-- **A walk to a cut**, its leaf's state at the machine. -/
theorem walk_leaf (hp : Placed code k) {T : CutT} {i j : Nat} {lf : Leaf}
    (hrun : run code jt cuts i (slay.S T) = some [lf]) (hstop : lf.stop = .at j)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + i)) (hA : AtCut slay T V st.data) (hC : RgIn C.Rd C.Wr slay V st.data) :
    Eventually C.tr (fun st' ↦ st'.pc = Host.addrOf (k + j) ∧
      Match (slay.env st.data V) lf.S st'.data) st := by
  refine walk_thenC hp hrun hA.1 ⟨show Stop.RetOk _ _ lf.stop by rw [hstop]; trivial, trivial⟩ hC hpc hA.2
    ⟨fun st' ⟨hm, _, hok⟩ ↦ .done _ ⟨?_, hm⟩, trivial⟩
  rw [hstop] at hok
  exact hok

end

end

end ProverX64V3Clmul.KeccakGkr.Skip.Stage
