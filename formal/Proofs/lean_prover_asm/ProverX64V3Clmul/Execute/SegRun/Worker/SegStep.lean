module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Kit

/-!
# The segment worker (x86-64): the later cuts' edges

The cuts from `Prediction::own` on (`postOwn` to `outW`) share their first sixteen regions
(`segRs`: the entry's, the closures', the page pointers' `Vec`), aliases (`segAl`) and bound. This
module gives an edge between two of them from its checked `Bool` (`edgeL`, `callL`):

- `seg_aliases`, `seg_bounds`: the aliases and the bound at such a cut;
- `seg_next`: a leaf's edge (`At2.next`), the new cut's ghosts from `gOf`;
- `InSeg.leaf`: the segment's facts after a leaf that writes only the frame.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr InRegions Region)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.ExecuteRunClosure0 (code)

@[expose] public section

/-- The later cuts' first sixteen regions: the entry's, the closures', the page pointers' `Vec`. -/
def segRs : List (Nat × Nat) := entryRs ++ envRs ++ [(32, 24)]

/-- The later cuts' aliases: the bounds' window, the page pointers' `Vec`. -/
def segAl : List (Sym × Nat × Int) := [bwinA, bwinA1, (.var 32, 15, 0)]

/-- The later cuts' bound: the cursors' count. -/
def segBd : List (Sym × Nat) := [(nS, 1152921504606846976)]

end

public section

variable {T : Type}

theorem segRs_get10 {B : Cut2} (hrs : B.rs.take 16 = segRs) (g : Nat → BitVec 64) :
    (B.regions g)[10]? = some (g 25, 16) := by
  rw [Cut.regions_get, ← List.getElem?_take_of_lt (show 10 < 16 by decide), hrs]; rfl

theorem segRs_get15 {B : Cut2} (hrs : B.rs.take 16 = segRs) (g : Nat → BitVec 64) :
    (B.regions g)[15]? = some (g 32, 24) := by
  rw [Cut.regions_get, ← List.getElem?_take_of_lt (show 15 < 16 by decide), hrs]; rfl

theorem segRs_take7 {B : Cut2} (hrs : B.rs.take 16 = segRs) : B.rs.take 7 = entryRs := by
  rw [show B.rs.take 7 = (B.rs.take 16).take 7 by rw [List.take_take]; rfl, hrs]; rfl

theorem segRs_take15 {B : Cut2} (hrs : B.rs.take 16 = segRs) : B.rs.take 15 = entryRs ++ envRs := by
  rw [show B.rs.take 15 = (B.rs.take 16).take 15 by rw [List.take_take]; rfl, hrs]; rfl

theorem segRs_take1 {B : Cut2} (hrs : B.rs.take 16 = segRs) :
    B.rs.take 1 = [(17, frameSize + 8)] := by
  rw [show B.rs.take 1 = (B.rs.take 16).take 1 by rw [List.take_take]; rfl, hrs]; rfl

section
variable [Kraken.Labels] {c : Call T}

/-- **The later cuts' aliases hold**: the bounds' window at segment `cc`'s bounds, the page
pointers' `Vec` at its region. -/
theorem seg_aliases {g : Nat → BitVec 64} {cc : Nat} (hg : Ghosts c g cc) {env : Env}
    (h10 : env.regions[10]? = some (g 25, 16)) (h15 : env.regions[15]? = some (g 32, 24))
    (hv : ∀ j, env.vars j = g j) :
    ∀ q ∈ segAl, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [segAl, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact aliases_head hg h10 hv _ (by simp [head])
  · exact aliases_head hg h10 hv _ (by simp [head])
  · show env.vars 32 = env.base 15 + BitVec.ofInt 64 0
    rw [Env.base_eq h15, hv, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **The later cuts' bound**: the cursors' count below `2 ^ 60`. -/
theorem seg_bounds {g : Nat → BitVec 64} (hp : PredG c g) {env : Env}
    (hv : ∀ j, env.vars j = g j) : ∀ q ∈ segBd, (q.1.eval env).toNat < q.2 := by
  intro q hq
  simp only [segBd, List.mem_singleton] at hq
  subst hq
  show (env.vars 39).toNat < _
  rw [hv, hp.n, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hp.nlt (by decide))]
  exact hp.nlt

end

section
variable {c : Call T} [Host] {k : Nat}

/-- **A leaf's edge between two later cuts** of sixteen regions, from its checked `edgeL`: at `B`
with the ghosts `gOf σ`, given the segment's ghosts and the cursors' count there and `B`'s
facts. -/
theorem seg_next {A B : Cut2} {j j' : Nat} {P P' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize c.Out (heap c j) A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)} (hok : edgeL σ A B 16 S lim = true)
    (hrs : B.rs = segRs) (hal : B.aliases = segAl) (hbd : B.bounds = segBd) {cc : Nat}
    (hg : Ghosts c (gOf σ (A.envAt k g st.data)) cc) (hp : PredG c (gOf σ (A.envAt k g st.data)))
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize c.Out (heap c j') B P' (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edgeL, Bool.and_eq_true] at hok
  have hrs16 : B.rs.take 16 = segRs := by rw [hrs]; rfl
  exact hA.next hm hpc hok.1 (fresh2_none (by rw [hrs]; decide))
    (by rw [hal]; exact seg_aliases hg (segRs_get10 hrs16 _) (segRs_get15 hrs16 _) fun _ ↦ rfl)
    (by rw [hbd]; exact seg_bounds hp fun _ ↦ rfl)
    (covered_cov (fun _ _ ↦ rfl) hok.2 fun _ h ↦ h) hP

end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
