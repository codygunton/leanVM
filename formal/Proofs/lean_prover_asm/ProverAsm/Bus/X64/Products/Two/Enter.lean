module

public import ProverAsm.Bus.X64.Products.Frame
public import ProverAsm.Runtime.X64.ReserveFs
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Runtime.StopIn
import ProverAsm.Bus.X64.Products.Two.Levels
import all ProverAsm.Bus.X64.Products.Two.Levels
import ProverAsm.Bus.X64.Products.Two.Made
import all ProverAsm.Bus.X64.Products.Two.Made
import ProverAsm.Bus.X64.Products.Two.Model
import all ProverAsm.Bus.X64.Products.Two.Model
import ProverAsm.Bus.X64.Products.Two.OneRuns
import all ProverAsm.Bus.X64.Products.Two.OneRuns
import ProverAsm.Bus.X64.Products.Two.Runs
import all ProverAsm.Bus.X64.Products.Two.Runs
import ProverAsm.Bus.X64.Products.Two.Room
import all ProverAsm.Bus.X64.Products.Two.Room
import ProverAsm.Bus.X64.Products.Two.ChalCuts
import all ProverAsm.Bus.X64.Products.Two.ChalCuts
import ProverAsm.Bus.X64.Products.Two.Take
import all ProverAsm.Bus.X64.Products.Two.Take
import ProverAsm.Bus.X64.Products.Two.Pad
import all ProverAsm.Bus.X64.Products.Two.Pad
import ProverAsm.Bus.X64.Products.One.Walks
import all ProverAsm.Bus.X64.Products.One.Walks
import ProverAsm.Bus.X64.Products.One.Proof
import all ProverAsm.Bus.X64.Products.One.Proof
import ProverAsm.Bus.X64.Products.Kit.Path
import ProverAsm.Bus.X64.Products.Kit.PathWant
import ProverAsm.Bus.X64.Products.Kit.Entry
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Bus.X64.Products.Round.Model
import all ProverAsm.Bus.X64.Products.Round.Model
import ProverAsm.Bus.X64.Products.Begin.Copy
import all ProverAsm.Bus.X64.Products.Begin.Copy
import ProverAsm.Bus.X64.Products.Begin.Entry
import all ProverAsm.Bus.X64.Products.Begin.Entry
import ProverAsm.Bus.X64.Products.Roots.Proof
import all ProverAsm.Bus.X64.Products.Roots.Proof
import ProverAsm.Model.Gkr.Products.Walk
import ProverAsm.Model.Gkr.Products.Levels
import ProverAsm.Model.Gkr.Products.Build
import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Transcript.X64Tier.Common
import Mathlib.Tactic.Abel
import ProverAsm.Heavy

/-!
# A step of two levels: from its head to the rounds (1457 to 2689 or 2773)

- `start_run`: the specification's state at the start of the step's rounds.
- `tree_state`: a tree's first state from what the code wrote.
- `Opened`: the place 2773, where the next round's messages are not computed yet. `enter`: the step's head to there, or to the children where the step is from the root.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages
open ProverAsm.Statement.TranscriptTier (DuplexSpec duplexStack rcSize RcAt VecHdr)
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Statement.RawVec (coreReserveSym)
open ProverX64V3Clmul.Runtime (AllocAbort ReserveStopFew)
open ProverAsm.Model.Gkr (coarsen LayerState LevelRep treeLevel tbl)
open ProverAsm.Bus.X64.Products.Roots
open ProverAsm.Bus.X64.Products.One (oneL atDraw atPar wDraw)
open ProverAsm.Bus.X64.Products.Begin (ofNat_word)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (jumpTargets)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

/-- **The specification's state at the start of the rounds**: the step's combiner is drawn, and no round is done. -/
theorem start_run {g : ProductsArgs} {j : Nat} {s : GkrState} {sp0 sp1 sp2 : Sponge} {bytes : List UInt8} {c : E} (h : transcriptRun (gkrAt (layersOf g 0) (layersOf g 1) (layersOf g 2) g.D j) sp0 = some (s, sp1, bytes)) (hc : sampled sp1 = (c, sp2)) :
    transcriptRun (productsAt g j 0) sp0 =
      some (⟨s, c, [], ⟨(layersOf g 0).getD (leftAt g.D (j + 1)) #[], (layersOf g 1).getD (leftAt g.D (j + 1)) #[], (layersOf g 2).getD (leftAt g.D (j + 1)) #[], s.point⟩⟩, sp2, bytes) := by
  rw [productsAt, gkrRoundsAt, transcriptRun_bind, h, Option.bind_some, stepRounds, transcriptRun_bind, Round.run_sample, hc]
  simp [sumcheckBy, transcriptRun]

/-- The buffers of a tree's first state: its scalars in `V`, its runs in `U`, and no group. -/
def firstBufs (V U : Buf) : TreeBufs := { vp := V.ptr, vcap := V.cap, gp := 64, gcap := 0, sp := 64, scap := 0, op := U.ptr, ocap := U.cap }

/-- A tree's first state. -/
def firstLayer (xs : List E) (rows : Nat) (ones : List (Nat × Nat)) : Layer := { (LayerState.new xs.toArray rows : Layer) with ones := ones }

theorem first_blocks {V U : Buf} : (firstBufs V U).blocks = V.block 24 ++ U.block 16 := by
  unfold TreeBufs.blocks LayerBufs.blocks firstBufs Buf.block
  by_cases h : V.cap = 0 <;> simp [h, Nat.pos_of_ne_zero]

/-- **A tree's first state is in place.** -/
theorem tree_state {g : ProductsArgs} {m0 m : MachineData} {t : Fin 3} {n : Nat} {V U : Buf} {xs : List E} (h2 : 2 ≤ n) (hn : n ≤ g.D) (hl : LeavesOf (g.P t) g.D (g.leaves t)) (hr : ∀ r ∈ (g.leaves t).ones, r.2 ≤ 2 ^ g.D)
    (y : StoresLevel xs ((layersOf g t).getD (n - 2) #[])) (hw : ∀ i < 13, ¬ (9 ≤ i ∧ i < 12) → FW m0 m (1808 + 104 * t.val + 8 * i) ((madeN V (xs.length + pad xs.length) (2 ^ (g.D - n))).getD i 0))
    (he : EsAt m.dmem V.ptr (xs ++ List.replicate (pad xs.length) 1)) (M : xs.length + pad xs.length ≤ V.cap ∧ V.cap < 2 ^ 59 ∧ V.ptr ≠ 0 ∧ V.ptr.toNat % 8 = 0) (hU : U.cap < 2 ^ 63) (Q : Ran m0 t.val n (g.leaves t).ones U m) :
    TreeStateAt m.dmem (gf m0 (1808 + 104 * t.val)) (firstBufs V U) (firstLayer xs (2 ^ (g.D - n)) (coarsen (g.leaves t).ones n)) ((layersOf g t).getD (n - 2) #[]) (g.D - n) := by
  obtain ⟨m1, m2, m3, m4⟩ := M
  obtain ⟨hsz, -, -, -, hp, ho⟩ := hl
  have u : ∀ i < 13, ¬ (9 ≤ i ∧ i < 12) → UsizeAt m.dmem (off (gf m0 (1808 + 104 * t.val)) (8 * i)) ((madeN V (xs.length + pad xs.length) (2 ^ (g.D - n))).getD i 0) := fun i hi hx ↦ usize_fw (hw i hi hx)
  have u0 : UsizeAt m.dmem (gf m0 (1808 + 104 * t.val)) V.cap := by have := u 0 (by decide) (by decide); rwa [off, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at this
  have uc : UsizeAt m.dmem (off (gf m0 (1808 + 104 * t.val)) 72) U.cap := usize_fw (by have := Q.cap; rwa [show 1880 + 104 * t.val = 1808 + 104 * t.val + 72 by omega] at this)
  have up : UsizeAt m.dmem (off (gf m0 (1808 + 104 * t.val)) 80) U.ptr.toNat := usize_fw (by have := Q.ptr; rwa [show 1888 + 104 * t.val = 1808 + 104 * t.val + 80 by omega] at this)
  have ul : UsizeAt m.dmem (off (gf m0 (1808 + 104 * t.val)) 88) (coarsen (g.leaves t).ones n).length := usize_fw (by have := Q.len; rwa [show 1896 + 104 * t.val = 1808 + 104 * t.val + 88 by omega] at this)
  have oo : ∀ a b, off (off (gf m0 (1808 + 104 * t.val)) a) b = off (gf m0 (1808 + 104 * t.val)) (a + b) := fun a b ↦ by simp only [off, BitVec.add_assoc, BitVec.ofNat_add]
  have hv : (firstLayer xs (2 ^ (g.D - n)) (coarsen (g.leaves t).ones n)).values.toList = xs ++ List.replicate (pad xs.length) 1 := by
    show (xs.toArray ++ Array.replicate (4 * ((max xs.toArray.size 1 + 3) / 4) - xs.toArray.size) 1).toList = _
    rw [Array.toList_append, Array.toList_replicate]
    rfl
  have hT : (layersOf g t).getD (n - 2) #[] = treeLevel (g.P t) (n - 2) := ProverAsm.Model.Gkr.getD_treeLayers _ _ _ (by omega)
  have sT : (treeLevel (g.P t) (n - 2)).size = 4 * 2 ^ (g.D - n) := by
    rw [ProverAsm.Model.Gkr.size_treeLevel_pow hsz (by omega), show g.D - (n - 2) = 2 + (g.D - n) by omega, Nat.pow_add]
  have rep : LevelRep xs.toArray (treeLevel (g.P t) (n - 2)) := by
    rw [hT] at y
    refine ⟨y.1, y.2.1, fun i hi ↦ (y.2.2 i hi).trans ?_⟩
    rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  have ov := ProverAsm.Model.Gkr.onesValid_level (P := g.P t) (ones := (g.leaves t).ones) (fun r hr ↦ (ho r hr).2) (n - 2)
  rw [Nat.sub_add_cancel h2] at ov
  have so := ProverAsm.Model.Gkr.sorted_coarsen (ones := (g.leaves t).ones) ⟨hp, fun r hr ↦ (ho r hr).1⟩ n
  have l0 := y.1
  rw [hT]
  refine ⟨⟨⟨⟨V.cap, u0, u 1 (by decide) (by decide), ?_, ?_, by omega, m3, m4⟩, ?_⟩, u0, ⟨64, ⟨0, u 3 (by decide) (by decide), by rw [oo]; exact u 4 (by decide) (by decide), by rw [oo]; exact u 5 (by decide) (by decide), Nat.zero_le _, by decide, by decide, by decide⟩, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩,
      ⟨U.ptr, ⟨U.cap, uc, by rw [oo]; exact up, by rw [oo]; exact ul, Q.vec.le, hU, Q.vec.ne, Q.vec.aligned⟩, Q.vec.ranges⟩, u 12 (by decide) (by decide)⟩,
    ⟨u0, u 1 (by decide) (by decide), u 3 (by decide) (by decide), u 4 (by decide) (by decide), u 6 (by decide) (by decide), u 7 (by decide) (by decide), up⟩, ⟨uc, Q.vec.le⟩, ⟨Nat.le_refl 0, (by decide : 1536 * 0 < 2 ^ 63), (by decide : (64 : BitVec 64) ≠ 0), (by decide : (64 : BitVec 64).toNat % 64 = 0)⟩,
    ⟨0, u 8 (by decide) (by decide), Nat.le_refl 0, (by decide : 1536 * 0 < 2 ^ 63), (by decide : (64 : BitVec 64) ≠ 0), (by decide : (64 : BitVec 64).toNat % 64 = 0)⟩, ProverAsm.Model.Gkr.treeOk_new rep sT ov so, fun i hi ↦ absurd hi (Nat.not_lt_zero _), ?_, fun r hr' ↦ ?_⟩
  · have e : (firstLayer xs (2 ^ (g.D - n)) (coarsen (g.leaves t).ones n)).values.toList.length = xs.length + pad xs.length := by rw [hv, List.length_append, List.length_replicate]
    rw [e]; exact u 2 (by decide) (by decide)
  · rw [hv, List.length_append, List.length_replicate]; exact m1
  · rw [hv]; exact he
  · show 4 ≤ (firstLayer xs (2 ^ (g.D - n)) (coarsen (g.leaves t).ones n)).values.size
    rw [← Array.length_toList, hv, List.length_append, List.length_replicate, (pad_le l0).2]
    omega
  · obtain ⟨-, q, hq, -, h4⟩ := ProverAsm.Model.Gkr.mem_coarsen hr'
    have h5 := hr q hq
    have h6 : 2 ^ g.D = 2 ^ (g.D - n) * 2 ^ n := by rw [← Nat.pow_add]; exact congrArg _ (by omega)
    have h7 : r.2 * 2 ^ n ≤ 2 ^ (g.D - n) * 2 ^ n := by rw [← h6]; exact h4.trans h5
    exact Nat.le_of_mul_le_mul_right h7 (Nat.two_pow_pos n)

theorem left_le (D : Nat) : ∀ j, leftAt D j ≤ D
  | 0 => le_rfl
  | j + 1 => (Nat.sub_le _ _).trans (left_le D j)

theorem even_ok : walkOk productsCode jumpTargets [2039, 8932] atPar wEven = true ∧ stays [] wEven = true := by decide +kernel

theorem even_eval : ∀ n < 60, n % 2 = 0 → CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true := by decide +kernel

/-- The ranges that the code from 1476 to 2689 writes. -/
def enterL : List (Nat × Nat) := levelsL ++ runsL ++ roomL

theorem enterL_ok : within levelsL enterL = true ∧ within runsL enterL = true ∧ within roomL enterL = true ∧ within [(2816, 2840)] ((2816, 2840) :: enterL) = true ∧ within enterL ((2816, 2840) :: enterL) = true := by decide

theorem made_stays : ∀ t < 3, ∀ i < 13, ¬ (9 ≤ i ∧ i < 12) → clear runsL (1808 + 104 * t + 8 * i) 8 = true ∧ clear roomL (1808 + 104 * t + 8 * i) 8 = true := by decide

theorem ran_stays : ∀ t < 3, ranOff roomL t = true := by decide

section
variable [Host]

/-- **The place 2773**: a step of two levels that is not from the root has its state, no round is done, and the first round's messages are not computed yet. -/
public structure OpenHead (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (j : Nat) (x : RoundState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs) (st : Fin 3 → Layer) (m : MachineData) : Prop where
  step : InStep rt S σ T pool wp tb cell sc g m0 j 0 x sp bytes σ' lines B P R L st m
  lt : leftAt g.D j < g.D
  rounds : FW m0 m 2288 (g.D - leftAt g.D j) ∧ FW m0 m 2880 (g.D - leftAt g.D j)
  combiner : EsAt m.dmem (gf m0 2816) [x.c]
  rows : ∀ t, (st t).groups = #[] ∧ 4 ≤ (st t).values.size

@[inherit_doc OpenHead] public abbrev Opened (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (j : Nat) (m : MachineData) : Prop :=
  ∃ x sp bytes σ' lines B P R L st, OpenHead rt S σ T pool wp tb cell sc g m0 j x sp bytes σ' lines B P R L st m

set_option maxHeartbeats 2000000 in
/-- **A step of two levels from its head to the start of its rounds**: to 2773, or to the children (2689) where the step is from the root and has no round. -/
public theorem enter {rt : Runtime} {S Sr : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} (hC : ProductsCall rt S σ T pool wp tb cell sc g m0)
    (hp : Placed productsCode k) (hD : DuplexSpec) (hDS : duplexStack + 3184 ≤ S) (hres : ReserveStopFew AllocAbort (· < 2 ^ 57) coreReserveSym 24 8 rt Sr) (hcpy : MemcpySpec rt Sr) (hmal : MallocSpec rt Sr) (hre : ReallocSpec rt Sr)
    (hre' : RustReallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) (j : Nat) (hj : leftAt g.D j % 2 = 0) :
    Part k 1457 (Step rt S σ T pool wp tb cell sc g m0 j)
      fun st ↦ if leftAt g.D j = g.D then At k 2689 (Child rt S σ T pool wp tb cell sc g m0 j) st else At k 2773 (Opened rt S σ T pool wp tb cell sc g m0 j) st := by
  rintro m ⟨s, sp, bytes, σ1, lines, B, PB, h⟩
  have w := h.walking
  have H := home_of hC (by omega)
  have hD56 := hC.small
  obtain ⟨n, hn⟩ : ∃ n, leftAt g.D j = n := ⟨_, rfl⟩
  have hle : n ≤ g.D := hn ▸ left_le g.D j
  have h2 : 2 ≤ n := by have := h.more; omega
  have hnext : leftAt g.D (j + 1) = n - 2 := by rw [leftAt, hn, stepHeight, ite_eq_right (by omega)]
  have hps := hC.pre.2.2.2.2.2.2.2.2.1
  have hrc := hps.2.2
  have hT := hC.pre.2.2.2.2.2.2.2.2.2.1.1
  have hlf := fun t ↦ (hC.pre.2.2.2.2.2.1 t).2
  have hsz := fun t ↦ (hlf t).1
  have hlv := ProverAsm.Transcript.X64Tier.ProverStateAt.live hps.1
  have hop : ∀ b ∈ openBlocks g.ps.heap, b ∈ σ.live := fun b hb ↦ hlv b (by unfold TranscriptTier.PsHeap.blocks; rw [List.append_assoc]; exact List.mem_append_right _ hb)
  have Rr := ro_of hC ⟨hC.constants.1, hC.constants.2.1⟩
  have Rc : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 [(TranscriptTier.rcAddr, TranscriptTier.rcSize)] := Rr.sub fun r hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have hone : (oneL, wordsLE [1, 0, 0]) ∈ productsRodata := by decide +kernel
  have Ro : RoAt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) m0 (tableRegions [(oneL, wordsLE [1, 0, 0])]) := Rr.sub fun r hr ↦ List.mem_append_right _ (by
    rw [List.mem_singleton.mp hr]; exact List.mem_map.mpr ⟨_, hone, rfl⟩)
  have hT1 : TablesAt m0 S [(oneL, wordsLE [1, 0, 0])] := fun t ht ↦ by rw [List.mem_singleton.mp ht]; exact hT _ hone
  have hpow : 2 ^ g.D ≤ 2 ^ 56 := Nat.pow_le_pow_right (by decide) hD56
  have hruns := hC.runs
  have hsm : ∀ t, ∀ r ∈ (g.leaves t).ones, r.1 < 2 ^ 62 ∧ r.2 < 2 ^ 63 := fun t r hr ↦ by
    have h1 := hruns t r hr
    have h2 := ((hlf t).2.2.2.2.2 r hr).1
    omega
  have hfew : ∀ t, (g.leaves t).ones.length ≤ 2 ^ 56 := fun t ↦ by
    have := runs_few (N := 2 ^ g.D) (m := 0) (hlf t).2.2.2.2.1 (fun r hr ↦ ⟨Nat.zero_le _, ((hlf t).2.2.2.2.2 r hr).1, hruns t r hr⟩) (Nat.zero_le _)
    omega
  let hold := B.runBlocks g ++ PB.block 24
  have hk : KeptAt rt S σ T pool wp tb cell sc (depth m0) (taken g) (g.regions m0) m0 σ1 lines (treesOf B g ++ B.proof.block 1 ++ PB.block 24) m := (kept_body H).mp w.kept
  have P0 : Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps ((2816, 2840) :: enterL) (treesOf B g ++ PB.block 24) m lines (depth m0) (treesOf B g) (PB.block 24) σ1 B.proof sp bytes m :=
    Path.start hk w.transcript fun _ h ↦ h
  have base1 : ∀ {d : MachineData}, (Sym.ptr 1 0).eval (atDraw.envAt k (ghosts m0 [reg m0 .rdx]) d) = reg m0 .rdx := fun {d} ↦ by
    show Env.base _ 1 + BitVec.ofInt 64 0 = _
    rw [base_at (A := atDraw) (i := 0) (r := (reg m0 .rdx, 8)) rfl rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  -- the combiner
  refine P0.draw (st := ⟨m, Host.addrOf (k + 1457)⟩) H (psIn g m0) hD hDS Rc hrc hp (xs := []) (ws := [fw 64 (.ptr 1 0)]) (vs := []) (o := 2816) (by decide) wDraw (keep := [.rbx, .r12, .r14]) (by decide +kernel) enterL_ok.2.2.2.1 rfl
    (fun _ h ↦ by cases h) (fun w' hw' ↦ by rw [List.mem_singleton.mp hw']; exact frame_in H (A := atDraw) rfl (.of w.fixed.ps (congrArg BitVec.toNat base1))) (Reaches.refl _) fun st1 hpc1 P1 c1 f1 r1 hs1 ↦ ?_
  have trees1 : ∀ u : Fin 3, TreeAt g m0 B (2624 + 24 * u.val) n u st1.data := fun u ↦ (hn ▸ w.trees u).keep (by
      have := (f1.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
      rwa [off, ← gf_add] at this) P1.own fun x hx ↦ List.mem_append_left _ (tree_mem u x hx)
  have h14 : reg st1.data .r14 = BitVec.ofNat 64 n := (r1 .r14 (.tail _ (.tail _ (.head _)))).trans (hn ▸ h.r14)
  have Q1 : Path rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 (reg m0 .rdx) g.ps enterL hold st1.data lines (depth m0) (treesOf B g) (PB.block 24) σ1 B.proof (sampled sp).2 bytes st1.data :=
    Path.start P1.kept P1.tr fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  -- the parity
  have hrs : atPar.regions (ghosts m0 [0, 0, 0, 0, 0, BitVec.ofNat 64 n, 0, BitVec.ofNat 64 (g.D + 1)]) = frameReg m0 :: [] := rfl
  refine Q1.want H (psIn g m0) hp (c := (0, 0)) even_ok.1 (stay_in even_ok.2 rfl) hrs (fun _ h ↦ by cases h) .nil hpc1 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    (.inl rfl) (fun w hw p hp' ↦ ?_) hs1 ⟨fun st2 G2 hs2 hlv2 ↦ ?_, fun st2 G2 _ _ ↦ ?_, trivial⟩
  · simp only [atPar, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    exacts [(P1.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, h14]
  · rw [List.mem_singleton.mp hw']; exact frame_in H hrs (.ofNat (at_words (o := 2624) (trees1 0).outer).2.2)
  · simp only [wEven, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> cases hp'
  swap
  · have h1 : CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false := G2.conds.1
    rw [even_eval n (by omega) (by omega)] at h1
    cases h1
  obtain ⟨Q2, q2⟩ := hlv2 rfl
  obtain ⟨-, f2, -, r2, -, -⟩ := G2.live rfl
  have o2 : OwnSame (treesOf B g) st1.data.dmem st2.data.dmem := fun b hb q hq ↦ q2 q (P1.kept.own_stk H (List.mem_append_left _ (List.mem_append_left _ hb)) hq) fun h ↦ absurd rfl h
  have trees2 : ∀ u : Fin 3, TreeAt g m0 B (2624 + 24 * u.val) n u st2.data := fun u ↦ (trees1 u).keep (by
      have := (f2.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
      rwa [off, ← gf_add] at this) o2 (tree_mem u)
  have f12 : FrSame m0 [(2816, 2840)] m.dmem st2.data.dmem := f1.into f2 rfl
  have hpl := h.pointLen
  have hpc2 := h.pointCap
  have hpp := h.pointPtr
  rw [hn] at hpl
  -- the trees' states
  refine levels H hp Ro hT1 hres hcpy hSr hop (a := PB.ptr.toNat) (b := s.point.length) (c := PB.cap) h2 hle hD56 (by omega) hsz Q2 enterL_ok.1 (fun b hb ↦ List.mem_append.mp hb) trees2 (f12.word (by decide) (by decide) w.fixed.depth)
    ((r2.1.trans (r1 .rbx (.head _))).trans hpl.2) (by omega) r2.2.1 (f12.word (by decide) (by decide) hpc2.1) (f12.word (by decide) (by decide) hpp.1) (G2.stop _ rfl) hs2 (R := fun st ↦ _ ∨ ProductsRefused k _ st) (fun _ h ↦ .inr h)
    fun st3 σ3 V xs hpc3 Q3 y M3 trees3 r14 a488 a496 a504 a2584 a2288 a128 hs3 ↦ ?_
  have P1h := P1.less (hold' := hold) fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
  have Q13 := Path.join P1h Q3 (fun _ h ↦ h) enterL_ok.2.2.2.2
  have fx3 := w.fixed.keep Q13.frame (by decide) Q13.own fun x hx ↦ List.mem_append_left _ hx
  have en3 := w.ends.keep Q13.frame (by decide)
  have E3 : ∀ t, Pre g m0 B t st3.data := fun t ↦ match t with
    | 0 => ⟨en3.runBytes 0, fx3.runPtr 0, en3.runEnd 0, (M3 0).hdr 9 (by decide)⟩
    | 1 => ⟨en3.runBytes 1, fx3.runPtr 1, en3.runEnd 1, (M3 1).hdr 9 (by decide)⟩
    | 2 => ⟨en3.runBytes 2, fx3.runPtr 2, en3.runEnd 2, (M3 2).hdr 9 (by decide)⟩
  -- their runs of ones
  refine all_runs H hp hmal hre hre' hSr hop (B := B) (n := n) (by omega) (by omega) (fun x hx ↦ List.mem_append_left _ hx) (fun t ↦ (fx3.runs t).2.2) hsm hfew Q3 enterL_ok.2.1 (Q3.r13.trans (P1.r13.trans w.r13)) E3 r14 a128 hpc3 hs3
    (fun _ h ↦ .inr h) fun st4 σ4 U hpc4 Q4 o4 f4 R4 r14' hs4 ↦ ?_
  -- the room for the challenges
  refine room H hp hmal hSr hop (n := n) (r := g.D - n) (by omega) hD56 (by omega) Q4 enterL_ok.2.2.1 r14' (f4.word (by decide) (by decide) a2288) (f4.word (by decide) (by decide) en3.rounds) (f4.word (by decide) (by decide) fx3.depth) hpc4 hs4
    (fun _ h ↦ .inr h) fun st5 σ5 RB hpc5 Q5 o5 f5 hR hRc hs5 ↦ ?_
  have PF := Path.join P1h Q5 (fun _ h ↦ h) enterL_ok.2.2.2.2
  have fx := w.fixed.keep PF.frame (by decide) PF.own fun x hx ↦ List.mem_append_left _ hx
  have en := w.ends.keep PF.frame (by decide)
  have kw : ∀ {o v : Nat}, clear runsL o 8 = true → clear roomL o 8 = true → o + 8 ≤ 3072 → FW m0 st3.data o v → FW m0 st5.data o v := fun c1 c2 ho h ↦ f5.word c2 ho (f4.word c1 ho h)
  let TA := takeAll B (n - 2)
  have trees5 : ∀ u : Fin 3, TreeAt g m0 TA (2624 + 24 * u.val) (n - 2) u st5.data := fun u ↦ by
    have a4 := (f4.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
    have a5 := (f5.ag (o := 2624) (n := 72) (by decide) (by decide)).part (o := 24 * u.val) (k := 24) (by omega)
    rw [off, ← gf_add] at a4 a5
    exact ((trees3 u).keep a4 o4 fun x hx ↦ List.mem_append_left _ (tree_mem u x hx)).keep a5 o5 fun x hx ↦ List.mem_append_left _ (tree_mem u x hx)
  have mV : ∀ t : Fin 3, ∀ x ∈ (V t).block 24, x ∈ (V 2).block 24 ++ ((V 1).block 24 ++ ((V 0).block 24 ++ PB.block 24)) := fun t x hx ↦ match t, hx with
    | 0, hx => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))
    | 1, hx => List.mem_append_right _ (List.mem_append_left _ hx)
    | 2, hx => List.mem_append_left _ hx
  have mU : ∀ t : Fin 3, ∀ x ∈ (U t).block 16, x ∈ (U 2).block 16 ++ ((U 1).block 16 ++ ((U 0).block 16 ++ ((V 2).block 24 ++ ((V 1).block 24 ++ ((V 0).block 24 ++ PB.block 24))))) := fun t x hx ↦ match t, hx with
    | 0, hx => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hx))
    | 1, hx => List.mem_append_right _ (List.mem_append_left _ hx)
    | 2, hx => List.mem_append_left _ hx
  have layers : ∀ t : Fin 3, TreeStateAt st5.data.dmem (gf m0 (1808 + 104 * t.val)) (firstBufs (V t) (U t)) (firstLayer (xs t) (2 ^ (g.D - n)) (coarsen (g.leaves t).ones n)) ((layersOf g t).getD (n - 2) #[]) (g.D - n) := fun t ↦ by
    have M := M3 t
    have ht := t.isLt
    have hl : (xs t ++ List.replicate (pad (xs t).length) 1).length ≤ (V t).cap := by rw [List.length_append, List.length_replicate]; exact M.le
    refine tree_state h2 hle (hlf t) (hruns t) (y t) (fun i hi hx ↦ ?_) (Ag.es (Ag.es M.es (Buf.ag o4 (fun x hx ↦ List.mem_append_right _ (mV t x hx)) hl)) (Buf.ag o5 (fun x hx ↦ List.mem_append_right _ ?_) hl)) ⟨M.le, M.small, M.ne, M.aligned⟩ ?_
      ((R4 t).keep ht (ran_stays t.val ht) f5 o5 fun x hx ↦ List.mem_append_right _ (mU t x hx))
    · obtain ⟨c1, c2⟩ := made_stays t.val ht i hi hx
      exact kw c1 c2 (by omega) (M.hdr i hi)
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (mV t x hx)))
    · by_cases h0 : (U t).cap = 0
      · rw [h0]; decide
      · have := (own_live Q4.kept (b := ((U t).ptr, 16 * (U t).cap)) (List.mem_append_right _ (mU t _ (by rw [Buf.block, ite_eq_right h0]; exact List.mem_singleton_self _)))).2.2.2.1
        simp only at this; omega
  have hst := start_run h.state (Prod.mk.eta (p := sampled sp)).symm
  have cmb : EsAt st5.data.dmem (gf m0 2816) [(sampled sp).1] := Ag.es c1 (Q5.frame.ag (n := 24 * 1) (by decide) (by decide))
  have r2880 := PF.frame.word (by decide) (by decide) h.rounds
  have perm : ((setProof TA B.proof).blocks g ++ (PB.block 24 ++ RB.block 24 ++ (List.finRange 3).flatMap fun t ↦ (firstBufs (V t) (U t)).blocks)).Perm
      (treesOf TA g ++ B.proof.block 1 ++ (RB.block 24 ++ ((U 2).block 16 ++ ((U 1).block 16 ++ ((U 0).block 16 ++ ((V 2).block 24 ++ ((V 1).block 24 ++ ((V 0).block 24 ++ PB.block 24)))))))) := by
    refine List.Perm.append_left _ ?_
    have e : (List.finRange 3).flatMap (fun t ↦ (firstBufs (V t) (U t)).blocks) = ((V 0).block 24 ++ (U 0).block 16) ++ (((V 1).block 24 ++ (U 1).block 16) ++ (((V 2).block 24 ++ (U 2).block 16) ++ [])) := by
      simp only [first_blocks]; rfl
    rw [e, ← Multiset.coe_eq_coe]
    simp only [← Multiset.coe_add, Multiset.coe_nil]
    abel
  have bw : Between rt S σ T pool wp tb cell sc g m0 (n - 2) (PB.block 24 ++ RB.block 24 ++ (List.finRange 3).flatMap fun t ↦ (firstBufs (V t) (U t)).blocks) (sampled sp).2 bytes σ5 lines (setProof TA B.proof) st5.data :=
    ⟨(kept_body H).mpr (PF.kept.perm perm), PF.rbp.trans w.rbp, ⟨fx.ps, fx.inTask, fx.depth, fx.result, fx.runLen, fx.runPtr, fx.runs⟩, ⟨en.runBytes, en.runEnd, en.sponge, en.proof, en.rounds, en.error1, en.error2⟩,
      fun u ↦ ⟨(trees5 u).outer, (trees5 u).levels⟩, PF.tr⟩
  have pcap : UsizeAt st5.data.dmem (gf m0 488) PB.cap := by
    have := usize_fw (o := 488) (i := 0) (kw (by decide) (by decide) (by decide) a488)
    rwa [off, BitVec.add_zero] at this
  subst hn
  have rw1 : g.D + leftAt g.D j % 2 - leftAt g.D j = g.D - leftAt g.D j := by omega
  rw [rw1] at r2880
  have stp : InStep rt S σ T pool wp tb cell sc g m0 j 0 _ _ _ σ5 lines (setProof TA B.proof) PB RB (fun t ↦ firstBufs (V t) (U t)) (fun t ↦ firstLayer (xs t) (2 ^ (g.D - leftAt g.D j)) (coarsen (g.leaves t).ones (leftAt g.D j))) st5.data := {
    state := hst
    two := ⟨h2, hj⟩
    walking := ⟨bw, PF.r13.trans w.r13⟩
    left := kw (by decide) (by decide) (by decide) a2584
    values := ⟨h.values.1, Ag.es h.values.2 (by rw [h.values.1]; exact PF.frame.ag (by decide) (by decide))⟩
    point := ⟨hpl.1, ⟨pcap, usize_fw (kw (by decide) (by decide) (by decide) a496), usize_fw (kw (by decide) (by decide) (by decide) a504), hpc2.2.1, hpc2.2.2, hpp.2.1, hpp.2.2⟩,
      Ag.es h.point (Buf.ag PF.own (fun x hx ↦ List.mem_append_right _ hx) hpc2.2.1)⟩
    rs := ⟨rfl, hR, ⟨by
      have := hR.ne
      unfold NoWrap
      have := RB.ptr.isLt
      show RB.ptr.toNat + 24 * 0 ≤ _
      omega, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩, hRc⟩
    trees := fun t ↦ by
      have := layers t
      rw [← hnext] at this
      match t with
      | 0 => exact this
      | 1 => exact this
      | 2 => exact this }
  have rows : ∀ t : Fin 3, (firstLayer (xs t) (2 ^ (g.D - leftAt g.D j)) (coarsen (g.leaves t).ones (leftAt g.D j))).groups = #[] ∧ 4 ≤ (firstLayer (xs t) (2 ^ (g.D - leftAt g.D j)) (coarsen (g.leaves t).ones (leftAt g.D j))).values.size :=
    fun t ↦ ⟨rfl, (layers t).stored⟩
  refine .done _ (.inl ?_)
  by_cases he : leftAt g.D j = g.D
  · rw [ite_eq_left he] at hpc5 ⊢
    exact ⟨hpc5, _, _, _, _, _, _, _, _, _, _, ⟨by rw [show g.D - leftAt g.D j = 0 by omega]; rw [show g.D - leftAt g.D j = 0 by omega] at stp; exact stp, rows⟩⟩
  · rw [ite_eq_right he] at hpc5 ⊢
    exact ⟨hpc5, _, _, _, _, _, _, _, _, _, _, ⟨stp, by omega, ⟨kw (by decide) (by decide) (by decide) a2288, r2880⟩, cmb, rows⟩⟩

end

#guard_axioms enter

end ProverAsm.Bus.X64.Products.Two
