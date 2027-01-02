import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Cut
import ProverAsm.Layout.X64.Build.Back.StateWindow
import ProverAsm.Heavy

/-!
# The premises of the build's rows at its cuts hold together, with two threads and a run with a row in each table

**`build_cuts_run`**: on the model host `host2`, from one start at 118 (`build_premises_run`'s: the placed code, the library's contracts from the one model library, a ready pool of two threads, the second
worker in the runtime's state), there are states at the cuts

- 339, where `split_stack` begins (`PF`): C7.03's `AllocatedWindows`;
- 1038, the placements' end (`PE`): C7.03's `CarveAndPad`;
- 1552, after the pad tail's dispatch (`PSk`): C7.04;
- the calls of the six tables' fills (`PS4` with the row `RowS`): C7.05 to C7.07.

Each state has the run's page, the lanes of its `KECCAK`, `split_stack`'s windows, and the buffers with what the specification's model has written by then (`splitStack`, `place`, the fills before the
table's), as its terms; nothing evaluates them.

**What it does not show**: that a run from the start comes to these states. They are built, and in them one block more than the build's own is live, and the lanes' block too where the text says that it may
have been given back.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off σ0
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Layout
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.Commit (w)
open ProverAsm.Witness.EntryLoaded (nat_ofNat)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.WarmState (Seed)
open ProverAsm.Model.Witness.Columns (Win Bufs carve splitStack place placedOrder zeroTail committedLen nStepsLog)
open LeanVM.Protocol.Verifier (qkeccakSlots)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.S4 ProverAsm.Layout.X64.Build.Back
open Deployment.C7.Target (BuildCalls BuildStack)

set_option maxRecDepth 100000

/-! ## The cuts -/

theorem ok339 : CutOk c339 1 := ⟨⟨rfl, by decide⟩, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ok1038 : CutOk c1038 0 := ⟨⟨rfl, by decide +kernel⟩, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ok1552 : CutOk D2.c1552 1 := ⟨⟨rfl, by decide +kernel⟩, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem okPd : ∀ t < 6, CutOk (cPd t) 0 := fun t ht ↦ by
  interval_cases t <;> exact ⟨⟨rfl, by decide +kernel⟩, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## The model -/

theorem ln_place : LN.placements.getD 5 none = some ⟨15, 0⟩ := by heavy_decide

theorem ln_len : committedLen LN.shape.mu LN.shape.nLanes = some 51200 := by heavy_decide

theorem ln_cols : LN.placements.length = 210 := by heavy_decide

theorem carve_le {n : Nat} : ∀ {l : List (Nat × LeanVM.Protocol.Verifier.Placement)} {wins wins' : Array Win} {p p' : Nat}, carve n l wins p = some (wins', p') → p ≤ n → p' ≤ n
  | [], _, _, _, _, h, hp => by
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact hp
  | (i, q) :: l, _, _, _, _, h, _ => by
    unfold carve at h
    split at h
    · rename_i hc
      exact carve_le h hc.2
    · cases h

/-- **The model of the run up to `place`**: `split_stack`'s windows, the buffers after it and after `place`. -/
structure ModelN (wins : Array Win) (placed : Nat) (b0 bP : Bufs) : Prop where
  carve : carve 51200 (placedOrder LN.placements) (Array.replicate LN.placements.length Win.empty) 0 = some (wins, placed)
  split : splitStack (bufs0 51200 512) LN.placements = some (b0, wins)
  size : wins.size = 210
  le : placed ≤ 51200
  w5 : wins.getD 5 Win.empty = ⟨.stack, 0, 2 ^ 15⟩
  place : place b0 ⟨.stack, 0, qkeccakSlots * 512⟩ #[stateN] 1 = some bP

theorem model_run (hc : CarveOk LN) : ∃ wins placed b0 bP, ModelN wins placed b0 bP := by
  obtain ⟨n, ⟨wins, placed⟩, hn, hc⟩ := hc
  obtain rfl : 51200 = n := Option.some.inj (ln_len.symm.trans hn)
  have hs : splitStack (bufs0 51200 512) LN.placements = some (zeroTail (bufs0 51200 512) placed, wins) := by
    unfold splitStack
    rw [show (bufs0 51200 512).q.size = 51200 from Array.size_replicate .., hc]
  have h9 : 2 ^ nStepsLog 1 = 512 := by decide +kernel
  obtain ⟨bP, hP⟩ : ∃ bP, place (zeroTail (bufs0 51200 512) placed) ⟨.stack, 0, qkeccakSlots * 512⟩ #[stateN] 1 = some bP := by
    unfold place
    rw [h9]
    exact ⟨_, ite_eq_left ⟨rfl, rfl⟩⟩
  refine ⟨wins, placed, _, bP, hc, hs, (carve_size _ _ _ hc).trans ((Array.size_replicate ..).trans ln_cols), carve_le hc (Nat.zero_le _), ?_, hP⟩
  exact split_placed hs ln_place

section
variable {s : Seed} {d : DataMem} {wins : Array Win} {placed : Nat} {b0 bP : Bufs}

theorem linkN (M : ModelN wins placed b0 bP) : LinkP (argsF s d) 51200 wins bP where
  ex := by
    rw [steps_eq, M.w5]
    exact ⟨b0, M.split, M.place⟩
  size := M.size
  states := by
    rw [steps_eq, M.w5]
    exact (by decide : qkeccakSlots * 512 ≤ 2 ^ 15)

theorem win_len (M : ModelN wins placed b0 bP) : ∀ c (h : c < wins.size), wins[c].len < 2 ^ 64 := fun c h ↦ by
  have := (S3.split_win M.split c).2
  rw [show (bufs0 51200 512).q.size = 51200 from Array.size_replicate .., Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h] at this
  dsimp only [Option.getD_some] at this
  omega

theorem winB_ok (M : ModelN wins placed b0 bP) : (winsB (argsF s d) wins).size = 210 ∧ ∀ c (h : c < (winsB (argsF s d) wins).size), (winsB (argsF s d) wins)[c].len < 2 ^ 64 := by
  refine ⟨?_, fun c h ↦ ?_⟩
  · unfold winsB ProverAsm.Model.Witness.Columns.spareWindows
    rw [ProverAsm.Model.Witness.Columns.size_fold_set, S3.winsV_size]
    exact M.size
  have := (linkN (s := s) (d := d) M).fit c
  rw [steps_eq, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h] at this
  dsimp only [Option.getD_some] at this
  unfold ProverAsm.Model.Witness.Columns.Win.Fits at this
  split at this <;> omega

/-- The contents before the fills: the buffers `B`, `split_stack`'s windows. -/
theorem ok_front (M : ModelN wins placed b0 bP) {B : Bufs} (hB : SameLen (bufs0 51200 512) B) {tk : Nat} (hk : tk < 2) : Cont.Ok ⟨0, B, wins, tk, placed⟩ :=
  ⟨(by decide : 0 < 6), M.size, win_len M, hB, hk, M.le⟩

/-- The contents at the call of table `t`'s fill. -/
noncomputable def contF (s : Seed) (d : DataMem) (wins : Array Win) (placed : Nat) (bP : Bufs) (t : Nat) : Cont :=
  ⟨t, fillsTo bP (winsB (argsF s d) wins) (argsF s d).fill t, winsB (argsF s d) wins, 0, placed⟩

theorem same_P (M : ModelN wins placed b0 bP) : SameLen (bufs0 51200 512) bP := (place_same (split_same M.split) M.place).1

theorem ok_fill (M : ModelN wins placed b0 bP) {t : Nat} (ht : t < 6) : (contF s d wins placed bP t).Ok :=
  ⟨ht, (winB_ok M).1, (winB_ok M).2, (same_P M).trans (fillsTo_same _ _ _ _), (by decide : 0 < 2), M.le⟩

end

/-! ## The facts at the cuts -/

section
variable [Host] [End] {G C : Label → Nat} {S B : Nat} {σ σ2 : RtState} {d d2 : DataMem} {s : Seed} {k : Nat} {X : Cont} {A : Cut2} {wins : Array Win} {placed : Nat} {b0 bP : Bufs}

theorem pbC (H : Grown G C σ d) (hF : HostFacts G C) (hT : ThreadFacts C) : PB k itC (mS s d) (gC s d k X) (mC s d k X A d2) :=
  ⟨rfl, gC_start (by decide), gC_start (by decide), gC_start (by decide), fun _ h1 h2 ↦ ite_eq_left (h1.imp id fun h ↦ ⟨h, h2⟩), by rw [gC26 H hF hT]; decide,
    by rw [show gC s d k X 22 = BitVec.ofNat 64 (adr 0) from rfl]; decide +kernel⟩

section
variable (hX : X.Ok) (hA : CutOk A X.tk) (H : Grown G C σ d) (H2 : Grown2 s d σ σ2 d2 X.t) (hF : HostFacts G C) (hT : ThreadFacts C)
include hX hA H hF hT

/-- **`g_powers`' buffer holds the powers.** -/
theorem doneC : Done (gC s d k X) (mC s d k X A d2) (ProverAsm.Layout.X64.Build.nOf (gC s d k X)) := fun i hi ↦ by
  have hi : i < (gC s d k X 26).toNat := hi
  rw [gC26 H hF hT] at hi
  have h := holdB (s := s) (d := d) (k := k) (d2 := d2) hX hA hF (List.mem_of_getElem? (i := 0) rfl)
  exact ProverAsm.Bus.X64.wordAt_of_usizeAt (usz_at h i _ (by simp [hi]) rfl (BitVec.isLt _))

theorem baseC : BaseE 2 k (argsF s d) tbP itC (mS s d) (gC s d k X) (mC s d k X A d2) where
  base := pbC H hF hT
  tls := rfl
  counts := (topoC H hF hT).1
  con0 := rfl
  con1 := rfl
  steps := by rw [steps_eq]; exact ⟨rfl, by decide⟩
  log := by
    show (9#64 : BitVec 64) = BitVec.ofNat 64 (LN.taus.toList.getD LeanVM.Protocol.Verifier.opKeccak 0)
    rw [ln_tau]
  qlen := ln_len
  gpow := doneC hX hA H hF hT
  mlog := rfl
  addrs := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact (by decide +kernel : (BitVec.ofNat 64 (adr 4) ≠ 0 ∧ (BitVec.ofNat 64 (adr 4)).toNat % 8 = 0) ∧ (BitVec.ofNat 64 (adr 1) ≠ 0 ∧ (BitVec.ofNat 64 (adr 1)).toNat % 8 = 0) ∧
      BitVec.ofNat 64 (adr 2) ≠ 0 ∧ (BitVec.ofNat 64 (adr 2)).toNat % 8 = 0)

include H2

/-- **The facts at 339.** -/
theorem pfC (h8 : 8 ≤ S) (hS : S ≤ 0x40000) : PF (wrt B) S σ 2 pE wE cellW (scW C) (argsF s d) k tbP itC (mS s d) (gC s d k X) (mC s d k X A d2) := by
  have hb := bufC (k := k) (A := A) (s := s) hX hA H H2 hF hT
  refine ⟨pbC H hF hT, rfl, (topoC H hF hT).1, rfl, doneC hX hA H hF hT, σ2, pastC hX hA H H2 hF hT h8 hS, .inr (hb.fresh _ List.mem_cons_self ?_)⟩
  show 0 < 8 * (gC s d k X 26).toNat
  rw [gC26 H hF hT]
  decide

/-- **The facts at 1038.** -/
theorem peC (M : ModelN wins placed b0 bP) (hB : X.B = bufs0 51200 512) (hW : X.W = wins) (hp : X.placed = placed) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    PE (wrt B) S σ 2 pE wE cellW (scW C) (argsF s d) k tbP itC (mS s d) (gC s d k X) (mC s d k X A d2) := by
  have hb := bufC (k := k) (A := A) (s := s) hX hA H H2 hF hT
  rw [hB, hW] at hb
  subst hp
  refine ⟨baseC hX hA H hF hT, wins, X.placed, M.carve, rfl, ?_, σ2, baC, pastC hX hA H H2 hF hT h8 hS, by rw [steps_eq]; exact hb⟩
  show (BitVec.ofNat 64 (51200 - X.placed)).toNat = 51200 - X.placed
  exact nat_ofNat (by omega)

/-- **The facts at 1552.** -/
theorem pskC (M : ModelN wins placed b0 bP) (hB : X.B = b0) (hW : X.W = wins) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    PSk none (wrt B) S σ 2 pE wE cellW (scW C) (argsF s d) k tbP itC (mS s d) (gC s d k X) (mC s d k X A d2) := by
  have hb := bufC (k := k) (A := A) (s := s) hX hA H H2 hF hT
  rw [hB, hW] at hb
  exact ⟨⟨baseC hX hA H hF hT, b0, wins, by rw [steps_eq]; exact M.split, σ2, baC, pastC hX hA H H2 hF hT h8 hS, hb⟩, rfl⟩

/-- The padding row's block is a block of the loop's own, and holds the row. -/
theorem rowC {fr : List (BitVec 64 × Nat)} {bQ : Bufs} (hQ : SameLen bQ X.B) :
    RowS σ 2 (scW C) (mS s d) X.t fr (scW C).lines baC bQ σ2 (gC s d k X) (mC s d k X A d2) := by
  have hsz := padding_size X.t hX.t
  have hm : (BitVec.ofNat 64 (adr 68), 8 * rowN X.t) ∈ blks X.t := List.mem_append_right _ List.mem_cons_self
  have h1 := blks_at X.t hX.t _ hm
  have h2 := blk2 hX H2 hm
  have hq : InRange (BitVec.ofNat 64 (adr 68)) (8 * rowN X.t) (BitVec.ofNat 64 (adr 68)) := ProverAsm.Runtime.inRange_self h1.2.2
  have e : (gC s d k X 224, rowBytes X.t) = (BitVec.ofNat 64 (adr 68), 8 * rowN X.t) := by rw [rowBytes, hsz]; rfl
  refine ⟨rfl, ?_, by rw [hsz]; rfl, by rw [hsz]; rfl, by exact (by decide +kernel : BitVec.ofNat 64 (adr 68) ≠ 0 ∧ (BitVec.ofNat 64 (adr 68)).toNat % 8 = 0), ?_, ?_⟩
  · exact (by decide +kernel : ∀ t < 6, (BitVec.ofNat 64 (rowN t)).toNat = (kindOf t).nCommittedColumns) X.t hX.t
  · rw [e]
    refine ⟨h2.1, fun hl ↦ ?_, fun q hq ↦ .inl (.inl (h2.2 q hq)), fun i _ h ↦ ?_, fun h ↦ ?_⟩
    · exact absurd (h2.2 _ hq) (by have := H.apart.1 _ hl 0 h1.2.2; rwa [show BitVec.ofNat 64 (adr 68) + BitVec.ofNat 64 0 = BitVec.ofNat 64 (adr 68) from BitVec.add_zero _] at this)
    · refine ProverAsm.Witness.WarmProve.no_line (i := i) (q := BitVec.ofNat 64 (adr 68)) ?_
      show InRange (lineBlock ((scW C).lines i)).1 (lineBlock ((scW C).lines i)).2 _
      rw [← h]
      exact hq
    · rw [← blocksE_same hQ, blocksC hX H hF hT] at h
      have hp := blks_apart X.t hX.t
      rw [← List.take_append_drop 68 (blks X.t), List.pairwise_append] at hp
      have := hp.2.2 _ h (BitVec.ofNat 64 (adr 68), 8 * rowN X.t) (by rw [show (blks X.t).drop 68 = [(BitVec.ofNat 64 (adr 68), 8 * rowN X.t)] from rfl]; exact List.mem_cons_self)
      omega
  · have h := holdB (s := s) (d := d) (k := k) (d2 := d2) hX hA hF (List.mem_append_right _ List.mem_cons_self)
    refine ⟨?_, fun i hi ↦ ?_⟩
    · show NoWrap (BitVec.ofNat 64 (adr 68)) _
      unfold NoWrap
      rw [Array.length_toList, hsz]
      dsimp only at h1
      omega
    · have e : ((kindOf X.t).padding.toList.map (·.lane.toNat)).flatMap w = (kindOf X.t).padding.toList.flatMap K.toBytes := by
        rw [List.flatMap_map]
        refine List.flatMap_congr fun v _ ↦ ?_
        show LeanVM.Protocol.KeccakHash.wordBytes v.lane.toNat.toUInt64 = _
        rw [show v.lane.toNat.toUInt64 = v.lane from UInt64.ofNat_toNat]
        rfl
      dsimp only at h
      rw [e] at h
      exact h i hi

end

/-- **The facts at the call of table `t`'s fill.** -/
theorem ps4C (M : ModelN wins placed b0 bP) {t : Nat} (ht : t < 6) (H : Grown G C σ d) (H2 : Grown2 s d σ σ2 d2 t) (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    PS4 none (51200, baC.q) (wrt B) S σ 2 pE wE cellW (scW C) (argsF s d) k tbP (mS s d) t (freed1 (argsF s d)) (RowS σ 2 (scW C) (mS s d) t (freed1 (argsF s d)))
      (gC s d k (contF s d wins placed bP t)) (mC s d k (contF s d wins placed bP t) (cPd t) d2) := by
  have hX := ok_fill (s := s) (d := d) M ht
  have hA := okPd t ht
  have hp := prem (s := s) (B := B) H hF hT h8 hS
  have P := (pastC (k := k) (B := B) hX hA H H2 hF hT h8 hS).toL hp
  have hsub : ∀ b ∈ freed1 (argsF s d), b ∈ (argsF s d).taken := by exact (by decide : ∀ b ∈ [(lanesA, 200)], b ∈ takenA)
  have lo : ∀ q, LooseF σ 2 (scW C) [] (mS s d) q → LooseF σ 2 (scW C) (freed1 (argsF s d)) (mS s d) q := fun _ ↦ loose_mono fun _ h ↦ absurd h List.not_mem_nil
  refine ⟨wins, bP, (scW C).lines, baC, σ2, ⟨⟨baseC hX hA H hF hT, rfl⟩, rfl, ?_, ?_, linkN M, ?_, fun x hx i _ h ↦ ?_, bufC hX hA H H2 hF hT⟩, rowC hX hA H H2 hF hT (fillsTo_same _ _ _ _)⟩
  · show (9#64 : BitVec 64) = BitVec.ofNat 64 (nStepsLog 1)
    decide +kernel
  · rw [M.w5]
    exact (BitVec.add_zero _).symm
  · exact ⟨P.rt, fun b hb h1 _ ↦ P.live b hb h1 List.not_mem_nil, fun q h ↦ lo q (P.own q h), fun i hi q h ↦ lo q (P.lines i hi q h), fun b hb hn q h ↦ lo q (P.new b hb hn q h), P.hole,
      fun q hn hm ↦ P.kept q (fun h ↦ hn (lo q h)) hm, P.since,
      fun q hq ↦ P.same q fun h ↦ hq (h.imp_right fun h ↦ h.imp_right fun h ↦ h.imp_right fun h ↦ h.elim (fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil) .inr), hsub, P.tab⟩
  · rw [← blocks_fills _ _ bP (winsB (argsF s d) wins) (argsF s d).fill t, show fillsTo bP (winsB (argsF s d) wins) (argsF s d).fill t = (contF s d wins placed bP t).B from rfl, blocksC hX H hF hT] at hx
    refine ProverAsm.Witness.WarmProve.no_line (i := i) (q := x.1) ?_
    show InRange (lineBlock ((scW C).lines i)).1 (lineBlock ((scW C).lines i)).2 _
    rw [← h]
    exact ProverAsm.Runtime.inRange_self (blks_at t ht x (List.mem_of_mem_take hx)).2.2

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All

section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The premises of C7.03 to C7.07 hold together** at one start at 118 with two threads, with a state at each of the rows' cuts. The stack `Sf` of the fills is what `TableFill.fills_spec` asks. -/
theorem build_cuts_run (s : Seed) : ∃ (rt : Runtime) (S Sf Sw Sd : Nat) (pool wp cell tb : BitVec 64) (k : Nat) (σ : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (m : MachineData),
    (2 ≤ T ∧ Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ BuildCalls rt Sw tb cell sc.off ∧ BuildStack rt S ∧ StopFacts a ∧ TausFit a.layout ∧
      PoolPlaced σ T pool wp cell sc m.dmem ∧ sc.tbs 0 = tb ∧ BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m) ∧
    (a.LanesHeld ∧ (2 ≤ T → PoolPlaces σ T pool wp cell sc m.dmem)) ∧
    (Sf + 8 ≤ S ∧ rt.budget + 72464 ≤ Sf ∧ Sd ≤ Sw ∧ 72464 + Sd + drainFrame ≤ Sf ∧ ProverAsm.Contract.Layout.FillTramp.Set.O.fsz + 56 + rt.budget + 16 ≤ Sd ∧
      ProverAsm.Contract.Layout.FillTramp.Deref.O.fsz + 56 + rt.budget + 16 ≤ Sd ∧ ProverAsm.Contract.Layout.FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + rt.budget + 16 ≤ Sd ∧
      ProverAsm.Contract.Layout.FillTramp.Arith.O.fsz + 56 + rt.budget + 16 ≤ Sd ∧ rt.budget + 8 + 51600 ≤ Sd ∧ ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd) ∧
    (∃ g st, AtB k σ T sc a (tb + addrOf inTaskDtpoffLabel) m c339 (PF rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m) g st) ∧
    (∃ g st, AtB k σ T sc a (tb + addrOf inTaskDtpoffLabel) m c1038 (PE rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m) g st) ∧
    (∃ g st, ProverAsm.Layout.X64.Build.T.AtT k m D2.c1552 (PSk none rt S σ T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m) g st) ∧
    ∃ Q, ∀ t < 6, ∃ g st, ProverAsm.Layout.X64.Build.T.AtT k m (cPd t) (PS4 none Q rt S σ T pool wp cell sc a k tb m t (freed1 a) (RowS σ T sc m t (freed1 a))) g st := by
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨B, Sw, hB, hc, k, hk⟩ := Cold.build_calls
  have hT := ProverAsm.Witness.ColdFill.threads2
  obtain ⟨σ, d, H⟩ := grown hostFacts2
  have hp := prem (s := s) (B := B) (S := 0x40000) H hostFacts2 hT (by decide) (Nat.le_refl _)
  obtain ⟨wins, placed, b0, bP, M⟩ := model_run hp.carveOk
  have hw := hc.worker
  have e3 : (wrt B).budget = B := rfl
  rw [e3] at hw
  have e1 : ProverAsm.Contract.Layout.FillTramp.Set.O.fsz + 56 + 16 ≤ 51888 ∧ ProverAsm.Contract.Layout.FillTramp.Deref.O.fsz + 56 + 16 ≤ 51888 ∧
      ProverAsm.Contract.Layout.FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + 16 ≤ 51888 ∧ ProverAsm.Contract.Layout.FillTramp.Arith.O.fsz + 56 + 16 ≤ 51888 := by decide
  have e2 : ProverAsm.Statement.Keccak.keccakFStack = 280 := rfl
  have e4 : drainFrame = 128 := rfl
  obtain ⟨Sd, hd⟩ : ∃ n, n = B + 51888 := ⟨_, rfl⟩
  obtain ⟨Sf, hf⟩ : ∃ n, n = 72464 + Sd + 128 := ⟨_, rfl⟩
  have f0 : Sf + 8 ≤ 0x40000 := by omega
  have f1 : B + 72464 ≤ Sf := by omega
  have f2 : 72464 + Sd + drainFrame ≤ Sf := by omega
  have f3 : ProverAsm.Contract.Layout.FillTramp.Set.O.fsz + 56 + B + 16 ≤ Sd := by omega
  have f4 : ProverAsm.Contract.Layout.FillTramp.Deref.O.fsz + 56 + B + 16 ≤ Sd := by omega
  have f5 : ProverAsm.Contract.Layout.FillTramp.Jump.O.fsz + (ProverX64V3Clmul.Field.Inv.invStack + 8) + B + 16 ≤ Sd := by omega
  have f6 : ProverAsm.Contract.Layout.FillTramp.Arith.O.fsz + 56 + B + 16 ≤ Sd := by omega
  have f7 : B + 8 + 51600 ≤ Sd := by omega
  have f8 : ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd := by omega
  refine ⟨wrt B, 0x40000, Sf, Sw, Sd, pE, wE, cellW, tbP, k, σ, 2, scW (startOf cellsAt), argsF s d, mS s d,
    ⟨Nat.le_refl 2, hk, hc, build_stack hB, stop_facts, taus_fit, placedE H hostFacts2 hT, rfl, pre_of_grown H hostFacts2 hT (by decide) (Nat.le_refl _)⟩,
    ⟨(by decide : lanesA ≠ 0), fun _ ↦ placesE H hostFacts2 hT⟩,
    ⟨f0, f1, hd ▸ hw, f2, f3, f4, f5, f6, f7, f8⟩, ?_, ?_, ?_, (51200, baC.q), fun t ht ↦ ?_⟩
  · have hX := ok_front M (SameLen.refl _) (tk := 1) (by decide)
    obtain ⟨σ2, d2, H2⟩ := grown2 H hostFacts2 s (t := 0) (by decide)
    exact ⟨_, _, atB_of hX ok339 H H2 hostFacts2 hT (fun r ↦ ⟨fun h ↦ absurd h List.not_mem_nil, fun h ↦ by have h1 : r < 20 := h.1; omega⟩) (by decide) (by decide +kernel) (pfC hX ok339 H H2 hostFacts2 hT (by decide) (Nat.le_refl _))⟩
  · have hX := ok_front M (SameLen.refl _) (tk := 0) (by decide)
    obtain ⟨σ2, d2, H2⟩ := grown2 H hostFacts2 s (t := 0) (by decide)
    exact ⟨_, _, atB_of hX ok1038 H H2 hostFacts2 hT (fun r ↦ by
      rw [show c1038.born = [20, 21, 23] from rfl, show c1038.rs.length = 24 from rfl]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega) (by decide) (by decide +kernel) (peC hX ok1038 H H2 hostFacts2 hT M rfl rfl rfl (by decide) (Nat.le_refl _))⟩
  · have hX := ok_front M (split_same M.split) (tk := 1) (by decide)
    obtain ⟨σ2, d2, H2⟩ := grown2 H hostFacts2 s (t := 0) (by decide)
    exact ⟨_, _, atT_of hX ok1552 H H2 hostFacts2 hT (by decide +kernel) (pskC hX ok1552 H H2 hostFacts2 hT M rfl rfl (by decide) (Nat.le_refl _))⟩
  · obtain ⟨σ2, d2, H2⟩ := grown2 H hostFacts2 s ht
    exact ⟨_, _, atT_of (ok_fill M ht) (okPd t ht) H H2 hostFacts2 hT ((by decide +kernel : ∀ t < 6, (cPd t).born = List.range (cPd t).rs.length) t ht)
      (ps4C M ht H H2 hostFacts2 hT (by decide) (Nat.le_refl _))⟩

end

#guard_axioms build_cuts_run

end ProverX64V3Clmul.Runtime.Witness.BuildRun
