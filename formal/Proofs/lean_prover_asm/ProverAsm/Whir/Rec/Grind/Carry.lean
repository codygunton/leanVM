module

public import ProverAsm.Whir.Rec.Kit.OpenedZero
public import ProverAsm.Whir.Rec.Kit.GrindBack
import ProverAsm.Heavy

/-!
# What the pieces from the grind to the next cut keep

The callees of the transcript speak of the verifier's sponge. So between the two cuts the transcript is the sponge `sp`, the proof's bytes and the openings, and not the model's state.

- `SpBase`: `RecBase` with such a transcript. `SpBase.of_base`, `SpBase.base`: from and to `RecBase`.
- `Carry`: the clauses of `AtGrind` and `AtQueried` that no piece changes.
- `SpBase.step`, `Carry.step`: both in a later memory, where the frame is the same outside the ranges `L` and the kept blocks have the same bytes.
-/

namespace ProverAsm.Whir.Rec.Grind

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (ProverStateAt PsBufs)
open ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Model.Transcript (ProverState Holds)
open ProverAsm.Model.Whir.Recursive (LevelState)

@[expose] public section

/-- **The transcript at a piece's end**: the sponge, the proof and the openings in the `ProverState`, its buffers held, and no two of the buffers that the cut names the same. -/
def SpAt (own : List (BitVec 64 × Nat)) (ps : BitVec 64) (names : List (BitVec 64)) (sp : Sponge) (pf : List UInt8) (os : List (List UInt8)) (m : MachineData) : Prop :=
  ∃ pb : PsBufs, ProverStateAt m.dmem ps sp pf os pb ∧ (∀ b ∈ pb.blocks, b ∈ own) ∧ (names ++ pb.blocks.map (·.1)).Nodup ∧ ∀ q ∈ names, ∃ n, (q, n) ∈ own

/-- **`RecBase` with the transcript on the sponge.** -/
structure SpBase [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (σ' : RtState)
    (own : List (BitVec 64 × Nat)) (bufs : List (BitVec 64)) (i : Nat) (s : LevelState) (sp : Sponge) (pf : List UInt8) (os : List (List UInt8)) (m : MachineData) : Prop where
  kept : RecKept rt S σ T pool wp tb cell sc a m0 σ' own m
  fixed : RecFixed a m0 m
  inTask : FrWord m0 8 (tb + addrOf inTaskDtpoffLabel).toNat m
  transcript : SpAt own a.ps (levelBufs m0 m ++ bufs) sp pf os m
  tables : TablesHeld own m0 s m
  capW : ∃ c, c ≠ 0 ∧ FrWord m0 184 c m
  none : i = 0 → FrWord m0 1680 (2 ^ 64 - 1) m

/-- **What no piece changes**: the opened commitment, the sizes, the out-of-domain point's table, the new commitment, the value's second word, the level. -/
structure Carry (a : RecArgs) (m0 : MachineData) (own : List (BitVec 64 × Nat)) (i : Nat) (level next : Whir.Level) (before s : LevelState) (z : List E) (m : MachineData) : Prop where
  opened : RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) m
  sizes : RecSizes m0 i level s m
  eq : VecHeld own m.dmem (fr m0 2104) (eqTable z).toList
  fresh : ∃ b, CommitmentHeld own (fr m0 2688) b s.p (s.mu - next.fold) next m
  freshRows : NewRows m0 s next m
  value1 : FrWord m0 1944 (eWord (oodSent s z) 1) m
  index : FrWord m0 48 i m

/-- The words of the frame that no piece writes, each with its length. -/
def keptWords : List (Nat × Nat) :=
  fixedOffs.map (·, 8) ++ [(8, 8), (48, 8), (72, 8), (88, 8), (160, 8), (184, 8), (448, 8), (464, 8), (496, 24), (560, 8), (656, 8), (664, 8), (688, 24), (720, 8), (1680, 176), (1944, 8), (2104, 24),
    (2576, 8), (2688, 176)]

/-- The ranges `L` miss all of them. -/
def misses (L : List (Nat × Nat)) : Bool := keptWords.all fun w ↦ clear L w.1 w.2

end

public section

theorem clear_sub {L : List (Nat × Nat)} {o n o' n' : Nat} (h : clear L o n = true) (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : clear L o' n' = true := List.all_eq_true.mpr fun r hr ↦ by
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m m' : MachineData}
  {own mid own' : List (BitVec 64 × Nat)} {bufs bufs' : List (BitVec 64)} {i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {sp sp' : Sponge} {pf pf' : List UInt8}
  {os os' : List (List UInt8)} {L : List (Nat × Nat)}

theorem SpBase.of_base (h : RecBase rt S σ T pool wp tb cell sc a m0 σ' own bufs i s m) :
    ∃ sp, Holds s.ps.fs sp ∧ SpBase rt S σ T pool wp tb cell sc a m0 σ' own bufs i s sp s.ps.proof s.ps.openings m :=
  let ⟨sp, pb, h1, h2, h3, h4, h5⟩ := h.transcript
  ⟨sp, h1, h.kept, h.fixed, h.inTask, ⟨pb, h2, h3, h4, h5⟩, h.tables, h.capW, h.none⟩

theorem SpBase.base (h : SpBase rt S σ T pool wp tb cell sc a m0 σ' own bufs i s sp pf os m) {ps : ProverState} (h1 : Holds ps.fs sp) (h2 : ps.proof = pf) (h3 : ps.openings = os) :
    RecBase rt S σ T pool wp tb cell sc a m0 σ' own bufs i { s with ps := ps } m :=
  let ⟨pb, h4, h5, h6, h7⟩ := h.transcript
  ⟨h.kept, h.fixed, h.inTask, ⟨sp, pb, h1, by rw [h2, h3]; exact h4, h5, h6, h7⟩, h.tables, h.capW, h.none⟩

section
variable (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hc : misses L = true)
include hf hc

omit [Kraken.Labels] hf in
theorem miss {o n o' n' : Nat} (hm : (o, n) ∈ keptWords) (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : clear L o' n' = true := clear_sub (List.all_eq_true.mp hc (o, n) hm) h1 h2

omit [Kraken.Labels] in
/-- **The buffers that the kept words name** are the same. -/
theorem names_same : levelBufs m0 m' = levelBufs m0 m ∧ openedBufs a m0 i m' = openedBufs a m0 i m ∧ freshBufs m0 m' = freshBufs m0 m := by
  have c : ∀ {o n o' n' : Nat}, (o, n) ∈ keptWords → o ≤ o' → o' + n' ≤ o + n → clear L o' n' = true := miss hc
  refine ⟨levelBufs_same hf (List.all_eq_true.mpr fun o ho ↦ ?_) (by decide), ?_, ?_⟩
  · have ho : o = 184 ∨ o = 464 ∨ o = 496 ∨ o = 504 ∨ o = 688 ∨ o = 696 := by simpa using ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    · exact c (o := 184) (n := 8) (by decide) (by omega) (by omega)
    · exact c (o := 464) (n := 8) (by decide) (by omega) (by omega)
    · exact c (o := 496) (n := 24) (by decide) (by omega) (by omega)
    · exact c (o := 496) (n := 24) (by decide) (by omega) (by omega)
    · exact c (o := 688) (n := 24) (by decide) (by omega) (by omega)
    · exact c (o := 688) (n := 24) (by decide) (by omega) (by omega)
  · unfold openedBufs
    split
    · rfl
    · exact laterBufs_same hf (c (o := 1680) (n := 176) (by decide) (by omega) (by omega)) (by decide)
  · unfold freshBufs
    rw [frBuf_same hf (c (o := 2104) (n := 24) (by decide) (by omega) (by omega)) (c (o := 2104) (n := 24) (by decide) (by omega) (by omega)) (by decide) (by decide),
      laterBufs_same hf (c (o := 2688) (n := 176) (by decide) (by omega) (by omega)) (by decide)]

/-- **`SpBase` in a later memory**, with the new transcript. -/
theorem SpBase.step (h : SpBase rt S σ T pool wp tb cell sc a m0 σ' own bufs i s sp pf os m) (hk : RecKept rt S σ T pool wp tb cell sc a m0 σ'' own' m') (hr : rspOf m' = rspOf m)
    (hs : OwnSame mid m.dmem m'.dmem) (hsub : ∀ b ∈ mid, b ∈ own') (hst : Stays own mid (levelBufs m0 m)) (ht : SpAt own' a.ps (levelBufs m0 m ++ bufs') sp' pf' os' m') :
    SpBase rt S σ T pool wp tb cell sc a m0 σ'' own' bufs' i s sp' pf' os' m' := by
  have c : ∀ {o n o' n' : Nat}, (o, n) ∈ keptWords → o ≤ o' → o' + n' ≤ o + n → clear L o' n' = true := miss hc
  obtain ⟨cw, hc0, hcw⟩ := h.capW
  refine ⟨hk, fixed_keep hf h.fixed hr (List.all_eq_true.mpr fun o ho ↦ c (List.mem_append_left _ (List.mem_map_of_mem ho)) (Nat.le_refl _) (Nat.le_refl _)) (by decide),
    hf.frWord h.inTask (c (o := 8) (n := 8) (by decide) (by omega) (by omega)) (by decide), (names_same (a := a) (i := i) hf hc).1 ▸ ht, tables_keep hf hs hsub h.tables h.capW ?_ (by decide) hst,
    ⟨cw, hc0, hf.frWord hcw (c (o := 184) (n := 8) (by decide) (by omega) (by omega)) (by decide)⟩,
    fun h0 ↦ hf.frWord (h.none h0) (c (o := 1680) (n := 176) (by decide) (by omega) (by omega)) (by decide)⟩
  simp only [Bool.and_eq_true]
  exact ⟨⟨c (o := 496) (n := 24) (by decide) (by omega) (by omega), c (o := 688) (n := 24) (by decide) (by omega) (by omega)⟩, c (o := 464) (n := 8) (by decide) (by omega) (by omega)⟩

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **`Carry` in a later memory.** -/
theorem Carry.step (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hk : RecKept rt S σ T pool wp tb cell sc a m0 σ' own m)
    (hk' : RecKept rt S σ T pool wp tb cell sc a m0 σ'' own' m') (h1 : 1 ≤ level.logInvRate) (h2 : 1 ≤ next.logInvRate) (h : Carry a m0 own i level next before s z m) (hs : OwnSame mid m.dmem m'.dmem)
    (hsub : ∀ b ∈ mid, b ∈ own') (hst : Stays own mid (openedBufs a m0 i m ++ freshBufs m0 m)) : Carry a m0 own' i level next before s z m' := by
  have c : ∀ {o n o' n' : Nat}, (o, n) ∈ keptWords → o ≤ o' → o' + n' ≤ o + n → clear L o' n' = true := miss hc
  obtain ⟨b, hb⟩ := h.fresh
  have c72 : clear L 72 = true := c (o := 72) (n := 8) (by decide) (by omega) (by omega)
  have c448 : clear L 448 = true := c (o := 448) (n := 8) (by decide) (by omega) (by omega)
  have c664 : clear L 664 = true := c (o := 664) (n := 8) (by decide) (by omega) (by omega)
  have c560 : clear L 560 = true := c (o := 560) (n := 8) (by decide) (by omega) (by omega)
  have c1680 : clear L 1680 176 = true := c (o := 1680) (n := 176) (by decide) (by omega) (by omega)
  refine ⟨?_, sizes_keep hf h.sizes ?_ (by decide), vec_keep hf hs hsub h.eq (c (o := 2104) (n := 24) (by decide) (by omega) (by omega)) (by decide) ?_, ⟨b, ?_⟩, ⟨?_, ?_⟩,
    hf.frWord h.value1 (c (o := 1944) (n := 8) (by decide) (by omega) (by omega)) (by decide), hf.frWord h.index (c (o := 48) (n := 8) (by decide) (by omega) (by omega)) (by decide)⟩
  · by_cases h0 : i = 0
    · subst h0
      obtain ⟨l1, hk⟩ := hk
      obtain ⟨l2, hk'⟩ := hk'
      refine opened_zero_keep hE hk hk' hf hs hsub h.opened (by simp [c72, c448, c664, c560]) (by decide) (hst.sub fun p hp ↦ List.mem_append_left _ ?_)
      unfold openedBufs
      rwa [ite_eq_left rfl]
    · refine opened_keep hf hs hsub h.opened h0 (by omega) (by simp [c72, c448, c664, c560, c1680]) (by decide) (hst.sub fun p hp ↦ List.mem_append_left _ ?_)
      unfold openedBufs
      rwa [ite_eq_right h0]
  · simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨c (o := 88) (n := 8) (by decide) (by omega) (by omega), c (o := 160) (n := 8) (by decide) (by omega) (by omega)⟩, c (o := 720) (n := 8) (by decide) (by omega) (by omega)⟩,
      c (o := 656) (n := 8) (by decide) (by omega) (by omega)⟩, c (o := 2576) (n := 8) (by decide) (by omega) (by omega)⟩
  · exact hst.sub fun p hp ↦ List.mem_append_right _ (List.mem_append_left _ hp)
  · exact commitment_keep hf hs hsub hb (by omega) (c (o := 2688) (n := 176) (by decide) (by omega) (by omega)) (by decide)
      (hst.sub fun p hp ↦ List.mem_append_right _ (List.mem_append_right _ hp))
  · exact hf.frWord h.freshRows.1 (c (o := 2688) (n := 176) (by decide) (by omega) (by omega)) (by decide)
  · exact hf.frWord h.freshRows.2 (c (o := 2688) (n := 176) (by decide) (by omega) (by omega)) (by decide)

end

end

end

end ProverAsm.Whir.Rec.Grind
