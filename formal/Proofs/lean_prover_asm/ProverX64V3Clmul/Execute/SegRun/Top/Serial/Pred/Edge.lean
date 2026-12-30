module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.State
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Edge
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.SeedsWin
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCell
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CmpStep

/-!
# `segments::run`'s serial part (x86-64): the edges of `predict`'s loop

`AtP c X A o a σ g st`: at the template `A` of the loop, the offset `o`, the arguments `a`. An edge by a leaf `S` that
writes the frame only takes the ghosts `sg A B S` (`σOf`'s, without those of the base) and keeps the loop's
(`edOk`, a decided check): `AtP.to0` without windows, `AtP.to1` with `frame1`'s cell, `AtP.to2` with one more.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Cell)
open ProverAsm.Model.Segments
open ProverX64V3Clmul.Execute.SegRun (CellAt stateCode)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Trace (add_apply eval_load)

@[expose] public section

/-- The ghosts of the edge from `A` to `B` by the leaf `S`. -/
def sg (A B : Cut2) (S : SState) : List (Nat × Sym) :=
  (σOf A B S).filter fun q ↦ decide (45 ≤ q.1) && !decide (q.2 = .var q.1)

/-- **The edge's check**: the leaf in the template, the ranges, the loop's ghosts kept. -/
def edOk (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 (sg A B S) A B 13 S limA && (A.dirty ++ limA).all (covered (sg A B S) [] A B) &&
    loopGh.all fun j ↦ decide (sv (sg A B S) j = .var j)

/-- **At a template of `predict`'s loop.** -/
structure AtP [Host] (c : Ctx) (X : PredX) (A : Cut2) (o : Nat) (a : List Arg) (σ : RtState) (g : Nat → BitVec 64)
    (st : MachineState) : Prop where
  held : PLoop c X A σ g st
  loop : LoopD c X o a g st.data.dmem

/-- `frame1`'s cell as the walk from `pl` loaded it. -/
structure C1 (k : Cell) (g : Nat → BitVec 64) : Prop where
  w0 : g 159 = k.word.c0.lane.toBitVec
  w1 : g 160 = k.word.c1.lane.toBitVec
  w2 : g 161 = k.word.c2.lane.toBitVec
  n : g 162 = BitVec.ofNat 64 k.count
  s : g 163 = BitVec.ofNat 64 (stateCode k.state)
  lt : k.count < 2 ^ 32

end

public section

theorem sg_low {A B : Cut2} {S : SState} : ∀ q ∈ sg A B S, 45 ≤ q.1 := fun q hq ↦ by
  have := (List.mem_filter.mp hq).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact this.1

theorem edOk_1 {A B : Cut2} {S : SState} (h : edOk A B S = true) : edgeOk2 (sg A B S) A B 13 S limA = true := by
  simp only [edOk, Bool.and_eq_true] at h
  exact h.1.1

theorem edOk_2 {A B : Cut2} {S : SState} (h : edOk A B S = true) :
    (A.dirty ++ limA).all (covered (sg A B S) [] A B) = true := by
  simp only [edOk, Bool.and_eq_true] at h
  exact h.1.2

theorem edOk_3 [Kraken.Labels] {A B : Cut2} {S : SState} (h : edOk A B S = true) {E : Env} :
    ∀ j ∈ loopGh, gOf (sg A B S) E j = E.vars j := fun j hj ↦ by
  simp only [edOk, Bool.and_eq_true] at h
  show (sv (sg A B S) j).eval E = _
  rw [of_decide_eq_true (List.all_eq_true.mp h.2 j hj)]
  rfl

theorem limA_64 : (limA.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true := by decide

/-- `frame1`'s cursor less `28`: the cell. -/
theorem cur_base (x : BitVec 64) (o : Nat) :
    x + BitVec.ofNat 64 (32 * o + 28) + BitVec.ofNat 64 18446744073709551588 = x + BitVec.ofNat 64 (32 * o) := by
  rw [BitVec.ofNat_add (32 * o) 28, ← BitVec.add_assoc x, BitVec.add_assoc (x + _),
    show BitVec.ofNat 64 28 + BitVec.ofNat 64 18446744073709551588 = 0#64 by decide, BitVec.add_zero]

theorem cur_alias (x : BitVec 64) :
    x = x + BitVec.ofNat 64 18446744073709551588 + BitVec.ofInt 64 28 := by
  rw [BitVec.add_assoc, show BitVec.ofNat 64 18446744073709551588 + BitVec.ofInt 64 28 = 0#64 by decide,
    BitVec.add_zero]

section
variable [Host] {c : Ctx} {X : PredX} {A B : Cut2} {o o' : Nat} {a : List Arg} {σ : RtState} {g : Nat → BitVec 64}
  {st st' : MachineState} {S : SState} {it : BitVec 64}

/-- The first window's base. -/
theorem base_13 (hg : BaseG c it g) {u n : Nat} {r : List (Nat × Nat)} (hrs : A.rs = baseRs ++ (u, n) :: r)
    (m : MachineData) : (A.envAt c.k g m).base 13 = g u :=
  Env.base_eq (n := n) (show (A.regions g)[13]? = _ by rw [Merge.regions_of hg hrs]; rfl)

/-- The second window's base. -/
theorem base_14 (hg : BaseG c it g) {q : Nat × Nat} {u n : Nat} {r : List (Nat × Nat)}
    (hrs : A.rs = baseRs ++ q :: (u, n) :: r) (m : MachineData) : (A.envAt c.k g m).base 14 = g u :=
  Env.base_eq (n := n) (show (A.regions g)[14]? = _ by rw [Merge.regions_of hg hrs]; rfl)

omit [Host] in
theorem f1_own : (g 90, 32 * X.f1.length) ∈ X.bl ++ predOwn X g := by simp [predOwn]

/-- `frame1`'s cell's window. -/
theorem AtP.win1 (hL : Layout c) (h : AtP c X A o a σ g st) (ho : o' < X.f1.length) :
    WinS c st.data.dmem (g 90 + BitVec.ofNat 64 (32 * o')) 32 :=
  h.held.core.win hL f1_own (by decide) (by omega)

section
variable (hpre : EntryPre c) (hL : Layout c) (h : AtP c X A o a σ g st) {ra : List (Nat × Nat)}
  (hra : A.rs = baseRs ++ ra) (hm : Match (A.envAt c.k g st.data) S st'.data) (hd : edOk A B S = true)
  (hpc : st'.pc = Host.addrOf (c.k + B.i)) (ho : o' < X.f1.length)
  (h156 : gOf (sg A B S) (A.envAt c.k g st.data) 156 = BitVec.ofNat 64 o')
  (h157 : gOf (sg A B S) (A.envAt c.k g st.data) 157 = g 90 + BitVec.ofNat 64 (32 * o' + 28))
  (hargs : predTo X (X.at1 c) (X.at2 c) o' = some a)
include hpre hL h hra hm hd hpc ho h156 h157 hargs

/-- **An edge**, its windows' facts given. -/
theorem AtP.to {rest : List (Nat × Nat)} (hrs : B.rs = baseRs ++ rest) (hbd : B.bounds = spillAligned ++ [])
    (hborn : ∀ i < rest.length, 13 + i ∈ B.born) (hone : rest.length ≤ 1 ∨ ∀ i < rest.length, 13 + i ∈ B.ro)
    (hW : ∀ q ∈ rest, WinS c st.data.dmem (gOf (sg A B S) (A.envAt c.k g st.data) q.1) q.2)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt c.k (gOf (sg A B S) (A.envAt c.k g st.data)) st'.data) =
      (B.envAt c.k (gOf (sg A B S) (A.envAt c.k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtP c X B o' a σ (gOf (sg A B S) (A.envAt c.k g st.data)) st' ∧
      Same c σ σ [] st.data.dmem st'.data.dmem := by
  have hg : ∀ j ∈ loopGh, gOf (sg A B S) (A.envAt c.k g st.data) j = g j := edOk_3 hd
  obtain ⟨h1, h2⟩ := h.held.next hpre hL hra hm hrs hbd hborn hone hpc sg_low limA_fr limA_64 (edOk_1 hd) (edOk_2 hd)
    hW hal (fun _ hq ↦ absurd hq List.not_mem_nil)
  rw [← predOwn_congr hg] at h1
  exact ⟨⟨h1, h.loop.move hL h.held.core h2 hg ho h156 h157 hargs⟩, h2⟩

/-- An edge to a template without windows. -/
theorem AtP.to0 (hrs : B.rs = baseRs) (hbd : B.bounds = spillAligned ++ []) (hal : B.aliases = []) :
    AtP c X B o' a σ (gOf (sg A B S) (A.envAt c.k g st.data)) st' ∧ Same c σ σ [] st.data.dmem st'.data.dmem :=
  h.to hpre hL hra hm hd hpc ho h156 h157 hargs (rest := []) (by rw [hrs, List.append_nil]) hbd
    (fun _ hi ↦ absurd hi (Nat.not_lt_zero _)) (.inl (Nat.zero_le _)) (fun _ hq ↦ absurd hq List.not_mem_nil)
    fun _ hq ↦ absurd (hal ▸ hq) List.not_mem_nil

/-- An edge to a template with `frame1`'s cell. -/
theorem AtP.to1 (hrs : B.rs = baseRs ++ [(158, 32)]) (hbd : B.bounds = spillAligned ++ []) (hborn : 13 ∈ B.born)
    (hal : B.aliases = [(.var 157, 13, 28)])
    (h158 : gOf (sg A B S) (A.envAt c.k g st.data) 158 =
      gOf (sg A B S) (A.envAt c.k g st.data) 157 + BitVec.ofNat 64 18446744073709551588) :
    AtP c X B o' a σ (gOf (sg A B S) (A.envAt c.k g st.data)) st' ∧ Same c σ σ [] st.data.dmem st'.data.dmem := by
  have hg' : BaseG c X.it (gOf (sg A B S) (A.envAt c.k g st.data)) := h.held.baseG.of_gOf sg_low fun _ ↦ rfl
  refine h.to hpre hL hra hm hd hpc ho h156 h157 hargs hrs hbd (fun i hi ↦ ?_) (.inl (Nat.le_refl _))
    (fun q hq ↦ ?_) fun q hq ↦ ?_
  · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact hborn
  · rw [List.mem_singleton] at hq
    subst hq
    dsimp only
    rw [h158, h157, cur_base]
    exact h.win1 hL ho
  · rw [hal, List.mem_singleton] at hq
    subst hq
    dsimp only
    rw [base_13 hg' hrs, h158]
    exact cur_alias _

/-- An edge to a template with `frame1`'s cell and one more window. -/
theorem AtP.to2 {u n : Nat} {x : Sym} (hrs : B.rs = baseRs ++ [(158, 32), (u, n)])
    (hbd : B.bounds = spillAligned ++ []) (hborn : 13 ∈ B.born ∧ 14 ∈ B.born) (hro : 13 ∈ B.ro ∧ 14 ∈ B.ro)
    (hal : B.aliases = [(.var 157, 13, 28), (x, 14, 0)])
    (h158 : gOf (sg A B S) (A.envAt c.k g st.data) 158 =
      gOf (sg A B S) (A.envAt c.k g st.data) 157 + BitVec.ofNat 64 18446744073709551588)
    (hW : WinS c st.data.dmem (gOf (sg A B S) (A.envAt c.k g st.data) u) n)
    (hx : x.eval (B.envAt c.k (gOf (sg A B S) (A.envAt c.k g st.data)) st'.data) =
      gOf (sg A B S) (A.envAt c.k g st.data) u) :
    AtP c X B o' a σ (gOf (sg A B S) (A.envAt c.k g st.data)) st' ∧ Same c σ σ [] st.data.dmem st'.data.dmem := by
  have hg' : BaseG c X.it (gOf (sg A B S) (A.envAt c.k g st.data)) := h.held.baseG.of_gOf sg_low fun _ ↦ rfl
  have two : ∀ {i : Nat}, i < 2 → i = 0 ∨ i = 1 := fun hi ↦ by omega
  refine h.to hpre hL hra hm hd hpc ho h156 h157 hargs hrs hbd (fun i hi ↦ ?_) (.inr fun i hi ↦ ?_)
    (fun q hq ↦ ?_) fun q hq ↦ ?_
  · rcases two hi with rfl | rfl
    · exact hborn.1
    · exact hborn.2
  · rcases two hi with rfl | rfl
    · exact hro.1
    · exact hro.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · dsimp only
      rw [h158, h157, cur_base]
      exact h.win1 hL ho
    · exact hW
  · rw [hal] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · dsimp only
      rw [base_13 hg' hrs, h158]
      exact cur_alias _
    · dsimp only
      rw [base_14 hg' hrs, hx]
      exact (BitVec.add_zero _).symm

end

/-! ## The cells' loads -/

omit [Host] in
theorem ofNat_u64 (x : UInt64) : BitVec.ofNat 64 x.toNat = x.toBitVec := by
  rw [show x.toNat = x.toBitVec.toNat from rfl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Host] in
/-- A cell at a window, as the code loads it. -/
theorem cell_loads [Kraken.Labels] {E : Env} {r : Nat} {k : Cell} (h : CellAt E.mem0 (E.base r) k) :
    E.load r 0 8 = k.word.c0.lane.toBitVec ∧ E.load r 8 8 = k.word.c1.lane.toBitVec ∧
      E.load r 16 8 = k.word.c2.lane.toBitVec ∧ E.load r 24 4 = BitVec.ofNat 64 k.count ∧
      E.load r 28 1 = BitVec.ofNat 64 (stateCode k.state) ∧ k.count < 2 ^ 32 := by
  refine ⟨?_, ?_, ?_, eval_load h.count, eval_load h.state, Merge.wordAt4_lt h.count⟩
  · rw [← ofNat_u64]
    exact eval_load (by rw [BitVec.add_zero]; exact h.c0)
  · rw [← ofNat_u64]
    exact eval_load h.c1
  · rw [← ofNat_u64]
    exact eval_load h.c2

omit [Host] in
theorem zext_code (k : Cell) : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (stateCode k.state)) =
    BitVec.ofNat 64 (stateCode k.state) := by
  cases k.state <;> decide

/-- The cell of the offset. -/
theorem LoopD.f1At {d : DataMem} (h : LoopD c X o a g d) :
    CellAt d (g 90 + BitVec.ofNat 64 (32 * o)) (X.f1.getD o Cell.unwritten) := by
  have := h.data.cells o h.oLt
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.oLt, Option.getD_some]

end

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
