module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.PassCongr
public import ProverAsm.Model.KeccakGkr.Layer.Tail

/-!
# The pass of a fold, by its tasks

`Round::fold`'s dispatch leaves the sums of the tasks in the workers' slots (`Pass.passSlot`). This module has the pass as the dispatch's contract takes it (`passM`, `foldM`), and what its parts give together:

- `slots_total`: the slots' sums, added up, are the sums of all tasks in their order, whichever worker ran which;
- `tasks_sums`: those are the model's (`passSumsW`, `mainSums`), and with the groups that are padding alone, they are the pass's (`passSums_eq`);
- `foldRow_eq`: a row that a task writes is the model's (`foldWriteW`); `fold_bounds`: each row that it reads is one of the table's, or its segment has a padding row.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Layer (Rows RoundData LayoutOK)
open ProverX64V3Clmul.KeccakGkr.Layer (WSlot)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.Layer.FoldPass
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (addQuadWords)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover.KeccakGkr
open LeanVM.Prover hiding Rows

@[expose] public section

/-- The words of two sums added. -/
def xorS (a b : SumsW) : SumsW := fun m k ↦ a m k ^^^ b m k

/-- The layout after the challenges `bd` are bound. -/
def nextL (L : Rows) (bd : List E) : Rows := bd.foldl (fun l _ ↦ l.next) L

/-- The padding rows as one list of words. -/
def padWords (pads : Array WRow) (n : ℕ) : ℕ := pads.getD (n / 4800) zeroRow (n % 4800)

/-- The weights of a pass over the layout `dst` at the rest of the point `pt`. -/
def passEq (dst : Rows) (pt : List E) : Array E := eqTable (if min dst.m 4 = 4 then pt.drop 1 else pt)

/-- **The pass over the layout `dst`** as the closure's contract takes it, for `T` workers and the write `wr`. -/
def passM (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (T : Nat) (dst : Rows) (pads : Array WRow) (pt : List E) (wr : ℕ → ℕ → ℕ → ℕ → ℕ) : PassModel where
  T := T
  segments := dst.segments
  tasks := (dst.live + min dst.m 4 - 1) / min dst.m 4
  live := dst.live
  group := min dst.m 4
  groups := dst.m / min dst.m 4
  pads := padWords pads
  eqs j := toF ((passEq dst pt).getD j 0)
  F := fieldOf tb s
  tb := tb
  a := (fieldOf tb s).splitRow (rowWords tb fun j ↦ rd.weights.getD j 0) keccakBits
  c := rowWords tb rd.constant
  wr := wr

/-- The fold's inputs: the table's words `src`, the layout `fr`, the challenges `bd`. -/
def foldM (tb : ℕ → ℕ → Limbs) (src : ℕ → ℕ) (nSrc : Nat) (fr : Rows) (bd : List E) : FoldModel where
  src := src
  nSrc := nSrc
  toM := (nextL fr bd).m
  fromM := fr.m
  fromLive := fr.live
  nE := 2 ^ bd.length
  eqw b := toPolyWords tb ((eqTable bd).getD b 0)

/-- The model's sums of the groups that have a row of the table. -/
def mainSums (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (dst : Rows) (pads : Array WRow) (pt : List E) (write : ℕ → ℕ → WRow) : SumsW :=
  let group := min dst.m 4
  let tasks := (dst.live + group - 1) / group
  (List.range (dst.segments * tasks)).foldl (fun sums task ↦
    addQuadW tb s rd sums (fun k : Fin 4 ↦ if k.val % group < min (dst.live - group * (task % tasks)) group then write (task / tasks) (group * (task % tasks) + k.val % group)
      else pads.getD (task / tasks) zeroRow) ((passEq dst pt).getD (dst.m / group * (task / tasks) + task % tasks) 0)) zeroSums

/-- The weight of a segment's groups that are padding alone. -/
def padEq (dst : Rows) (pt : List E) (segment : ℕ) : E :=
  let tasks := (dst.live + min dst.m 4 - 1) / min dst.m 4
  let groups := dst.m / min dst.m 4
  sumRange (groups - tasks) fun k ↦ (passEq dst pt).getD (groups * segment + tasks + k) 0

/-- The sums after the padding groups of the first `n` segments. -/
def padSums (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (dst : Rows) (pads : Array WRow) (pt : List E) (n : ℕ) (sums : SumsW) : SumsW :=
  (List.range n).foldl (fun sums segment ↦ addQuadW tb s rd sums (fun _ ↦ pads.getD segment zeroRow) (padEq dst pt segment)) sums

end

public section

/-- **The pass's sums** are the tasks' and the padding groups'. -/
theorem passSums_eq (tb : ℕ → ℕ → Limbs) (s : E) (rd : RoundData) (dst : Rows) (pads : Array WRow) (pt : List E) (write : ℕ → ℕ → WRow) :
    passSumsW tb s rd dst pads pt write = if (dst.live + min dst.m 4 - 1) / min dst.m 4 < dst.m / min dst.m 4 then padSums tb s rd dst pads pt dst.segments (mainSums tb s rd dst pads pt write)
      else mainSums tb s rd dst pads pt write := rfl

theorem addMul_acc (A B : Nat) (a b acc : Nat → Nat) (k : Nat) : addMul A B a b acc k = acc k ^^^ addMul A B a b (fun _ ↦ 0) k := by
  have step : ∀ (acc acc' : Nat → Nat) (i v : Nat), (∀ k, xorAt (fun j ↦ acc j ^^^ acc' j) i v k = acc k ^^^ xorAt acc' i v k) := fun acc acc' i v k ↦ by
    unfold xorAt
    rw [Function.update_apply, Function.update_apply]
    split
    · rename_i e
      subst e
      exact Nat.xor_assoc _ _ _
    · rfl
  have gen : ∀ (l : List Nat) (f : (Nat → Nat) → Nat → Nat → Nat), (∀ (acc acc' : Nat → Nat) (i : Nat), f (fun j ↦ acc j ^^^ acc' j) i = fun j ↦ acc j ^^^ f acc' i j) →
      ∀ acc acc' : Nat → Nat, l.foldl f (fun j ↦ acc j ^^^ acc' j) = fun j ↦ acc j ^^^ l.foldl f acc' j := by
    intro l f hf
    induction l with
    | nil => intro _ _; rfl
    | cons i l ih => intro acc acc'; rw [List.foldl_cons, List.foldl_cons, hf, ih]
  have h := gen (List.range A) (fun acc i ↦ (List.range B).foldl (fun acc k ↦
    let p := ProverAsm.Model.KeccakGkr.Layer.mulWide (a i) (b k)
    xorAt (xorAt acc (i + k) (p % 2 ^ 64)) (i + k + 1) (p >>> 64)) acc) (fun acc acc' i ↦ gen (List.range B) _ (fun acc acc' k ↦ by
      funext j
      rw [show xorAt (fun j ↦ acc j ^^^ acc' j) (i + k) (ProverAsm.Model.KeccakGkr.Layer.mulWide (a i) (b k) % 2 ^ 64) = fun j ↦ acc j ^^^ xorAt acc' (i + k) (ProverAsm.Model.KeccakGkr.Layer.mulWide (a i) (b k) % 2 ^ 64) j from funext (step _ _ _ _)]
      exact step _ _ _ _ _) acc acc') acc fun _ ↦ 0
  have h := congrFun h k
  simp only [Nat.xor_zero] at h
  exact h

theorem commOp_xorS : CommOp xorS zeroSums :=
  ⟨fun _ _ _ ↦ funext fun _ ↦ funext fun _ ↦ Nat.xor_assoc _ _ _, fun _ _ ↦ funext fun _ ↦ funext fun _ ↦ Nat.xor_comm _ _, fun _ ↦ funext fun _ ↦ funext fun _ ↦ Nat.zero_xor _⟩

/-- A task adds its own sums. -/
theorem taskSums_acc (M : PassModel) (sums : SumsW) (t : Nat) : taskSums M sums t = xorS sums (taskSums M zeroSums t) := by
  funext m k
  have := addMul_acc 6 3 (M.F.quadSumsPortable M.a M.c (quadRow M t) ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.width 64 roundSources m) (fun k ↦ (PowerBasis.toPoly M.tb (eqOf M t) k).toNat) (sums m) k
  exact this

/-- **The workers' sums added up** are the sums of all tasks in their order. -/
theorem slots_total (L : PassLay) (M : PassModel) {cs : List Claim} (ht : Tiles M.T 0 M.nTasks cs) :
    combine xorS zeroSums M.T (fun w ↦ (passSlot L M).val (cs.filter (·.worker == w))) = (List.range M.nTasks).foldl (taskSums M) zeroSums := by
  have e : ∀ (l : List Nat) (v : SumsW), l.foldl (taskSums M) v = fold xorS v (l.map (taskSums M zeroSums)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons t l ih => intro v; rw [List.foldl_cons, ih, taskSums_acc]; rfl
  rw [Slots.total commOp_xorS (taskSums M zeroSums) ht (fun w _ ↦ ?_), e]
  show (cs.filter (·.worker == w)).foldl (passSlot L M).claim zeroSums = _
  congr 1
  funext v c
  exact e _ v

section
variable {tb : ℕ → ℕ → Limbs} {s : E} {rd : RoundData} {T : Nat} {dst : Rows} {pads : Array WRow} {pt : List E} {wr : ℕ → ℕ → ℕ → ℕ → ℕ} {write : ℕ → ℕ → WRow}

theorem padWords_at (pads : Array WRow) {n w : ℕ} (hw : w < 4800) : padWords pads (n * 4800 + w) = pads.getD n zeroRow w := by
  unfold padWords
  rw [show (n * 4800 + w) / 4800 = n by omega, show (n * 4800 + w) % 4800 = w by omega]

/-- **The tasks' sums are the model's**, for a write with the model's words. -/
theorem tasks_sums (h : ∀ t < dst.segments * ((dst.live + min dst.m 4 - 1) / min dst.m 4), ∀ j < (passM tb s rd T dst pads pt wr).n t, ∀ w < 4800,
      (passM tb s rd T dst pads pt wr).row t j w = write ((passM tb s rd T dst pads pt wr).seg t) ((passM tb s rd T dst pads pt wr).r0 t + j) w) :
    (List.range (passM tb s rd T dst pads pt wr).nTasks).foldl (taskSums (passM tb s rd T dst pads pt wr)) zeroSums = mainSums tb s rd dst pads pt write := by
  refine foldl_range_congr _ (fun sums t ht ↦ ?_) _
  refine (addQuad_eq tb s rd sums (fun k w hw ↦ ?_) _)
  set M := passM tb s rd T dst pads pt wr with hM
  show (if k.val % M.group < M.n t then M.row t (k.val % M.group) w else M.pads (M.seg t * Layer.Pass.rowWords + w)) =
    (if k.val % M.group < M.n t then write (M.seg t) (M.r0 t + k.val % M.group) else pads.getD (M.seg t) zeroRow) w
  by_cases hk : k.val % M.group < M.n t
  · rw [ite_eq_left hk, ite_eq_left hk]
    exact h t ht _ hk w hw
  · rw [ite_eq_right hk, ite_eq_right hk]
    exact padWords_at pads hw

end

/-! ## The fold's rows -/

section
variable {tb : ℕ → ℕ → Limbs} {s : E} {src : Array WRow} {sw : ℕ → ℕ} {nSrc : Nat} {fr : Rows} {pads : Array WRow} {bd : List E}

theorem size_eqTable (bd : List E) : (eqTable bd).size = 2 ^ bd.length := ProverAsm.Model.KeccakGkr.Layer.size_eqTable bd

theorem foldRow_congr (F : PowerField) {lo lo' : Nat → Nat} {N : Nat} {o o' : Nat → (Nat → Nat) × (Nat → Nat)} (h : ∀ w < 4800, lo w = lo' w) (ho : ∀ b < N, (∀ w < 4800, (o b).1 w = (o' b).1 w) ∧ (o b).2 = (o' b).2)
    {d d' : Nat → Nat} {n : Nat} (hn : n < 4800) : F.foldRowPortable d lo N o 1600 n = F.foldRowPortable d' lo' N o' 1600 n := by
  unfold PowerField.foldRowPortable setRow
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  have e : (List.range N).foldl (fun acc b ↦ PowerField.addSplit acc (add (get lo 1600 (n % 1600)) (get (o b).1 1600 (n % 1600))) (F.split (o b).2)) (fun _ ↦ 0) =
      (List.range N).foldl (fun acc b ↦ PowerField.addSplit acc (add (get lo' 1600 (n % 1600)) (get (o' b).1 1600 (n % 1600))) (F.split (o' b).2)) fun _ ↦ 0 := by
    refine foldl_range_congr N (fun acc b hb ↦ ?_) _
    unfold PowerField.addSplit
    refine foldl_range_congr 3 (fun acc k hk ↦ ?_) _
    obtain ⟨h1, h2⟩ := ho b hb
    have a1 : lo (k * 1600 + n % 1600) = lo' (k * 1600 + n % 1600) := h _ (by omega)
    have a2 : (o b).1 (k * 1600 + n % 1600) = (o' b).1 (k * 1600 + n % 1600) := h1 _ (by omega)
    rw [h2]
    refine congrArg (fun v : Nat ↦ ProverAsm.Model.KeccakGkr.Power.addMul 1 3 (fun _ ↦ v) _ acc) ?_
    show lo _ ^^^ (o b).1 _ = lo' _ ^^^ (o' b).1 _
    rw [a1, a2]
  show lo _ ^^^ F.reduce4 _ _ = lo' _ ^^^ F.reduce4 _ _
  rw [h _ (by omega)]
  exact congrArg (fun v ↦ _ ^^^ F.reduce4 v (n / 1600)) e

/-- The layouts' sizes: each fold halves the rows. -/
theorem total_next {L : Rows} {k : ℕ} (h : LayoutOK L (k + bd.length)) : 2 ^ bd.length * ((nextL L bd).m * (nextL L bd).segments) = L.m * L.segments ∧ LayoutOK (nextL L bd) k := by
  have h1 := LayoutOK.foldl_next bd h
  refine ⟨?_, h1⟩
  have t1 := h1.total
  rw [h.total]
  unfold nextL
  rw [t1, ← pow_add, Nat.add_comm]

/-- A row that a task reads is in the table's range. -/
private theorem read_lt {k : ℕ} (hL : LayoutOK fr (k + bd.length)) {seg r j b : ℕ} (hseg : seg < (nextL fr bd).segments) (hr : r + j < (nextL fr bd).m) (hb : b < 2 ^ bd.length) :
    2 ^ bd.length * ((nextL fr bd).m * seg + r + j) + b < fr.m * fr.segments := by
  have hv : (nextL fr bd).m * seg + r + j < (nextL fr bd).m * (nextL fr bd).segments := by
    have : (nextL fr bd).m * (seg + 1) ≤ (nextL fr bd).m * (nextL fr bd).segments := Nat.mul_le_mul_left _ hseg
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  rw [← (total_next hL).1]
  calc 2 ^ bd.length * ((nextL fr bd).m * seg + r + j) + b < 2 ^ bd.length * ((nextL fr bd).m * seg + r + j + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ hv

/-- A row that a task reads is the model's. -/
private theorem rowAt_eq (hsrc : ∀ z < fr.len, ∀ w < 4800, sw (z * 4800 + w) = src.getD z zeroRow w) {u w : ℕ} (hu : u < fr.m * fr.segments) (hw : w < 4800) :
    (foldM tb sw nSrc fr bd).rowAt (padWords pads) u w = rowW fr src pads (u / fr.m) (u % fr.m) w := by
  have hs : u / fr.m < fr.segments := Nat.div_lt_of_lt_mul hu
  unfold FoldModel.rowAt rowW
  show (if u % fr.m < fr.live then sw ((fr.live * (u / fr.m) + u % fr.m) * 4800 + w) else padWords pads (u / fr.m * 4800 + w)) = _
  split
  · rename_i hlt
    refine hsrc _ ?_ w hw
    have : fr.live * (u / fr.m + 1) ≤ fr.live * fr.segments := Nat.mul_le_mul_left _ hs
    rw [Nat.mul_add, Nat.mul_one] at this
    have hl : fr.len = fr.live * fr.segments := Nat.mul_comm _ _
    rw [hl]
    omega
  · exact padWords_at pads hw

/-- Two folds of rows with the same words. -/
private theorem fold_rows (F : PowerField) {A B : ℕ → ℕ → ℕ} {e : ℕ → ℕ → ℕ} {N : ℕ} (hN : 0 < N) (h : ∀ b < N, ∀ w < 4800, A b w = B b w) {d d' : ℕ → ℕ} {n : ℕ} (hn : n < 4800) :
    F.foldRowPortable d (A 0) (N - 1) (fun b ↦ (A (b + 1), e (b + 1))) 1600 n = F.foldRowPortable d' (B 0) (N - 1) (fun b ↦ (B (b + 1), e (b + 1))) 1600 n := by
  have hb : ∀ b < N - 1, (∀ w < 4800, A (b + 1) w = B (b + 1) w) ∧ e (b + 1) = e (b + 1) := fun b hb ↦ ⟨h (b + 1) (by omega), rfl⟩
  exact foldRow_congr F (lo := A 0) (lo' := B 0) (N := N - 1) (o := fun b ↦ (A (b + 1), e (b + 1))) (o' := fun b ↦ (B (b + 1), e (b + 1))) (h 0 hN) hb (d := d) (d' := d') (n := n) hn

/-- The model's row, its rows by their number in the table. -/
private theorem foldWriteW_eq (seg r : ℕ) : foldWriteW tb s src fr pads bd seg r =
    (fieldOf tb s).foldRowPortable zeroRow (rowW fr src pads ((2 ^ bd.length * ((nextL fr bd).m * seg + r) + 0) / fr.m) ((2 ^ bd.length * ((nextL fr bd).m * seg + r) + 0) % fr.m)) (2 ^ bd.length - 1)
      (fun b ↦ (rowW fr src pads ((2 ^ bd.length * ((nextL fr bd).m * seg + r) + (b + 1)) / fr.m) ((2 ^ bd.length * ((nextL fr bd).m * seg + r) + (b + 1)) % fr.m), toPolyWords tb ((eqTable bd).getD (b + 1) 0))) 1600 := by
  have e := size_eqTable bd
  unfold foldWriteW
  dsimp only
  rw [e]
  rfl

/-- The write of a task, its rows by their number in the table. -/
private theorem foldWr_eq (F : PowerField) (p : ℕ → ℕ) (seg r j : ℕ) : foldWr F (foldM tb sw nSrc fr bd) p seg r j =
    F.foldRowPortable (fun _ ↦ 0) ((foldM tb sw nSrc fr bd).rowAt p (2 ^ bd.length * ((nextL fr bd).m * seg + r + j) + 0)) (2 ^ bd.length - 1)
      (fun b ↦ ((foldM tb sw nSrc fr bd).rowAt p (2 ^ bd.length * ((nextL fr bd).m * seg + r + j) + (b + 1)), toPolyWords tb ((eqTable bd).getD (b + 1) 0))) 1600 := rfl

/-- **A row that a task writes is the model's.** `sw` are the table's words: `src`'s rows in the layout `fr`. -/
theorem foldRow_eq {k : ℕ} (hL : LayoutOK fr (k + bd.length))
    (hsrc : ∀ z < fr.len, ∀ w < 4800, sw (z * 4800 + w) = src.getD z zeroRow w) {seg r j w : ℕ} (hseg : seg < (nextL fr bd).segments) (hr : r + j < (nextL fr bd).m) (hw : w < 4800) :
    foldWr (fieldOf tb s) (foldM tb sw nSrc fr bd) (padWords pads) seg r j w = foldWriteW tb s src fr pads bd seg (r + j) w := by
  rw [foldWr_eq, foldWriteW_eq, ← Nat.add_assoc ((nextL fr bd).m * seg) r j]
  exact fold_rows (fieldOf tb s) (A := fun b ↦ (foldM tb sw nSrc fr bd).rowAt (padWords pads) (2 ^ bd.length * ((nextL fr bd).m * seg + r + j) + b))
    (B := fun b ↦ rowW fr src pads ((2 ^ bd.length * ((nextL fr bd).m * seg + r + j) + b) / fr.m) ((2 ^ bd.length * ((nextL fr bd).m * seg + r + j) + b) % fr.m))
    (e := fun b ↦ toPolyWords tb ((eqTable bd).getD b 0)) (Nat.two_pow_pos _) (fun b hb w hw ↦ rowAt_eq hsrc (read_lt hL hseg hr hb) hw) hw

/-- **The rows that a task reads**: in the table, or its segment's padding row. -/
theorem fold_bounds {k : ℕ} (hL : LayoutOK fr (k + bd.length)) {seg r j b nP : ℕ} (hseg : seg < (nextL fr bd).segments) (hr : r + j < (nextL fr bd).m) (hb : b < 2 ^ bd.length)
    (hn : fr.len * 4800 ≤ nSrc) (hP : 4800 * fr.segments ≤ nP) (h64 : fr.m * fr.segments < 2 ^ 64) :
    let u := 2 ^ bd.length * ((nextL fr bd).m * seg + r + j) + b
    u < 2 ^ 64 ∧ if u % fr.m < fr.live then (fr.live * (u / fr.m) + u % fr.m + 1) * 4800 ≤ nSrc else (u / fr.m + 1) * 4800 ≤ nP := by
  intro u
  have hu : u < fr.m * fr.segments := read_lt hL hseg hr hb
  have hs : u / fr.m < fr.segments := Nat.div_lt_of_lt_mul hu
  refine ⟨by omega, ?_⟩
  split
  · have h1 : fr.live * (u / fr.m + 1) ≤ fr.live * fr.segments := Nat.mul_le_mul_left _ hs
    rw [Nat.mul_add, Nat.mul_one] at h1
    have h2 : fr.len = fr.live * fr.segments := Nat.mul_comm _ _
    have h3 : fr.live * (u / fr.m) + u % fr.m + 1 ≤ fr.len := by omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ h3) hn
  · refine Nat.le_trans ?_ hP
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hs

end

end

#guard_axioms slots_total
#guard_axioms tasks_sums
#guard_axioms foldRow_eq
#guard_axioms fold_bounds

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
