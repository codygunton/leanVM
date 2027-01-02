module

public import ProverAsm.Model.Bus.Stages
public import ProverAsm.Model.Gkr.Products.Build
public import ProverAsm.Model.Gkr.Vertical.Base
public import ProverAsm.Model.Bus.Leaves.SpecStack
public import ProverAsm.Contract.Bus.Equiv
import ProverAsm.Model.Hints.Dlog
import NativeProver.Transcript.Bytes
import ProverAsm.Heavy

/-!
# How many scalars the bus sends

`Sends n p Q`: each run of `p` sends `n` scalars, and its value has `Q`. The rules are `Sends.bind` and its like. With them:

- `sends_products`: the three trees' walk sends `productsSends D` scalars, and its point has `D` coordinates, for trees of `2 ^ D` leaves;
- `sends_busAt`: `l` steps of the bus send `busSends L l` scalars, `0` before the walk. The leaves have the right number by `size_sideLeaves`;
- `productsSends_le`: the numbers are small.
-/

namespace ProverAsm.Model.Bus.Stages

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open ProverAsm.Statement.Bus (productsA transcriptRun)
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Model.Gkr (treeLevel getD_treeLayers size_treeLevel_pow length_addCoeffs length_sumCoeffs)
open ProverAsm.Model.Bus.Leaves (total kOf)

@[expose] public section

/-- **Each run of `p` sends `n` scalars**, 24 bytes each, and ends in a value with `Q`. -/
def Sends {α : Type} (n : Nat) (p : Script α) (Q : α → Prop) : Prop := ∀ sp x sp' bytes, transcriptRun p sp = some (x, sp', bytes) → bytes.length = 24 * n ∧ Q x

/-- A step of the walk of `h` levels from a point of `p` coordinates: `2 ^ h` scalars a round, then the three trees' children. -/
def stepSends (h p : Nat) : Nat := 2 ^ h * p + 3 * 2 ^ h

/-- The walk from `n` levels above the leaves of trees of depth `D`. -/
def walkSends (D : Nat) : Nat → Nat
  | 0 => 0
  | 1 => stepSends 1 (D - 1)
  | n + 2 => if n % 2 = 1 then stepSends 1 (D - (n + 2)) + walkSends D (n + 1) else stepSends 2 (D - (n + 2)) + walkSends D n

/-- The two roots and the walk. -/
def productsSends (D : Nat) : Nat := 2 + walkSends D D

/-- **The scalars that the bus has sent after `l` steps**: the walk's, the framework's five values, the bytecode's share, two scalars for each of its rounds, and its last slot. -/
def busSends (L : Layout) : Nat → Nat
  | 0 => 0
  | 1 => productsSends (busDepth L)
  | 2 => productsSends (busDepth L) + 5
  | _ => productsSends (busDepth L) + 5 + (1 + 2 * busBits + 1)

end

public section

section
variable {α β σ : Type} {n m : Nat} {Q : α → Prop} {R : β → Prop}

theorem Sends.ret {a : α} (h : Q a) : Sends 0 (.ret a) Q := fun sp x sp' bytes hr ↦ by
  simp only [transcriptRun, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, -, rfl⟩ := hr
  exact ⟨rfl, h⟩

theorem Sends.bind {p : Script α} {f : α → Script β} (h : Sends n p Q) (hf : ∀ x, Q x → Sends m (f x) R) : Sends (n + m) (p.bind f) R := fun sp y sp' bytes hr ↦ by
  rw [transcriptRun_bind] at hr
  obtain ⟨⟨x, sp1, b1⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨y', sp2, b2⟩, h2, hr⟩ := Option.map_eq_some_iff.mp hr
  simp only [Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl, rfl⟩ := hr
  obtain ⟨g1, g2⟩ := h _ _ _ _ h1
  obtain ⟨g3, g4⟩ := hf x g2 _ _ _ _ h2
  exact ⟨by rw [List.length_append, g1, g3]; omega, g4⟩

theorem Sends.mono {p : Script α} {Q' : α → Prop} (h : Sends n p Q) (hm : n = m) (hq : ∀ x, Q x → Q' x) : Sends m p Q' := fun sp x sp' bytes hr ↦ by
  obtain ⟨h1, h2⟩ := h sp x sp' bytes hr
  exact ⟨hm ▸ h1, hq x h2⟩

theorem sends_sendList : ∀ xs : List E, Sends xs.length (Script.sendList xs) fun _ ↦ True
  | [] => .ret trivial
  | x :: xs => fun sp y sp' bytes hr ↦ by
    rw [Script.sendList, transcriptRun] at hr
    obtain ⟨⟨y', sp1, b1⟩, h1, hr⟩ := Option.map_eq_some_iff.mp hr
    simp only [Prod.mk.injEq] at hr
    obtain ⟨-, -, rfl⟩ := hr
    have := (sends_sendList xs _ _ _ _ h1).1
    have h24 : ProverAsm.Statement.Transcript.scalarSize = 24 := rfl
    exact ⟨by rw [List.length_append, this, NativeProver.Transcript.length_toBytes, List.length_cons]; omega, trivial⟩

theorem sends_sendE (x : E) : Sends 1 (Script.sendE x) fun _ ↦ True := sends_sendList [x]

theorem sends_sampleE : Sends 0 Script.sampleE fun _ ↦ True := fun sp x sp' bytes hr ↦ by
  simp only [Script.sampleE, transcriptRun, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨-, -, rfl⟩ := hr
  exact ⟨rfl, trivial⟩

theorem sends_sampleN : ∀ n, Sends 0 (Script.sampleN n) fun xs ↦ xs.length = n
  | 0 => .ret rfl
  | n + 1 => by
    show Sends 0 (Script.sampleE.bind fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)) _
    exact sends_sampleE.bind fun x _ ↦ (sends_sampleN n).bind (m := 0) fun xs h ↦ .ret (by simp [h])

/-- **A sumcheck** of rounds with `c` scalars on the wire, for a state with the invariant `I`, which counts the rounds left, and for modes with `M`. -/
theorem sends_sumcheck {round : σ → List E} {fold : σ → E → σ} (I : Nat → σ → Prop) (M : Option E → Prop) {c : Nat} (hr : ∀ n m st, I (n + 1) st → M m → (wire m (round st)).length = c)
    (hf : ∀ n st r, I (n + 1) st → I n (fold st r)) : ∀ (modes : List (Option E)) (st : σ), (∀ m ∈ modes, M m) → I modes.length st →
      Sends (c * modes.length) (sumcheckBy round fold modes st) fun r ↦ r.1.length = modes.length ∧ I 0 r.2
  | [], st, _, h => .ret ⟨rfl, h⟩
  | m :: modes, st, hm, h => by
    rw [sumcheckBy]
    refine ((sends_sendList (wire m (round st))).bind fun _ _ ↦ sends_sampleE.bind fun r _ ↦
      (sends_sumcheck I M hr hf modes (fold st r) (fun m' h' ↦ hm m' (List.mem_cons_of_mem _ h')) (hf _ _ _ h)).bind (m := 0) fun x hx ↦ .ret ⟨by simp [hx.1], hx.2⟩).mono ?_ fun _ h ↦ h
    rw [hr _ _ _ h (hm m List.mem_cons_self), List.length_cons, Nat.mul_succ]
    omega

end

/-! ## The walk -/

theorem length_mulLine (a b : E) (P : List E) : (mulLine a b P).length = P.length + 1 := by
  simp [mulLine, length_addCoeffs, scaleCoeffs]

theorem length_lineProd' (h : Nat) (t : Array E) (b : Nat) : (lineProd h t b).length = 2 ^ h + 1 := by
  have key : ∀ (m : Nat) (f : (j : Nat) → j < m → List E → List E), (∀ j hj P, (f j hj P).length = P.length + 1) → (Nat.fold m f [1]).length = m + 1 := fun m ↦ by
    induction m with
    | zero => exact fun _ _ ↦ by rw [Nat.fold_zero]; rfl
    | succ m ih => exact fun f hf ↦ by rw [Nat.fold_succ, hf, ih _ fun _ _ _ ↦ hf _ _ _]
  exact key _ _ fun _ _ _ ↦ length_mulLine _ _ _

theorem length_gkrRound (h : Nat) (c : E) (st : GkrFold) : (gkrRound h c st).length = 2 ^ h + 1 :=
  length_sumCoeffs _ _ _ fun b _ ↦ by simp [scaleCoeffs, length_addCoeffs, length_lineProd']

/-- The three layers of a step have `2 ^ (h + n)` entries where `n` rounds are left. -/
def Folded (h n : Nat) (st : GkrFold) : Prop := st.t₀.size = 2 ^ (h + n) ∧ st.t₁.size = 2 ^ (h + n) ∧ st.t₂.size = 2 ^ (h + n)

theorem Folded.step {h n : Nat} {st : GkrFold} (r : E) (hs : Folded h (n + 1) st) : Folded h n (gkrFold h st r) := by
  have key : ∀ t : Array E, t.size = 2 ^ (h + (n + 1)) → (foldStride h r t).size = 2 ^ (h + n) := fun t ht ↦ by
    rw [foldStride, Array.size_ofFn, ht, ← Nat.add_assoc, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
  exact ⟨key _ hs.1, key _ hs.2.1, key _ hs.2.2⟩

/-- **A step of the walk.** -/
theorem sends_step {t₀ t₁ t₂ : Array E} {h : Nat} {s : GkrState} (h0 : Folded h s.point.length ⟨t₀, t₁, t₂, s.point⟩) :
    Sends (stepSends h s.point.length) (gkrStepA t₀ t₁ t₂ h s) fun s' ↦ s'.point.length = s.point.length + h := by
  unfold gkrStepA
  have hp : s.point.length = (s.point.map some).length := by rw [List.length_map]
  refine (sends_sampleE.bind fun c _ ↦ (sends_sumcheck (c := 2 ^ h) (Folded h) (fun m ↦ ∃ e, m = some e) (fun n m st _ ⟨e, he⟩ ↦ ?_) (fun n st r ↦ Folded.step r) (s.point.map some) _ (fun m hm ↦ ?_) (hp ▸ h0)).bind
    (m := 3 * 2 ^ h) fun r ⟨hr1, hr2⟩ ↦ ?_).mono (by rw [← hp, stepSends, Nat.zero_add]) fun _ h ↦ h
  · rw [he, wire, List.length_drop, length_gkrRound, Nat.add_sub_cancel]
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hm
    exact ⟨e, rfl⟩
  · obtain ⟨g0, g1, g2⟩ := hr2
    refine ((sends_sendList r.2.t₀.toList).bind fun _ _ ↦ (sends_sendList r.2.t₁.toList).bind fun _ _ ↦ (sends_sendList r.2.t₂.toList).bind fun _ _ ↦ (sends_sampleN h).bind (m := 0) fun y hy ↦ .ret ?_).mono ?_ fun _ h ↦ h
    · rw [List.length_append, hy, hr1, ← hp, Nat.add_comm]
    · rw [Array.length_toList, Array.length_toList, Array.length_toList, g0, g1, g2, Nat.add_zero]
      omega

/-- **The walk from `n` levels above the leaves**, where layer `k` of each tree has `2 ^ (D - k)` entries. -/
theorem sends_layers {A₀ A₁ A₂ : List (Array E)} {D : Nat} (hA : ∀ k ≤ D, (A₀.getD k #[]).size = 2 ^ (D - k) ∧ (A₁.getD k #[]).size = 2 ^ (D - k) ∧ (A₂.getD k #[]).size = 2 ^ (D - k)) :
    ∀ (n : Nat) (s : GkrState), n ≤ D → s.point.length = D - n → Sends (walkSends D n) (gkrLayersA A₀ A₁ A₂ n s) fun s' ↦ s'.point.length = D
  | 0, s, _, hs => .ret hs
  | 1, s, hn, hs => by
    obtain ⟨g0, g1, g2⟩ := hA 0 (by omega)
    have e : D - 0 = 1 + s.point.length := by omega
    rw [e] at g0 g1 g2
    exact ((sends_step ⟨g0, g1, g2⟩).bind (m := 0) fun s' h' ↦ .ret (h'.trans (by omega))).mono (by rw [walkSends, hs, Nat.add_zero]) fun _ h ↦ h
  | n + 2, s, hn, hs => by
    unfold gkrLayersA walkSends
    split
    · obtain ⟨g0, g1, g2⟩ := hA (n + 1) (by omega)
      have e : D - (n + 1) = 1 + s.point.length := by omega
      rw [e] at g0 g1 g2
      rw [← hs]
      exact (sends_step ⟨g0, g1, g2⟩).bind fun s' h' ↦ sends_layers hA (n + 1) s' (by omega) (by omega)
    · obtain ⟨g0, g1, g2⟩ := hA n (by omega)
      have e : D - n = 2 + s.point.length := by omega
      rw [e] at g0 g1 g2
      rw [← hs]
      exact (sends_step ⟨g0, g1, g2⟩).bind fun s' h' ↦ sends_layers hA n s' (by omega) (by omega)

/-- **The walk of the three trees** of `2 ^ D` leaves each: its scalars, and its point has `D` coordinates. -/
theorem sends_products {D : Nat} {P : Fin 3 → Array E} (hP : ∀ i, (P i).size = 2 ^ D) : Sends (productsSends D) (productsA D P) fun g ↦ g.1.length = D := by
  have hA : ∀ i, ∀ k ≤ D, ((treeLayers D (P i)).getD k #[]).size = 2 ^ (D - k) := fun i k hk ↦ by rw [getD_treeLayers _ _ _ hk, size_treeLevel_pow (hP i) hk]
  refine (((sends_sendE _).bind fun _ _ ↦ (sends_sendE _).bind fun _ _ ↦ (sends_layers (fun k hk ↦ ⟨hA 0 k hk, hA 1 k hk, hA 2 k hk⟩) D ⟨_, []⟩ le_rfl (Nat.sub_self D).symm).bind (m := 0) fun s hs ↦
    .ret (Q := fun g : E × List E × List E ↦ g.2.1.length = D) hs).bind (m := 0) fun g hg ↦ .ret hg).mono ?_ fun _ h ↦ h
  rw [productsSends]
  omega

/-! ## The leaves -/

/-- **A stack's log-size** is that of its blocks' total. -/
theorem stackOffsets_snd (ks : List Nat) : (stackOffsets ks).2 = log2Ceil (total ks) := by
  have := ProverAsm.Model.Bus.Leaves.placeFold_snd (fun i ↦ 2 ^ ks.getD i 0) ((List.range ks.length).mergeSort fun i j ↦
    decide (ks.getD j 0 < ks.getD i 0) || (decide (ks.getD i 0 = ks.getD j 0) && decide (i ≤ j))) (List.replicate ks.length 0, 0)
  refine (congrArg log2Ceil this).trans (congrArg log2Ceil ?_)
  rw [Nat.zero_add, ((List.mergeSort_perm _ _).map _).sum_eq, total]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [List.length_map] at h2
  simp [List.getD_eq_getElem?_getD, h2]

/-- The log-size of a stack holds its blocks. -/
theorem total_le (ks : List Nat) : total ks ≤ 2 ^ (stackOffsets ks).2 := by
  rw [stackOffsets_snd]
  exact ProverAsm.Model.Hints.le_pow_log2Ceil _

/-- **A side's stacked leaves**, whose blocks fit. -/
theorem size_stackA {ks : List Nat} {tab : Nat → Array E} {D : Nat} (hsz : ∀ b < ks.length, (tab b).size = 2 ^ kOf ks b) (h : total ks ≤ 2 ^ D) : (stackA ks tab D).size = 2 ^ D := by
  have hb : ((blockOrder ks).foldl (fun acc b ↦ acc ++ tab b) #[]).size = total ks := by
    rw [ProverAsm.Model.Bus.Leaves.size_foldl_append, Array.size_empty, Nat.zero_add, List.map_congr_left fun b hb ↦ hsz b (ProverAsm.Model.Bus.Leaves.blockOrder_lt ks hb),
      ((ProverAsm.Model.Bus.Leaves.blockOrder_perm ks).map _).sum_eq, total]
    congr 1
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp only [List.length_map] at h2
    simp [List.getD_eq_getElem?_getD, h2]
  rw [stackA, Array.size_append, hb, Array.size_replicate]
  omega

/-- **Each tree has `2 ^ busDepth L` leaves**, where no side needs more than the push side. -/
theorem size_sideLeaves (L : Layout) (cols : Array (Array K)) (w : List E) (beta : E) (h1 : total (sideLogs [0, L.logMemory, L.logBytecode] L.pull) ≤ 2 ^ busDepth L) (h2 : total (sideLogs [] L.count) ≤ 2 ^ busDepth L) :
    ∀ i, (sideLeaves L cols w beta i).size = 2 ^ busDepth L := by
  have tbl : ∀ (fw : List Nat) (Bs : List BusBlock) (k : Nat) (beta : E) (w : List E), k < Bs.length → (tableTabA cols beta w (Bs.getD k default)).size = 2 ^ kOf (sideLogs fw Bs) (k + fw.length) := fun fw Bs k beta w hk ↦ by
    have e : kOf (sideLogs fw Bs) (k + fw.length) = Bs[k].logRows := by
      rw [kOf, sideLogs, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel, List.getElem?_map, List.getElem?_eq_getElem hk]
      rfl
    rw [tableTabA, Array.size_ofFn, e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rfl
  have len : ∀ (fw : List Nat) (Bs : List BusBlock), (sideLogs fw Bs).length = Bs.length + fw.length := fun fw Bs ↦ by rw [sideLogs, List.length_append, List.length_map, Nat.add_comm]
  have h0 : total (sideLogs [0, L.logMemory, L.logBytecode] L.push) ≤ 2 ^ busDepth L := total_le _
  intro i
  match i with
  | 0 =>
    refine size_stackA (fun b hb ↦ ?_) h0
    rw [len] at hb
    match b with
    | 0 => rfl
    | 1 => exact Array.size_ofFn
    | 2 => exact Array.size_ofFn
    | b + 3 => exact tbl [0, L.logMemory, L.logBytecode] _ _ _ _ (by simp only [List.length_cons, List.length_nil] at hb; omega)
  | 1 =>
    refine size_stackA (fun b hb ↦ ?_) h1
    rw [len] at hb
    match b with
    | 0 => rfl
    | 1 => exact Array.size_ofFn
    | 2 => exact Array.size_ofFn
    | b + 3 => exact tbl [0, L.logMemory, L.logBytecode] _ _ _ _ (by simp only [List.length_cons, List.length_nil] at hb; omega)
  | 2 =>
    refine size_stackA (fun b hb ↦ ?_) h2
    rw [len] at hb
    exact tbl [] _ _ _ _ hb

/-! ## The bus -/

/-- **The bytecode's rounds**: two scalars each, for any tables. -/
theorem sends_shareRounds (r : Nat) (st : Array E × Array E) : Sends (2 * r) (sumcheckBy prodRound prodFold (List.replicate r none) st) fun _ ↦ True := by
  refine (sends_sumcheck (c := 2) (fun _ _ ↦ True) (fun m ↦ m = none) (fun n m st _ hm ↦ ?_) (fun _ _ _ _ ↦ trivial) _ st (fun m hm ↦ List.eq_of_mem_replicate hm) trivial).mono (by rw [List.length_replicate]) fun _ _ ↦ trivial
  rw [hm, wire, List.length_cons, List.length_drop, prodRound, length_sumCoeffs 3 _ _ fun _ _ ↦ by simp]

/-- **The bus after `l` steps** has sent `busSends L l` scalars; its slot weights are sixteen, and its point has as many coordinates as the trees are deep once the walk is done. -/
theorem sends_busAt {L : Layout} {cols : Array (Array K)} (hL : ∀ w beta i, (sideLeaves L cols w beta i).size = 2 ^ busDepth L) :
    ∀ l ≤ 3, Sends (busSends L l) (busAt L cols l) fun s ↦ s.w.length = 2 ^ busBits ∧ (1 ≤ l → s.point.length = busDepth L)
  | 0, _ => (sends_sampleN _).bind (m := 0) fun w hw ↦ sends_sampleE.bind (m := 0) fun beta _ ↦ .ret ⟨hw, fun h ↦ absurd h (by decide)⟩
  | 1, _ => ((sends_busAt hL 0 (by decide)).bind fun s hs ↦ (sends_products (hL s.w s.beta)).bind (m := 0) fun g hg ↦ .ret ⟨hs.1, fun _ ↦ hg⟩).mono (by simp only [busSends]; omega) fun _ h ↦ h
  | 2, _ => (sends_busAt hL 1 (by decide)).bind fun s hs ↦ (sends_sendList _).bind (m := 0) fun _ _ ↦ .ret ⟨hs.1, fun _ ↦ hs.2 le_rfl⟩
  | 3, _ => (sends_busAt hL 2 (by decide)).bind fun s hs ↦ ((sends_sendE _).bind fun _ _ ↦ (sends_shareRounds _ _).bind fun _ _ ↦ sends_sendE _).bind (m := 0) fun _ _ ↦ .ret ⟨hs.1, fun _ ↦ hs.2 (by decide)⟩

/-- **The walk's scalars are few**: each step takes a level or two, for at most `4 * (D + 3)` scalars. -/
theorem walkSends_le (D : Nat) : ∀ n, walkSends D n ≤ 4 * (D + 3) * n
  | 0 => Nat.zero_le _
  | 1 => by rw [walkSends, stepSends]; omega
  | n + 2 => by
    have h1 := walkSends_le D (n + 1)
    have h2 := walkSends_le D n
    rw [walkSends]
    have e1 : 4 * (D + 3) * (n + 1) = 4 * (D + 3) * n + 4 * (D + 3) := Nat.mul_succ _ _
    have e2 : 4 * (D + 3) * (n + 2) = 4 * (D + 3) * n + 4 * (D + 3) + 4 * (D + 3) := by rw [Nat.mul_succ, Nat.mul_succ]
    split <;> rw [stepSends] <;> omega

#guard_axioms sends_busAt
#guard_axioms walkSends_le

end

end ProverAsm.Model.Bus.Stages
