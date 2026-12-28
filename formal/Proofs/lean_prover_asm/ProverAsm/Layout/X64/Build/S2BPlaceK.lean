module

public import ProverAsm.Layout.X64.Build.S2BWinL
public import ProverAsm.Layout.X64.Build.S2End

/-!
# `split_stack` (S2), its placement loop: the model's facts

The placement loop takes the sorted pairs (`placedOrder`) in turn and runs `carve` on them, from the `210` empty
windows (`initW`) and no slot placed. After pair `t` the windows in memory are `carve`'s on the first `t` pairs
(`CarveAt`), the stack's buffer at ghost 95 (`baQ`).

- `carve_append`, `carve_take`: `carve` on a list's parts;
- `initW`, `baQ`, `CarveAt`;
- `winsAt_init`: the windows `(8, 0)` are `initW`;
- `winsAt_set`: the column's window written;
- `fresh2_inAt`: a region inside a block, not the cut's last.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (Win Buf carve placedOrder)
open LeanVM.Protocol.Verifier (Placement)

@[expose] public section

/-- **`carve` on two lists**: on the first, then on the second from its result. -/
theorem carve_append (qLen : Nat) : ∀ (l1 l2 : List (Nat × Placement)) (wins : Array Win) (placed : Nat),
    carve qLen (l1 ++ l2) wins placed = (carve qLen l1 wins placed).bind fun r => carve qLen l2 r.1 r.2
  | [], _, _, _ => rfl
  | (i, p) :: rest, l2, wins, placed => by
    simp only [List.cons_append, carve]
    split
    · exact carve_append qLen rest l2 _ _
    · rfl

/-- **`carve` on the first `t + 1` pairs**: on the first `t`, then at pair `t`. -/
theorem carve_take {qLen t : Nat} {l : List (Nat × Placement)} (ht : t < l.length) {wins : Array Win}
    {placed : Nat} {r : Array Win × Nat} (h : carve qLen (l.take t) wins placed = some r) :
    carve qLen (l.take (t + 1)) wins placed = carve qLen [l[t]] r.1 r.2 := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, carve_append, h]
  rfl

/-- **`carve` from pair `t` on**: the whole list's result, from the first `t` pairs'. -/
theorem carve_drop' {qLen t : Nat} {l : List (Nat × Placement)} {wins : Array Win} {placed : Nat}
    {r r' : Array Win × Nat} (h : carve qLen l wins placed = some r) (ht : carve qLen (l.take t) wins placed = some r') :
    carve qLen (l.drop t) r'.1 r'.2 = some r := by
  rw [← List.take_append_drop t l, carve_append, ht] at h
  exact h

/-- `carve` keeps the windows' count. -/
theorem carve_size {qLen : Nat} : ∀ (l : List (Nat × Placement)) (wins : Array Win) (placed : Nat)
    {r : Array Win × Nat}, carve qLen l wins placed = some r → r.1.size = wins.size
  | [], _, _, _, h => by cases h; rfl
  | (i, p) :: rest, wins, placed, r, h => by
    simp only [carve] at h
    split at h
    · rw [carve_size rest _ _ h, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    · cases h

/-- The `210` empty windows `carve` starts from. -/
def initW : Array Win := Array.replicate 210 Win.empty

/-- The buffers' addresses with the stack's at `q`. -/
def baQ (q : BitVec 64) : BufAddrs := ⟨q, fun _ => 0, fun _ => 0⟩

/-- **The windows `(8, 0)` are `initW`**. -/
theorem winsAt_init {d : DataMem} {wa q : BitVec 64} (h : ∀ c < 210, WinE d wa c) : WinsAt d wa (baQ q) initW := by
  refine ⟨rfl, fun c hc => ⟨?_, fun h0 => ?_⟩⟩
  · have hc' : c < 210 := hc
    have := (h c hc').2
    simpa [initW, Win.empty] using this
  · simp [initW, Win.empty] at h0

/-- **The column's window written**: its length `len` at `16 c + 8` and its address at `16 c`, the others kept. -/
theorem winsAt_set {d d' : DataMem} {wa q : BitVec 64} {wins : Array Win} (hw : WinsAt d wa (baQ q) wins) {c : Nat}
    (hc : c < 210) {off0 len : Nat}
    (hl : UsizeAt d' (off wa (16 * c + 8)) len) (ha : UsizeAt d' (off wa (16 * c)) (q + BitVec.ofNat 64 (8 * off0)).toNat)
    (hk : ∀ c' < 210, c' ≠ c → ∀ i < 16, d'.get? (wa + BitVec.ofNat 64 (16 * c' + i)) =
      d.get? (wa + BitVec.ofNat 64 (16 * c' + i))) :
    WinsAt d' wa (baQ q) (wins.set! c ⟨.stack, off0, len⟩) := by
  obtain ⟨hs, hw⟩ := hw
  have hs' : (wins.set! c ⟨.stack, off0, len⟩).size = nCols := by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hs]
  refine ⟨hs', fun c' hc' => ?_⟩
  have hc'' : c' < 210 := by rw [hs'] at hc'; exact hc'
  have hcw : c' < wins.size := by rw [hs]; exact hc''
  by_cases he : c' = c
  · subst he
    simp only [Array.set!, Array.setIfInBounds, hcw, ↓reduceDIte, Array.getElem_set_self]
    exact ⟨hl, fun _ => ha⟩
  · have hget : (wins.set! c ⟨.stack, off0, len⟩)[c'] = wins[c'] := by
      simp only [Array.set!, Array.setIfInBounds]
      split <;> simp [Array.getElem_set, Ne.symm he]
    rw [hget]
    have keep : ∀ o, o + 8 ≤ 16 → ∀ {x : Nat}, UsizeAt d (off wa (16 * c' + o)) x → UsizeAt d' (off wa (16 * c' + o)) x :=
      fun o ho x hu => ProverAsm.Runtime.usizeAt_congr hu fun i hi => by
        unfold off
        rw [addr_add, Nat.add_assoc]
        exact hk c' hc'' he (o + i) (by omega)
    obtain ⟨h1, h2⟩ := hw c' hcw
    exact ⟨keep 8 (by omega) h1, fun hn => by simpa using keep 0 (by omega) (by simpa using h2 hn)⟩

section
variable [Kraken.Labels] {S : Nat} {σs : RtState} {m0 : MachineData}

omit [Kraken.Labels] in
/-- **A region inside a block handed out along the fragment, born at a cut**, before regions that are already
`Fresh2`: `Fresh2` from it on. Each region before it is the start's bytes or apart from the block. -/
theorem fresh2_inAt {Out : BitVec 64 → Prop} (hO : OutOk S σs m0 Out) {B : Cut2}
    {g' : Nat → BitVec 64} {p : Nat} (hborn : p ∈ B.born) {xb : BitVec 64} {xn : Nat}
    (hb : (B.regions g')[p]? = some (xb, xn)) (hpos : 0 < xn) (hnw : NoWrap xb xn) {y : BitVec 64 × Nat}
    (hin : ∀ j < xn, InRange y.1 y.2 (xb + BitVec.ofNat 64 j)) {σ : RtState} {d : MachineData}
    (hf : FreshB σs σ m0 y d)
    (hreg : ∀ r2 b2 n2, r2 < p → (B.regions g')[r2]? = some (b2, n2) →
      (0 < n2 ∧ ∀ j < n2, ¬ σs.own (b2 + BitVec.ofNat 64 j) ∧ (m0.dmem.get? (b2 + BitVec.ofNat 64 j)).isSome) ∨
      (0 < n2 ∧ ∀ q, InRange y.1 y.2 q → ¬ InRange b2 n2 q))
    (hrest : Fresh2 m0 d Out B g' (p + 1)) : Fresh2 m0 d Out B g' p := by
  intro r hr b' n' hb'
  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
  swap
  · exact hrest r hlt b' n' hb'
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  obtain ⟨⟨-, -, hmap, -, hsrc⟩, -⟩ := hf
  have hsrc' : ∀ i < xn, σs.own (xb + BitVec.ofNat 64 i) ∨ Unm m0 (xb + BitVec.ofNat 64 i) := fun i hi => by
    obtain ⟨t, ht, he⟩ := inRange_eq (hin i hi)
    rw [he]
    exact hsrc t ht
  refine ⟨fun i hi => ?_, hnw, fun r2 b2 n2 hne hb2 hro => ?_, fun h' => absurd hborn h', fun _ i hi => .inl (hO.own _ (hsrc' i hi))⟩
  · obtain ⟨j, hj, he⟩ := inRange_eq (hin i hi)
    rw [he]
    exact hmap j hj
  · rcases Nat.lt_or_gt_of_ne hne with hlt2 | hgt
    · have hn2 : 0 < n2 := by rcases hreg r2 b2 n2 hlt2 hb2 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
      refine Classical.byContradiction fun hap => ?_
      obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hpos hn2 hap
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
      rcases hreg r2 b2 n2 hlt2 hb2 with ⟨-, hs⟩ | ⟨-, hap'⟩
      · obtain ⟨ho, hsome⟩ := hs j hj
        rw [← hj'] at ho hsome
        exact src_quiet (hsrc' i hi) ho hsome
      · exact hap' _ (hin i hi) (by rw [hj']; exact inR _ hj)
    · have := (hrest r2 (by omega) b2 n2 hb2).2.2.1 p xb xn (Ne.symm hne) hb hro.symm
      unfold Apart at this ⊢
      omega

end

end

end ProverAsm.Layout.X64.Build
