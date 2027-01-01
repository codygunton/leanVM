module

public import ProverAsm.Commit.X64.Rows.DedupRun
public import ProverAsm.Commit.X64.RebuildNext.Contract
public import ProverX64V3Clmul.Ntt.RowsDisp.Run
import ProverAsm.Heavy

/-!
# `rows` of a codeword that keeps nothing: the arguments of `Rebuild::run`'s job

`Cosets g subs i cs`: the first `i` sub-blocks are in the cosets `cs`; a coset is its first sub-block, the number of its
sub-blocks, and the address of its rows. `rebuildJob` is the job that the code makes of them, `rebuildJob_shape` its shape,
from `RebuildOk`: the plan rebuilds from the lanes, and the message has the lanes' length.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RebuildNext (IsRun)
open ProverAsm.Model.Ntt (dedupConsec)
open ProverX64V3Clmul.Ntt.Rebuild (RbArgs)

set_option Elab.async false

@[expose] public section

/-- **The plan rebuilds from the lanes**, and the message has the length of `nl` lanes: what `Rebuild::new` asserts. -/
structure RebuildOk (N start deep maxG nl n len : Nat) : Prop where
  start_lt : start < deep
  deep_le : deep ≤ N
  N_le : N ≤ 63
  n8 : n % 8 = 0
  n0 : 0 < n
  three : 3 ≤ N - deep
  max : deep - start ≤ maxG
  few : deep - start ≤ 50
  block : n * 2 ^ (N - deep) ≤ 2 ^ 55
  nl0 : 0 < nl
  nl_le : nl ≤ n
  len : len = nl * 2 ^ (N - start)
  fits : n * 2 ^ N < 2 ^ 60

/-- A coset: its first sub-block, the number of its sub-blocks, and the address of its rows. -/
structure Coset where
  lo : Nat
  r : Nat
  q : BitVec 64

/-- **The first `i` sub-blocks are in the cosets `cs`.** -/
inductive Cosets (g : Nat) (subs : List Nat) : Nat → List Coset → Prop
  | nil : Cosets g subs 0 []
  | snoc {i r : Nat} {cs : List Coset} {q : BitVec 64} (h : Cosets g subs i cs) (hr : IsRun g (subs.drop i) r)
      (hq : q ≠ 0) : Cosets g subs (i + r) (cs ++ [⟨i, r, q⟩])

/-- The sub-blocks that `rows` reads, in order. -/
abbrev subsOf (ps : List Nat) (ls : Nat) : List Nat := dedupConsec (ps.map (· / 2 ^ ls))

/-- **The job of `Rebuild::run`**: `B` is the frame's base, `cs` the cosets, `recs` the address of their records, `out` that
of the rows built, `mp` that of the message, and `ntt`, `ev`, `tb` those of the table. -/
def rebuildJob (B : BitVec 64) (N start deep maxG nl n : Nat) (msg : List K) (subs : List Nat) (cs : List Coset)
    (mp ntt ev tb recs out : BitVec 64) : RbArgs where
  p := { logD := N, numNtts := n, start := start, deepStart := deep, maxG := maxG }
  msg := msg.toArray
  nLanes := nl
  msgPtr := mp
  subs := subs
  cnt := cs.length
  start := fun i => if h : i < cs.length then cs[i].lo else subs.length
  coset := fun i => subs.getD (if h : i < cs.length then cs[i].lo else 0) 0 / 2 ^ (deep - start)
  live := fun i => if h : i < cs.length then ((subs.drop cs[i].lo).take cs[i].r).map (· % 2 ^ (deep - start)) else []
  lp := fun i => if h : i < cs.length then cs[i].q else 0
  env := off B 152
  aRows := off B 224
  aN := off B 104
  self := off B 376
  aDeep := off B 96
  aStart := off B 144
  aOut := off B 112
  aSub := off B 248
  out := out
  recs := recs
  ntt := ntt
  ev := ev
  tb := tb

end

public section

theorem dedupConsec_sublist : ∀ l : List Nat, (dedupConsec l).Sublist l
  | [] => List.Sublist.refl _
  | a :: l => by
    have ih := dedupConsec_sublist l
    simp only [dedupConsec]
    split
    · rename_i b bs hb
      rw [hb] at ih
      split
      · exact ih.cons _
      · exact ih.cons_cons _
    · exact (List.nil_sublist _).cons_cons _

theorem dedupConsec_pos : ∀ {l : List Nat}, 0 < l.length → 0 < (dedupConsec l).length
  | a :: l, _ => by
    simp only [dedupConsec]
    split
    · split <;> simp
    · simp

section
variable {g i : Nat} {subs : List Nat} {cs : List Coset}

theorem run_le {r : Nat} (h : IsRun g (subs.drop i) r) : i + r ≤ subs.length := by
  have := h.1
  have := h.2.1
  rw [List.length_drop] at this
  omega

/-- **The cosets by their numbers.** -/
theorem Cosets.get (h : Cosets g subs i cs) :
    i ≤ subs.length ∧ cs.length ≤ i ∧ (i = 0 ↔ cs = []) ∧ (∀ h0 : 0 < cs.length, cs[0].lo = 0) ∧
      (∀ j (hj : j < cs.length), IsRun g (subs.drop cs[j].lo) cs[j].r ∧ cs[j].q ≠ 0 ∧
        cs[j].lo + cs[j].r = if h : j + 1 < cs.length then cs[j + 1].lo else i) := by
  induction h with
  | nil => exact ⟨Nat.zero_le _, Nat.le_refl _, by simp, fun h => absurd h (by simp), fun j hj => absurd hj (by simp)⟩
  | @snoc i r cs q h hr hq ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have hr0 := hr.1
    refine ⟨run_le hr, by simp; omega, ⟨fun h => by omega, fun h => by simp at h⟩, fun _ => ?_, fun j hj => ?_⟩
    · rcases Nat.eq_zero_or_pos cs.length with h0 | h0
      · have : cs = [] := List.length_eq_zero_iff.mp h0
        subst this
        exact h3.mpr rfl
      · rw [List.getElem_append_left h0]
        exact h4 h0
    · rw [List.length_append, List.length_singleton] at hj
      rcases Nat.lt_or_ge j cs.length with hlt | hge
      · obtain ⟨e1, e2, e3⟩ := h5 j hlt
        rw [List.getElem_append_left hlt]
        refine ⟨e1, e2, ?_⟩
        rw [dite_eq_left (by simp; omega), e3]
        split
        · rename_i hj1
          rw [List.getElem_append_left hj1]
        · rename_i hj1
          have hj2 : j + 1 = cs.length := by omega
          simp [hj2]
      · obtain rfl : j = cs.length := by omega
        refine ⟨by simpa using hr, by simpa using hq, ?_⟩
        rw [dite_eq_right (by simp)]
        simp

end

/-- **The job has its shape.** -/
theorem rebuildJob_shape {B : BitVec 64} {N start deep maxG nl n : Nat} {msg : List K} {ps : List Nat} {cs : List Coset}
    {mp ntt ev tb recs out : BitVec 64} (hR : RebuildOk N start deep maxG nl n msg.length) (hps : 0 < ps.length)
    (hsort : ps.Pairwise (· ≤ ·)) (hlt : ∀ q ∈ ps, q < 2 ^ N)
    (hcs : Cosets (deep - start) (subsOf ps (N - deep)) (subsOf ps (N - deep)).length cs) :
    (rebuildJob B N start deep maxG nl n msg (subsOf ps (N - deep)) cs mp ntt ev tb recs out).Shape := by
  have hsl := dedupConsec_sublist (ps.map (· / 2 ^ (N - deep)))
  have hpos : 0 < (subsOf ps (N - deep)).length := dedupConsec_pos (by simpa using hps)
  have hs2 : (subsOf ps (N - deep)).Pairwise (· ≤ ·) :=
    (List.pairwise_map.mpr (hsort.imp fun h => Nat.div_le_div_right h)).sublist hsl
  have hl2 : ∀ q ∈ subsOf ps (N - deep), q < 2 ^ deep := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hsl.subset hq)
    have h1 := hlt p hp
    have h2 := hR.deep_le
    refine Nat.div_lt_of_lt_mul ?_
    rwa [← Nat.pow_add, show N - deep + deep = N by omega]
  generalize subsOf ps (N - deep) = subs at *
  obtain ⟨h1, h2, h3, h4, h5⟩ := hcs.get
  have hc0 : 0 < cs.length := by
    rcases Nat.eq_zero_or_pos cs.length with h0 | h0
    · have := h3.mpr (List.length_eq_zero_iff.mp h0)
      omega
    · exact h0
  have hsd := hR.start_lt
  have hdN := hR.deep_le
  exact
    { start := Nat.le_of_lt hsd
      deep := hdN
      dim := hR.N_le
      sub8 := hR.three
      n8 := hR.n8
      pos := hR.n0
      fits := by
        have := hR.fits
        show n * 2 ^ N ≤ 2 ^ 61
        omega
      data := hR.nl0
      lanes := hR.nl_le
      size := by
        show msg.toArray.size = _
        rw [List.size_toArray]
        exact hR.len
      cntPos := hc0
      first := by
        show (if h : 0 < cs.length then cs[0].lo else _) = 0
        rw [dite_eq_left hc0]
        exact h4 hc0
      last := by
        show (if h : cs.length < cs.length then cs[cs.length].lo else _) = _
        rw [dite_eq_right (Nat.lt_irrefl _)]
        rfl
      coset := fun i hi => by
        have hi : i < cs.length := hi
        obtain ⟨hr, hq, hn⟩ := h5 i hi
        have hle := run_le hr
        have hlen : (((subs.drop cs[i].lo).take cs[i].r).map (· % 2 ^ (deep - start))).length = cs[i].r := by
          rw [List.length_map, List.length_take, List.length_drop]
          omega
        have hel : ∀ j (hj : j < cs[i].r), (((subs.drop cs[i].lo).take cs[i].r).map (· % 2 ^ (deep - start)))[j]'(by
            rw [hlen]; exact hj) = subs[cs[i].lo + j]'(by omega) % 2 ^ (deep - start) := fun j hj => by
          simp
        have hdiv : ∀ j (hj : j < cs[i].r), subs[cs[i].lo + j]'(by omega) / 2 ^ (deep - start) =
            subs.getD cs[i].lo 0 / 2 ^ (deep - start) := fun j hj => by
          have h := hr.2.2.1 j hj
          have g1 : (subs.drop cs[i].lo).getD j 0 = subs[cs[i].lo + j]'(by omega) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_eq_getElem (by omega)]
            rfl
          have g2 : (subs.drop cs[i].lo).getD 0 0 = subs.getD cs[i].lo 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD, Nat.add_zero]
          rwa [g1, g2] at h
        have eL : (rebuildJob B N start deep maxG nl n msg subs cs mp ntt ev tb recs out).live i =
            ((subs.drop cs[i].lo).take cs[i].r).map (· % 2 ^ (deep - start)) := dite_eq_left hi
        have eS : (rebuildJob B N start deep maxG nl n msg subs cs mp ntt ev tb recs out).start i = cs[i].lo :=
          dite_eq_left hi
        have eC : (rebuildJob B N start deep maxG nl n msg subs cs mp ntt ev tb recs out).coset i =
            subs.getD cs[i].lo 0 / 2 ^ (deep - start) := by
          show subs.getD (if h : i < cs.length then cs[i].lo else 0) 0 / _ = _
          rw [dite_eq_left hi]
        have hr0 := hr.1
        refine { next := ?_, some := ?_, sorted := ?_, row := ?_, lt := ?_, sub := ?_, lpNe := ?_ }
        · rw [eL, eS, hlen, hn]
          rfl
        · rw [eL, hlen]
          exact hr0
        · rw [eL, List.pairwise_iff_getElem]
          intro a b ha hb hab
          rw [hlen] at ha hb
          rw [hel a ha, hel b hb]
          have h6 := List.pairwise_iff_getElem.mp hs2 (cs[i].lo + a) (cs[i].lo + b) (by omega) (by omega) (by omega)
          have h7 := hdiv a ha
          have h8 := hdiv b hb
          have h9 := Nat.div_add_mod (subs[cs[i].lo + a]'(by omega)) (2 ^ (deep - start))
          have h10 := Nat.div_add_mod (subs[cs[i].lo + b]'(by omega)) (2 ^ (deep - start))
          rw [h7] at h9
          rw [h8] at h10
          omega
        · intro r hr
          rw [eL] at hr
          obtain ⟨y, -, rfl⟩ := List.mem_map.mp hr
          exact Nat.mod_lt _ (Nat.two_pow_pos _)
        · rw [eC, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
          refine Nat.div_lt_of_lt_mul ?_
          show subs[cs[i].lo] < 2 ^ (deep - start) * 2 ^ start
          rw [← Nat.pow_add, show deep - start + start = deep by omega]
          exact hl2 _ (List.getElem_mem _)
        · intro j hj
          have hj' : j < cs[i].r := by
            rw [eL, hlen] at hj
            exact hj
          have e : ((rebuildJob B N start deep maxG nl n msg subs cs mp ntt ev tb recs out).live i)[j] =
              subs[cs[i].lo + j]'(by omega) % 2 ^ (deep - start) := by
            simp only [eL]
            exact hel j hj'
          rw [e, eS, eC]
          show subs[cs[i].lo + j]? = _
          rw [List.getElem?_eq_getElem (by omega), ← hdiv j hj']
          exact congrArg some (Nat.div_add_mod' _ _).symm
        · show (if h : i < cs.length then cs[i].q else 0) ≠ 0
          rw [dite_eq_left hi]
          exact hq }

end

end ProverAsm.Commit.X64.Rows
