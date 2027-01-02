module

public import ProverX64V3Clmul.Whir.LigeroOpen.Token
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`, the loop over the tree's levels: the siblings of a level's nodes

`sibs`: from the level's head to `c811`, where the digests of the siblings that were not known are in the list.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverAsm.Model.Merkle
open ProverAsm.Whir.Rec.OpenFirst (sibToks sibToks_zero sibToks_succ)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

set_option Elab.async false
set_option linter.unusedSectionVars false

public section

local notation "Ev" => Eventually (step1 Host.exe)

section
variable [Host] {x : Fx} {v : Vw} {ob gp lp qb : BitVec 64} {gc l k : Nat} {ks : List Nat} {st : MachineState} {T0 : List (List UInt8)}
variable (hp : Placed code k) (hv : Ok' x v) (ht : Tr x v) (hk : Known v.a.qs l ks) (hl : l < v.a.N)

/-- The tokens, their list and the cut's facts, at the cut `A`. -/
@[expose] def Listed (x : Fx) (v : Vw) (ob gp : BitVec 64) (gc : Nat) (lp : BitVec 64) (qo : Obj) (k : Nat) (A : Cut2)
    (P : BitVec 64 → Nat → List (BitVec 64 × List UInt8) → (Nat → BitVec 64) → MachineData → Prop) (T : List (List UInt8)) (st : MachineState) : Prop :=
  ∃ tp tc ts g, ts.map (·.2) = T ∧ HAt x k A (blks (osLev v ob gp gc lp qo tp tc ts)) (P tp tc ts) g st

local notation "Lst" => Listed x v ob gp gc lp (v.kn qb ks.length (gd ks)) k
local notation "Pt" i => fun tp tc ts ↦ FLev v ob gp gc lp qb tp tc ts l ks.length (osLev v ob gp gc lp (v.kn qb ks.length (gd ks)) tp tc ts) i
local notation "Pd" => fun tp tc ts ↦ FD v ob gp gc lp qb tp tc ts l ks.length (osLev v ob gp gc lp (v.kn qb ks.length (gd ks)) tp tc ts)

include hp hv ht hk hl

/-- **One node**: its sibling's digest is a token, unless the sibling is known. -/
theorem node1 {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hgr : GrowVecsSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) {T : List (List UInt8)} (hT : T.length < 2 ^ 50) {i : Nat} (h : Lst c725 (Pt i) T st) :
    Ev (fun st' ↦ (i < ks.length ∧ Lst c721 (Pt i) (T ++ if gd ks i ^^^ 1 ∈ ks then [] else [digestBytes (v.node l (gd ks i ^^^ 1))]) st') ∨ Runtime.AllocAbort st') st := by
  obtain ⟨tp, tc, ts, g, rfl, h⟩ := h
  have hi := h.p.hi
  rw [List.length_map] at hT
  refine (sib hp hv ht hk hl h).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hm, g1, h1⟩ | ⟨hm, m, bp, g1, hsrc, h1⟩
  · exact .done _ (.inl ⟨hi, tp, tc, ts, g1, by rw [ite_eq_left hm, List.append_nil], h1⟩)
  · refine (put hp hv hmal hgr hSr ht hsrc hT h1).mono fun _ h ↦ h.imp_left fun ⟨p, tp', tc', g', h⟩ ↦ ⟨hi, tp', tc', _, g', by rw [ite_eq_right hm, List.map_append]; rfl, h⟩

/-- **The siblings of the nodes from `i` on.** -/
theorem sibs_from {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hgr : GrowVecsSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (hT : T0.length + ks.length < 2 ^ 50) : ∀ (n i : Nat) (st : MachineState), ks.length - i ≤ n →
    Lst c725 (Pt i) (T0 ++ sibToks (v.node l) ks i) st → Ev (fun st' ↦ Lst c811 Pd (T0 ++ sibToks (v.node l) ks ks.length) st' ∨ Runtime.AllocAbort st') st
  | 0, i, st, hn, h => by obtain ⟨tp, tc, ts, g, -, h⟩ := h; have := h.p.hi; omega
  | n + 1, i, st, hn, h => by
    have hlen : (sibToks (v.node l) ks i).length ≤ ks.length := by
      unfold sibToks
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (List.length_take_le' _ _)
    refine (node1 hp hv ht hk hl hmal hgr hSr (by rw [List.length_append]; omega) h).bind fun st1 h1 ↦ ?_
    rcases h1 with ⟨hi, tp, tc, ts, g, hts, h1⟩ | h1
    · have e : gd ks i = ks[i] := List.getD_eq_getElem _ _ hi
      rw [e, List.append_assoc, ← sibToks_succ _ _ hi] at hts
      refine (t721 hp hv h1).bind fun st2 h2 ↦ ?_
      rcases h2 with ⟨-, g2, h2⟩ | ⟨he, g2, h2⟩
      · exact sibs_from hmal hgr hSr hT n (i + 1) st2 (by omega) ⟨tp, tc, ts, g2, hts, h2⟩
      · exact .done _ (.inl ⟨tp, tc, ts, g2, by rw [hts, he], h2⟩)
    · exact .done _ (.inr h1)

/-- **The siblings of a level's nodes**, from the level's head on. -/
theorem sibs {Sr : Nat} (hmal : MallocSpec x.rt Sr) (hgr : GrowVecsSpec x.rt Sr) (hSr : Sr + 656 ≤ x.S) (hT : T0.length + ks.length < 2 ^ 50)
    (h : Lst c683 (fun tp tc ts ↦ F683 v ob gp gc lp qb tp tc ts l ks.length (gd ks)) T0 st) : Ev (fun st' ↦ Lst c811 Pd (T0 ++ sibToks (v.node l) ks ks.length) st' ∨ Runtime.AllocAbort st') st := by
  obtain ⟨tp, tc, ts, g, hts, h⟩ := h
  exact (t683 hp hv ht hk hl h).bind fun st1 ⟨g1, h1⟩ ↦ sibs_from hp hv ht hk hl hmal hgr hSr hT _ 0 st1 (Nat.le_refl _) ⟨tp, tc, ts, g1, by rw [hts, sibToks_zero, List.append_nil], h1⟩

end

end

#guard_axioms sibs

end ProverX64V3Clmul.Whir.LigeroOpen
