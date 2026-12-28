module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Inv1
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Pair1
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Odd1
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Body
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Pair1
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Odd1

/-!
# `Closure1`: the code of a pair of rows and of a single row

- `elG g`: the elements whose limbs are the ghosts of the inputs, and the products of them that the code computes; `den_D`: the names' terms are right;
- `stage`: from one of its cuts to the next; `pairRun`, `oddRun`: from its start to its end.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1 (code)

@[expose] public section

/-- **The elements of a pair's code**, by the names of `D`: the challenge, the rows of `pairs`, the rows written. -/
def elG (g : Nat → BitVec 64) (i : Nat) : F192 :=
  if 24 ≤ i ∧ i < 32 then
    let o := 1 + 8 * ((i - 24) / 4) + (i - 24) % 4
    interp (inG g o) (inG g (o + 4)) (inG g 0)
  else inG g i

/-- The regions of a cut of a pair's code, `n` rows (`2` or `1`). -/
def rosP (n : Nat) : List (Nat × Nat) := rosS ++ [(70, 192 * n)]
def wosP (n : Nat) : List (Nat × Nat) := [(26, 104), (71, 96 * n)]

variable [Kraken.Labels]

/-- The objects of the code of `n` rows. -/
structure Objs (x : Cx) (A : PairsIn) (n : Nat) (g : Nat → BitVec 64) : Prop where
  cs : Holds g (cstS x A)
  tag : Tag x (g 80)
  obj : Obj x (g 70) (192 * n)
  row : ∀ i < 96 * n, ∃ t, x.c.start ≤ t ∧ t < x.c.stop ∧ InChunk x.E x.n t (g 71 + BitVec.ofNat 64 i)
  nw : NoWrap (g 71) (96 * n)

end

public section

section
variable {g : Nat → BitVec 64}

/-- **The names' terms are the names'.** -/
theorem den_D (g : Nat → BitVec 64) (i : Nat) : den (limbN (elG g)) (D i) = limbN (elG g) i := by
  have hk : i % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold D
  simp only []
  split
  · rename_i h
    have hr : limbN (elG g) i = limb (elG g (i / 3)) (i % 3) := rfl
    generalize ho : 1 + 8 * ((i / 3 - 24) / 4) + (i / 3 - 24) % 4 = o
    have hin : ∀ q, q < 24 → elG g q = inG g q := fun q hq ↦ ite_eq_right (by omega)
    have e : elG g (i / 3) = interp (inG g o) (inG g (o + 4)) (inG g 0) := (ite_eq_left h).trans (by rw [ho])
    rw [den_v, den_redT _ _ hk, sumE_one, sumE_two, hr, e, limbN_at _ hk, ← limb_add, hin 0 (by decide), hin o (by omega), hin (o + 4) (by omega)]
    rfl
  · rw [den_v]; exact BitVec.xor_zero

/-- The ghosts of the inputs are the named limbs. -/
theorem limbN_in (g : Nat → BitVec 64) {i : Nat} (hi : i < 72) : limbN (elG g) i = g (100 + i) := by
  have e : elG g (i / 3) = inG g (i / 3) := ite_eq_right (by omega)
  unfold limbN limb
  rw [e]
  unfold inG
  split
  · exact congrArg g (show 100 + 3 * (i / 3) = 100 + i by omega)
  · split
    · exact congrArg g (show 101 + 3 * (i / 3) = 100 + i by omega)
    · exact congrArg g (show 102 + 3 * (i / 3) = 100 + i by omega)

end

variable [Host] {x : Cx} {A : PairsIn} {k n : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {d0 : DataMem}
  {g0 : Nat → BitVec 64}

omit [Host] in
theorem Objs.of_eq [Kraken.Labels] (hO : Objs x A n g0) {g : Nat → BitVec 64} (e : ∀ j < 200, g j = g0 j) : Objs x A n g where
  cs := hO.cs.keep fun p hp ↦ e _ (by
    have hk : (cstS x A).map (·.1) ++ [80] = keysS := rfl
    have : p.1 ∈ keysS := by rw [← hk]; exact List.mem_append_left _ (List.mem_map_of_mem hp)
    have hb : ∀ j ∈ keysS, j < 200 := by decide
    exact hb _ this)
  tag := (e 80 (by decide)).symm ▸ hO.tag
  obj := by rw [e 70 (by decide)]; exact hO.obj
  row := by rw [e 71 (by decide)]; exact hO.row
  nw := by rw [e 71 (by decide)]; exact hO.nw

omit [Host] in
/-- **The regions of a cut of the code.** -/
theorem Hyp.regsP [Kraken.Labels] (h : Hyp x A) (h0 : 0 < n) {g : Nat → BitVec 64} (hO : Objs x A n g) {B : Cut2}
    (hB : regsC fsz B (rosP n) (wosP n) = true) : Regs x B g := by
  have g26 : g 26 = x.sl := hO.cs (26, x.sl) (by simp [cstS, cst, cstH, cstW])
  have hrow : WObj x (g 71) (96 * n) := ⟨hO.nw, by omega, fun i hi ↦ .inr (hO.row i hi)⟩
  have hsl : WObj x (g 26) 104 := g26 ▸ h.toGood.slotW
  have hap : Apart (g 26) 104 (g 71) (96 * n) := StepSums.apart_of (by decide) (by omega) fun i hi j hj e ↦ by
    obtain ⟨t, -, -, ht⟩ := hO.row j hj
    refine (h.geo.rowsApart _ (ht.rows h.geo.rowsN)).2 (e ▸ slotV_slots (w := x.c.worker) ⟨h.w, ?_⟩)
    rw [g26]
    exact in_of h.toGood.slotW.1 hi
  refine Regs.of (by rw [h.hfsz]; exact hB) (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp p' hp' hne ↦ ?_
  · rcases List.mem_append.mp hp with hp | hp
    · exact h.objS (Holds.base hO.cs) (Holds.head hO.cs) p hp
    · rw [List.mem_singleton] at hp
      subst hp
      exact hO.obj
  · simp only [wosP, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hsl
    · exact hrow
  · simp only [wosP, List.mem_cons, List.not_mem_nil, or_false] at hp hp'
    rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
    · exact absurd rfl hne
    · exact hap
    · exact hap.symm
    · exact absurd rfl hne

/-- **From one cut of the code to the next.** -/
theorem stage (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) (h0 : 0 < n) (hO : Objs x A n g0) {A' B : Cut2} {S : SState}
    {nm : List (Nat × List Nat)} {gs : List Nat} {lim : List (Nat × Nat × Nat)} {eA eB : Tab}
    (hw : run code (jumpTable code) cuts A'.i A'.S = some [⟨[], S, .at B.i⟩])
    (hs : stageOk D nm gs A' B 15 S lim limF eA eB = true) (hrA : regsC fsz A' (rosP n) (wosP n) = true) (hrB : regsC fsz B (rosP n) (wosP n) = true)
    (hli : limC fsz A' lim limF = true) (hlr : limR 71 n A' lim = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH A' (PB x (elG g0) 71 n d0 g0 eA) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 x.fsz x.Out noH B (PB x (elG g0) 71 n d0 g0 eB) g' st') st :=
  stageG hp h.toGood hl (den_D g0) (fun _ e ↦ h.regsP h0 (hO.of_eq e) hrA) (fun _ e ↦ h.regsP h0 (hO.of_eq e) hrB) hw hs (by rw [h.hfsz]; exact hli) hlr (by decide) hA

/-- **The code of a pair of rows.** -/
theorem pairRun (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) (hO : Objs x A 2 g0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c164 (PB x (elG g0) 71 2 d0 g0 []) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 x.fsz x.Out noH c774 (PB x (elG g0) 71 2 d0 g0 e774) g' st') st := by
  refine Eventually.bindR (stage hp h hl (by decide) hO w164 s201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w201 s245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w245 s283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w283 s319 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w319 s355 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w355 s396 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w396 s453 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w453 s551 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w551 s681 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  exact stage hp h hl (by decide) hO w681 s774 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

/-- **The code of the last single row.** -/
theorem oddRun (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) (hO : Objs x A 1 g0) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c813 (PB x (elG g0) 71 1 d0 g0 []) g st) :
    Eventually tr (fun st' ↦ ∃ g', At2 k x.m0 x.fsz x.Out noH c1028 (PB x (elG g0) 71 1 d0 g0 e1028) g' st') st := by
  refine Eventually.bindR (stage hp h hl (by decide) hO w813 s850 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w850 s896 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w896 s945 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  refine Eventually.bindR (stage hp h hl (by decide) hO w945 s978 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA) fun st ⟨g, hA⟩ ↦ ?_
  exact stage hp h hl (by decide) hO w978 s1028 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) hA

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
