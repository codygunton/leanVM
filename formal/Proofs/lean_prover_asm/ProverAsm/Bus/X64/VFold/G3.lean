module

public import ProverAsm.Bus.X64.VFold.Rw2Step
public import ProverAsm.Bus.X64.VFold.E2

/-!
# `vertical::fold`'s task: the second input group

After the first input group (`g2`, group `2 g` staged at 5632) the code stages the identity at 7168
and asks for `inputs[t].get(2 g + 1)` (ghost 47 now `2 g + 1`): the input's runs empty, rows go to
`rw3`, groups past the end keep the identity (to `fo`), the others are copied (`memcpy`, to `fo`);
runs, their search (`p3`, `f3`). `to_run` is the edge to a search's cut, its run a region of its own.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (badd bult)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- From the second input group on: `Ph`, group `2 g` staged at 5632 (ghosts from 400), `2 g + 1`
(ghost 47). -/
structure Q3 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d where
  g47 : g 47 = BitVec.ofNat 64 (2 * (g 31).toNat + 1)
  st1 : groupOf (stG g 400) = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat)

/-- At the second input group's probe `p3`: `Q3`, the search for `16 (2 g + 1)`. -/
structure Pp3 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Q3 S inputs dst i m0 g d,
      Probe (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat + 1)) g

/-- At the second input group's last probe `f3`. -/
structure Pf3 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Q3 S inputs dst i m0 g d,
      Last (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat + 1)) g

/-- At the second input group's run's end `e3`. -/
structure Pe3 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Q3 S inputs dst i m0 g d,
      End (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat + 1)) g

/-- At the second input group's rows' path `rw3`: `Q3`, `2 g + 1` not covered, the rows (ghost 48)
and their count (49). -/
structure Prw3 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Q3 S inputs dst i m0 g d where
  nc : Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat + 1)) (16 * (2 * (g 31).toNat + 1) + 16) = false
  rows : ∃ v, (vIn inputs (task inputs i).1).data = .rows v ∧ g 48 = dbuf m0 (task inputs i).1 ∧
    g 49 = BitVec.ofNat 64 v.size

/-- At the second input group's full rows' path `rf3`: `Q3`, `2 g + 1` not covered, its sixty-four
rows within the table, region 15 (ghost 44) their 1536 bytes. -/
structure Prf3 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Q3 S inputs dst i m0 g d where
  nc : Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat + 1)) (16 * (2 * (g 31).toNat + 1) + 16) = false
  rows : ∃ v, (vIn inputs (task inputs i).1).data = .rows v ∧ 64 * (2 * (g 31).toNat + 1) + 64 ≤ v.size ∧
    g 44 = dbuf m0 (task inputs i).1 + BitVec.ofNat 64 (1536 * (2 * (g 31).toNat + 1))

/-- After the second input group's padded rows' copy `pd3`: `Q3`, `2 g + 1` not covered, its rows
past the table's end, padded with the identity at 4096. -/
structure Ppd3 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Q3 S inputs dst i m0 g d where
  nc : Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat + 1)) (16 * (2 * (g 31).toNat + 1) + 16) = false
  rows : ∃ v, (vIn inputs (task inputs i).1).data = .rows v ∧ v.size < 64 * (2 * (g 31).toNat + 1) + 64 ∧
    PadAt d.dmem (g 23) v (64 * (2 * (g 31).toNat + 1))

/-- Both input groups staged (`fo`): `Ph`, group `2 g` at 5632 (ghosts from 400), `2 g + 1` at 7168
(ghosts from 600). -/
structure Pfo [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d where
  st1 : groupOf (stG g 400) = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat)
  st2 : groupOf (stG g 600) = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat + 1)

/-- `2 g + 1` from `2 g` (ghost 47). -/
def y1 : Sym := .bin .add .W64 (.var 47) (.lit 1)

/-- The edge from `g2` to `rw3`. -/
def σG3R : List (Nat × Sym) := [(47, y1), (48, .load 14 8 8), (49, .load 14 16 8)]

/-- The edge from `g2` to the last probe `f3`: one run. -/
def σG3F : List (Nat × Sym) :=
  [(47, y1), (38, .bin .shl .W64 y1 (.lit 4)), (39, .lit 0), (43, .lit 0), (44, .bin .add .W64 (.var 37) (.lit 0))]

/-- The runs' count halved. -/
def h46S : Sym := .bin .shr .W64 (.var 46) (.lit 1)

/-- The edge from `g2` to the probe `p3`. -/
def σG3P : List (Nat × Sym) :=
  [(47, y1), (38, .bin .shl .W64 y1 (.lit 4)), (39, h46S), (40, .lit 0), (41, .var 46), (42, h46S),
    (43, .bin .shl .W64 h46S (.lit 4)), (44, .bin .add .W64 (.var 37) (.bin .shl .W64 h46S (.lit 4)))]

/-- The ghosts from 400 an edge with `σ` keeps: the first input group staged. -/
theorem st1_keep [Host] {σ : List (Nat × Sym)} {c : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (hσ : ∀ q < 192, σ.lookup (400 + q) = none) : stG (gOf σ (c.envAt k g d)) 400 = stG g 400 := by
  funext v kk jj
  exact sv_keep (hσ _ (by omega))

/-- A `σ` setting only ghosts below 400 or from 600 keeps the first input group staged. -/
def keeps400 (σ : List (Nat × Sym)) : Bool := σ.all fun q => q.1 < 400 || 592 ≤ q.1

theorem keeps400_lookup {σ : List (Nat × Sym)} (h : keeps400 σ = true) {q : Nat} (hq : q < 192) :
    σ.lookup (400 + q) = none := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
    simp only [keeps400, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [List.lookup_cons, show (400 + q == a.1) = false from beq_false_of_ne (by omega)]
    exact ih h.2

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}

/-- **An edge to a search's cut** `B` (one region of its own, 15, the run at ghost 44 and `e`,
`n` bytes, read-only), from a loop's cut `A` with `Ph` (`σ` keeps the ghosts below 37 and `1`): at
`B` with `P'`, given `Ph`, and a kept fact `X` carried. -/
theorem to_run (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : A.rs.take 10 = baseRs)
    (hAl : A.S.labels.lookup ".LCPI400_1" = some 6) (hA14 : A.rs[14]? = some (29, 40)) {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st)
    (hP : Ph S inputs dst i m0 g st.data) {σ : List (Nat × Sym)} (hσ : ∀ j < 37, σ.lookup j = none)
    (hσ99 : σ.lookup 99 = none) (hσm : ∀ j < 60, σ.lookup (100 + j) = none) {n : Nat} (hn : 0 < n) (hBr : B.rs = loopRs ++ [(44, n)]) (hBb : B.born = [8, 9])
    (hBro : ∀ x < B.rs.length, x ∉ B.ro → x = 0 ∨ x = 1 ∨ x = 8 ∨ x = 9) (h15 : 15 ∈ B.ro)
    {e : Sym} (hBal : B.aliases = [(.ptr 8 (-8), 9, 0), (e, 15, 0)])
    (hBbd : B.bounds = alignB ++ [alignFact 11 32, alignFact 11 16, (.var 30, 3)])
    (he : e.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) = gOf σ (A.envAt k g st.data) 44)
    (hobj : NoWrap (gOf σ (A.envAt k g st.data) 44) n ∧ Mapped m0.dmem (gOf σ (A.envAt k g st.data) 44) n ∧
      Within inp (gOf σ (A.envAt k g st.data) 44) n)
    (hok : edgeOk2 σ A B 15 Sy dirtyB = true) (hcv : (A.dirty ++ dirtyB).all (covered σ [] A B) = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) (hx : X g st.data)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : Ph S inputs dst i m0 (gOf σ (A.envAt k g st.data)) st'.data →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ G, At2 k m0 48 (Out S m0) (Hv inputs dst i m0) B (fun G d => P' G d ∧ X G d) G st' := by
  obtain ⟨-, -, h21, h17, h5, h30, hM', hk, -⟩ := stage_ctx hpre hS hAc hAl hA14 hA hP
  let G := gOf σ (A.envAt k g st.data)
  have hkeep : ∀ j < 37, G j = g j := fun j hj => sv_keep (hσ j hj)
  have hPh := hP.keep (hM' hm (edgeOk2_within hok)) ((hm.df).trans hP.df) hkeep (sv_keep hσ99)
  have hc : B.rs.take 10 = baseRs := by rw [hBr]; rfl
  have h11 : (B.envAt k G st'.data).regions[11]? = some (G 26, 192) := by
    show (B.regions G)[11]? = _
    rw [Cut.regions_get, hBr]
    rfl
  have hb15 : (B.envAt k G st'.data).regions[15]? = some (G 44, n) := by
    show (B.regions G)[15]? = _
    rw [Cut.regions_get, hBr]
    rfl
  exact ⟨_, hA.next (H' := Hv inputs dst i m0) hm hpc hok
    (fresh_one hpre hS hc hBb hBro (by rw [hBr]; rfl) (by decide) h15 (hk hm) hPh.loc hPh.ret
      ((hkeep 17 (by decide)).trans h17) ((hkeep 5 (by decide)).trans h5) hb15 hn hobj)
    (alias_one hc hBal hPh.ret hb15 he)
    (bounds_loop hpre hc hBbd hPh.loc ((hkeep 21 (by decide)).trans h21)
      (by rw [Env.base_eq h11]; exact hPh.chal) (by rw [hkeep 30 (by decide)]; exact h30))
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr)
    ⟨hP' hPh, hX _ _ _ _ hx (hkeep 31 (by decide)) (hkeep 33 (by decide)) (fun j hj => sv_keep (hσm j hj))
      (stk_leaf hpre hS hAc hA hP.loc hm (edgeOk2_within hok))⟩⟩

/-- `Q3` from `Pg2` at an edge setting `2 g + 1` and keeping the first input group staged. -/
theorem q3_of {g G : Nat → BitVec 64} {d d' : MachineData}
    (hP : Pg2 S inputs dst i m0 g d') (hPh : Ph S inputs dst i m0 G d) (h31 : G 31 = g 31)
    (h47 : G 47 = BitVec.ofNat 64 (2 * (g 31).toNat + 1)) (hst : stG G 400 = stG g 400) :
    Q3 S inputs dst i m0 G d :=
  { toPh := hPh, g47 := h31 ▸ h47, st1 := by rw [hst, h31]; exact hP.st }


end

end

end ProverAsm.Bus.X64.VFold
