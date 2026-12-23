module

public import ProverAsm.Bus.X64.Products.Q.Step
public import ProverAsm.Bus.X64.Products.R.Step

/-!
# `gkr::prove_products_with`: `Q`'s leaves by a check

A leaf of `Q`'s walks at the next cut is `q_edge`'s with its side conditions decided (`edgeQ`): both
cuts standard (`stdB`), the edge's ghosts neither base ones nor `PQ`'s (`pqgB`), its writes the
stack's, no new region (`B`'s regions below `p`), `B`'s own aliases a region's base ghost
(`aliasOk`), no bounds of `B`'s own, `A`'s dirty ranges the stack's or `IN_TASK`'s byte, which both
cuts hold at region 24. `q_next`: such a leaf carries `PQ` from `X` to `X'`.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

set_option Elab.async false

@[expose] public section

/-- `PQG` by a check. -/
def pqgB (j : Nat) : Bool :=
  j == 26 || j == taskG || j == 28 || j == 38 || j == 39 || (decide (120 ≤ j) && decide (j < 129)) ||
    j == 201 || (decide (420 ≤ j) && decide (j < 427))

theorem pqgB_of {j : Nat} (h : PQG j) : pqgB j = true := by
  rcases h with rfl | rfl | ⟨t, rfl⟩ | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩
  · rfl
  · rfl
  · fin_cases t <;> rfl
  · simp [pqgB, h1, h2]
  · rfl
  · simp [pqgB, h1, h2]

/-- A cut as `cut2` builds it, by a check. -/
def stdB (c : Cut2) : Bool :=
  decide (c.rs.take 24 = baseRs ++ constRs) && decide (c.labels = labs ++ constLabs 10) &&
    decide (c.aliases.head? = some (.ptr 8 (-8), 9, 0)) && decide (c.bounds.take 17 = alignB ++ constAl 10) &&
    decide (c.dirty.head? = some (0, 0, 48))

theorem std_of {c : Cut2} (h : stdB c = true) : Std c := by
  simp only [stdB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr, hl⟩, ha⟩, hb⟩, hd⟩ := h
  refine ⟨⟨c.rs.drop 24, by rw [← hr, List.take_append_drop]⟩, hl, ?_, ⟨c.bounds.drop 17, by
    rw [← hb, List.take_append_drop]⟩, ?_⟩
  · cases e : c.aliases with
    | nil => rw [e] at ha; cases ha
    | cons x t => rw [e] at ha; cases ha; exact ⟨t, rfl⟩
  · cases e : c.dirty with
    | nil => rw [e] at hd; cases hd
    | cons x t => rw [e] at hd; cases hd; exact ⟨t, rfl⟩

/-- `B`'s own aliases: each a ghost the base of its region. -/
def aliasOk (B : Cut2) : Bool :=
  B.aliases.tail.all fun q => match q with
    | (.var j, r, o) => o == 0 && (B.rs[r]?.map (·.1)) == some j
    | _ => false

/-- **The side conditions of a leaf at the next cut**, decided. -/
def edgeQ (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  stdB A && stdB B && KeepsBase σ && σ.all (fun q => !pqgB q.1) && lim.all StackLim &&
    decide (B.rs.length ≤ p) && aliasOk B && (B.bounds.drop 17).isEmpty &&
    A.dirty.tail.all (fun q => StackLim q || q == (24, 0, 1)) && B.dirty.contains (24, 0, 1) &&
    decide (A.rs[24]? = some (taskG, 1)) && decide (B.rs[24]? = some (taskG, 1))

section
variable [Kraken.Labels]

/-- An edge whose ghosts are none of `PQ`'s keeps `PQ`'s. -/
theorem gOf_pqg {σ : List (Nat × Sym)} (h : σ.all (fun q => !pqgB q.1) = true) (env : Env) {j : Nat}
    (hj : PQG j) : gOf σ env j = env.vars j :=
  BL.gOf_out (fun q hq e => by
    have := List.all_eq_true.mp h q hq
    rw [e, pqgB_of hj] at this
    cases this) env

theorem aliasOk_spec [Host] {B : Cut2} (h : aliasOk B = true) {k : Nat} {g : Nat → BitVec 64} {d : MachineData} :
    ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have hq' := List.all_eq_true.mp h q hq
  obtain ⟨e, r, o⟩ := q
  cases e with
  | var j =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hq'
    obtain ⟨rfl, hr⟩ := hq'
    cases e' : B.rs[r]? with
    | none => rw [e'] at hr; cases hr
    | some p =>
      rw [e'] at hr
      obtain ⟨j', n⟩ := p
      cases hr
      show g j' = ((B.envAt k g d).regions[r]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
      rw [show (B.envAt k g d).regions = B.regions g from rfl, R.regions_some e']
      exact (BitVec.add_zero _).symm
  | _ => cases hq'

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A leaf of `Q` at the next cut**, its side conditions decided (`edgeQ`): `PQ` at `B`, `X'` from
`X`. -/
theorem q_next (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hq : edgeQ σ A B p lim = true)
    (hX : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st'.data → X σr g st.data →
      X' σr (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edgeQ, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAs, hBs⟩, hkeys⟩, hpq⟩, hlim⟩, hlen⟩, hal⟩, hbd⟩, hd⟩, hBd⟩, hA24⟩, hB24⟩ := hq
  have hg : ∀ j, PQG j → gOf σ (A.envAt k g st.data) j = g j := fun j hj => gOf_pqg hpq _ hj
  refine q_edge hpre hS (std_of hAs) (std_of hBs) hA hm hpc hok hkeys (List.all_eq_true.mp hlim)
    (fun q hq => ?_) (fresh2_none hlen) (aliasOk_spec hal) (fun q hq => ?_) hg hX
  · rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.mp hd q hq with h | h
    · exact .inl h
    · rw [beq_iff_eq.mp h]
      exact .inr fun x hx => .inl (R.task_dirty (R.regions_some hA24) (R.regions_some hB24)
        (List.contains_iff_mem.mp hBd) (hg taskG (.inr (.inl rfl))) hx)
  · rw [List.isEmpty_iff.mp hbd] at hq
    cases hq

end

end

end ProverAsm.Bus.X64.Products.Q
