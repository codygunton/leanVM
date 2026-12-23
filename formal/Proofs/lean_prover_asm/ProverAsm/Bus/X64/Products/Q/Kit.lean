module

public import ProverAsm.Bus.X64.Products.Q.Step
public import ProverAsm.Bus.X64.Products.R.Step
public import ProverAsm.Bus.X64.Products.Q.Stops
public import ProverAsm.Bus.X64.Products.BL.Edge
public import Elf.X64.Sym.Cfg.Div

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
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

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

/-- `B`'s own aliases: each a ghost the base of its region, or one of `A`'s carried by `σ` (its value
and its region `A`'s, as `tsub` and `rmap` rewrite them). -/
def baseAlias (B : Cut2) (q : Sym × Nat × Int) : Bool :=
  match q.1 with
  | .var j => q.2.2 == 0 && (B.rs[q.2.1]?.map (·.1)) == some j
  | _ => false

/-- An alias of `A`'s carried by `σ` to `B`'s alias `q`. -/
def carriedAlias (σ : List (Nat × Sym)) (A B : Cut2) (q : Sym × Nat × Int) : Bool :=
  match tsub σ [] A.toCut B.toCut q.1, rmap σ [] A.toCut B.toCut q.2.1 with
  | some x', some r' => A.aliases.lookup x' == some (r', q.2.2)
  | _, _ => false

/-- `B`'s own aliases: each a ghost the base of its region, or one of `A`'s carried by `σ`. -/
def aliasOk (σ : List (Nat × Sym)) (A B : Cut2) : Bool :=
  B.aliases.tail.all fun q => baseAlias B q || carriedAlias σ A B q

/-- **The side conditions of a leaf at the next cut**, decided. -/
def edgeQ (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  stdB A && stdB B && KeepsBase σ && σ.all (fun q => !pqgB q.1) && lim.all StackLim &&
    decide (B.rs.length ≤ p) && aliasOk σ A B && (B.bounds.drop 17).isEmpty &&
    A.dirty.tail.all (fun q => StackLim q || q == (24, 0, 1)) && B.dirty.contains (24, 0, 1) &&
    decide (A.rs[24]? = some (taskG, 1)) && decide (B.rs[24]? = some (taskG, 1))

/-- The ghosts of the trees' states (`QTrees`): their values' (218 to 226) and coarsened runs' (680
to 688). A cut's own facts read no others. -/
def qK (j : Nat) : Bool := (decide (218 ≤ j) && decide (j < 227)) || (decide (680 ≤ j) && decide (j < 689))

/-- `edgeQ`, the edge's ghosts none of `qK`'s. -/
def edgeQK (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  edgeQ σ A B p lim && σ.all (fun q => !qK q.1)

section
variable [Kraken.Labels]

/-- An edge whose ghosts are none of `PQ`'s keeps `PQ`'s. -/
theorem gOf_pqg {σ : List (Nat × Sym)} (h : σ.all (fun q => !pqgB q.1) = true) (env : Env) {j : Nat}
    (hj : PQG j) : gOf σ env j = env.vars j :=
  BL.gOf_out (fun q hq e => by
    have := List.all_eq_true.mp h q hq
    rw [e, pqgB_of hj] at this
    cases this) env

/-- An alias of `A`'s carried by `σ` (`tsub`, `rmap`) holds at `B`. -/
theorem alias_carried {σ : List (Nat × Sym)} {A B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData}
    {ret ret' : BitVec 64} (hv : GOk σ [] (A.env g d ret) g') (hm : Match (A.env g d ret) A.S d)
    {x x' : Sym} {r r' : Nat} {o : Int} (hx : tsub σ [] A.toCut B.toCut x = some x')
    (hr : rmap σ [] A.toCut B.toCut r = some r') (hl : A.aliases.lookup x' = some (r', o)) :
    x.eval (B.env g' d' ret') = (B.env g' d' ret').base r + BitVec.ofInt 64 o := by
  obtain ⟨b, nB, nA, hB, hA⟩ := rmap_spec (B := B.toCut) hv hr
  rw [tsub_eval hv hx, hm.aliases x' r' o hl, Env.base_eq (show (A.env g d ret).regions[r']? = _ from hA),
    Env.base_eq (show (B.env g' d' ret').regions[r]? = _ from hB)]

theorem aliasOk_spec [Host] {σ : List (Nat × Sym)} {A B : Cut2} (h : aliasOk σ A B = true) {k : Nat}
    {g : Nat → BitVec 64} {d d' : MachineData} (hm : Match (A.envAt k g d) A.S d) :
    ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g d)) d') =
      (B.envAt k (gOf σ (A.envAt k g d)) d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hv : GOk σ [] (A.envAt k g d) (gOf σ (A.envAt k g d)) := fun _ _ => rfl
  intro q hq
  rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.mp h q hq with hb | hc
  · obtain ⟨e, r, o⟩ := q
    unfold baseAlias at hb
    split at hb
    · rename_i j he
      simp only at he
      subst he
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨rfl, hr⟩ := hb
      cases e' : B.rs[r]? with
      | none => rw [e'] at hr; cases hr
      | some p =>
        rw [e'] at hr
        obtain ⟨j', n⟩ := p
        cases hr
        show gOf σ (A.envAt k g d) j' = ((B.envAt k _ d').regions[r]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
        rw [show (B.envAt k (gOf σ (A.envAt k g d)) d').regions = B.regions _ from rfl, R.regions_some e']
        exact (BitVec.add_zero _).symm
    · cases hb
  · unfold carriedAlias at hc
    split at hc
    · rename_i x' r' hx hr
      exact alias_carried hv hm hx hr (beq_iff_eq.mp hc)
    · cases hc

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
  refine q_edge hpre hS (plStack_now hpre) (std_of hAs) (std_of hBs) hA hm hpc hok hkeys (List.all_eq_true.mp hlim)
    (fun q hq => ?_) (fresh2_none hlen) (aliasOk_spec hal hA.m) (fun q hq => ?_) hg hX
  · rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.mp hd q hq with h | h
    · exact .inl h
    · rw [beq_iff_eq.mp h]
      exact .inr fun x hx => .inl (R.task_dirty (R.regions_some hA24) (R.regions_some hB24)
        (List.contains_iff_mem.mp hBd) (hg taskG (.inr (.inl rfl))) hx)
  · rw [List.isEmpty_iff.mp hbd] at hq
    cases hq

/-- **A cut's own facts that writes to the stack keep**, under ghosts that keep those of `K`. -/
def StableQ (m0 : MachineData) (S : Nat) (K : Nat → Bool) (X : RtState → (Nat → BitVec 64) → MachineData → Prop) :
    Prop :=
  ∀ σr g g' d d' (W : BitVec 64 → Prop), (∀ j, K j = true → g' j = g j) → Kept d.dmem d'.dmem →
    SameOutside d.dmem d'.dmem W → (∀ x, W x → scratchRet m0 S x) → X σr g d → X σr g' d'

/-- **The cut's own facts across a leaf at the next cut** (`StableQ`), its side conditions decided
(`edgeQ`), the edge's ghosts none of `K`. -/
theorem stableQ_next (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {K : Nat → Bool}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} (hX : StableQ m0 S K X) {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ P g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hq : edgeQ σ A B p lim = true)
    (hK : σ.all (fun q => !K q.1) = true) {σr : RtState} (hx : X σr g st.data) :
    X σr (gOf σ (A.envAt k g st.data)) st'.data := by
  simp only [edgeQ, Bool.and_eq_true, decide_eq_true_eq] at hq
  exact hX σr _ _ _ _ _ (fun j hj => BL.gOf_out
    (fun q hq e => by have := List.all_eq_true.mp hK q hq; rw [e, hj] at this; cases this) _)
    (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf (E.writes_of_edge hok))
    (fun x h => E.stackLim_scratch hpre hS (std_of hq.1.1.1.1.1.1.1.1.1.1.1) hA.fixed hA.p.1
      (List.all_eq_true.mp hq.1.1.1.1.1.1.1.2) h) hx

/-- **A leaf of `Q` at the next cut keeping the cut's own facts** (`StableQ`): `q_next`, the edge's
ghosts none of `K`. -/
theorem q_nextK (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {K : Nat → Bool} {X : RtState → (Nat → BitVec 64) → MachineData → Prop} (hX : StableQ m0 S K X)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hq : edgeQ σ A B p lim = true)
    (hK : σ.all (fun q => !K q.1) = true) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d)
      (gOf σ (A.envAt k g st.data)) st' :=
  q_next hpre hS hA hm hpc hok hq fun _ _ hx => stableQ_next hpre hS hX hA hm hok hq hK hx

/-- **At cut `A` of `Q`** under ghosts `g`: `PQ` and the cut's own facts `X`. -/
abbrev QAt (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (kr : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge) (X : RtState → (Nat → BitVec 64) → MachineData → Prop)
    (A : Cut2) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
    (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st

/-- **Where a walk of `Q` goes**: a stop, or a cut of `Bs` under some ghosts. -/
def QR (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (kr : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge) (X : RtState → (Nat → BitVec 64) → MachineData → Prop)
    (Bs : List Cut2) (st : MachineState) : Prop :=
  AtStop st ∨ ∃ B ∈ Bs, ∃ g, QAt k rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X B g st

/-- **The leaves `I` of a walk of `Q` from `A`** (stops `cuts`) reach `QR`: what a walk lemma takes for
the leaves it does not discharge. -/
def QLeaves (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (kr : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge) (X : RtState → (Nat → BitVec 64) → MachineData → Prop)
    (Bs : List Cut2) (cuts : List Nat) (A : Cut2) (I : List Nat) (g : Nat → BitVec 64) (st : MachineState) :
    Prop :=
  ∀ i ∈ I, ∀ lf, ((run code jumpTargets cuts A.i A.S).getD [])[i]? = some lf → ∀ st',
    lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X Bs) st'

/-- **A leaf at a cut of `Bs`**, its side conditions and the cut's own facts' ghosts decided
(`edgeQK`): `q_nextK`. -/
theorem q_leafEdge (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} {Bs : List Cut2} (hB : B ∈ Bs) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hX : StableQ m0 S qK X) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hq : edgeQK σ A B p lim = true) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X Bs) st' :=
  have hq' := Bool.and_eq_true _ _ ▸ hq
  .done _ (.inr ⟨B, hB, _, q_nextK hpre hS hX hA hm hpc hok hq'.1 hq'.2⟩)

/-- **A leaf at a panic of `Q`** (`qSites`), RSP the local area's base: a stop. -/
theorem q_leafPanic (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} (hAs : stdB A = true) {Bs : List Cut2} {kr : Script (List E × List E)}
    {sp : Sponge} {bytes : List UInt8} {held : Sponge} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 8 0))
    {d : Nat} (hd : d ∈ qSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X Bs) st' :=
  (q_panic_leaf hp hpre hS (std_of hAs) hA hm hrsp hd hpc).mono fun _ h => .inl h

/-- **A leaf at a block whose only leaf calls a stop entry** (8724, `RawVec`'s capacity overflow,
which stores through the local area's word 640 first), walked from the leaf's state on its own
(`panic_walk`): a stop. -/
theorem q_leafStop (hp : Placed code k) {A : Cut2} {Bs : List Cut2} {kr : Script (List E × List E)}
    {sp : Sponge} {bytes : List UInt8} {held : Sponge} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQ rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hS : stFree none Sy = true)
    {j r : Nat} {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code jumpTargets [] j Sy = some [⟨cs, S', .call l r⟩]) (hl : l ∈ stopEntries)
    (hpc : st'.pc = Host.addrOf (k + j)) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell dtpoff sc a kr sp bytes held X Bs) st' :=
  (panic_walk hp hA.wf hS hw hpc hm).mono fun _ h => .inl ⟨l, hl, h⟩

end

end

end ProverAsm.Bus.X64.Products.Q
