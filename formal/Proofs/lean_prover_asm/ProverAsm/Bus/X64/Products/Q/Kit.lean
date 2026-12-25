module

public import ProverAsm.Bus.X64.Products.Q.Step
public import ProverAsm.Bus.X64.Products.R.Step
public import ProverAsm.Bus.X64.Products.Q.Stops
public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Bus.X64.Products.BL.Inline
public import ProverAsm.Bus.X64.Products.Q.EdgeQ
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

/-- `pqgB` decides `PQG`. -/
theorem pqgB_of {j : Nat} (h : PQG j) : pqgB j = true := by
  rcases h with rfl | rfl | ⟨t, rfl⟩ | ⟨h1, h2⟩ | rfl | ⟨h1, h2⟩
  · rfl
  · rfl
  · fin_cases t <;> rfl
  · simp [pqgB, h1, h2]
  · rfl
  · simp [pqgB, h1, h2]

/-- `stdB` decides `Std`. -/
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
  {pool wp cell : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A leaf of `Q` at the next cut**, its side conditions decided (`edgeQ`): `PQ` at `B`, `X'` from
`X`. -/
theorem q_next (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Pl : RtState → DataMem → Prop} (hPS : PlStack m0 S Pl)
    {A B : Cut2} {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQP Pl rt S σ0 m0 T sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hq : edgeQ σ A B p lim = true)
    (hX : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st'.data → X σr g st.data →
      X' σr (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQP Pl rt S σ0 m0 T sc a kr sp bytes held X' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  simp only [edgeQ, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAs, hBs⟩, hkeys⟩, hpq⟩, hlim⟩, hlen⟩, hal⟩, hbd⟩, hd⟩, hBd⟩, hA24⟩, hB24⟩ := hq
  have hg : ∀ j, PQG j → gOf σ (A.envAt k g st.data) j = g j := fun j hj => gOf_pqg hpq _ hj
  refine q_edge hpre hS hPS (std_of hAs) (std_of hBs) hA hm hpc hok hkeys (List.all_eq_true.mp hlim)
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
theorem stableQ_next (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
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
theorem q_nextK (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {Pl : RtState → DataMem → Prop} (hPS : PlStack m0 S Pl)
    {A B : Cut2} {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {K : Nat → Bool} {X : RtState → (Nat → BitVec 64) → MachineData → Prop} (hX : StableQ m0 S K X)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PQP Pl rt S σ0 m0 T sc a kr sp bytes held X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hq : edgeQ σ A B p lim = true)
    (hK : σ.all (fun q => !K q.1) = true) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PQP Pl rt S σ0 m0 T sc a kr sp bytes held X g d)
      (gOf σ (A.envAt k g st.data)) st' :=
  q_next hpre hS hPS hA hm hpc hok hq fun _ _ hx => stableQ_next hpre hS hX hA hm hok hq hK hx

omit [Host] in
theorem PhOff.mono {p q i : Nat} (h : p ≤ q) (hi : PhOff p i) : PhOff q i := by
  rcases p with _ | _ | p <;> rcases q with _ | _ | q
  all_goals first | omega | exact hi.elim | exact hi | exact .inl hi

/-- **The pool at directive `i` of `Q`** by its phase (`qPhase`): ready now (`PlNow`), or between a
publication and the join (`PoolMid`), written at the phase's offsets (`PhOff`); the workers' array
as at the entry (`ArrKept`). -/
def QPl (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : ProductsArgs) (i : Nat) (σ : RtState) (d : DataMem) : Prop :=
  (if qPhase i = 0 then PlNow σ0 m0 T pool wp cell sc a σ d
    else PoolMid (PhOff (qPhase i)) σ0 m0 σ T pool wp cell sc (freedB a) d) ∧ ArrKept m0 wp T d

/-- `QPl` between two dispatches is `BL`'s `PoolNowA`. -/
theorem QPl.now {i : Nat} (h : qPhase i = 0) {σ : RtState} {d : DataMem} :
    QPl σ0 m0 T pool wp cell sc a i σ d ↔ BL.PoolNowA σ0 m0 T pool wp cell sc a σ d := by
  unfold QPl
  simp only [h, ↓reduceIte]

/-- `QPl` is kept across writes to the stack. -/
theorem qPl_stack (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (i : Nat) :
    PlStack m0 S (QPl σ0 m0 T pool wp cell sc a i) := fun σ d d' R h hk hs hR => by
  refine ⟨?_, fun h2 q hq => (hs q fun hr => ?_).trans (h.2 h2 q hq)⟩
  · have h1 := h.1
    split at h1
    · rename_i h0; simp only [h0, ↓reduceIte]; exact plStack_now hpre σ d d' R h1 hk hs hR
    · rename_i h0; simp only [h0, ↓reduceIte]; exact plStack_mid hpre σ d d' R h1 hk hs hR
  · exact PoolFoot.not_stack hpre (hR q hr) (.inr (.inl ⟨h2, hq⟩))

/-- **`QPl`'s pool as `PoolMid`** at a phase `j` after a dispatch's publication, from an earlier
phase: the pool ready now is between a publication and the join (`PoolMid.of_now`), for more offsets
written (`PoolMid.mono`). -/
theorem QPl.toMid (h2 : 2 ≤ T) {i j : Nat} (h : qPhase i ≤ qPhase j) {σ : RtState} {d : DataMem}
    (hp : QPl σ0 m0 T pool wp cell sc a i σ d) :
    PoolMid (PhOff (qPhase j)) σ0 m0 σ T pool wp cell sc (freedB a) d := by
  have h1 := hp.1
  split at h1
  · exact PoolMid.of_now h2 h1
  · exact PoolMid.mono h1 fun _ => PhOff.mono h

/-- **`QPl` at a later phase** at the same memory (`PoolMid.mono`), no dispatch published between the two. -/
theorem QPl.mono {i j : Nat} (h : qPhase i ≤ qPhase j ∧ (qPhase i = 0 → qPhase j = 0)) {σ : RtState} {d : DataMem}
    (hp : QPl σ0 m0 T pool wp cell sc a i σ d) : QPl σ0 m0 T pool wp cell sc a j σ d := by
  refine ⟨?_, hp.2⟩
  by_cases hj : qPhase j = 0
  · have h1 := hp.1
    simp only [show qPhase i = 0 by have := h.1; omega, ↓reduceIte] at h1
    simp only [hj, ↓reduceIte]
    exact h1
  · simp only [hj, ↓reduceIte]
    have h1 := hp.1
    simp only [show qPhase i ≠ 0 from fun h0 => hj (h.2 h0), ↓reduceIte] at h1
    exact PoolMid.mono h1 fun _ => PhOff.mono h.1

/-- **At cut `A` of `Q`** under ghosts `g`: `PQP` with the pool as `A`'s phase states it (`QPl`)
and the cut's own facts `X`. -/
abbrev QAt (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (kr : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge) (X : RtState → (Nat → BitVec 64) → MachineData → Prop)
    (A : Cut2) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
    (fun g d => Base m0 g d ∧
      PQP (QPl σ0 m0 T pool wp cell sc a A.i) rt S σ0 m0 T sc a kr sp bytes held X g d) g st

omit [Host] in
/-- A `snap` cut's ghosts (900 on) are none of `qKc`'s. -/
theorem snapσ_qKc (A : Cut2) (Sy : SState) (i : Nat) : (snapσ A Sy).all (fun q => !qKc i q.1) = true := by
  have h : ∀ q ∈ snapσ A Sy, 900 ≤ q.1 := by
    intro q hq
    unfold snapσ at hq
    simp only [Id.run, bind, pure] at hq
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact Nat.le_add_right _ _
  refine List.all_eq_true.mpr fun q hq => ?_
  have := h q hq
  have h1 : qKc i q.1 = false := by
    simp only [qKc, qK, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
    omega
  rw [h1]
  rfl

/-- **Where a walk of `Q` goes**: a stop, or a cut `B` of `Bs` under some ghosts with its own facts
`Xc B`. -/
def QR (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (kr : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge)
    (Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop) (Bs : List Cut2) (st : MachineState) :
    Prop :=
  AtStop st ∨ ∃ B ∈ Bs, ∃ g, QAt k rt S σ0 m0 T pool wp cell sc a kr sp bytes held (Xc B) B g st

/-- **The leaves `I` of a walk of `Q` from `A`** (stops `cuts`) reach `QR`: what a walk lemma takes for
the leaves it does not discharge. -/
def QLeaves (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : ProductsArgs) (kr : Script (List E × List E))
    (sp : Sponge) (bytes : List UInt8) (held : Sponge)
    (Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop)
    (Bs : List Cut2) (cuts : List Nat) (A : Cut2) (I : List Nat) (g : Nat → BitVec 64) (st : MachineState) :
    Prop :=
  ∀ i ∈ I, ∀ lf, ((run code jumpTargets cuts A.i A.S).getD [])[i]? = some lf → ∀ st',
    lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell sc a kr sp bytes held Xc Bs) st'

/-- **A leaf at a cut `B` of `Bs`**, its side conditions decided (`edgeQK`), the edge's ghosts none of
those `A`'s own facts read (`qKc`), which hold at `A` (`hX`: `StableQ`) and give `B`'s (`hsub`), the
pool's phase no earlier at `B`, with no publication in between (`QPl.mono`): `q_nextK`. -/
theorem q_leafEdge (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} {Bs : List Cut2} (hB : B ∈ Bs) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hX : StableQ m0 S (qKc A.i) (Xc A)) (hsub : ∀ σr g d, Xc A σr g d → Xc B σr g d)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell sc a kr sp bytes held (Xc A) A g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hq : edgeQK σ A B p lim = true)
    (hK : σ.all (fun q => !qKc A.i q.1) = true)
    (hph : qPhase A.i ≤ qPhase B.i ∧ (qPhase A.i = 0 → qPhase B.i = 0)) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell sc a kr sp bytes held Xc Bs) st' :=
  have h := q_next hpre hS (qPl_stack hpre A.i) hA hm hpc hok (Bool.and_eq_true _ _ ▸ hq).1
    fun _ _ hx => hsub _ _ _ (stableQ_next hpre hS hX hA hm hok (Bool.and_eq_true _ _ ▸ hq).1 hK hx)
  .done _ (.inr ⟨B, hB, _, { h with p := ⟨h.p.1, h.p.2.pl fun _ _ => QPl.mono hph⟩ }⟩)

/-- **A cut's own facts that writes to the stack, off the heap and to the `Pool` keep** (`StableQ`
for the writes `PQP.frameT` allows), under ghosts that keep those of `K`. -/
def StableW (m0 : MachineData) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (a : ProductsArgs) (K : Nat → Bool) (X : RtState → (Nat → BitVec 64) → MachineData → Prop) : Prop :=
  ∀ σr g g' d d' (W : BitVec 64 → Prop), (∀ j, K j = true → g' j = g j) → Kept d.dmem d'.dmem →
    SameOutside d.dmem d'.dmem W →
    (∀ x, W x → scratchRet m0 S x ∨ BL.OffHeap σ0 m0 T pool wp cell sc a x ∨
      2 ≤ T ∧ InRange pool poolBytes x) →
    X σr g d → X σr g' d'

theorem StableW.stableQ {K : Nat → Bool} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    (h : StableW m0 S σ0 T pool wp cell sc a K X) : StableQ m0 S K X :=
  fun σr g g' d d' W hg hk hs hW hx => h σr g g' d d' W hg hk hs (fun x hx => .inl (hW x hx)) hx

/-- **A byte of a `Pool` range a leaf writes in phase `p`** (`limW`'s third case), the `Pool` region
26's base `pool`: `pool + i` with `i` at the phase's offsets. -/
theorem poolLim_byte (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hT : 2 ≤ T) {A : Cut2}
    {g : Nat → BitVec 64} {d : MachineData} (hA26 : A.rs[26]? = some (229, poolBytes)) (hpool : g 229 = pool)
    {ph lo hi : Nat} (hle : hi ≤ poolBytes)
    (hall : ∀ i ∈ List.range' lo (hi - lo), phOffB ph i = true) {x : BitVec 64}
    (hx : InLim (A.envAt k g d) [(26, lo, hi)] x) : ∃ i < poolBytes, PhOff ph i ∧ x = pool + BitVec.ofNat 64 i := by
  obtain ⟨q', hq', b, sz, hrb, h1, h2⟩ := hx
  obtain rfl := List.mem_singleton.mp hq'
  simp only at h1 h2
  change (A.regions g)[26]? = some (b, sz) at hrb
  rw [R.regions_some hA26, hpool] at hrb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
  have hnw : pool.toNat + poolBytes ≤ 2 ^ 64 := (pre_poolAt hpre hT).2.2.2.1
  refine ⟨x.toNat - pool.toNat, by omega, phOffB_iff.mp (hall _ (List.mem_range'_1.mpr ⟨by omega, by omega⟩)), ?_⟩
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)

omit [Host] in
/-- **A range a leaf writes in phase `p`** (`limW`): the stack's, `IN_TASK`'s byte, or a `Pool`
range at the phase's offsets. -/
theorem limW_cases {ph : Nat} {q : Nat × Nat × Nat} (hq : limW ph q = true) :
    StackLim q = true ∨ q = (24, 0, 1) ∨ ∃ lo hi, q = (26, lo, hi) ∧ hi ≤ poolBytes ∧
      ∀ i ∈ List.range' lo (hi - lo), phOffB ph i = true := by
  obtain ⟨r, lo, hi⟩ := q
  simp only [limW, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hq
  rcases hq with (h | h) | ⟨⟨rfl, hle⟩, hall⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨lo, hi, rfl, hle, hall⟩)

/-- **A byte a leaf writes in phase `p`** (`limW`), the `Pool` region 26's base `pool`: the stack's,
`IN_TASK`'s byte, or `pool + i` with `i` at the phase's offsets. -/
theorem limW_byte (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S) (hT : 2 ≤ T)
    {A : Cut2} (hAs : Std A) {g : Nat → BitVec 64} {d : MachineData} (hfx : Fixed m0 48 g) (hb : Base m0 g d)
    (htask : g taskG = sc.tbs 0 + addrOf inTaskDtpoffLabel) (hA24 : A.rs[24]? = some (taskG, 1))
    (hA26 : A.rs[26]? = some (229, poolBytes)) (hpool : g 229 = pool) {ph : Nat} {q : Nat × Nat × Nat}
    (hq : limW ph q = true) {x : BitVec 64} (hx : InLim (A.envAt k g d) [q] x) :
    scratchRet m0 S x ∨ BL.OffHeap σ0 m0 T pool wp cell sc a x ∨
      ∃ i < poolBytes, PhOff ph i ∧ x = pool + BitVec.ofNat 64 i := by
  rcases limW_cases hq with hq | rfl | ⟨lo, hi, rfl, hle, hall⟩
  · exact .inl (E.stackLim_scratch hpre hS hAs hfx hb (fun q' hq' => by rw [List.mem_singleton.mp hq']; exact hq) hx)
  · obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hx
    obtain rfl := List.mem_singleton.mp hq
    change (A.regions g)[24]? = some (b, sz) at hrb
    rw [R.regions_some hA24] at hrb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb)
    obtain rfl : x = g taskG := BitVec.eq_of_toNat_eq (by simp only at h1 h2; omega)
    rw [htask]
    exact .inr (.inl (BL.task_off hpre))
  · exact .inr (.inr (poolLim_byte hpre hT hA26 hpool hle hall hx))

/-- **A leaf writing the `Pool`** at a cut `B` of `Bs` (`edgeW`), the `Pool`'s address ghost 229 and two threads
by `A`'s own facts (`hpool`), which hold at `A` and are kept by such writes (`hX`: `StableW`) and
give `B`'s (`hsub`): `q_edgeW`, the pool after the writes by `PoolMid.write`. -/
theorem q_leafPool (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0) (hS : 3200 ≤ S)
    (hpw : 2 ≤ T → Apart pool poolBytes wp (workerBytes * T))
    {A B : Cut2} {Bs : List Cut2} (hB : B ∈ Bs) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hX : StableW m0 S σ0 T pool wp cell sc a (qKc A.i) (Xc A)) (hsub : ∀ σr g d, Xc A σr g d → Xc B σr g d)
    (hpool : ∀ σr g d, Xc A σr g d → g 229 = pool ∧ 2 ≤ T)
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell sc a kr sp bytes held (Xc A) A g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hq : edgeW σ A B p lim = true) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell sc a kr sp bytes held Xc Bs) st' := by
  simp only [edgeW, Bool.and_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hAs, hBs⟩, hkeys⟩, hpq⟩, hK⟩, hlim⟩, hlen⟩, hal⟩, hbd⟩, hd⟩, hBd⟩, hA24⟩, hB24⟩,
    hA26⟩, hB0⟩, hph⟩ := hq
  have hAs' := std_of hAs
  have hb := hA.p.1
  have hg : ∀ j, PQG j → gOf σ (A.envAt k g st.data) j = g j := fun j hj => gOf_pqg hpq _ hj
  obtain ⟨hp229, hT⟩ : g 229 = pool ∧ 2 ≤ T := let ⟨_, hσ⟩ := hA.p.2.rt; hpool _ _ _ hσ.2.2.2.2.2.2.2
  have hby : ∀ q ∈ lim, ∀ x, InLim (A.envAt k g st.data) [q] x → scratchRet m0 S x ∨
      BL.OffHeap σ0 m0 T pool wp cell sc a x ∨ ∃ i < poolBytes, PhOff (qPhase B.i) i ∧ x = pool + BitVec.ofNat 64 i :=
    fun q hq x hx => limW_byte hpre hS hT hAs' hA.fixed hb hA.p.2.task hA24 hA26 hp229
      (List.all_eq_true.mp hlim q hq) hx
  have hone : ∀ x, InLim (A.envAt k g st.data) lim x → ∃ q ∈ lim, InLim (A.envAt k g st.data) [q] x :=
    fun x ⟨q, hq, h⟩ => ⟨q, hq, q, List.mem_singleton_self _, h⟩
  have hW : ∀ x, InLim (A.envAt k g st.data) lim x →
      scratchRet m0 S x ∨ BL.OffHeap σ0 m0 T pool wp cell sc a x ∨
        2 ≤ T ∧ InRange pool poolBytes x := fun x hx => by
    obtain ⟨q, hq, h⟩ := hone x hx
    rcases hby q hq x h with h | h | ⟨i, hi, -, rfl⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨hT, inRange_add_self hi⟩)
  have hPW : PoolW (PhOff (qPhase B.i)) T pool wp cell sc (InLim (A.envAt k g st.data) lim) := fun x hx hf => by
    obtain ⟨q, hq, h⟩ := hone x hx
    rcases hby q hq x h with h | h | h
    · exact (PoolFoot.not_stack hpre h hf).elim
    · exact (h.2.2.2.2.1 hf).elim
    · exact h
  have h := q_edgeW hpre hS hAs' (std_of hBs) hA hm hpc hok hkeys
    (fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · rcases Bool.or_eq_true _ _ ▸ List.all_eq_true.mp hd q hq with h | h
        · exact .inl h
        · rw [beq_iff_eq.mp h]
          exact .inr fun x hx => .inl (R.task_dirty (R.regions_some hA24) (R.regions_some hB24)
            (List.contains_iff_mem.mp hBd) (hg taskG (.inr (.inl rfl))) hx)
      · rcases limW_cases (List.all_eq_true.mp hlim q hq) with hs | rfl | ⟨lo, hi, rfl, hle, hall⟩
        · exact .inl hs
        · exact .inr fun x hx => .inl (R.task_dirty (R.regions_some hA24) (R.regions_some hB24)
            (List.contains_iff_mem.mp hBd) (hg taskG (.inr (.inl rfl))) hx)
        · refine .inr fun x hx => .inr ?_
          obtain ⟨i, hi, -, rfl⟩ := poolLim_byte hpre hT hA26 hp229 hle hall hx
          exact hp_pool ⟨hT, inRange_add_self hi⟩)
    hW (Pl' := QPl σ0 m0 T pool wp cell sc a B.i)
    (fun σr hpl hso => ⟨by
      simp only [hB0, ↓reduceIte]
      exact PoolMid.write hpre hpw (QPl.toMid hT hph hpl) (hm.kept_ro hA.wf) hso hPW,
      fun h2 q hq => ((PoolW.agree hpre h2 hpw hPW hso).2.1 q (.inl hq)).trans (hpl.2 h2 q hq)⟩)
    (fresh2_none hlen) (aliasOk_spec hal hA.m) (fun q hq => by rw [List.isEmpty_iff.mp hbd] at hq; cases hq) hg
    (fun σr _ hx => hsub _ _ _ (hX σr g _ st.data st'.data _
      (fun j hj => BL.gOf_out (fun q hq e => by
        have := List.all_eq_true.mp hK q hq; rw [e, hj] at this; cases this) _)
      (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf (E.writes_of_edge hok)) hW hx))
  exact .done _ (.inr ⟨B, hB, _, h⟩)

/-- **A leaf at a panic of `Q`** (`qSites`), RSP the local area's base: a stop. -/
theorem q_leafPanic (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} (hAs : stdB A = true) {Bs : List Cut2} {kr : Script (List E × List E)}
    {sp : Sponge} {bytes : List UInt8} {held : Sponge} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {Xc : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell sc a kr sp bytes held X A g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hrsp : Sy.reg .rsp = some (.ptr 8 0))
    {d : Nat} (hd : d ∈ qSites) (hpc : st'.pc = Host.addrOf (k + d)) :
    Eventually (step1 Host.exe) (QR k rt S σ0 m0 T pool wp cell sc a kr sp bytes held Xc Bs) st' :=
  (q_panic_leaf hp hpre hS (std_of hAs) hA hm hrsp hd hpc).mono fun _ h => .inl h

/-! ## Calls never taken: the `OnceLock` setups and `panic_count`'s slow path -/

/-- `TOPOLOGY`'s `Once` word (constant region 21, 4 bytes at 16) not `0`: the branch to its setup. -/
def onceTq : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 21 16 4) (.load 21 16 4)) (.lit 0))

/-- `POOL`'s `Once` word (constant region 22, 4 bytes at 8) not `0`: the branch to its setup. -/
def oncePq : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 22 8 4) (.load 22 8 4)) (.lit 0))

/-- `GLOBAL_PANIC_COUNT` (constant region 23) without its `ALWAYS_ABORT` bit `0`: taken false, the
branch to `panic_count::is_zero_slow_path`. -/
def panicZ : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 23 0 8) (.lit 1)) (.bin .shl .W64 (.load 23 0 8) (.lit 1)))
    (.lit 0)

/-- Fewer than two threads (`TOPOLOGY`'s two counts, constant region 21): a dispatch's test before `POOL` is read. -/
def thrQ : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.load 21 8 8) (.load 21 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 21 8 8) (.load 21 0 8)) (.lit 1))

/-- **A condition no leaf of `Q` meets**: a `OnceLock` setup's branch (`onceTq`; `oncePq` past the threads'
test, `thrQ` false) or `panic_count`'s slow path (`panicZ` false, or its negation true). -/
def deadC (cs : List (SBool × Bool)) : Bool :=
  cs.contains (onceTq, true) || (cs.contains (oncePq, true) && cs.contains (thrQ, false)) ||
    cs.contains (panicZ, false) ||
    cs.contains (.not panicZ, true)

omit [Host] in
theorem inRange_offQ {b : BitVec 64} {o i n : Nat} (h : o + i < n) :
    InRange b n (b + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_assoc, BitVec.add_comm b, BitVec.add_sub_cancel, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _)) h)

/-- `TOPOLOGY`'s counts at an environment whose region 21 it is: `thrQ` is false only with two threads. -/
theorem thrQ_two {env : Env} (h21 : env.base 21 = addrOf topologyLabel) {T : Nat}
    (ht : TopologyAt T env.mem0) (h : thrQ.eval env = false) : 2 ≤ T := by
  obtain ⟨perf, eff, hp, he, -, hT, -⟩ := ht
  have hl : ∀ {o v : Nat}, WordAt env.mem0 (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v →
      env.load 21 o 8 = BitVec.ofNat 64 v := fun {o v} hw => by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h21, hw.2]
  have hx : (Sym.bin .add .W64 (.load 21 8 8) (.load 21 0 8)).eval env = BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
    show BinOp.apply .add .W64 (env.load 21 8 8) (env.load 21 0 8) = _
    rw [hl he, hl (o := 0) (by rw [BitVec.add_zero]; exact hp), ProverX64V3Clmul.Trace.add_ofNat_apply]
    apply BitVec.eq_of_toNat_eq
    simp
  have hm : (eff + perf) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have h' : (CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.load 21 8 8) (.load 21 0 8)).eval env) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.load 21 8 8) (.load 21 0 8)).eval env) (BitVec.ofNat 64 1)) =
        false := h
  rw [hx, ProverX64V3Clmul.Trace.ult_apply hm (by decide), ProverX64V3Clmul.Trace.eq_apply hm (by decide)] at h'
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
  have := Nat.mod_le (eff + perf) (2 ^ 64)
  omega

/-- **The statics as at a ready pool** in every phase: `TOPOLOGY`'s and, with two threads, `POOL`'s `Once` words
`0`, no thread panicking. -/
theorem QPl.statics {i : Nat} {σ : RtState} {d : DataMem} (h : QPl σ0 m0 T pool wp cell sc a i σ d) :
    TopologyAt T d ∧ (2 ≤ T → WordAt d (addrOf poolLabel + 8#64) 4 0) ∧ NoPanic d := by
  obtain ⟨h1, -⟩ := h
  split at h1
  · obtain ⟨_, ⟨⟨ht, hpp, -, -, -, -, -, -, hnp⟩, -⟩, -⟩ := h1
    exact ⟨ht, fun h2 => (hpp h2).pool.2.1, hnp⟩
  · obtain ⟨-, d0, ⟨ht, ⟨⟨-, hp8, -, -, -, -, -, -, -, -, -, -, hnp⟩, -⟩, -⟩, -, -, hst, -⟩ := h1
    refine ⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun j hj =>
        hst _ (.inr (.inl (.inl (ProverAsm.Commit.X64.inRange_add _ hj)))),
      fun _ => hp8.of_agree fun j hj => hst _ (.inr (.inl (.inr (.inl (inRange_offQ (by
        simp only [ProverAsm.Runtime.poolStaticBytes]; omega)))))),
      hnp.of_agree fun j hj => hst _ (.inr (.inl (.inr (.inr ?_))))⟩
    rw [show addrOf globalPanicCountLabel + BitVec.ofNat 64 j =
      addrOf globalPanicCountLabel + BitVec.ofNat 64 0 + BitVec.ofNat 64 j by simp]
    exact inRange_offQ (by omega)

omit [Host] in
/-- A load of 4 bytes holding the word `0`. -/
theorem load4_zeroQ {env : Env} {r off : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 4 0) :
    env.load r off 4 = 0 := by
  rw [Env.load_of_bytesAt (bs := List.replicate 4 0) (by simp) fun i hi => by
    rw [ProverAsm.Runtime.WordAt.byte h (by simpa using hi)]
    have : i < 4 := by simpa using hi
    interval_cases i <;> rfl]
  decide

omit [Host] in
/-- A load of 8 bytes holding the word `0`. -/
theorem load8_zeroQ {env : Env} {r off : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 8 0) :
    env.load r off 8 = 0 := by
  rw [Env.load_of_bytesAt (bs := List.replicate 8 0) (by simp) fun i hi => by
    rw [ProverAsm.Runtime.WordAt.byte h (by simpa using hi)]
    have : i < 8 := by simpa using hi
    interval_cases i <;> rfl]
  decide

/-- **A leaf of `Q` under a condition no leaf meets** (`deadC`: a `OnceLock` setup's branch or
`panic_count`'s slow path) is not taken: the pool's phase keeps the statics as at a ready pool
(`QPl.statics`). -/
theorem q_leafDead {A : Cut2} (hAs : stdB A = true) {kr : Script (List E × List E)} {sp : Sponge}
    {bytes : List UInt8} {held : Sponge} {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : QAt k rt S σ0 m0 T pool wp cell sc a kr sp bytes held X A g st)
    {cs : List (SBool × Bool)} (hc : CondsOk (A.envAt k g st.data) cs) (hd : deadC cs = true) : False := by
  obtain ⟨σ, hσ⟩ := hA.p.2.rt
  obtain ⟨htop, hp8, hnp⟩ := QPl.statics hσ.2.2.2.1
  obtain ⟨_, _, -, -, ht, -⟩ := id htop
  have hS := std_of hAs
  have hT := hS.const_base rfl hA.m 11 (by decide)
  have hP := hS.const_base rfl hA.m 12 (by decide)
  have hG := hS.const_base rfl hA.m 13 (by decide)
  have e0 : (A.envAt k g st.data).load 21 16 4 = 0 := load4_zeroQ (by
    rw [show (21 : Nat) = 10 + 11 from rfl, hT]; exact ht)
  have e1 : 2 ≤ T → (A.envAt k g st.data).load 22 8 4 = 0 := fun h2 => load4_zeroQ (by
    rw [show (22 : Nat) = 10 + 12 from rfl, hP]; exact hp8 h2)
  have e2 : (A.envAt k g st.data).load 23 0 8 = 0 := load8_zeroQ (by
    rw [show (23 : Nat) = 10 + 13 from rfl, hG, BitVec.add_zero]; exact hnp)
  simp only [deadC, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at hd
  rcases hd with ((h | ⟨h, ht2⟩) | h) | h
  · have := mem_of_allOf hc h
    simp only [onceTq, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, e0] at this
    exact absurd this (by decide)
  · have := mem_of_allOf hc h
    simp only [oncePq, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply,
      e1 (thrQ_two hT htop (mem_of_allOf hc ht2))] at this
    exact absurd this (by decide)
  · have := mem_of_allOf hc h
    simp only [panicZ, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, e2] at this
    exact absurd this (by decide)
  · have := mem_of_allOf hc h
    simp only [panicZ, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, e2] at this
    exact absurd this (by decide)

/-- `coarsen`'s push's new capacity: `1` from an empty `Vec`, else twice its capacity (ghost 240). -/
def newCap : Sym :=
  .ite (.cmp .eq .W64 (.bin .and .W64 (.var 240) (.var 240)) (.lit 0)) (.lit 1) (.bin .add .W64 (.var 240) (.var 240))

/-- **`RawVec`'s capacity overflow** (the branch to 8724): the new capacity (`newCap`) at least
`2^59 - 1`, the most `16`-byte elements a block of `isize::MAX` bytes holds. -/
def capOver : SBool :=
  .and (.not (.cmp .ult .W64 newCap (.lit 576460752303423487)))
    (.not (.cmp .eq .W64 newCap (.lit 576460752303423487)))

/-- **No capacity overflow** with a capacity of at most `2^57`. -/
theorem capOver_false {env : Env} (h : (env.vars 240).toNat ≤ 2 ^ 57) : capOver.eval env = false := by
  have hlt : (newCap.eval env).toNat < 576460752303423487 := by
    simp only [newCap, Sym.eval, SBool.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
    split
    · simp
    · rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
  have hu : (CmpOp.apply .ult .W64 (newCap.eval env) (BitVec.ofNat 64 576460752303423487)) = true := by
    simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
    exact hlt
  simp only [capOver, SBool.eval, Sym.eval]
  rw [hu]
  rfl

/-- The `Vec`'s length (ghost 241) not its capacity (240): the push's branch past the growth. -/
def lenCap : SBool := .not (.cmp .eq .W64 (.var 241) (.var 240))

/-- **A leaf past `RawVec`'s capacity overflow is not taken**: its conditions (`capOver`, then the
length the capacity, `lenCap` false) fail when `A`'s own facts bound the `Vec`'s length (ghost 241)
below `2^57` (`hlen`). -/
theorem q_leafCap {A : Cut2} {kr : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8}
    {held : Sponge} {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : QAt k rt S σ0 m0 T pool wp cell sc a kr sp bytes held X A g st)
    (hlen : ∀ σr g d, X σr g d → (g 241).toNat < 2 ^ 57) {cs : List (SBool × Bool)}
    (hc : CondsOk (A.envAt k g st.data) ((capOver, true) :: (lenCap, false) :: cs)) : False := by
  obtain ⟨_, hσ⟩ := hA.p.2.rt
  have hl := hlen _ _ _ hσ.2.2.2.2.2.2.2
  have he : g 241 = g 240 := by
    have h2 := hc.2.1
    simp only [lenCap, SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.not_eq_false',
      beq_iff_eq] at h2
    exact h2
  have h := capOver_false (env := A.envAt k g st.data) (show (g 240).toNat ≤ 2 ^ 57 by rw [← he]; omega)
  rw [hc.1] at h
  cases h

end

end

end ProverAsm.Bus.X64.Products.Q
