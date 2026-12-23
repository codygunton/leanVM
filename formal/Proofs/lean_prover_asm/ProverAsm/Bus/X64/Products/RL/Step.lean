module

public import ProverAsm.Bus.X64.Products.Step
public import ProverAsm.Bus.X64.Products.WalkOk
public import ProverAsm.Bus.X64.Products.RL.Cuts

/-!
# `gkr::prove_products_with`: `RL`, from cut to cut

`RL`'s cuts are `cutL`'s (`cut3`: `IN_TASK`'s byte the shared region 24, dirty; the `ProverState`,
own region 0), some with regions of their own past it, each dirty or read-only. A leaf's writes and
`A`'s own dirty ranges land (`limsE`, decided on the leaf, `limsOk` on a walk) in the stack
(`StackLim`), in a range `B` holds dirty on the same region (`sameDirty`: one base ghost, which the
edge keeps), or on a region of `hs`, whose bytes the caller shows in the heap part (`Hp`). `e_step`
and `e_call` are `pstep` and `pcall` with those ranges discharged.

`EPlain`: a cut with no region past the `ProverState`; its aliases and bounds are `cut3`'s, so a
leaf into it (`e_next`) needs no fresh region, alias or bound.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN

set_option Elab.async false

@[expose] public section


/-- `A`'s range `q` in a dirty range of `B` on the same region: `A`'s and `B`'s region `q.1` on one
base ghost, neither set by `σ` nor a call's result (`ex`). -/
def sameDirty (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (q : Nat × Nat × Nat) : Bool :=
  match A.rs[q.1]?, B.rs[q.1]? with
  | some (u, _), some (u', _) => u == u' && (σ.lookup u).isNone && !ex.contains u &&
      B.dirty.any fun r => r.1 == q.1 && decide (r.2.1 ≤ q.2.1) && decide (q.2.2 ≤ r.2.2)
  | _, _ => false

/-- `A`'s own dirty ranges and the leaf's `lim`: each in the stack, in `B`'s dirty ranges on the same
region, or on a region of `hs`. -/
def limsE (σ : List (Nat × Sym)) (ex : List Nat) (A B : Cut2) (hs : List Nat) (lim : List (Nat × Nat × Nat)) :
    Bool :=
  (A.dirty.tail ++ lim).all fun q => StackLim q || sameDirty σ ex A B q || hs.contains q.1

/-- A leaf of a walk from `A`, the heap regions `hs`: at a cut `B` of `Bs`, its ghosts keep the
base ones and its ranges are `limsE`'s; at a call returning to `B`, also the results' ghosts and
the callee's ranges. -/
def leafLims (callee : Nat → Callee) (A : Cut2) (Bs : List Cut2) (hs : List Nat) (l : Leaf) : Bool :=
  match l.stop with
  | .at n => match Bs.find? (·.i == n) with
    | some B => KeepsBase (σOf [] A B l.S) && limsE (σOf [] A B l.S) [] A B hs (limOf l.S)
    | none => true
  | .call _ n => match Bs.find? (·.i == n) with
    | some B =>
      let ex := exOf (callee n).res (callee n).resM
      KeepsBase (σOf ex A B l.S) && ex.all keyOk && limsE (σOf ex A B l.S) ex A B hs (limOf l.S ++ (callee n).clim)
    | none => true
  | _ => true

/-- Every leaf of a walk from `A` is `leafLims`. -/
def limsOk (callee : Nat → Callee) (A : Cut2) (Bs : List Cut2) (hs : List Nat) : Option (List Leaf) → Bool
  | some lv => lv.all (leafLims callee A Bs hs)
  | none => false

theorem limsOk_edge {callee : Nat → Callee} {A : Cut2} {Bs : List Cut2} {hs : List Nat} {lv : List Leaf}
    {l : Leaf} {n : Nat} {B : Cut2} (h : limsOk callee A Bs hs (some lv) = true) (hl : l ∈ lv)
    (hs' : l.stop = .at n) (hB : Bs.find? (·.i == n) = some B) :
    KeepsBase (σOf [] A B l.S) = true ∧ limsE (σOf [] A B l.S) [] A B hs (limOf l.S) = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafLims, hs', hB, Bool.and_eq_true] at h'
  exact h'

theorem limsOk_call {callee : Nat → Callee} {A : Cut2} {Bs : List Cut2} {hs : List Nat} {lv : List Leaf}
    {l : Leaf} {n : Nat} {B : Cut2} {lb : Label} (h : limsOk callee A Bs hs (some lv) = true) (hl : l ∈ lv)
    (hs' : l.stop = .call lb n) (hB : Bs.find? (·.i == n) = some B) :
    KeepsBase (σOf (exOf (callee n).res (callee n).resM) A B l.S) = true ∧
      (exOf (callee n).res (callee n).resM).all keyOk = true ∧
      limsE (σOf (exOf (callee n).res (callee n).resM) A B l.S) (exOf (callee n).res (callee n).resM) A B hs
        (limOf l.S ++ (callee n).clim) = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [leafLims, hs', hB, Bool.and_eq_true] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- A range `sameDirty` places: in `B`'s dirty ranges, under ghosts `g'` that keep `A`'s region's. -/
theorem sameDirty_inLim {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut2} {q : Nat × Nat × Nat}
    (h : sameDirty σ ex A B q = true) {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hg : ∀ u, σ.lookup u = none → ex.contains u = false → g' u = g u) {x : BitVec 64}
    (hx : InLim (A.envAt k g d) [q] x) : InLim (B.envAt k g' d') B.dirty x := by
  obtain ⟨q', hq', b, sz, hb, h1, h2⟩ := hx
  rw [List.mem_singleton] at hq'
  subst hq'
  unfold sameDirty at h
  cases hA : A.rs[q'.1]? with
  | none => rw [hA] at h; cases h
  | some pa =>
    cases hB : B.rs[q'.1]? with
    | none => rw [hA, hB] at h; cases h
    | some pb =>
      obtain ⟨u, n⟩ := pa
      obtain ⟨u', n'⟩ := pb
      rw [hA, hB] at h
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true',
        List.any_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, hl⟩, he⟩, r, hr, ⟨hr1, hr2⟩, hr3⟩ := h
      have hb' : (A.regions g)[q'.1]? = some (b, sz) := hb
      rw [Cut.regions_get, hA] at hb'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      refine ⟨r, hr, g u, n', ?_, by omega, by omega⟩
      show (B.regions g')[r.1]? = _
      rw [Cut.regions_get, hr1, hB]
      simp [hg u hl he]

/-- **The ranges of a leaf** (`limsE`) in `pstep`'s and `pcall`'s terms, the regions of `hs` in the
heap part (`hH`). -/
theorem limsE_lim {σ : List (Nat × Sym)} {ex : List Nat} {A B : Cut2} {hs : List Nat}
    {lim : List (Nat × Nat × Nat)} (h : limsE σ ex A B hs lim = true) {g g' : Nat → BitVec 64}
    {d d' : MachineData} (hg : ∀ u, σ.lookup u = none → ex.contains u = false → g' u = g u)
    (hH : ∀ q ∈ A.dirty.tail ++ lim, q.1 ∈ hs → ∀ x, InLim (A.envAt k g d) [q] x → Hp S σ0 T pool wp sc a m0 g x) :
    ∀ q ∈ A.dirty.tail ++ lim, StackLim q = true ∨ ∀ x, InLim (A.envAt k g d) [q] x →
      InLim (B.envAt k g' d') B.dirty x ∨ Hp S σ0 T pool wp sc a m0 g x := by
  intro q hq
  have hq' := List.all_eq_true.mp h q hq
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hq'
  rcases hq' with (h1 | h1) | h1
  · exact .inl h1
  · exact .inr fun x hx => .inl (sameDirty_inLim h1 hg hx)
  · exact .inr fun x hx => .inr (hH q hq h1 x hx)

/-- A ghost an edge keeps: `gOf σ` of one `σ` does not set. -/
theorem gOf_keep {σ : List (Nat × Sym)} {g : Nat → BitVec 64} {d : MachineData} {A : Cut2} {u : Nat}
    (h : σ.lookup u = none) : gOf σ (A.envAt k g d) u = g u := by
  unfold gOf sv; rw [h]; rfl

/-- A ghost a call keeps: neither `σ`'s nor a result (a register's or a word's). -/
theorem gC_keep {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {g : Nat → BitVec 64} {d d2 : MachineData} {A : Cut2} {u : Nat} (h : σ.lookup u = none)
    (he : (exOf res resM).contains u = false) :
    gC σ res resM (A.envAt k g d) d2 u = g u := by
  have h1 : res.find? (fun q => q.2 == u) = none := List.find?_eq_none.mpr fun q hq hu => by
    rw [exOf, List.contains_iff_mem.mpr (List.mem_append_left _
      (List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hu⟩))] at he
    cases he
  have h2 : resM.find? (fun q => q.2.2 == u) = none := List.find?_eq_none.mpr fun q hq hu => by
    rw [exOf, List.contains_iff_mem.mpr (List.mem_append_right _
      (List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hu⟩))] at he
    cases he
  simp only [gC, h1, h2]
  exact gOf_keep h

/-- **A leaf of part e at the next cut**: `pstep` with the leaf's ranges decided (`limsE`), those on
the regions `hs` in the heap part. -/
theorem e_step (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hkeys : KeepsBase σ = true) {hs : List Nat}
    (hL : limsE σ [] A B hs lim = true)
    (hH : ∀ q ∈ A.dirty.tail ++ lim, q.1 ∈ hs → ∀ x, InLim (A.envAt k g st.data) [q] x →
      Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 a) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' :=
  pstep hpre hS hAs hBs hA hm hpc hok hkeys (limsE_lim hL (fun _ h _ => gOf_keep h) hH) hfr hal hbd hQ

/-- **A call leaf at the next cut** (results `res` in registers, `resM` in words): `pcall` with
the leaf's and the callee's ranges decided (`limsE`), those on the regions `hs` in the heap part. -/
theorem e_call (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : Spec (Kraken.Labels.label! l) Pc Qc) (hPc : Pc st1.data)
    {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ res resM A B p Sy lim clim [] = true) (hkeys : KeepsBase σ = true)
    (hres : (exOf res resM).all keyOk = true) {hs : List Nat}
    (hL : limsE σ (exOf res resM) A B hs (lim ++ clim) = true)
    (hH : ∀ q ∈ A.dirty.tail ++ (lim ++ clim), q.1 ∈ hs → ∀ x, InLim (A.envAt k g st.data) [q] x →
      Hp S σ0 T pool wp sc a m0 g x)
    {Rc : BitVec 64 → Prop}
    (hB : ∀ st2 : MachineState, Qc st1.data st2.data →
      CallEff (A.envAt k g st.data) (Out σ0 S m0 a) m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      Fresh2 m0 st2.data (Out σ0 S m0 a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases.tail,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds.drop 17,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      st2.data.df = false ∧ Q' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ Q' g d) (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 :=
  pcall hpre hS hAs hBs hA hm hpc hspec hPc hok hkeys hres (fun q hq => by
    have hq' := List.all_eq_true.mp hL q hq
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hq'
    rcases hq' with (h1 | h1) | h1
    · exact .inl h1
    · exact .inr fun x hx _ => .inl (sameDirty_inLim h1 (fun _ h he => gC_keep h he) hx)
    · exact .inr fun x hx _ => .inr (hH q hq h1 x hx)) hB

end

/-- A cut of part e with no region, alias or bound of its own: `cut3`'s, `IN_TASK`'s byte `task`. -/
structure EPlain (c : Cut2) : Prop where
  std : Std c
  rs : c.rs = baseRs ++ constRs ++ (taskG, 1) :: psR
  al : c.aliases = (.ptr 8 (-8), 9, 0) :: psA
  bounds : c.bounds = alignB ++ constAl 10

theorem cutL_ePlain {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {t : Sym} :
    EPlain (cutL i regs words (task := t)) :=
  ⟨cut2_std, rfl, rfl, rfl⟩

theorem EPlain.withRet {c : Cut2} (h : EPlain c) (n : Nat) : EPlain { c with ret := n } :=
  ⟨⟨h.std.rs, h.std.labels, h.std.aliases, h.std.bounds, h.std.dirty⟩, h.rs, h.al, h.bounds⟩

theorem EPlain.length {c : Cut2} (h : EPlain c) : c.rs.length = 26 := by
  rw [h.rs, List.length_append, baseRs_constRs_length]; rfl

section
variable [Host] {k : Nat}

/-- An `EPlain` cut's `ProverState` alias holds under any ghosts. -/
theorem EPlain.alias {c : Cut2} (h : EPlain c) (g : Nat → BitVec 64) (d : MachineData) :
    ∀ q ∈ c.aliases.tail, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [h.al] at hq
  simp only [List.tail_cons, psA, List.mem_singleton] at hq
  subst hq
  have e : (c.envAt k g d).regions[25]? = some (g 3, 288) := by
    show (c.regions g)[25]? = _
    rw [Cut.regions_get, h.rs]
    simp [baseRs, constRs, consts_length, psR]
  simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, BitVec.ofInt_ofNat]
  exact (BitVec.add_zero _).symm

omit [Host] in
/-- An `EPlain` cut has no bound past `cut3`'s seventeen. -/
theorem EPlain.bounds_drop {c : Cut2} (h : EPlain c) : c.bounds.drop 17 = [] := by
  rw [h.bounds]; simp [alignB, constAl, consts_length]

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A leaf of part e into an `EPlain` cut**: `e_step`, no fresh region, alias or bound to show. -/
theorem e_next (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBp : EPlain B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 26 Sy lim = true) (hkeys : KeepsBase σ = true) {hs : List Nat}
    (hL : limsE σ [] A B hs lim = true)
    (hH : ∀ q ∈ A.dirty.tail ++ lim, q.1 ∈ hs → ∀ x, InLim (A.envAt k g st.data) [q] x →
      Hp S σ0 T pool wp sc a m0 g x)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' :=
  e_step hpre hS hAs hBp.std hA hm hpc hok hkeys hL hH (fresh2_none (le_of_eq hBp.length))
    (hBp.alias _ _) (fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq List.not_mem_nil) hQ

end

end

end ProverAsm.Bus.X64.Products.RL
