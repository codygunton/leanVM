module

public import ProverAsm.Bus.X64.Products.Step
public import ProverAsm.Bus.X64.Products.WalkOk
public import ProverAsm.Bus.X64.Products.RL.Facts
public import ProverAsm.Bus.X64.Products.E.Step

/-!
# `gkr::prove_products_with`: `RL`, from cut to cut

`RL`'s cuts are `cutL`'s (`cut3`: `IN_TASK`'s byte the shared region 24, dirty; the `ProverState`,
own region 0), some with regions of their own past it, each dirty or read-only. A leaf's writes and
`A`'s own dirty ranges land (`limsE`, decided on the leaf, `limsOk` on a walk) in the stack
(`StackLim`), in a range `B` holds dirty on the same region (`sameDirty`: one base ghost, which the
edge keeps), or on a region of `hs`, whose bytes the caller shows in the heap part (`Hp`). `e_step`
and `e_call` are `pstep` and `pcall` with those ranges discharged.

`Plain`: a cut with no region past the `ProverState`; its aliases and bounds are `cut3`'s, so a
leaf into it (`e_next`) needs no fresh region, alias or bound. `rl_leaf`: a leaf between two
`Plain` cuts that writes only the stack, `PR` carried.

`PR.rtCall`: `PR` across a runtime call (`RtPost`), the pool kept by the call's footprint missing its
bytes (`foot_not_pool`); the trees' states and the `SplitEq`'s tables by the live blocks kept
(`TreesLive.rtCall`, `SplitEqLive.rtCall`). `PR.alloc`, `PR.realloc`, `PR.posixMemalign`, `PR.free`:
`PR` across the allocator's calls, a block handed out a `Blk` (`Blk.handed`).
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)
open ProverAsm.Contract.Bus.Balance (CoarsenSpec CoarsenPre CoarsenPost coarsenLabel)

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

/-- A ghost a call's leaf gives, not a result (a register's or a word's): the edge's. -/
theorem gC_gOf {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {env : Env} {d2 : MachineData} {u : Nat} (he : (exOf res resM).contains u = false) :
    gC σ res resM env d2 u = gOf σ env u := by
  have h1 : res.find? (fun q => q.2 == u) = none := List.find?_eq_none.mpr fun q hq hu => by
    rw [exOf, List.contains_iff_mem.mpr (List.mem_append_left _
      (List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hu⟩))] at he
    cases he
  have h2 : resM.find? (fun q => q.2.2 == u) = none := List.find?_eq_none.mpr fun q hq hu => by
    rw [exOf, List.contains_iff_mem.mpr (List.mem_append_right _
      (List.mem_map.mpr ⟨q, hq, beq_iff_eq.mp hu⟩))] at he
    cases he
  simp only [gC, h1, h2]
  rfl

/-- A ghost a call keeps: neither `σ`'s nor a result (a register's or a word's). -/
theorem gC_keep {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {g : Nat → BitVec 64} {d d2 : MachineData} {A : Cut2} {u : Nat} (h : σ.lookup u = none)
    (he : (exOf res resM).contains u = false) :
    gC σ res resM (A.envAt k g d) d2 u = g u :=
  (gC_gOf he).trans (gOf_keep h)

/-- A ghost an edge sets: `gOf σ` of one `σ` sets to `s`. -/
theorem gOf_some {σ : List (Nat × Sym)} {g : Nat → BitVec 64} {d : MachineData} {A : Cut2} {u : Nat} {s : Sym}
    (h : σ.lookup u = some s) : gOf σ (A.envAt k g d) u = s.eval (A.envAt k g d) := by
  unfold gOf sv; rw [h]; rfl

/-- A ghost a call's leaf sets, not a result. -/
theorem gC_some {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {g : Nat → BitVec 64} {d d2 : MachineData} {A : Cut2} {u : Nat} {s : Sym} (h : σ.lookup u = some s)
    (he : (exOf res resM).contains u = false) :
    gC σ res resM (A.envAt k g d) d2 u = s.eval (A.envAt k g d) :=
  (gC_gOf he).trans (gOf_some h)

/-- **A leaf of part e at the next cut**: `pstep` with the leaf's ranges decided (`limsE`), those on
the regions `hs` in the heap part. -/
theorem e_step (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hkeys : KeepsBase σ = true) {hs : List Nat}
    (hL : limsE σ [] A B hs lim = true)
    (hH : ∀ q ∈ A.dirty.tail ++ lim, q.1 ∈ hs → ∀ x, InLim (A.envAt k g st.data) [q] x →
      Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17,
      (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' :=
  pstep hpre hS hAs hBs hA hm hpc hok hkeys (limsE_lim hL (fun _ h _ => gOf_keep h) hH) hfr hal hbd hQ

/-- **A call leaf at the next cut** (results `res` in registers, `resM` in words): `pcall` with
the leaf's and the callee's ranges decided (`limsE`), those on the regions `hs` in the heap part. -/
theorem e_call (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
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
      CallEff (A.envAt k g st.data) (Out σ0 S m0 T sc a) m0 B (gC σ res resM (A.envAt k g st.data) st2.data) p clim
        Rc st1.data st2.data ∧
      Fresh2 m0 st2.data (Out σ0 S m0 T sc a) B (gC σ res resM (A.envAt k g st.data) st2.data) p ∧
      (∀ q ∈ B.aliases.tail,
        q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) =
        (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data).base q.2.1 +
          BitVec.ofInt 64 q.2.2) ∧
      (∀ q ∈ B.bounds.drop 17,
        (q.1.eval (B.envAt k (gC σ res resM (A.envAt k g st.data) st2.data) st2.data)).toNat < q.2) ∧
      st2.data.df = false ∧ Q' (gC σ res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ Q' g d) (gC σ res resM (A.envAt k g st.data) st2.data) st2) st1 :=
  pcall hpre hS hAs hBs hA hm hpc hspec hPc hok hkeys hres (fun q hq => by
    have hq' := List.all_eq_true.mp hL q hq
    simp only [Bool.or_eq_true, List.contains_iff_mem] at hq'
    rcases hq' with (h1 | h1) | h1
    · exact .inl h1
    · exact .inr fun x hx _ => .inl (sameDirty_inLim h1 (fun _ h he => gC_keep h he) hx)
    · exact .inr fun x hx _ => .inr (hH q hq h1 x hx)) hB

end

/-- **A cut of `RL` with no region past the `ProverState`** and no alias, bound or born region of its
own: `cut3`'s, `IN_TASK`'s byte (region 24) and the frame its only dirty ranges. -/
structure Plain (c : Cut2) : Prop where
  std : Std c
  rs : c.rs = baseRs ++ constRs ++ (taskG, 1) :: psR
  al : c.aliases = (.ptr 8 (-8), 9, 0) :: psA
  bounds : c.bounds = alignB ++ constAl 10
  dirty : c.dirty = [(0, 0, 48), (24, 0, 1)]

theorem cutL_plain {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {t : Sym} :
    Plain (cutL i regs words (task := t)) :=
  ⟨cut2_std, rfl, rfl, rfl, rfl⟩

theorem Plain.withRet {c : Cut2} (h : Plain c) (n : Nat) : Plain { c with ret := n } :=
  ⟨⟨h.std.rs, h.std.labels, h.std.aliases, h.std.bounds, h.std.dirty⟩, h.rs, h.al, h.bounds, h.dirty⟩

/-- The regions of a `Plain` cut's list: 24 `IN_TASK`'s byte, 25 the `ProverState`. -/
theorem rs_24 : (baseRs ++ constRs ++ (taskG, 1) :: psR)[24]? = some (41, 1) := by
  rw [List.getElem?_append_right (by rw [baseRs_constRs_length]), baseRs_constRs_length]; rfl

theorem rs_25 : (baseRs ++ constRs ++ (taskG, 1) :: psR)[25]? = some (3, 288) := by
  rw [List.getElem?_append_right (by rw [baseRs_constRs_length]; omega), baseRs_constRs_length]; rfl

theorem Plain.length {c : Cut2} (h : Plain c) : c.rs.length = 26 := by
  rw [h.rs, List.length_append, baseRs_constRs_length]; rfl

/-- A `Plain` cut has no bound past `cut3`'s seventeen. -/
theorem Plain.bounds_drop {c : Cut2} (h : Plain c) : c.bounds.drop 17 = [] := by
  rw [h.bounds]; simp [alignB, constAl, consts_length]

section
variable [Host] {k : Nat}

/-- A `Plain` cut's `ProverState` alias holds under any ghosts. -/
theorem Plain.alias {c : Cut2} (h : Plain c) (g : Nat → BitVec 64) (d : MachineData) :
    ∀ q ∈ c.aliases.tail, q.1.eval (c.envAt k g d) = (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [h.al] at hq
  simp only [List.tail_cons, psA, List.mem_singleton] at hq
  subst hq
  have e : (c.envAt k g d).regions[25]? = some (g 3, 288) := by
    show (c.regions g)[25]? = _
    rw [Cut.regions_get, h.rs, rs_25]; rfl
  simp only [Env.base, own, e, Option.map_some, Option.getD_some, Sym.eval, BitVec.ofInt_ofNat]
  exact (BitVec.add_zero _).symm

/-- `IN_TASK`'s byte at two `Plain` cuts, ghost 41 kept: the same, and dirty at both. -/
theorem Plain.task_dirty {A B : Cut2} (hA : Plain A) (hB : Plain B) {σ : List (Nat × Sym)}
    (h41 : σ.lookup taskG = none) {g : Nat → BitVec 64} {d d' : MachineData} {x : BitVec 64}
    (hx : InLim (A.envAt k g d) [(24, 0, 1)] x) :
    InLim (B.envAt k (gOf σ (A.envAt k g d)) d') B.dirty x := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hx
  simp only [List.mem_singleton] at hq
  subst hq
  have eA : (A.envAt k g d).regions[24]? = some (g 41, 1) := by
    show (A.regions g)[24]? = _
    rw [Cut.regions_get, hA.rs, rs_24]; rfl
  refine ⟨(24, 0, 1), by rw [hB.dirty]; simp, b, sz, ?_, h1, h2⟩
  rw [eA] at hb
  show (B.regions _)[24]? = _
  rw [Cut.regions_get, hB.rs, rs_24, ← hb]
  show some (gOf σ (A.envAt k g d) 41, 1) = _
  rw [gOf_keep h41]

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A leaf into a `Plain` cut**: `e_step`, no fresh region, alias or bound to show. -/
theorem e_next (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBp : Plain B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 26 Sy lim = true) (hkeys : KeepsBase σ = true) {hs : List Nat}
    (hL : limsE σ [] A B hs lim = true)
    (hH : ∀ q ∈ A.dirty.tail ++ lim, q.1 ∈ hs → ∀ x, InLim (A.envAt k g st.data) [q] x →
      Hp S σ0 T pool wp sc a m0 g x)
    (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' :=
  e_step hpre hS hAs hBp.std hA hm hpc hok hkeys hL hH (fresh2_none (le_of_eq hBp.length))
    (hBp.alias _ _) (fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq List.not_mem_nil) hQ

/-- The ghosts no leaf of `RL` between its cuts sets: `PR`'s, `IN_TASK`'s byte's (41), the
`SplitEq`'s (`loBits` at 295, its tables at 1000 to 1012). -/
def rlKeep (j : Nat) : Bool :=
  j == 26 || j == 40 || j == 41 || j == 295 || (420 ≤ j && j < 427) || (1000 ≤ j && j < 1013) ||
    (1700 ≤ j && j < 1730)

omit [Host] in
theorem rlKeep_lookup {σ : List (Nat × Sym)} (h : σ.all (fun q => !rlKeep q.1) = true) {j : Nat}
    (hj : rlKeep j = true) : σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    obtain ⟨u, s⟩ := q
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have : (j == u) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [hj] at h; exact absurd h.1 (by decide)
    simp only [List.lookup_cons, this]
    exact ih h.2

/-- A ghost an edge of `RL` may give: none of `rlKeep`'s, or one of the `SplitEq`'s and the trees'
(from 1000 on) copied through memory, a load of `A`'s word holding it (`knownLoad`). -/
def rlKeepOk (A : Cut2) (q : Nat × Sym) : Bool := !rlKeep q.1 || (decide (1000 ≤ q.1) && knownLoad A q.1 q.2)

omit [Host] in
theorem rlKeepOk_lookup {A : Cut2} {σ : List (Nat × Sym)} (h : σ.all (rlKeepOk A) = true) {j : Nat}
    (hj : rlKeep j = true) : σ.lookup j = none ∨ 1000 ≤ j ∧ ∃ s, σ.lookup j = some s ∧ knownLoad A j s = true := by
  induction σ with
  | nil => exact .inl rfl
  | cons q σ ih =>
    obtain ⟨u, s⟩ := q
    simp only [List.all_cons, Bool.and_eq_true] at h
    by_cases hju : j = u
    · subst hju
      simp only [rlKeepOk, hj, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .inr ⟨h.1.1, s, by simp, h.1.2⟩
    · have : (j == u) = false := beq_eq_false_iff_ne.mpr hju
      simp only [List.lookup_cons, this]
      exact ih h.2

omit [Host] in
theorem rlKeep_PRG {j : Nat} (h : PRG j) : rlKeep j = true := by
  simp only [PRG] at h
  simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

omit [Host] in
/-- The regions of a cut of `RL` from `cut3`'s on: `IN_TASK`'s byte at 24, the `ProverState` at 25. -/
theorem rsP_24 {t : List (Nat × Nat)} : (baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)[24]? = some (41, 1) := by
  rw [List.append_assoc, List.getElem?_append_right (by rw [baseRs_constRs_length]),
    baseRs_constRs_length]; rfl

omit [Host] in
theorem rsP_25 {t : List (Nat × Nat)} : (baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)[25]? = some (3, 288) := by
  rw [List.append_assoc, List.getElem?_append_right (by rw [baseRs_constRs_length]; omega),
    baseRs_constRs_length]; rfl

omit [Host] in
/-- A byte of `IN_TASK`'s range at a cut whose regions start with `RL`'s is ghost 41. -/
theorem task_eq_rs [Host] {k : Nat} {A : Cut2} (hrs : ∃ t, A.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t)
    {g : Nat → BitVec 64} {d : MachineData} {x : BitVec 64} (hx : InLim (A.envAt k g d) [(24, 0, 1)] x) :
    x = g 41 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := hx
  simp only [List.mem_singleton] at hq
  subst hq
  obtain ⟨t, ht⟩ := hrs
  have e : (A.envAt k g d).regions[24]? = some (g 41, 1) := by
    show (A.regions g)[24]? = _
    rw [Cut.regions_get, ht, rsP_24]; rfl
  rw [e] at hb
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
  exact BitVec.eq_of_toNat_eq (by dsimp only at h1 h2; omega)

omit [Host] in
/-- A byte of `IN_TASK`'s range at a `Plain` cut is ghost 41. -/
theorem Plain.task_eq [Host] {k : Nat} {A : Cut2} (hAp : Plain A) {g : Nat → BitVec 64} {d : MachineData}
    {x : BitVec 64} (hx : InLim (A.envAt k g d) [(24, 0, 1)] x) : x = g 41 :=
  task_eq_rs ⟨[], by rw [hAp.rs, List.append_nil]⟩ hx

/-- **A leaf between two `Plain` cuts that writes only the stack and `IN_TASK`'s byte, `PR`
carried**: its edge's check `hok` on the ranges `lim` (each in the stack, `IN_TASK`'s byte or on a
region whose bytes are the heap part's, `hlim`; their bytes the entry's stack or `IN_TASK`'s, `hR`),
under ghosts `σ` that keep the base ones and `PR`'s; the part's own facts carried by `hX`. -/
theorem rl_leafT (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAp : Plain A) (hBp : Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hp : 26 ≤ p) (hkeys : KeepsBase σ = true)
    (hkeep : ∀ j, PRG j → σ.lookup j = none)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨ q = (24, 0, 1) ∨
      ∀ x, InLim (A.envAt k g st.data) [q] x → Hp S σ0 T pool wp sc a m0 g x)
    (hR : ∀ x, InLim (A.envAt k g st.data) lim x → scratchRet m0 S x ∨ x = sc.tbs 0 + dtpoff)
    (hX : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st'.data → X σr g st.data → X' σr (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hgg : ∀ j, BaseG j → gOf σ (A.envAt k g st.data) j = g j := fun j hj => gOf_base hkeys hj
  have hb' : Base m0 (gOf σ (A.envAt k g st.data)) st'.data := hb.next hgg (hm.df.trans hb.df)
  have hPR := PR.stackT hpre hA.p.2 hb' (fun j hj => gOf_keep (hkeep j hj)) (hm.kept_ro hA.wf)
    (hm.sameOutside_within hA.wf (E.writes_of_edge hok)) hR hX
  have h41 := hkeep 41 (by simp [PRG])
  exact pstep hpre hS hAp.std hBp.std hA hm hpc hok hkeys (by
      rw [hAp.dirty]
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · simp only [List.tail_cons, List.mem_singleton] at hq
        subst hq
        exact .inr fun x hx => .inl (hAp.task_dirty hBp h41 hx)
      · rcases hlim q hq with h | rfl | h
        · exact .inl h
        · exact .inr fun x hx => .inl (hAp.task_dirty hBp h41 hx)
        · exact .inr fun x hx => .inr (h x hx))
    (fresh2_none (by rw [hBp.length]; exact hp)) (hBp.alias _ _)
    (fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq List.not_mem_nil) hPR

/-- **A leaf between two `Plain` cuts that writes only the stack, `PR` carried** (`rl_leafT`). -/
theorem rl_leaf (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAp : Plain A) (hBp : Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B p Sy lim = true) (hp : 26 ≤ p) (hkeys : KeepsBase σ = true)
    (hkeep : ∀ j, PRG j → σ.lookup j = none)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨
      ∀ x, InLim (A.envAt k g st.data) [q] x → Hp S σ0 T pool wp sc a m0 g x)
    (hR : ∀ x, InLim (A.envAt k g st.data) lim x → scratchRet m0 S x)
    (hX : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st'.data → X σr g st.data → X' σr (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gOf σ (A.envAt k g st.data)) st' :=
  rl_leafT hpre hS hAp hBp hA hm hpc hok hp hkeys hkeep (fun q hq => (hlim q hq).imp_right .inr)
    (fun x hx => .inl (hR x hx)) hX

omit [Host] in
/-- **A range's bytes**: those of a range of `lim`, one at a time. -/
theorem inLim_one {e : Env} {lim : List (Nat × Nat × Nat)} {x : BitVec 64} (h : InLim e lim x) :
    ∃ q ∈ lim, InLim e [q] x := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  exact ⟨q, hq, q, List.mem_singleton_self q, b, sz, hb, h1, h2⟩

/-- **A leaf at a cut that writes the stack, `IN_TASK`'s byte and live blocks, `PR` carried**:
`e_step` with each of the leaf's ranges the stack's or, at `PR`'s `σ` with the part's facts `X`,
`IN_TASK`'s byte or bytes of a live block that `PoolReady` does not read (`hnew`: a `Blk`), and
`PR`'s ghosts kept (`hkeep`); the ranges on the regions `hs` in the heap part (`hH`); `B`'s new
regions (`Fresh2`: a born window in a block), extra aliases and bounds and the part's own facts (`hX`,
given that the writes miss `PoolReady`'s bytes) given. -/
theorem rl_fresh (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAs : Std A) (hBs : Std B) {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} {p : Nat} {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p Sy lim = true)
    (hkeys : KeepsBase σ = true) {hs : List Nat} (hL : limsE σ [] A B hs lim = true)
    (hnew : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st.data → X σr g st.data → ∀ q ∈ lim,
      StackLim q = false → ∀ x, InLim (A.envAt k g st.data) [q] x →
        x = sc.tbs 0 + dtpoff ∨ (InRegions σr.live x ∧ ¬PoolFoot T pool wp cell sc x))
    (hkeep : ∀ j, PRG j → σ.lookup j = none)
    (hH : ∀ q ∈ A.dirty.tail ++ lim, q.1 ∈ hs → ∀ x, InLim (A.envAt k g st.data) [q] x →
      Hp S σ0 T pool wp sc a m0 g x)
    (hfr : Fresh2 m0 st'.data (Out σ0 S m0 T sc a) B (gOf σ (A.envAt k g st.data)) p)
    (hal : ∀ q ∈ B.aliases.tail, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B.bounds.drop 17, (q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).toNat < q.2)
    (hX : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st'.data → X σr g st.data →
      (∀ x, PoolFoot T pool wp cell sc x → st'.data.dmem.get? x = st.data.dmem.get? x) →
      X' σr (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gOf σ (A.envAt k g st.data)) st' := by
  have hb := hA.p.1
  have hb' : Base m0 (gOf σ (A.envAt k g st.data)) st'.data := hb.next (fun j hj => gOf_base hkeys hj) (hm.df.trans hb.df)
  have hR : ∀ σr, RtAtM rt σ0 m0 T sc.lines (freedB a) σr st.data → X σr g st.data → ∀ x,
      InLim (A.envAt k g st.data) lim x → scratchRet m0 S x ∨ x = sc.tbs 0 + dtpoff ∨
        (InRegions σr.live x ∧ ¬PoolFoot T pool wp cell sc x) := fun σr hrt hx x hR => by
    obtain ⟨q, hq, hx1⟩ := inLim_one hR
    cases hst : StackLim q
    · exact .inr (hnew σr hrt hx q hq hst x hx1)
    · exact .inl (E.stackLim_scratch hpre hS hAs hA.fixed hb (by simpa using hst) hx1)
  have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
  /- the writes miss `PoolReady`'s bytes -/
  have hc : ∀ x, PoolFoot T pool wp cell sc x → st'.data.dmem.get? x = st.data.dmem.get? x := by
    obtain ⟨σr, hrt, -, -, hx⟩ := hA.p.2.rt
    refine fun x hf => hso x fun hw => ?_
    rcases hR σr hrt hx x hw with h | rfl | ⟨-, h⟩
    · exact PoolFoot.not_stack hpre h hf
    · exact (task_off hpre).2.1 hf
    · exact h hf
  exact e_step hpre hS hAs hBs hA hm hpc hok hkeys hL hH hfr hal hbd
    (PR.fresh hpre hA.p.2 hb' (fun j hj => gOf_keep (hkeep j hj)) (hm.kept_ro hA.wf) hso hR
      fun σr h1 h2 => hX σr h1 h2 hc)


/-- `TOPOLOGY`'s `Once` word (constant region 21, 4 bytes at 16) not `0`: the branch to its
`OnceLock` setup. -/
def onceT : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 21 16 4) (.load 21 16 4)) (.lit 0))

/-- `POOL`'s `Once` word (constant region 22, 4 bytes at 8) not `0`: the branch to its setup. -/
def onceP : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.load 22 8 4) (.load 22 8 4)) (.lit 0))

/-- A leaf taken only when `TOPOLOGY`'s or `POOL`'s `Once` word is not `0`. -/
def onceOff (cs : List (SBool × Bool)) : Bool := cs.contains (onceT, true) || cs.contains (onceP, true)

omit [Host] in
/-- A load of 4 bytes holding the word `0`. -/
theorem load4_zero {env : Env} {r off : Nat} (h : WordAt env.mem0 (env.base r + BitVec.ofNat 64 off) 4 0) :
    env.load r off 4 = 0 := by
  rw [Env.load_of_bytesAt (bs := List.replicate 4 0) (by simp) fun i hi => by
    rw [ProverAsm.Runtime.WordAt.byte h (by simpa using hi)]
    have : i < 4 := by simpa using hi
    interval_cases i <;> rfl]
  decide

/-- **The `OnceLock` setups are not called at a cut with `PR`**: `PoolReady`'s `TOPOLOGY` and `POOL`
`Once` words are `0`. -/
theorem onceOff_dead {A : Cut2} (hAs : Std A)
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {cs : List (SBool × Bool)} (hc : onceOff cs = true) : ¬CondsOk (A.envAt k g st.data) cs := by
  intro hok
  obtain ⟨σ, -, -, ⟨lines, ⟨⟨_, _, -, -, ht, -⟩, ⟨-, hp8, -⟩, -⟩, -⟩, -⟩ := hA.p.2.rt
  have hT := hAs.const_base rfl hA.m 11 (by decide)
  have hP := hAs.const_base rfl hA.m 12 (by decide)
  have e0 : (A.envAt k g st.data).load 21 16 4 = 0 := load4_zero (by
    rw [show (21 : Nat) = 10 + 11 from rfl, hT]; exact ht)
  have e1 : (A.envAt k g st.data).load 22 8 4 = 0 := load4_zero (by
    rw [show (22 : Nat) = 10 + 12 from rfl, hP]; exact hp8)
  have ev : ∀ {r o : Nat}, (A.envAt k g st.data).load r o 4 = 0 →
      (SBool.not (.cmp .eq .W32 (.bin .and .W32 (.load r o 4) (.load r o 4)) (.lit 0))).eval (A.envAt k g st.data) = false :=
    fun h => by
      show (!(CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (Env.load _ _ _ 4) (Env.load _ _ _ 4)) (BitVec.ofNat 64 0))) = false
      rw [h]; decide
  simp only [onceOff, Bool.or_eq_true, List.contains_iff_mem] at hc
  rcases hc with h | h
  · have : onceT.eval (A.envAt k g st.data) = true := mem_of_allOf hok h
    rw [show onceT.eval (A.envAt k g st.data) = false from ev e0] at this
    cases this
  · have : onceP.eval (A.envAt k g st.data) = true := mem_of_allOf hok h
    rw [show onceP.eval (A.envAt k g st.data) = false from ev e1] at this
    cases this

/-- A leaf at a cut `B` of `Bs` that writes only the stack and `IN_TASK`'s byte: its edge's check
(`edgeE`), its ghosts keep the base ones and `rlKeep`'s (`rlKeepOk`: or copy one through memory), it
inherits every region of `A`'s up to the `ProverState`. -/
def stackEdge (A B : Cut2) (S : SState) : Bool :=
  edgeE A B S && KeepsBase (σOf [] A B S) && (σOf [] A B S).all (rlKeepOk A) &&
    decide (26 ≤ pOf (σOf [] A B S) [] A B) && (limOf S).all (fun q => StackLim q || q == (24, 0, 1))

/-- Every leaf of a walk from `A`: at a panic's call of `ps` (RSP the local area's base); at a stop of
`outs`; at a cut of `Bs` (`stackEdge`); or at a call returning to `A`'s `ret`: a `OnceLock` setup's,
never taken (`onceOff`), or one returning to a cut `C` of `Cs`, its check (`callE`, the callee
`callee C`). -/
def walkR (A : Cut2) (Bs Cs : List Cut2) (callee : Cut2 → Callee) (outs ps : List Nat) :
    Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => (ps.contains n && l.S.reg .rsp == some (Sym.ptr 8 0)) || outs.contains n ||
      Bs.any fun B => B.i == n && stackEdge A B l.S
    | .call _ n => n == A.ret && (onceOff l.conds || Cs.any fun C => C.i == n && callE (callee C) A C l.S)
    | _ => false
  | none => false

/-- A walk between `Plain` cuts that writes only the stack and `IN_TASK`'s byte, its calls
`OnceLock` setups never taken (`walkR` with no stop, panic or other call). -/
abbrev stackOk (A : Cut2) (Bs : List Cut2) : Option (List Leaf) → Bool := walkR A Bs [] (fun _ => {}) [] []

/-- The calls of a walk from `A` returning to `C` (`callee`): the ghosts the leaf and the results set
keep the base ones and miss `rlKeep`'s, the results' are keys, the new regions start past a
`Plain` cut's 26, the leaf's and the callee's ranges are the stack's or `IN_TASK`'s byte, RSP the
return address's, the registers `regs` as given. -/
def callR (A C : Cut2) (callee : Cut2 → Callee) (regs : List (Reg64 × Sym)) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .call _ n => n != C.i || (
        let ex := exOf (callee C).res (callee C).resM
        let σ := σOf ex A C l.S
        KeepsBase σ && ex.all keyOk && decide (26 ≤ pOf σ ex A C) && σ.all (fun q => !rlKeep q.1) &&
          !ex.any rlKeep && (limOf l.S ++ (callee C).clim).all (fun q => StackLim q || q == (24, 0, 1)) &&
          l.S.reg .rsp == some (.ptr 8 (-8)) && regs.all fun q => l.S.reg q.1 == some q.2)
    | _ => true
  | none => false

omit [Host] in
theorem callR_leaf {A C : Cut2} {callee : Cut2 → Callee} {regs : List (Reg64 × Sym)} {lv : List Leaf}
    (h : callR A C callee regs (some lv) = true)
    {l : Leaf} (hl : l ∈ lv) {lb : Label} (hs : l.stop = .call lb C.i) :
    let ex := exOf (callee C).res (callee C).resM
    let σ := σOf ex A C l.S
    KeepsBase σ = true ∧ ex.all keyOk = true ∧ 26 ≤ pOf σ ex A C ∧ σ.all (fun q => !rlKeep q.1) = true ∧
      ex.any rlKeep = false ∧ (∀ q ∈ limOf l.S ++ (callee C).clim, StackLim q = true ∨ q = (24, 0, 1)) ∧
      l.S.reg .rsp = some (.ptr 8 (-8)) ∧ ∀ q ∈ regs, l.S.reg q.1 = some q.2 := by
  have h' := List.all_eq_true.mp h l hl
  simp only [hs, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    beq_iff_eq, List.all_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h'
  exact ⟨h1, List.all_eq_true.mpr h2, h3, List.all_eq_true.mpr fun x hx => by simpa using h4 x hx, h5,
    fun q hq => by simpa using h6 q hq, h7, h8⟩

/-- Each call of a walk returning to `C` is to `lb`. -/
def lbOk (C : Cut2) (lb : Label) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .call lb' n => n != C.i || lb' == lb
    | _ => true
  | none => false

omit [Host] in
theorem lbOk_leaf {C : Cut2} {lb : Label} {lv : List Leaf} (h : lbOk C lb (some lv) = true) {l : Leaf}
    (hl : l ∈ lv) {lb' : Label} (hs : l.stop = .call lb' C.i) : lb' = lb := by
  have h' := List.all_eq_true.mp h l hl
  simp only [hs, bne_self_eq_false, Bool.false_or, beq_iff_eq] at h'
  exact h'

/-- **A walk of `RL` from a `Plain` cut with `PR`** (`walkR`), to what `R` holds of: a leaf at a
panic's call reaches a stop, its conditions holding (`hstop`, which may refute the leaf from them); one
at a stop of `outs` is left to `hout`; one at a `Plain` cut
`B` of `Bs` is at `B` with `PR`, the part's facts there given by `hX` from the leaf's conditions and
state (`Match`) at the edge's ghosts (`gOf`, which keep `rlKeep`'s; `hnext`); a call of a `OnceLock` setup is never taken, one returning
to a cut of `Cs` is left to `hcall` with its check. -/
theorem rl_walkRc {jt : List (Nat × Nat)} {stops : List Nat} (hp : Placed code k)
    (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} {Bs Cs : List Cut2} {callee : Cut2 → Callee} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B)
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {X' : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {lv : List Leaf} (hw : run code jt stops A.i A.S = some lv) {outs ps : List Nat}
    (hok : walkR A Bs Cs callee outs ps (some lv) = true) (hps : ∀ n ∈ ps, n ∈ panicSites)
    (hX : ∀ lf ∈ lv, ∀ B ∈ Bs, lf.stop = .at B.i → CondsOk (A.envAt k g st.data) lf.conds →
      ∀ σr (d' : MachineData), Match (A.envAt k g st.data) lf.S d' →
      (∀ j, rlKeep j = true → gOf (σOf [] A B lf.S) (A.envAt k g st.data) j = g j) →
      Kept st.data.dmem d'.dmem → CellsKept T sc st.data.dmem d'.dmem → X σr g st.data →
      X' B σr (gOf (σOf [] A B lf.S) (A.envAt k g st.data)) d')
    {R : MachineState → Prop}
    (hstop : ∀ lf ∈ lv, ∀ n ∈ ps, lf.stop = .at n → CondsOk (A.envAt k g st.data) lf.conds →
      ∀ s, AtStop s → R s)
    (hnext : ∀ B ∈ Bs, ∀ s (g' : Nat → BitVec 64), At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (X' B) g d) g' s →
      Eventually (step1 Host.exe) R s)
    (hcall : ∀ lf ∈ lv, ∀ l, ∀ C ∈ Cs, lf.stop = .call l C.i → callE (callee C) A C lf.S = true →
      ∀ st1, lf.Holds (A.envAt k g st.data) k st1 → Eventually (step1 Host.exe) R st1)
    (hout : ∀ lf ∈ lv, ∀ n ∈ outs, lf.stop = .at n → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hleaf : ∀ lf ∈ lv, (∃ n ∈ ps, lf.stop = .at n ∧ lf.S.reg .rsp = some (Sym.ptr 8 0)) ∨
      (∃ n ∈ outs, lf.stop = .at n) ∨
      (∃ l, lf.stop = .call l A.ret ∧
        (onceOff lf.conds = true ∨ ∃ C ∈ Cs, C.i = A.ret ∧ callE (callee C) A C lf.S = true)) ∨
      ∃ B ∈ Bs, lf.stop = .at B.i ∧ stackEdge A B lf.S = true := by
    intro lf hlf
    have h := List.all_eq_true.mp hok lf hlf
    cases hs : lf.stop with
    | «at» n =>
      simp only [hs, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq,
        List.any_eq_true] at h
      rcases h with (⟨hn, hr⟩ | hn) | ⟨B, hB, hi, he⟩
      · exact .inl ⟨n, hn, rfl, hr⟩
      · exact .inr (.inl ⟨n, hn, rfl⟩)
      · exact .inr (.inr (.inr ⟨B, hB, by rw [hi], he⟩))
    | call l n =>
      simp only [hs, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true] at h
      obtain ⟨rfl, h⟩ := h
      exact .inr (.inr (.inl ⟨l, rfl, h.imp_right fun ⟨C, hC, hi, he⟩ => ⟨C, hC, hi, he⟩⟩))
    | _ => simp [hs] at h
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => by
      rcases hleaf lf hlf with ⟨n, -, hst, -⟩ | ⟨n, -, hst⟩ | ⟨l, hst, -⟩ | ⟨B, -, hst, -⟩ <;> rw [hst]
      · trivial
      · trivial
      · rfl
      · trivial)
    (allOf_of_forall fun lf hlf st' hh => ?_)
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases hleaf lf hlf with ⟨n, hn, hst, hr⟩ | ⟨n, hn, hst⟩ | ⟨l, hst, hd | ⟨C, hC, hi, he⟩⟩ | ⟨B, hB, hst, he⟩
  · rw [hst] at hpc
    exact Eventually.mono (panic_leaf hp hpre hS hAp.std hA hm hr (hps n hn) hpc)
      (hstop lf hlf n hn hst hc)
  · exact hout lf hlf n hn hst st' ⟨hm, hc, hpc⟩
  · exact absurd hc (onceOff_dead hAp.std hA hd)
  · exact hcall lf hlf l C hC (by rw [hst, hi]) he st' ⟨hm, hc, hpc⟩
  rw [hst] at hpc
  simp only [stackEdge, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨he, hkeys⟩, hkp⟩, hp26⟩, hstk⟩ := he
  have hok' : edgeOk2 (σOf [] A B lf.S) A B (pOf (σOf [] A B lf.S) [] A B) lf.S (limOf lf.S) = true := he
  have hkeep : ∀ j, PRG j → (σOf [] A B lf.S).lookup j = none := fun j hj =>
    (rlKeepOk_lookup hkp (rlKeep_PRG hj)).resolve_right fun ⟨h, _⟩ => by simp only [PRG] at hj; omega
  have hg : ∀ j, rlKeep j = true → gOf (σOf [] A B lf.S) (A.envAt k g st.data) j = g j := fun j hj =>
    (rlKeepOk_lookup hkp hj).elim gOf_keep fun ⟨_, _, hl, hk⟩ => gOf_knownLoad hl hk hA.m
  have hstk' : ∀ q ∈ limOf lf.S, StackLim q = true ∨ q = (24, 0, 1) := fun q hq => by
    simpa using List.all_eq_true.mp hstk q hq
  have hR : ∀ x, InLim (A.envAt k g st.data) (limOf lf.S) x → scratchRet m0 S x ∨ x = sc.tbs 0 + dtpoff :=
    fun x ⟨q, hq, hx⟩ => (hstk' q hq).elim
      (fun h => .inl (E.stackLim_scratch hpre hS hAp.std hA.fixed hA.p.1 (lim := [q])
        (fun q' hq' => by rw [List.mem_singleton.mp hq']; exact h) ⟨q, List.mem_singleton_self _, hx⟩))
      (fun h => .inr (by
        subst h
        rw [hAp.task_eq ⟨_, List.mem_singleton_self _, hx⟩]; exact hA.p.2.inTask.2))
  /- the leaf misses the scratches' cells: they are off the stack and not `IN_TASK`'s byte -/
  have hcells : CellsKept T sc st.data.dmem st'.data.dmem := CellsKept.of_pool fun x hf =>
    hm.sameOutside_within hA.wf (E.writes_of_edge hok') x fun hx => (hR x hx).elim
      (fun hs => PoolFoot.not_stack hpre hs hf) fun ht => (task_off hpre).2.1 (ht ▸ hf)
  refine hnext B hB st' _ (rl_leafT hpre hS hAp (hBs B hB) hA hm hpc hok' hp26 hkeys
    hkeep (fun q hq => (hstk' q hq).imp_right .inl) hR
    (fun σr _ hx => hX lf hlf B hB hst hc σr _ hm hg (hm.kept_ro hA.wf)
      hcells hx))

/-- **A walk of `RL` from a `Plain` cut with `PR`** (`walkR`): `rl_walkRc`, a leaf at a panic's call
a stop of the run. -/
theorem rl_walkR {jt : List (Nat × Nat)} {stops : List Nat} (hp : Placed code k)
    (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} {Bs Cs : List Cut2} {callee : Cut2 → Callee} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B)
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {X' : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {lv : List Leaf} (hw : run code jt stops A.i A.S = some lv) {outs ps : List Nat}
    (hok : walkR A Bs Cs callee outs ps (some lv) = true) (hps : ∀ n ∈ ps, n ∈ panicSites)
    (hX : ∀ lf ∈ lv, ∀ B ∈ Bs, lf.stop = .at B.i → CondsOk (A.envAt k g st.data) lf.conds →
      ∀ σr (d' : MachineData), Match (A.envAt k g st.data) lf.S d' →
      (∀ j, rlKeep j = true → gOf (σOf [] A B lf.S) (A.envAt k g st.data) j = g j) →
      Kept st.data.dmem d'.dmem → CellsKept T sc st.data.dmem d'.dmem → X σr g st.data →
      X' B σr (gOf (σOf [] A B lf.S) (A.envAt k g st.data)) d')
    {R : MachineState → Prop} (hstop : ps ≠ [] → ∀ s, AtStop s → R s)
    (hnext : ∀ B ∈ Bs, ∀ s (g' : Nat → BitVec 64), At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (X' B) g d) g' s →
      Eventually (step1 Host.exe) R s)
    (hcall : ∀ lf ∈ lv, ∀ l, ∀ C ∈ Cs, lf.stop = .call l C.i → callE (callee C) A C lf.S = true →
      ∀ st1, lf.Holds (A.envAt k g st.data) k st1 → Eventually (step1 Host.exe) R st1)
    (hout : ∀ lf ∈ lv, ∀ n ∈ outs, lf.stop = .at n → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  rl_walkRc hp hpre hS hAp hBs hA hw hok hps hX (fun _ _ _ hn _ _ => hstop (List.ne_nil_of_mem hn)) hnext hcall hout

/-- **A walk between `Plain` cuts that writes only the stack and `IN_TASK`'s byte** (`stackOk`):
`PR` at one of `Bs`, the part's facts carried by `hX` under the ghosts `rlKeep` keeps (`rl_walkR`). -/
theorem rl_walk {jt : List (Nat × Nat)} {stops : List Nat} (hp : Placed code k)
    (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} {Bs : List Cut2} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {lv : List Leaf} (hw : run code jt stops A.i A.S = some lv) (hok : stackOk A Bs (some lv) = true)
    (hX : ∀ σr (g' : Nat → BitVec 64) (d' : MachineData), (∀ j, rlKeep j = true → g' j = g j) →
      Kept st.data.dmem d'.dmem → X σr g st.data → X' σr g' d') :
    Eventually (step1 Host.exe) (fun st' => ∃ B ∈ Bs, ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a)
      (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d) g' st')
      st :=
  rl_walkR hp hpre hS hAp hBs hA hw hok (fun _ h => absurd h List.not_mem_nil)
    (X' := fun _ => X') (fun _ _ _ _ _ _ σr d' _ hg hk _ hx => hX σr _ d' hg hk hx)
    (fun h => absurd rfl h) (fun B hB _ g' h => .done _ ⟨B, hB, g', h⟩)
    (fun _ _ _ _ hC => absurd hC List.not_mem_nil) (fun _ _ _ hn => absurd hn List.not_mem_nil)


end


/-! ## Across a runtime call -/

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

omit [Host] in
/-- **The `SplitEq`'s tables across a runtime call** that keeps the live blocks live (`KeepsLive`). -/
theorem SplitEqLive.rtCall {bk : BitVec 64 × Nat → Prop} {σ σ' : RtState} {g : Nat → BitVec 64}
    (h : SplitEqLive bk σ g) (hkl : KeepsLive σ σ') : SplitEqLive bk σ' g :=
  ⟨h.1.keep fun _ hb => hkl _ hb, h.2.1.keep fun _ hb => hkl _ hb, h.2.2.keep fun _ hb => hkl _ hb⟩

omit [Host] in
/-- **The trees' states across a runtime call** that keeps the live blocks live (`KeepsLive`). -/
theorem TreesLive.rtCall {bk : BitVec 64 × Nat → Prop} {σ σ' : RtState} {g : Nat → BitVec 64}
    (h : TreesLive bk σ g) (hkl : KeepsLive σ σ') : TreesLive bk σ' g := fun t =>
  ⟨(h t).1.keep fun _ hb => hkl _ hb, (h t).2.1.keep fun _ hb => hkl _ hb,
    (h t).2.2.keep fun _ hb => hkl _ hb⟩

/-- **`PR` across a runtime call** (`RtPost`, the runtime from `σ` to `σ'`, the caller giving it
`G`), entered at `d1` from the local area's base (RSP `l - 8`, `Sr` bytes of stack) with `PR`'s
runtime facts at `σ` (`hrt`, `hlive`, `hpool`, from `h.rt`): the call keeps the live blocks of `F`
(`hkl`: a `KeepsLive` call takes `F` everything, `free(p)` all but `p`'s block), which hold the
entry's live blocks `PR` keeps (`hF0`) and the pool's lines (`hFl`); `G` misses `PoolReady`'s bytes
(`hGp`), and a byte of `G` the runtime owns after the call is memory a call may change along the
dispatch (`hGo`: by `NoGift`, or `G` memory a call may change at the entry); the pool by
`PoolNow.rtCall`. `Base` at the new ghosts `g'`, which keep `PR`'s (`PRG`), and the
part's facts `X'` at `σ'` given. -/
theorem PR.rtCall (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d1) {σ σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (hlive : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live)
    (hpool : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem)
    {G : BitVec 64 → Prop} (hpost : RtPost rt Sr σ σ' G d1 d2) {F : BitVec 64 × Nat → Prop}
    (hkl : ∀ b ∈ σ.live, F b → b ∈ σ'.live) (hF0 : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → F b)
    (hFl : ∀ lines, PoolReady σ T pool wp cell { sc with lines := lines } d1.dmem → ∀ i < T,
      0 < (lines i).2 → F (lineBlock (lines i)))
    (hGp : ∀ x, G x → ¬PoolFoot T pool wp cell sc x)
    (hGo : ∀ x, G x → σ'.own x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x)
    (hb : Base m0 g' d2) (hg : ∀ j, PRG j → g' j = g j) (hX : X' σ' g' d2) :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d2 := by
  have hpool' := PoolNow.rtCall hpre hSr hl hd hrt hpool hpost hkl hFl hGp
  obtain ⟨-, hinv, hla, -, hown, hgot⟩ := hpost
  refine h.at hb hg ⟨hinv, ⟨hla, hgot⟩, fun p hp => ?_⟩
    (fun b hb h1 h2 => hkl b (hlive b hb h1 h2) (hF0 b hb h1 h2)) hpool' hX
  rcases hown p hp with h | h | h
  · exact hrt.2.2 p h
  · exact .inl (.inr (.inl (unm_of_kept hk0 h)))
  · exact hGo p h hp

/-- **A block the call may free** (`freedB`: a `Leaves`' or the proof's) is a `Blk`: the entry's
regions miss `PoolReady`'s bytes. -/
theorem Blk.freed (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {b : BitVec 64 × Nat}
    (hb : b ∈ freedB a) : Blk σ0 m0 T pool wp cell sc a b := by
  have hin : b ∈ a.regions m0 ++ [(sc.tbs 0 + dtpoff, 1)] ++
      ProverAsm.Statement.tlsIndexRegions [tlsIndex] ++
        (TranscriptTier.rcAddr, TranscriptTier.rcSize) :: vtableRegions (dispatchVtables gkrVtables) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (freed_mem hb)))
  refine ⟨fun x hx => ⟨fun hf => ?_, .inr ⟨_, hb, hx⟩⟩, fun b' _ hb' _ he => hb' (he ▸ hb)⟩
  rcases PoolFoot.reads (d := m0.dmem) hf with hD | ⟨i, hi, hc⟩
  · exact (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2 _ hD).2.2.2
      ⟨_, List.mem_append_right _ (List.mem_append_left _ hin), hx⟩
  · exact hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_self ..⟩, hc⟩ ⟨_, List.mem_append_left _ hin, hx⟩

/-- **A block the runtime hands out** (`Handed`, the caller giving it `G`) by a call entered at `d1`
from the local area's base, the runtime at `σ` along the dispatch (`RtAtM`, `PoolNow`), is a `Blk`:
its bytes were the runtime's (memory a call may change along the dispatch, none of the pool's by
`foot_not_pool`), not data memory, or `G`'s (`hG`); and it is new among the live blocks after the
call (`(q, n) :: L`, `LiveApart`), the entry's live blocks the call keeps in `L` (`hL`). -/
theorem Blk.handed (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem) {σ σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) (hpool : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem)
    {G : BitVec 64 → Prop} (hG : ∀ x, G x → ¬PoolFoot T pool wp cell sc x ∧
      (RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x))
    {q : BitVec 64} {n : Nat} (hn : 0 < n) (hh : Handed Sr σ σ' G d1 d2 q n) (hla : LiveApart σ' d2.dmem)
    {L : List (BitVec 64 × Nat)} (hlv : σ'.live = (q, n) :: L)
    (hL : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ L) : Blk σ0 m0 T pool wp cell sc a (q, n) := by
  obtain ⟨lines, hpr, -⟩ := hpool
  refine ⟨fun x hx => ?_, fun b hb h1 h2 he => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hx
    rcases (hh.2.2 i hi).1 with ho | hu | hg
    · exact ⟨fun hf => foot_not_pool hpre hSr hl hd hrt hpr hf (.inl ho), hrt.2.2 _ ho⟩
    · exact ⟨fun hf => foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inr hu)),
        .inl (.inr (.inl (unm_of_kept hk0 hu)))⟩
    · exact hG _ hg
  · have hp := hla.2.1
    unfold LiveDisjoint at hp
    rw [hlv] at hp
    have hap := List.rel_of_pairwise_cons hp (hL b hb h1 h2)
    rw [he] at hap
    unfold Apart at hap
    dsimp only at hap
    omega

/-- A byte the runtime owns after a call that gives it nothing (`NoGift`) is memory a call may
change along the dispatch. -/
theorem noGift_own {σ σ' : RtState} {d1 : MachineData} (hk0 : Kept m0.dmem d1.dmem)
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) (hng : NoGift σ σ' d1) {x : BitVec 64} (ho : σ'.own x) :
    RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x :=
  (hng x ho).elim (hrt.2.2 x) fun h => .inl (.inr (.inl (unm_of_kept hk0 h)))

/-- **`PR` across an allocation** (`Allocated`: `malloc`, `__rust_alloc`): `PR.rtCall`, the call
keeping every live block and given nothing; on success the block is a new live `Blk`
(`Blk.handed`). `Base` at the new ghosts `g'`, which keep `PR`'s (`PRG`), and the part's facts `X'`
at `σ'` given from the outcome. -/
theorem PR.alloc (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d1) {σ σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (hlive : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live)
    (hpool : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem) {p : BitVec 64} {n : Nat}
    {align : BitVec 64 → Prop} (hn : 0 < n) (hal : Allocated rt Sr σ σ' d1 d2 p n align)
    (hb : Base m0 g' d2) (hg : ∀ j, PRG j → g' j = g j)
    (hX : (p = 0 ∧ σ'.live = σ.live) ∨
      (p ≠ 0 ∧ σ'.live = (p, n) :: σ.live ∧ Blk σ0 m0 T pool wp cell sc a (p, n)) → X' σ' g' d2) :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d2 := by
  obtain ⟨hpost, hr⟩ := hal
  have hkl : KeepsLive σ σ' := fun b hb => by
    rcases hr with ⟨-, e⟩ | ⟨-, -, -, e⟩ <;> rw [e]
    · exact hb
    · exact List.mem_cons_of_mem _ hb
  refine h.rtCall hpre hSr hl hd hk0 hrt hlive hpool hpost (F := fun _ => True) (fun b hb _ => hkl b hb)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ h => h.elim) (fun _ h => h.elim) hb hg
    (hX (hr.imp (fun h => h) fun ⟨h0, hh, _, e⟩ => ⟨h0, e, Blk.handed hpre hSr hl hd hk0 hrt hpool
      (fun _ h => h.elim) hn hh hpost.2.2.1 e hlive⟩))

/-- **`PR` across a reallocation** (`realloc`, `__rust_realloc`) of the live `Blk` of `n0` bytes at
`p`, no scratch's line (`hnl`), to `n` bytes: on failure (`q = 0`) `PR.rtCall` keeping every live
block and given nothing; on success keeping every live block but the old one, given the old block's
bytes, the new block a new live `Blk` (`Blk.handed`). The part's facts `X'` at `σ'` given from the
outcome. -/
theorem PR.realloc (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d1) {σ σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (hlive : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live)
    (hpool : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem) {p q : BitVec 64} {n0 n : Nat}
    (hbo : Blk σ0 m0 T pool wp cell sc a (p, n0))
    (hnl : ∀ lines, PoolReady σ T pool wp cell { sc with lines := lines } d1.dmem → ∀ i < T,
      0 < (lines i).2 → lineBlock (lines i) ≠ (p, n0)) (hn : 0 < n)
    (hr : (q = 0 ∧ RtPost rt Sr σ σ' (fun _ => False) d1 d2 ∧ σ'.live = σ.live) ∨
      (q ≠ 0 ∧ RtPost rt Sr σ σ' (InRange p n0) d1 d2 ∧ Handed Sr σ σ' (InRange p n0) d1 d2 q n ∧
        σ'.live = (q, n) :: σ.live.erase (p, n0)))
    (hb : Base m0 g' d2) (hg : ∀ j, PRG j → g' j = g j)
    (hX : (q = 0 ∧ σ'.live = σ.live) ∨
      (q ≠ 0 ∧ σ'.live = (q, n) :: σ.live.erase (p, n0) ∧ Blk σ0 m0 T pool wp cell sc a (q, n)) →
      X' σ' g' d2) :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d2 := by
  rcases hr with ⟨h0, hpost, e⟩ | ⟨h0, hpost, hh, e⟩
  · exact h.rtCall hpre hSr hl hd hk0 hrt hlive hpool hpost (F := fun _ => True)
      (fun b hb _ => by rw [e]; exact hb) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ h => h.elim) (fun _ h => h.elim) hb hg (hX (.inl ⟨h0, e⟩))
  · have hL : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live.erase (p, n0) :=
      fun b hb h1 h2 => (List.mem_erase_of_ne (hbo.2 b hb h1 h2)).mpr (hlive b hb h1 h2)
    exact h.rtCall hpre hSr hl hd hk0 hrt hlive hpool hpost (F := (· ≠ (p, n0)))
      (fun b hb hne => by rw [e]; exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hne).mpr hb))
      (fun b hb h1 h2 => hbo.2 b hb h1 h2) hnl (fun x hx => (hbo.1 x hx).1) (fun x hx _ => (hbo.1 x hx).2)
      hb hg (hX (.inr ⟨h0, e, Blk.handed hpre hSr hl hd hk0 hrt hpool hbo.1 hn hh hpost.2.2.1 e hL⟩))

/-- **`PR` across `posix_memalign`** writing the block's address to the 8 bytes at `out`, none of
`PoolReady`'s (`hout`): on success `PR.rtCall` keeping every live block, given `out`, which it does
not keep (`NoGift`), the block a new live `Blk` (`Blk.handed`); on failure given nothing. The part's
facts `X'` at `σ'` given from the outcome. -/
theorem PR.posixMemalign (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d1) {σ σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (hlive : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live)
    (hpool : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem) {out q : BitVec 64} {n : Nat}
    (hout : ∀ x, InRange out 8 x → ¬PoolFoot T pool wp cell sc x) (hn : 0 < n)
    (hr : (RtPost rt Sr σ σ' (InRange out 8) d1 d2 ∧ NoGift σ σ' d1 ∧
        Handed Sr σ σ' (fun _ => False) d1 d2 q n ∧ σ'.live = (q, n) :: σ.live) ∨
      (RtPost rt Sr σ σ' (fun _ => False) d1 d2 ∧ σ'.live = σ.live))
    (hb : Base m0 g' d2) (hg : ∀ j, PRG j → g' j = g j)
    (hX : (σ'.live = (q, n) :: σ.live ∧ Blk σ0 m0 T pool wp cell sc a (q, n)) ∨ σ'.live = σ.live →
      X' σ' g' d2) :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d2 := by
  rcases hr with ⟨hpost, hng, hh, e⟩ | ⟨hpost, e⟩
  · exact h.rtCall hpre hSr hl hd hk0 hrt hlive hpool hpost (F := fun _ => True)
      (fun b hb _ => by rw [e]; exact List.mem_cons_of_mem _ hb) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ _ => trivial) hout (fun _ _ ho => noGift_own hk0 hrt hng ho) hb hg
      (hX (.inl ⟨e, Blk.handed hpre hSr hl hd hk0 hrt hpool (fun _ h => h.elim) hn hh hpost.2.2.1 e hlive⟩))
  · exact h.rtCall hpre hSr hl hd hk0 hrt hlive hpool hpost (F := fun _ => True)
      (fun b hb _ => by rw [e]; exact hb) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ h => h.elim) (fun _ h => h.elim) hb hg (hX (.inr e))

/-- **`PR` across `free`** of the live `Blk` of `n` bytes at `p`, no scratch's line (`hnl`)
(`FreePost`'s nonnull case: `RtPost` giving the runtime the block, the live blocks `σ`'s but it):
`PR.rtCall` with the blocks kept those but `(p, n)`. `Base` at the new ghosts `g'`, which keep
`PR`'s (`PRG`), and the part's facts `X'` at `σ'` given. -/
theorem PR.free (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData}
    (hd : rspOf d1 = l - 8#64) (hk0 : Kept m0.dmem d1.dmem)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64}
    (h : PR rt σ0 m0 T pool wp cell dtpoff sc a X g d1) {σ σ' : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (hlive : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live)
    (hpool : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem) {p : BitVec 64} {n : Nat}
    (hp : Blk σ0 m0 T pool wp cell sc a (p, n))
    (hnl : ∀ lines, PoolReady σ T pool wp cell { sc with lines := lines } d1.dmem → ∀ i < T,
      0 < (lines i).2 → lineBlock (lines i) ≠ (p, n))
    (hpost : RtPost rt Sr σ σ' (InRange p n) d1 d2) (hlv : σ'.live = σ.live.erase (p, n))
    (hb : Base m0 g' d2) (hg : ∀ j, PRG j → g' j = g j) (hX : X' σ' g' d2) :
    PR rt σ0 m0 T pool wp cell dtpoff sc a X' g' d2 :=
  h.rtCall hpre hSr hl hd hk0 hrt hlive hpool hpost (F := (· ≠ (p, n)))
    (fun b hb hne => by rw [hlv]; exact (List.mem_erase_of_ne hne).mpr hb)
    (fun b hb h1 h2 => hp.2 b hb h1 h2) hnl (fun x hx => (hp.1 x hx).1) (fun x hx _ => (hp.1 x hx).2) hb hg hX

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A cut's regions up to the `ProverState` are no memory a call may change**: the regions of a
standard cut whose first 26 are `Plain`'s (`hrs`), none born but the local area, the return slot and
those past the `ProverState` (`hAb`). Their bytes were data memory at the entry and none of the
runtime's (`Std.old`, `IN_TASK`'s byte and the `ProverState` mapped), none of the scratches' lines or
the blocks the call may free (off the stack, or `At2.outer`). -/
theorem Std.notRt (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    (hrs : ∃ t, A.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 26 ≤ r)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    (h41 : g 41 = sc.tbs 0 + dtpoff) {r : Nat} (hr : r < 26) {b : BitVec 64} {n : Nat}
    (hb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬(RtMem σ0 T sc.lines m0.dmem (b + BitVec.ofNat 64 i) ∨ InRegions (freedB a) (b + BitVec.ofNat 64 i)) := by
  have hb' : (A.regions g)[r]? = some (b, n) := hb
  have hnw := hA.wf.noWrap r b n hb
  have hxn : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
  /- not born: the outer memory's bytes are none of it -/
  have hout : r ≠ 8 → r ≠ 9 → ¬Out σ0 S m0 T sc a (b + BitVec.ofNat 64 i) := fun h8 h9 =>
    hA.outer r b n hb' (fun hr' => by rcases hAb r hr' with h | h | h <;> omega) i hi
  /- the stack's bytes -/
  have hstk : r = 8 ∨ r = 9 → scratchRet m0 S (b + BitVec.ofNat 64 i) := fun h89 => by
    have hq : StackLim (r, 0, n) = true := by
      rcases h89 with rfl | rfl
      · have e : (b, n) = (g 24, 3072) := (Option.some.inj ((hAs.region g (by omega)).symm.trans hb')).symm
        rw [(Prod.mk.inj e).2]; rfl
      · have e : (b, n) = (g 25, 8) := (Option.some.inj ((hAs.region g (by omega)).symm.trans hb')).symm
        rw [(Prod.mk.inj e).2]; rfl
    exact E.stackLim_scratch hpre hS hAs hA.fixed hA.p.1 (lim := [(r, 0, n)])
      (fun q hq' => by rw [List.mem_singleton.mp hq']; exact hq)
      ⟨_, List.mem_singleton_self _, b, n, hb, by dsimp only; rw [hxn]; omega, by dsimp only; rw [hxn]; omega⟩
  /- data memory at the entry -/
  have hmap0 : (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
    by_cases h24 : r < 24
    · exact (Std.old hpre hS hAs (fun r hr => (hAb r hr).elim .inl fun h => h.elim (fun h => .inr (.inl h))
        fun h => .inr (.inr (by omega))) hA h24 hb hi).1
    obtain ⟨t, ht⟩ := hrs
    have e := hb'
    rw [Cut.regions_get, ht] at e
    rcases (show r = 24 ∨ r = 25 by omega) with rfl | rfl
    · rw [rsP_24] at e
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain rfl : i = 0 := by omega
      have hmap := (hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).1 0 (by decide)
      rw [BitVec.add_zero] at hmap
      rw [BitVec.add_zero, h41]
      exact hmap
    · rw [rsP_25] at e
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine regionsRc_mapped hpre ⟨(reg m0 .rdx, TranscriptTier.psSize), List.mem_append_left _
        (by simp [ProductsArgs.regions, PsArgs.regions]), ?_⟩
      have h3 : g 3 = reg m0 .rdx := hA.fixed.regs .rdx
      rw [← h3]
      exact ProverAsm.Commit.X64.inRange_add _ hi
  intro hM
  rcases hM with (h | h | h) | h
  · by_cases h89 : r = 8 ∨ r = 9
    · exact (pre_rt hpre).2.2.2.1 _ (hstk h89) h
    · exact hout (fun e => h89 (.inl e)) (fun e => h89 (.inr e)) (.inl h)
  · rw [Option.isNone_iff_eq_none.mp h] at hmap0; cases hmap0
  · by_cases h89 : r = 8 ∨ r = 9
    · exact line_not_stack hpre (line_blocks h) (hstk h89)
    · exact hout (fun e => h89 (.inl e)) (fun e => h89 (.inr e)) (Out.line (line_blocks h))
  · by_cases h89 : r = 8 ∨ r = 9
    · exact regions_not_stack hpre (freed_regions h) (hstk h89)
    · exact hout (fun e => h89 (.inl e)) (fun e => h89 (.inr e)) (.inr (.inr (.inl h)))

/-- A byte of a `Blk` is in the heap part: memory a call may change (`DispatchMem`: the runtime's, not
data memory, a scratch's line) or a block the call may free (the arguments' regions). -/
theorem Blk.hp {b : BitVec 64 × Nat} (hb : Blk σ0 m0 T pool wp cell sc a b) {x : BitVec 64}
    (hx : InRange b.1 b.2 x) (g : Nat → BitVec 64) : Hp S σ0 T pool wp sc a m0 g x := by
  rcases (hb.1 x hx).2 with (h | h | ⟨i, hi, h⟩) | h
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩)))))
  · exact .inr (freed_regions h)

/-- A byte of a `Blk` is outer memory or was not data memory at the entry. -/
theorem Blk.out {b : BitVec 64 × Nat} (hb : Blk σ0 m0 T pool wp cell sc a b) {x : BitVec 64}
    (hx : InRange b.1 b.2 x) : Out σ0 S m0 T sc a x ∨ m0.dmem.get? x = none := by
  rcases (hb.1 x hx).2 with (h | h | h) | h
  · exact .inl (.inl h)
  · exact .inr (Option.isNone_iff_eq_none.mp h)
  · exact .inl (Out.line (line_blocks h))
  · exact .inl (.inr (.inr (.inl h)))

omit [Host] in
/-- The regions of a `Plain` cut are nonempty. -/
theorem rsP_pos : ∀ p ∈ baseRs ++ constRs ++ (taskG, 1) :: psR, 0 < p.2 := by decide

omit [Host] in
/-- A byte of the `n` bytes from `w`, a window of the block `b`, is one of `b`'s. -/
theorem win_byte {b : BitVec 64 × Nat} (hnw : NoWrap b.1 b.2) {w : BitVec 64} {n : Nat}
    (hin : b.1.toNat ≤ w.toNat ∧ w.toNat + n ≤ b.1.toNat + b.2) {i : Nat} (hi : i < n) :
    InRange b.1 b.2 (w + BitVec.ofNat 64 i) ∧ (w + BitVec.ofNat 64 i).toNat = w.toNat + i := by
  have hx : (w + BitVec.ofNat 64 i).toNat = w.toNat + i := toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)
  refine ⟨(inRange_iff hnw).mpr (by rw [hx]; omega), hx⟩

/-- **A born window in a live block, new at an edge** (`Fresh2` from region 26 on): `B`'s regions
`Plain`'s and the window `(u, n)`, born, its first 26 regions `A`'s (`hreg`); the window's `n`
bytes from `g' u` in the live `Blk` `b`, data memory at `d`. The window is apart from `A`'s regions,
whose bytes are no memory a call may change (`Std.notRt`) while a `Blk`'s are. -/
theorem fresh2_win (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2} (hAs : Std A)
    (hrs : ∃ t, A.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ t) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9 ∨ 26 ≤ r)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    (h41 : g 41 = sc.tbs 0 + dtpoff) {u n : Nat} (hrsB : B.rs = baseRs ++ constRs ++ (taskG, 1) :: psR ++ [(u, n)])
    (hborn : 26 ∈ B.born) {g' : Nat → BitVec 64} (hreg : ∀ r < 26, (B.regions g')[r]? = (A.regions g)[r]?)
    {d : MachineData} {b : BitVec 64 × Nat} (hb : Blk σ0 m0 T pool wp cell sc a b) (hmap : Mapped d.dmem b.1 b.2)
    (hnw : NoWrap b.1 b.2) (hn : 0 < n) (hin : b.1.toNat ≤ (g' u).toNat ∧ (g' u).toNat + n ≤ b.1.toNat + b.2) :
    Fresh2 m0 d (Out σ0 S m0 T sc a) B g' 26 := by
  have hl : (baseRs ++ constRs ++ (taskG, 1) :: psR).length = 26 := by
    rw [List.length_append, baseRs_constRs_length]; rfl
  intro r hr b' n' hb'
  rw [Cut.regions_get, hrsB] at hb'
  rcases Nat.lt_or_ge 26 r with h27 | h26
  · rw [List.getElem?_eq_none (by rw [List.length_append, hl]; simp; omega)] at hb'
    cases hb'
  obtain rfl : r = 26 := by omega
  rw [List.getElem?_append_right (by rw [hl]), hl] at hb'
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  have hwnw : NoWrap (g' u) n := by unfold NoWrap at hnw ⊢; omega
  refine ⟨fun i hi => ?_, hwnw, fun r2 b2 n2 hne hb2 _ => ?_, fun h => absurd hborn h, fun _ i hi => ?_⟩
  · obtain ⟨hx, hxn⟩ := win_byte hnw hin hi
    obtain ⟨j, hj, e⟩ := ProverAsm.Commit.X64.InRange.exists hx
    rw [e]; exact hmap j hj
  · have hr2 : r2 < 26 := by
      have := (List.getElem?_eq_some_iff.mp hb2).1
      simp only [Cut.regions, List.length_map, hrsB, List.length_append, hl] at this
      simp at this; omega
    have hpos : 0 < n2 := by
      rw [Cut.regions_get, hrsB, List.getElem?_append_left (by rw [hl]; exact hr2)] at hb2
      obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.mp hb2
      rw [← (Prod.mk.inj e).2]
      exact rsP_pos p (List.mem_of_getElem? hp)
    rw [hreg r2 hr2] at hb2
    exact LayoutTables.apart_of_sep (Q := fun x => RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x)
      hn hpos (fun i hi => (hb.1 _ (win_byte hnw hin hi).1).2)
      (fun i hi => Std.notRt hpre hS hAs hrs hAb hA h41 hr2 hb2 hi)
  · exact hb.out (win_byte hnw hin hi).1

/-- **A `Plain` cut's regions miss a runtime call's footprint** (`RtFootG`), the call
entered from the local area's base (`hr`), memory kept since the cut (`hk1`) and the runtime at `σ`
(`RtAtM`): its bytes are no memory a call may change (`Std.notRt`), still data memory, and off the
callee's stack (`callee_apart`). -/
theorem Plain.rtApart (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAp : Plain A)
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st)
    (h41 : g 41 = sc.tbs 0 + dtpoff) {d1 : MachineData} (hr : rspOf d1 = g 24 - 8#64)
    (hk1 : Kept st.data.dmem d1.dmem) {σ : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) →
      ∀ i < n, ¬RtFootG σ0 T sc (freedB a) m0 σ Sr d1 (b + BitVec.ofNat 64 i) := by
  intro r b n hb i hi hx
  have hb' : (A.regions g)[r]? = some (b, n) := hb
  have hr26 : r < 26 := by
    have := (List.getElem?_eq_some_iff.mp hb').1
    simp only [Cut.regions, List.length_map, hAp.length] at this
    exact this
  have hM := Std.notRt hpre hS hAp.std ⟨[], by rw [hAp.rs, List.append_nil]⟩
    (fun r hr => (hAb r hr).imp_right .inl) hA h41 hr26 hb hi
  rcases hx with (ho | hs | hn) | hm
  · exact hM (hrt.2.2 _ ho)
  · exact E.callee_apart hpre hSr hAp.std hA hr (fun r hr h8 h9 => absurd (hAb r hr) (by omega)) hb hi hs
  · have := hk1 _ (hA.wf.mapped r b n hb i hi)
    rw [Option.isNone_iff_eq_none.mp hn] at this
    cases this
  · exact hM hm

/-- **A runtime call keeps the scratches' cells**: its footprint (`RtFoot`, by `foot_not_pool`) and
the bytes it is given (`G`, `hGp`) miss `PoolReady`'s bytes. -/
theorem RtPost.cellsKept (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) {Sr : Nat}
    (hSr : Sr + 3200 ≤ S) {l : BitVec 64} (hl : LocOk m0 l) {d1 d2 : MachineData} (hd : rspOf d1 = l - 8#64)
    {σ σ' : RtState} (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1)
    (hpool : PoolNow σ0 m0 σ T pool wp cell sc (freedB a) d1.dmem) {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hGp : ∀ x, G x → ¬PoolFoot T pool wp cell sc x) :
    CellsKept T sc d1.dmem d2.dmem := by
  obtain ⟨-, -, -, hso, -, -⟩ := hpost
  obtain ⟨lines, hpr, -⟩ := hpool
  exact CellsKept.of_pool fun x hf => hso x fun hx => by
    rcases hx with hx | hx | hx | hx
    · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inl hx)
    · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inl hx))
    · exact hGp x hx hf
    · exact foot_not_pool hpre hSr hl hd hrt hpr hf (.inr (.inr hx))

/-- **A runtime call between two `Plain` cuts**, `PR` carried: the leaf writes only the stack and
`IN_TASK`'s byte before the call and the callee only those besides its footprint (`hlim`); the ghosts keep the base ones
and `PR`'s, the call's results none of `PR`'s, and its new regions start past `B`'s 26. Given the
runtime at `σ` at the call (`RtAtM`, the part's facts there), the callee's contract `hcall` and,
after it, the runtime at `σ'` (`RtPost`, the caller giving `G`: its bytes in the callee's ranges, or
memory a call may change along the dispatch that `PoolReady` does not read, a block it frees), the
live blocks of `F` kept as `PR.rtCall` takes them, the direction flag clear and the part's facts
`X'`. The callee may stop instead (`Stp`, a `SpecOrStop` contract). -/
theorem rl_callGS (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {A B : Cut2} (hAp : Plain A) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9)
    (hBp : Plain B) {Stp : MachineState → Prop} {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B p Sy lim clim [] = true) (hp : 26 ≤ p)
    (hkeys : KeepsBase σs = true) (hres : (exOf res resM).all keyOk = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hex : ∀ j, PRG j → (exOf res resM).contains j = false)
    (hlim : ∀ q ∈ lim ++ clim, StackLim q = true ∨ q = (24, 0, 1))
    (hcall : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data →
      (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) →
      PoolNow σ0 m0 σ T pool wp cell sc (freedB a) st1.data.dmem → CellsKept T sc st.data.dmem st1.data.dmem →
      X σ g st.data →
      ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
        (∀ m, Pc m → Eventually (step1 Host.exe) (fun st ↦
          (st.pc = NativeRustcX64.retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Qc m st.data) ∨ Stp st)
          ⟨m, Kraken.Labels.label! l⟩) ∧ Pc st1.data ∧ ∀ st2 : MachineState, Qc st1.data st2.data →
        ∃ (σ' : RtState) (G : BitVec 64 → Prop) (F : BitVec 64 × Nat → Prop),
          RtPost rt Sr σ σ' G st1.data st2.data ∧
          (∀ x, G x → InLim (A.envAt k g st.data) clim x ∨
            (RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) ∧ ¬PoolFoot T pool wp cell sc x) ∧
          (∀ x, G x → σ'.own x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) ∧
          (∀ b ∈ σ.live, F b → b ∈ σ'.live) ∧ (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → F b) ∧
          (∀ lines, PoolReady σ T pool wp cell { sc with lines := lines } st1.data.dmem → ∀ i < T,
            0 < (lines i).2 → F (lineBlock (lines i))) ∧
          st2.data.df = false ∧
          (CellsKept T sc st.data.dmem st2.data.dmem → X' σ' (gC σs res resM (A.envAt k g st.data) st2.data) st2.data)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gC σs res resM (A.envAt k g st.data) st2.data) st2 ∨ Stp st2) st1 := by
  have hb := hA.p.1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAp.std hm hrsp
  have h41 : g 41 = sc.tbs 0 + dtpoff := hA.p.2.inTask.2
  /- the leaf's and the callee's ranges: the entry's stack or `IN_TASK`'s byte, off the pool -/
  have hR : ∀ x, InLim (A.envAt k g st.data) (lim ++ clim) x → scratchRet m0 S x ∨ x = sc.tbs 0 + dtpoff :=
    fun x ⟨q, hq, hx⟩ => (hlim q hq).elim
      (fun h => .inl (E.stackLim_scratch hpre hS hAp.std hA.fixed hb (lim := [q])
        (fun q' hq' => by rw [List.mem_singleton.mp hq']; exact h) ⟨q, List.mem_singleton_self _, hx⟩))
      (fun h => .inr (by subst h; rw [hAp.task_eq ⟨_, List.mem_singleton_self _, hx⟩]; exact h41))
  have hnp : ∀ x, InLim (A.envAt k g st.data) (lim ++ clim) x → ¬PoolFoot T pool wp cell sc x :=
    fun x hx hf => (hR x hx).elim (fun hs => PoolFoot.not_stack hpre hs hf) fun ht => (task_off hpre).2.1 (ht ▸ hf)
  /- `PR` at the call, the part's facts as at the cut -/
  have hPR1 : PR rt σ0 m0 T pool wp cell dtpoff sc a (fun σ _ _ => X σ g st.data) g st1.data :=
    PR.stackT hpre hA.p.2 (hb.next (fun _ _ => rfl) (hm.df.trans hb.df)) (fun _ _ => rfl) hk1
      (hm.sameOutside_within hA.wf (E.writes_of_call hok))
      (fun x hx => hR x (inLim_append.mpr (.inl hx))) (fun _ _ hx => hx)
  obtain ⟨σ, hrt, hlive, hpool, hx⟩ := hPR1.rt
  /- the leaf writes off the scratches' cells -/
  have hc1 : CellsKept T sc st.data.dmem st1.data.dmem := CellsKept.of_pool fun x hf =>
    hm.sameOutside_within hA.wf (E.writes_of_call hok) x fun hx => hnp x (inLim_append.mpr (.inl hx)) hf
  obtain ⟨Pc, Qc, hspec, hPc, hQ⟩ := hcall σ hrt hlive hpool hc1 hx
  /- `IN_TASK`'s byte is dirty at `B` too, ghost 41 kept -/
  have htask : ∀ x, InLim (A.envAt k g st.data) [(24, 0, 1)] x → ∀ st2 : MachineState,
      InLim (B.envAt k (gC σs res resM (A.envAt k g st.data) st2.data) st2.data) B.dirty x := by
    intro x hx st2
    obtain ⟨q, hq, b, sz, hb', h1, h2⟩ := hx
    simp only [List.mem_singleton] at hq
    subst hq
    have eA : (A.envAt k g st.data).regions[24]? = some (g 41, 1) := by
      show (A.regions g)[24]? = _
      rw [Cut.regions_get, hAp.rs, rs_24]; rfl
    refine ⟨(24, 0, 1), by rw [hBp.dirty]; simp, b, sz, ?_, h1, h2⟩
    rw [eA] at hb'
    show (B.regions _)[24]? = _
    rw [Cut.regions_get, hBp.rs, rs_24, ← hb']
    show some (gC σs res resM (A.envAt k g st.data) st2.data 41, 1) = _
    rw [gC_keep (hkeep 41 (by simp [PRG])) (hex 41 (by simp [PRG]))]
  refine pcallS hpre hS hAp.std hBp.std hA hm hpc hspec hPc hok hkeys hres (fun q hq => ?_)
    (Rc := RtFootG σ0 T sc (freedB a) m0 σ Sr st1.data) fun st2 hq2 => ?_
  · rw [hAp.dirty] at hq
    rcases List.mem_append.mp hq with hq | hq
    · simp only [List.tail_cons, List.mem_singleton] at hq
      subst hq
      exact .inr fun x hx st2 => .inl (htask x hx st2)
    · rcases hlim q hq with h | rfl
      · exact .inl h
      · exact .inr fun x hx st2 => .inl (htask x hx st2)
  obtain ⟨σ', G, F, hpost, hG, hGo, hkl, hF0, hFl, hdf, hX'⟩ := hQ st2 hq2
  have hgs : ∀ j, PRG j → gC σs res resM (A.envAt k g st.data) st2.data j = g j :=
    fun j hj => gC_keep (hkeep j hj) (hex j hj)
  refine ⟨(rt_callEffM hpre hSr hA hm hr (List.Subset.refl _) hrt hpost
      (fun x hx => (hG x hx).imp_right And.left) hGo
      (Plain.rtApart hpre hS hSr hAp hAb hA h41 hr hk1 hrt)).1,
    fresh2_none (by rw [hBp.length]; exact hp), hBp.alias _ _,
    fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq List.not_mem_nil, hdf, ?_⟩
  have hGp : ∀ x, G x → ¬PoolFoot T pool wp cell sc x := fun x hx =>
    (hG x hx).elim (fun h => hnp x (inLim_append.mpr (.inr h))) And.right
  exact PR.rtCall hpre hSr hb.loc hr (hA.kept.trans hk1) hPR1 hrt hlive hpool hpost hkl hF0 hFl hGp
    hGo (hb.next (fun j hj => gC_base hkeys hres hj) hdf) hgs
    (hX' (hc1.trans (RtPost.cellsKept hpre hSr hb.loc hr hrt hpool hpost hGp)))

/-- **A runtime call between two `Plain` cuts**, `PR` carried, under a `Spec` contract (`rl_callGS`). -/
theorem rl_callG (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {A B : Cut2} (hAp : Plain A) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9)
    (hBp : Plain B) {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B p Sy lim clim [] = true) (hp : 26 ≤ p)
    (hkeys : KeepsBase σs = true) (hres : (exOf res resM).all keyOk = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hex : ∀ j, PRG j → (exOf res resM).contains j = false)
    (hlim : ∀ q ∈ lim ++ clim, StackLim q = true ∨ q = (24, 0, 1))
    (hcall : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data →
      (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → b ∈ σ.live) →
      PoolNow σ0 m0 σ T pool wp cell sc (freedB a) st1.data.dmem → CellsKept T sc st.data.dmem st1.data.dmem →
      X σ g st.data →
      ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
        Spec (Kraken.Labels.label! l) Pc Qc ∧ Pc st1.data ∧ ∀ st2 : MachineState, Qc st1.data st2.data →
        ∃ (σ' : RtState) (G : BitVec 64 → Prop) (F : BitVec 64 × Nat → Prop),
          RtPost rt Sr σ σ' G st1.data st2.data ∧
          (∀ x, G x → InLim (A.envAt k g st.data) clim x ∨
            (RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) ∧ ¬PoolFoot T pool wp cell sc x) ∧
          (∀ x, G x → σ'.own x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) ∧
          (∀ b ∈ σ.live, F b → b ∈ σ'.live) ∧ (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → F b) ∧
          (∀ lines, PoolReady σ T pool wp cell { sc with lines := lines } st1.data.dmem → ∀ i < T,
            0 < (lines i).2 → F (lineBlock (lines i))) ∧
          st2.data.df = false ∧
          (CellsKept T sc st.data.dmem st2.data.dmem → X' σ' (gC σs res resM (A.envAt k g st.data) st2.data) st2.data)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gC σs res resM (A.envAt k g st.data) st2.data) st2) st1 :=
  Eventually.mono (rl_callGS hpre hS hSr hAp hAb hBp (Stp := fun _ => False) hA hm hrsp hpc hok hp hkeys hres hkeep
    hex hlim fun σ hrt hlive hpool hc1 hx => by
      obtain ⟨Pc, Qc, hs, hPc, hQ⟩ := hcall σ hrt hlive hpool hc1 hx
      exact ⟨Pc, Qc, fun m h => (hs m h).mono fun _ h => .inl h, hPc, hQ⟩) fun _ h => h.resolve_right id

/-- **A runtime call between two `Plain` cuts** whose given bytes `G` are in the callee's ranges
(`rl_callG`). -/
theorem rl_call (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {A B : Cut2} (hAp : Plain A) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9)
    (hBp : Plain B) {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim clim : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B p Sy lim clim [] = true) (hp : 26 ≤ p)
    (hkeys : KeepsBase σs = true) (hres : (exOf res resM).all keyOk = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hex : ∀ j, PRG j → (exOf res resM).contains j = false)
    (hlim : ∀ q ∈ lim ++ clim, StackLim q = true ∨ q = (24, 0, 1))
    (hcall : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      ∃ (Pc : MachineData → Prop) (Qc : MachineData → MachineData → Prop),
        Spec (Kraken.Labels.label! l) Pc Qc ∧ Pc st1.data ∧ ∀ st2 : MachineState, Qc st1.data st2.data →
        ∃ (σ' : RtState) (G : BitVec 64 → Prop) (F : BitVec 64 × Nat → Prop),
          RtPost rt Sr σ σ' G st1.data st2.data ∧ (∀ x, G x → InLim (A.envAt k g st.data) clim x) ∧
          (∀ x, G x → σ'.own x → RtMem σ0 T sc.lines m0.dmem x ∨ InRegions (freedB a) x) ∧
          (∀ b ∈ σ.live, F b → b ∈ σ'.live) ∧ (∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T → F b) ∧
          (∀ lines, PoolReady σ T pool wp cell { sc with lines := lines } st1.data.dmem → ∀ i < T,
            0 < (lines i).2 → F (lineBlock (lines i))) ∧
          st2.data.df = false ∧
          (CellsKept T sc st.data.dmem st2.data.dmem → X' σ' (gC σs res resM (A.envAt k g st.data) st2.data) st2.data)) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gC σs res resM (A.envAt k g st.data) st2.data) st2) st1 :=
  rl_callG hpre hS hSr hAp hAb hBp hA hm hrsp hpc hok hp hkeys hres hkeep hex hlim fun σ hrt _ _ _ hx => by
    obtain ⟨Pc, Qc, hs, hPc, hQ⟩ := hcall σ hrt hx
    refine ⟨Pc, Qc, hs, hPc, fun st2 hq => ?_⟩
    obtain ⟨σ', G, F, h1, hG, h2⟩ := hQ st2 hq
    exact ⟨σ', G, F, h1, fun x hx => .inl (hG x hx), h2⟩

/-- **`free(p)` between two `Plain` cuts** (`FreeSpec`, the call's label `free`), `PR` carried
(`rl_callG`): RDI `p` at the call; when `p ≠ 0`, the block of `n` bytes at `p` live, mapped, not
wrapping, a `Blk` and none of the pool's lines (`hblk`). After it the part's facts `X'` at `σ'`
given the live blocks: `σ`'s, or `σ`'s but the freed one (`hX`). -/
theorem rl_free (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {A B : Cut2} (hAp : Plain A)
    (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hl : l = "free")
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B p Sy lim [] [] = true) (hp : 26 ≤ p)
    (hkeys : KeepsBase σs = true) (hres : (exOf res resM).all keyOk = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hex : ∀ j, PRG j → (exOf res resM).contains j = false)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨ q = (24, 0, 1)) {n : Nat}
    (hblk : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data → reg st1.data .rdi ≠ 0 →
      (reg st1.data .rdi, n) ∈ σ.live ∧ Blk σ0 m0 T pool wp cell sc a (reg st1.data .rdi, n) ∧
        NoLine T sc [(reg st1.data .rdi, n)] st.data.dmem)
    (hX : ∀ σ σ' (st2 : MachineState), RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      (σ'.live = σ.live ∨ σ'.live = σ.live.erase (reg st1.data .rdi, n)) →
      CellsKept T sc st.data.dmem st2.data.dmem → X' σ' (gC σs res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gC σs res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  subst hl
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAp.std hm hrsp
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine rl_callG hpre hS hSr hAp hAb hBp hA hm hrsp hpc hok hp hkeys hres hkeep hex
    (by rw [List.append_nil]; exact hlim) fun σ hrt _ _ hc1 hx => ?_
  refine ⟨_, _, hfree σ n, ⟨⟨callee_rtPreM hpre hSr hA.p.1.loc hr hk0 hrt, ?_⟩, hm.df.trans hA.p.1.df⟩,
    fun st2 ⟨⟨σ', hσ⟩, hdf⟩ => ?_⟩
  · by_cases h0 : reg st1.data .rdi = 0
    · exact .inl h0
    · /- a live block: mapped and not wrapping (`LiveApart`) -/
      have hlv := (hblk σ hrt hx h0).1
      exact .inr ⟨hlv, (hrt.2.1.1.2.2 _ hlv).1, (hrt.2.1.1.2.2 _ hlv).2.1⟩
  rcases hσ with ⟨-, hpost, hlv⟩ | ⟨h0, hpost, hlv⟩
  · exact ⟨σ', _, fun _ => True, hpost, fun _ h => h.elim, fun _ h => h.elim, fun b hb _ => by rw [hlv]; exact hb,
      fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, hdf,
      fun hc => hX σ σ' st2 hrt hx (.inl hlv) hc⟩
  · obtain ⟨-, hB, hnl⟩ := hblk σ hrt hx h0
    exact ⟨σ', _, (· ≠ (reg st1.data .rdi, n)), hpost, fun x hx => .inr ⟨(hB.1 x hx).2, (hB.1 x hx).1⟩,
      fun x hx _ => (hB.1 x hx).2, fun b hb hne => by rw [hlv]; exact (List.mem_erase_of_ne hne).mpr hb,
      hB.2, fun _ hp i hi h0 => (hnl.keep hc1 fun _ h => h).ne (List.mem_singleton_self _) hp hi h0, hdf,
      fun hc => hX σ σ' st2 hrt hx (.inr hlv) hc⟩

/-- **Bytes of the local area as a callee's out parameter** (`n` bytes at offset `o` of region 8),
a call entered from the local area's base (`hr`), memory kept since the cut and the runtime at `σ`
(`RtAtM`): data memory that does not wrap, none of the runtime's or of the callee's stack, apart
from the runtime's GOT slots (`posix_memalign`'s premises on `out`). -/
theorem stack_out (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {Sr : Nat} (hSr : Sr + 3200 ≤ S) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} (hAs : Std A)
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) H A (fun g d => Base m0 g d ∧ Q g d) g st) {d1 : MachineData}
    (hk1 : Kept st.data.dmem d1.dmem) (hr : rspOf d1 = g 24 - 8#64) {σ : RtState}
    (hrt : RtAtM rt σ0 m0 T sc.lines (freedB a) σ d1) {o n : Nat} (ho : o + n ≤ 3072) :
    Mapped d1.dmem (g 24 + BitVec.ofNat 64 o) n ∧ NoWrap (g 24 + BitVec.ofNat 64 o) n ∧
      (∀ i < n, ¬σ.own (g 24 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
        ¬scratchRet d1 Sr (g 24 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      GotApart (g 24 + BitVec.ofNat 64 o) n := by
  have hs := pre_stack hpre
  have := hs.1
  have := hs.2.1
  obtain ⟨-, hl1, hl2⟩ := hA.p.1.loc
  have he : (A.envAt k g st.data).regions[8]? = some (g 24, 3072) := by
    show (A.regions g)[8]? = _
    rw [hAs.region g (by omega)]; rfl
  have hnw : (g 24).toNat + 3072 ≤ 2 ^ 64 := hA.wf.noWrap 8 _ _ he
  have hb : (g 24 + BitVec.ofNat 64 o).toNat = (g 24).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hx : ∀ i < n, g 24 + BitVec.ofNat 64 o + BitVec.ofNat 64 i = g 24 + BitVec.ofNat 64 (o + i) ∧
      (g 24 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (g 24).toNat + o + i := fun i hi => by
    have h1 : (g 24 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (g 24).toNat + o + i := by
      rw [toNat_add_ofNat _ _ (by omega), hb]
    exact ⟨BitVec.eq_of_toNat_eq (by rw [h1, toNat_add_ofNat _ _ (by omega)]; omega), h1⟩
  /- the entry's stack -/
  have hsr : ∀ y : BitVec 64, (g 24).toNat ≤ y.toNat → y.toNat < (g 24).toNat + 3072 → scratchRet m0 S y :=
    fun y h1 h2 => (scratchRet_iff hs).mpr ⟨by omega, by omega⟩
  have hk0 : Kept m0.dmem d1.dmem := hA.kept.trans hk1
  have hs1 := callee_stackOk hpre hSr hA.p.1.loc hr hk0
  have h8 : (g 24 - 8#64).toNat = (g 24).toNat - 8 := toNat_sub_ofNat (by omega)
  refine ⟨fun i hi => ?_, by unfold NoWrap; rw [hb]; omega, fun i hi => ⟨fun ho' => ?_, fun hc => ?_⟩, ?_⟩
  · rw [(hx i hi).1]
    exact hk1 _ (hA.wf.mapped 8 _ _ he (o + i) (by omega))
  · exact rtMemT_not_stack hpre (hrt.2.2 _ ho') (hsr _ (by rw [(hx i hi).2]; omega) (by rw [(hx i hi).2]; omega))
  · rw [scratchRet_iff hs1, hr, h8, (hx i hi).2] at hc
    omega
  · intro l hl i hi hin
    rw [inRange_iff (by rw [hb]; omega), hb] at hin
    exact (pre_rt hpre).2.2.2.2.2 l hl i hi (hsr _ (by omega) (by omega))

/-- **`posix_memalign(out, al, n)` between two `Plain` cuts** (`PosixMemalignSpec`, the call's label
`posix_memalign`), `PR` carried (`rl_callG`): `out` the word at offset `o` of the local area (RDI,
the callee's range `[(8, o, o + 8)]`), the alignment a power of two of at least 8 (RSI), `n` RDX.
After it the part's facts `X'` at `σ'` given its outcome: EAX `0`, the new block's address at `out`,
a new live block of `n` bytes, a `Blk` when nonempty, the live blocks apart; or EAX not `0`, the
live blocks as they were. -/
theorem rl_posixMemalign (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hpm : PosixMemalignSpec rt Sr) {A B : Cut2}
    (hAp : Plain A) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hl : l = "posix_memalign")
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} {o : Nat} (ho : o + 8 ≤ 3072)
    (hok : callOk2 σs res resM A B p Sy lim [(8, o, o + 8)] [] = true) (hp : 26 ≤ p)
    (hkeys : KeepsBase σs = true) (hres : (exOf res resM).all keyOk = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hex : ∀ j, PRG j → (exOf res resM).contains j = false)
    (hlim : ∀ q ∈ lim ++ [(8, o, o + 8)], StackLim q = true ∨ q = (24, 0, 1))
    (hrdi : Sy.reg .rdi = some (.ptr 8 (o : Int))) (hrsi : ∃ j, 3 ≤ j ∧ (reg st1.data .rsi).toNat = 2 ^ j)
    (hX : ∀ σ σ' (st2 : MachineState), RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      CellsKept T sc st.data.dmem st2.data.dmem →
      ((∃ q, (reg st2.data .rax).setWidth 32 = 0 ∧ WordAt st2.data.dmem (reg st1.data .rdi) 8 q.toNat ∧
          σ'.live = (q, (reg st1.data .rdx).toNat) :: σ.live ∧ LiveDisjoint σ' ∧
          (0 < (reg st1.data .rdx).toNat → Blk σ0 m0 T pool wp cell sc a (q, (reg st1.data .rdx).toNat))) ∨
        ((reg st2.data .rax).setWidth 32 ≠ 0 ∧ σ'.live = σ.live)) →
      X' σ' (gC σs res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gC σs res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  subst hl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAp.std hm hrsp
  have he8 : (A.envAt k g st.data).regions[8]? = some (g 24, 3072) := by
    show (A.regions g)[8]? = _
    rw [hAp.std.region g (by omega)]; rfl
  have hnw8 : (g 24).toNat + 3072 ≤ 2 ^ 64 := hA.wf.noWrap 8 _ _ he8
  have hbo : (g 24 + BitVec.ofNat 64 o).toNat = (g 24).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hrdi' : reg st1.data .rdi = g 24 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 8 + BitVec.ofInt 64 (o : Int) = _
    rw [hAp.std.base (by omega)]; rfl
  refine rl_callG hpre hS hSr hAp hAb hBp hA hm hrsp hpc hok hp hkeys hres hkeep hex hlim
    fun σ hrt hlive hpool _ hx => ?_
  obtain ⟨hmap, hnw, hown, hgot⟩ := stack_out hpre hS hSr hAp.std hA hk1 hr hrt ho
  refine ⟨_, _, hpm σ, ?_, fun st2 hq => ?_⟩
  · dsimp only
    rw [hrdi']
    exact ⟨callee_rtPreM hpre hSr hA.p.1.loc hr hk0 hrt, hrsi, hmap, hnw, hown, hgot,
      hm.df.trans hA.p.1.df⟩
  dsimp only at hq
  obtain ⟨⟨σ', hσ⟩, hdf⟩ := hq
  rcases hσ with ⟨hrax, q, hpost, hng, hwo, hh, -, hlv⟩ | ⟨hrax, hpost, hlv⟩
  · have hkl : KeepsLive σ σ' := fun b hb => by rw [hlv]; exact List.mem_cons_of_mem _ hb
    refine ⟨σ', InRange (reg st1.data .rdi) 8, fun _ => True, hpost, fun x hx => ?_,
      fun x _ ho => noGift_own hk0 hrt hng ho, fun b hb _ => hkl b hb, fun _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial, hdf, fun hc => hX σ σ' st2 hrt hx hc (.inl ⟨q, hrax, hwo, hlv, hpost.2.2.1.2.1,
        fun hn => Blk.handed hpre hSr hA.p.1.loc hr hk0 hrt hpool (fun _ h => h.elim) hn hh hpost.2.2.1 hlv
          hlive⟩)⟩
    rw [hrdi', inRange_iff (by rw [hbo]; omega), hbo] at hx
    exact .inl ⟨(8, o, o + 8), List.mem_singleton_self _, g 24, 3072, he8, by dsimp only; omega,
      by dsimp only; omega⟩
  · have hkl : KeepsLive σ σ' := fun b hb => by rw [hlv]; exact hb
    exact ⟨σ', fun _ => False, fun _ => True, hpost, fun _ h => h.elim, fun _ h => h.elim,
      fun b hb _ => hkl b hb, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, hdf,
      fun hc => hX σ σ' st2 hrt hx hc (.inr ⟨hrax, hlv⟩)⟩

/-- **`coarsen(out, runs, len)` between two `Plain` cuts** (`CoarsenSpec`, the call's label
`coarsenLabel`), `PR` carried (`rl_callGS`), or a stop: `out` the 24 bytes at offset `o` of the local
area (RDI, the callee's range `[(8, o, o + 24)]`); the runs `ones` at RSI, RDX their count, when
there is one inside a nonempty live `Blk` (`hruns`). After it the part's facts `X'` at `σ'` given its outcome: the live
blocks kept, at `out` a `Vec` of `coarsen ones 1` in a fresh block (`Owned`). -/
theorem rl_coarsen (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hco : CoarsenSpec rt Sr) {A B : Cut2}
    (hAp : Plain A) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hl : l = coarsenLabel)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} {o : Nat} (ho : o + 24 ≤ 3072)
    (hok : callOk2 σs res resM A B p Sy lim [(8, o, o + 24)] [] = true) (hp : 26 ≤ p)
    (hkeys : KeepsBase σs = true) (hres : (exOf res resM).all keyOk = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hex : ∀ j, PRG j → (exOf res resM).contains j = false)
    (hlim : ∀ q ∈ lim ++ [(8, o, o + 24)], StackLim q = true)
    (hrdi : Sy.reg .rdi = some (.ptr 8 (o : Int)))
    (hruns : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      ∃ ones : List (Nat × Nat), (reg st1.data .rdx).toNat = ones.length ∧
        RangesAt st1.data.dmem (reg st1.data .rsi) ones ∧ (ones.length ≠ 0 → ∃ b : BitVec 64 × Nat,
          b ∈ σ.live ∧ Blk σ0 m0 T pool wp cell sc a b ∧ 0 < b.2 ∧ b.1.toNat ≤ (reg st1.data .rsi).toNat ∧
          (reg st1.data .rsi).toNat + 16 * ones.length ≤ b.1.toNat + b.2))
    (hX : ∀ σ σ' (st2 : MachineState) (ones : List (Nat × Nat)),
      RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      RangesAt st1.data.dmem (reg st1.data .rsi) ones → CellsKept T sc st.data.dmem st2.data.dmem →
      KeepsLive σ σ' →
      (∃ q cap, VecAt st2.data.dmem (reg st1.data .rdi) q (ProverAsm.Model.Gkr.coarsen ones 1).length ∧
        RangesAt st2.data.dmem q (ProverAsm.Model.Gkr.coarsen ones 1) ∧
        UsizeAt st2.data.dmem (reg st1.data .rdi) cap ∧
        Owned Sr σ σ' (fun _ ↦ False) st1.data st2.data q (16 * cap)) →
      X' σ' (gC σs res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gC σs res resM (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  subst hl
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAp.std hm hrsp
  have he8 : (A.envAt k g st.data).regions[8]? = some (g 24, 3072) := by
    show (A.regions g)[8]? = _
    rw [hAp.std.region g (by omega)]; rfl
  have hnw8 : (g 24).toNat + 3072 ≤ 2 ^ 64 := hA.wf.noWrap 8 _ _ he8
  have hbo : (g 24 + BitVec.ofNat 64 o).toNat = (g 24).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hrdi' : reg st1.data .rdi = g 24 + BitVec.ofNat 64 o := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi]
    show (A.envAt k g st.data).base 8 + BitVec.ofInt 64 (o : Int) = _
    rw [hAp.std.base (by omega)]; rfl
  /- the local area's bytes are the entry's stack -/
  have hstk : ∀ i < 24, scratchRet m0 S (g 24 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun i hi =>
    E.stackLim_scratch hpre hS hAp.std hA.fixed hA.p.1 (lim := [(8, o, o + 24)])
      (fun q hq => hlim q (List.mem_append_right _ hq))
      ⟨_, List.mem_singleton_self _, g 24, 3072, he8,
        by dsimp only; rw [toNat_add_ofNat _ _ (by omega), hbo]; omega,
        by dsimp only; rw [toNat_add_ofNat _ _ (by omega), hbo]; omega⟩
  refine rl_callGS hpre hS hSr hAp hAb hBp hA hm hrsp hpc hok hp hkeys hres hkeep hex (fun q hq => .inl (hlim q hq))
    fun σ hrt hlive hpool _ hx => ?_
  obtain ⟨ones, hlen, hrg, hblk⟩ := hruns σ hrt hx
  obtain ⟨hmap, hnw, hown, hgot⟩ := stack_out hpre hS hSr hAp.std hA hk1 hr hrt (n := 24) ho
  /- the callee's stack is the entry's stack -/
  have hcal : ∀ i < Sr + 8, scratchRet m0 S (rspOf st1.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i) :=
    fun i hi => (callee_stack hpre hSr hA.p.1.loc hr (ProverAsm.Commit.X64.inRange_add _ hi)).1
  have hapw : Apart (g 24 + BitVec.ofNat 64 o) 24 (rspOf st1.data - BitVec.ofNat 64 Sr) (Sr + 8) :=
    LayoutTables.apart_of_sep (Q := fun y => ¬scratchRet st1.data Sr y) (by decide) (by omega)
      (fun i hi => (hown i hi).2) fun i hi h => h (ProverAsm.Commit.X64.inRange_add _ hi)
  have hreg : Regions σ st1.data Sr ((g 24 + BitVec.ofNat 64 o, 24) ::
      if ones.length = 0 then [] else [(reg st1.data .rsi, 16 * ones.length)]) := by
    by_cases h0 : ones.length = 0
    · simp only [h0, ↓reduceIte]
      exact ⟨fun r hr' => by
        rw [List.mem_singleton.mp hr']; exact ⟨⟨hnw, hapw⟩, fun i hi => (hown i hi).1, hgot⟩,
        List.pairwise_singleton _ _⟩
    obtain ⟨b, hb, hB, hb0, hb1, hb2⟩ := hblk h0
    simp only [h0, ↓reduceIte]
    have hbm := hrt.2.1.1.2.2 b hb
    have hbnw : b.1.toNat + b.2 ≤ 2 ^ 64 := hbm.2.1
    /- the runs' bytes are bytes of `b`, none of the entry's stack -/
    have hin : ∀ i < 16 * ones.length, reg st1.data .rsi + BitVec.ofNat 64 i =
        b.1 + BitVec.ofNat 64 ((reg st1.data .rsi).toNat - b.1.toNat + i) := fun i hi =>
      BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]; omega)
    have hbs : ∀ j < b.2, ¬scratchRet m0 S (b.1 + BitVec.ofNat 64 j) := fun j hj =>
      rtMemT_not_stack hpre (hB.1 _ (ProverAsm.Commit.X64.inRange_add _ hj)).2
    have hap : Apart b.1 b.2 (g 24 + BitVec.ofNat 64 o) 24 :=
      LayoutTables.apart_of_sep (Q := fun y => ¬scratchRet m0 S y) hb0 (by decide) hbs
        fun i hi h => h (hstk i hi)
    have hapc : Apart b.1 b.2 (rspOf st1.data - BitVec.ofNat 64 Sr) (Sr + 8) :=
      LayoutTables.apart_of_sep (Q := fun y => ¬scratchRet m0 S y) hb0 (by omega) hbs fun i hi h => h (hcal i hi)
    refine ⟨fun r hr' => ?_, List.pairwise_pair.mpr ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact ⟨⟨hnw, hapw⟩, fun i hi => (hown i hi).1, hgot⟩
      · dsimp only
        refine ⟨⟨by unfold NoWrap; omega, by unfold Apart at hapc ⊢; omega⟩, fun i hi h => ?_,
          fun l hl i hi h => ?_⟩
        · rw [off, hin i hi] at h
          exact hrt.2.1.1.1 b hb _ (by omega) h
        · rw [inRange_iff (by omega)] at h
          exact hrt.2.1.2.2.1 b hb l hl i hi ((inRange_iff hbnw).mpr (by omega))
    · dsimp only
      unfold Apart at hap ⊢; omega
  refine ⟨CoarsenPre rt Sr σ ones, CoarsenPost rt Sr σ ones, fun m h => hco σ ones m h, ?_, fun st2 hq => ?_⟩
  · show CoarsenPre rt Sr σ ones st1.data
    unfold CoarsenPre
    rw [hrdi']
    exact ⟨hm.df.trans hA.p.1.df, callee_rtPreM hpre hSr hA.p.1.loc hr hk0 hrt, hmap, hlen, hrg, hreg⟩
  obtain ⟨σ', q, cap, hdf, hpost, hng, hkl, hvec, hrq, hcap, hown', -⟩ := hq
  refine ⟨σ', InRange (reg st1.data .rdi) 24, fun _ => True, hpost, fun x hx => .inl ?_,
    fun x _ ho' => noGift_own hk0 hrt hng ho', fun b' hb' _ => hkl b' hb', fun _ _ _ _ => trivial,
    fun _ _ _ _ _ => trivial, hdf, fun hc => hX σ σ' st2 ones hrt hx hrg hc hkl ⟨q, cap, hvec, hrq, hcap, hown'⟩⟩
  rw [hrdi', inRange_iff (by rw [hbo]; omega), hbo] at hx
  exact ⟨(8, o, o + 24), List.mem_singleton_self _, g 24, 3072, he8, by dsimp only; omega,
    by dsimp only; omega⟩

/-- **`__rust_alloc(n, al)` between two `Plain` cuts** (`RustAllocSpec`, the call's label
`rustAllocLabel`), `PR` carried (`rl_callG`): `n` (RDI) not `0`, `al` (RSI) a power of two. After it the part's facts `X'` at `σ'` given its outcome: RAX `0`,
the live blocks as they were; or RAX a new live `Blk` of `n` bytes, the live blocks apart. -/
theorem rl_rustAlloc (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S)
    (hal : RustAllocSpec rt Sr) {A B : Cut2}
    (hAp : Plain A) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hl : l = rustAllocLabel)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B p Sy lim [] [] = true) (hp : 26 ≤ p)
    (hkeys : KeepsBase σs = true) (hres : (exOf res resM).all keyOk = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hex : ∀ j, PRG j → (exOf res resM).contains j = false)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨ q = (24, 0, 1)) (hn : 0 < (reg st1.data .rdi).toNat)
    (hpw : PowTwo (reg st1.data .rsi).toNat)
    (hX : ∀ σ σ' (st2 : MachineState), RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      CellsKept T sc st.data.dmem st2.data.dmem →
      ((reg st2.data .rax = 0 ∧ σ'.live = σ.live) ∨
        (reg st2.data .rax ≠ 0 ∧ σ'.live = (reg st2.data .rax, (reg st1.data .rdi).toNat) :: σ.live ∧
          LiveDisjoint σ' ∧ Blk σ0 m0 T pool wp cell sc a (reg st2.data .rax, (reg st1.data .rdi).toNat))) →
      X' σ' (gC σs res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gC σs res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  subst hl
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAp.std hm hrsp
  refine rl_callG hpre hS hSr hAp hAb hBp hA hm hrsp hpc hok hp hkeys hres hkeep hex
    (by rw [List.append_nil]; exact hlim) fun σ hrt hlive hpool _ hx => ?_
  refine ⟨_, _, hal σ, ⟨callee_rtPreM hpre hSr hA.p.1.loc hr hk0 hrt, hn, hpw, hm.df.trans hA.p.1.df⟩,
    fun st2 hq => ?_⟩
  obtain ⟨⟨σ', hpost, hσ⟩, hdf⟩ := hq
  rcases hσ with ⟨h0, hlv⟩ | ⟨h0, hh, -, hlv⟩
  · exact ⟨σ', fun _ => False, fun _ => True, hpost, fun _ h => h.elim, fun _ h => h.elim,
      fun b hb _ => by rw [hlv]; exact hb, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, hdf,
      fun hc => hX σ σ' st2 hrt hx hc (.inl ⟨h0, hlv⟩)⟩
  · exact ⟨σ', fun _ => False, fun _ => True, hpost, fun _ h => h.elim, fun _ h => h.elim,
      fun b hb _ => by rw [hlv]; exact List.mem_cons_of_mem _ hb, fun _ _ _ _ => trivial,
      fun _ _ _ _ _ => trivial, hdf, fun hc => hX σ σ' st2 hrt hx hc (.inr ⟨h0, hlv, hpost.2.2.1.2.1,
        Blk.handed hpre hSr hA.p.1.loc hr hk0 hrt hpool (fun _ h => h.elim) hn hh hpost.2.2.1 hlv hlive⟩)⟩

/-- **`__rust_realloc(p, n0, al, n)` between two `Plain` cuts** (`RustReallocSpec`, the call's label
`rustReallocLabel`), `PR` carried (`rl_callG`):
`(p, n0)` (RDI, RSI) a live `Blk`, none of the pool's lines (`hblk`), `al` (RDX) a power of two, `n`
(RCX) not `0`. After it the part's facts `X'` at `σ'` given its outcome: RAX `0`, the live blocks as
they were; or RAX a new live `Blk` of `n` bytes in the old one's place, the live blocks apart. -/
theorem rl_rustRealloc (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S)
    (hral : RustReallocSpec rt Sr) {A B : Cut2}
    (hAp : Plain A) (hAb : ∀ r ∈ A.born, r = 8 ∨ r = 9) (hBp : Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {l : Label} (hl : l = rustReallocLabel)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l B.i))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : callOk2 σs res resM A B p Sy lim [] [] = true) (hp : 26 ≤ p)
    (hkeys : KeepsBase σs = true) (hres : (exOf res resM).all keyOk = true)
    (hkeep : ∀ j, PRG j → σs.lookup j = none) (hex : ∀ j, PRG j → (exOf res resM).contains j = false)
    (hlim : ∀ q ∈ lim, StackLim q = true ∨ q = (24, 0, 1)) (hn : 0 < (reg st1.data .rcx).toNat)
    (hpw : PowTwo (reg st1.data .rdx).toNat)
    (hblk : ∀ σ, RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      (reg st1.data .rdi, (reg st1.data .rsi).toNat) ∈ σ.live ∧
        Blk σ0 m0 T pool wp cell sc a (reg st1.data .rdi, (reg st1.data .rsi).toNat) ∧
        NoLine T sc [(reg st1.data .rdi, (reg st1.data .rsi).toNat)] st.data.dmem)
    (hX : ∀ σ σ' (st2 : MachineState), RtAtM rt σ0 m0 T sc.lines (freedB a) σ st1.data → X σ g st.data →
      CellsKept T sc st.data.dmem st2.data.dmem →
      ((reg st2.data .rax = 0 ∧ σ'.live = σ.live) ∨
        (reg st2.data .rax ≠ 0 ∧ σ'.live = (reg st2.data .rax, (reg st1.data .rcx).toNat) ::
          σ.live.erase (reg st1.data .rdi, (reg st1.data .rsi).toNat) ∧ LiveDisjoint σ' ∧
          Blk σ0 m0 T pool wp cell sc a (reg st2.data .rax, (reg st1.data .rcx).toNat))) →
      X' σ' (gC σs res resM (A.envAt k g st.data) st2.data) st2.data) :
    Eventually (step1 Host.exe) (fun st2 => At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X' g d)
      (gC σs res resM (A.envAt k g st.data) st2.data) st2) st1 := by
  subst hl
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hr : rspOf st1.data = g 24 - 8#64 := E.rsp_call hAp.std hm hrsp
  refine rl_callG hpre hS hSr hAp hAb hBp hA hm hrsp hpc hok hp hkeys hres hkeep hex
    (by rw [List.append_nil]; exact hlim) fun σ hrt hlive hpool hc1 hx => ?_
  obtain ⟨hlv0, hB, hnl⟩ := hblk σ hrt hx
  refine ⟨_, _, hral σ, ⟨callee_rtPreM hpre hSr hA.p.1.loc hr hk0 hrt, hlv0, (hrt.2.1.1.2.2 _ hlv0).1,
    (hrt.2.1.1.2.2 _ hlv0).2.1, hn, hpw, hm.df.trans hA.p.1.df⟩, fun st2 hq => ?_⟩
  obtain ⟨⟨σ', hσ⟩, hdf⟩ := hq
  rcases hσ with ⟨h0, hpost, hlv⟩ | ⟨h0, hpost, hh, -, -, hlv⟩
  · exact ⟨σ', fun _ => False, fun _ => True, hpost, fun _ h => h.elim, fun _ h => h.elim,
      fun b hb _ => by rw [hlv]; exact hb, fun _ _ _ _ => trivial, fun _ _ _ _ _ => trivial, hdf,
      fun hc => hX σ σ' st2 hrt hx hc (.inl ⟨h0, hlv⟩)⟩
  · have hL : ∀ b ∈ σ0.live, b ∉ freedB a → b ∉ sc.blocks T →
        b ∈ σ.live.erase (reg st1.data .rdi, (reg st1.data .rsi).toNat) :=
      fun b hb h1 h2 => (List.mem_erase_of_ne (hB.2 b hb h1 h2)).mpr (hlive b hb h1 h2)
    exact ⟨σ', _, (· ≠ (reg st1.data .rdi, (reg st1.data .rsi).toNat)), hpost,
      fun x hx => .inr ⟨(hB.1 x hx).2, (hB.1 x hx).1⟩, fun x hx _ => (hB.1 x hx).2,
      fun b hb hne => by rw [hlv]; exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne hne).mpr hb),
      hB.2, fun _ hp i hi h0 => (hnl.keep hc1 fun _ h => h).ne (List.mem_singleton_self _) hp hi h0, hdf,
      fun hc => hX σ σ' st2 hrt hx hc (.inr ⟨h0, hlv, hpost.2.2.1.2.1,
        Blk.handed hpre hSr hA.p.1.loc hr hk0 hrt hpool hB.1 hn hh hpost.2.2.1 hlv hL⟩)⟩

end

end

end ProverAsm.Bus.X64.Products.RL
