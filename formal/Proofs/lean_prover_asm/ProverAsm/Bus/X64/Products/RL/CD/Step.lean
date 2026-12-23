module

public import ProverAsm.Bus.X64.Products.Step
public import ProverAsm.Bus.X64.Products.RL.CD.Cuts
public import ProverAsm.Bus.X64.Products.RL.Facts
public import ProverAsm.Bus.X64.Products.E.Step

/-!
# `gkr::prove_products_with`: `RL`'s parts c and d, from cut to cut

The cuts of parts c and d are `cutL`'s (`cut3` with `BIN.wLoop`'s words, `IN_TASK`'s byte shared
region 24 on ghost 41, and the `ProverState`, own region 0, ghost 3), with no other region but a
chunk's slot (own region 1, born). `cd_next` is `pstep` for a leaf of their walks at a cut with no
new region: `Std`, the base ghosts kept, `IN_TASK`'s byte's dirty range (the same region at both
cuts, ghost 41 kept), the ranges `lims` (the local area, its return slot; a chunk's slot only where
the leaf's cut has one), the `ProverState`'s alias and the bounds are discharged here. `cd_walk`
is a whole walk from a `Plain` cut all of whose leaves are at one `Plain` cut, `PR` carried (the
leaves write only the stack), the ghosts the edges set (`gs`) none of `keepB`'s.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN RL
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- A cut of `RL` with no region past the `ProverState` and no alias, bound or born region of its
own. -/
structure Plain (c : Cut2) : Prop where
  std : Std c
  rs : c.rs = baseRs ++ constRs ++ (taskG, 1) :: psR
  al : c.aliases = (.ptr 8 (-8), 9, 0) :: psA
  bounds : c.bounds = alignB ++ constAl 10
  dirty : c.dirty = [(0, 0, 48), (24, 0, 1)]

theorem cutL_plain {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} :
    Plain (cutL i regs words) :=
  ⟨cut2_std, rfl, rfl, rfl, rfl⟩

theorem Plain.withRet {c : Cut2} (h : Plain c) (n : Nat) : Plain (withRet c n) :=
  ⟨⟨h.std.rs, h.std.labels, h.std.aliases, h.std.bounds, h.std.dirty⟩, h.rs, h.al, h.bounds, h.dirty⟩

/-- The regions of a `Plain` cut's list: 24 `IN_TASK`'s byte, 25 the `ProverState`. -/
theorem rs_24 : (baseRs ++ constRs ++ (taskG, 1) :: psR)[24]? = some (41, 1) := by
  rw [List.getElem?_append_right (by rw [baseRs_constRs_length]), baseRs_constRs_length]; rfl

theorem rs_25 : (baseRs ++ constRs ++ (taskG, 1) :: psR)[25]? = some (3, 288) := by
  rw [List.getElem?_append_right (by rw [baseRs_constRs_length]; omega), baseRs_constRs_length]; rfl

theorem Plain.length {c : Cut2} (h : Plain c) : c.rs.length = 26 := by
  rw [h.rs, List.length_append, baseRs_constRs_length]; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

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

omit [Host] in
/-- A `Plain` cut has no bound past `cut2`'s seventeen. -/
theorem Plain.bounds_drop {c : Cut2} (h : Plain c) : c.bounds.drop 17 = [] := by
  rw [h.bounds]; simp [alignB, constAl, consts_length]

/-- The ranges `lims` from a `Plain` cut: the stack's, the chunk's slot absent. -/
theorem Plain.lims {c : Cut2} (h : Plain c) (g : Nat → BitVec 64) (d : MachineData) :
    ∀ q ∈ CD.lims, StackLim q = true ∨
      ∀ x, InLim (c.envAt k g d) [q] x → Hp S σ0 T pool wp sc a m0 g x := by
  intro q hq
  simp only [CD.lims, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inl rfl
  · refine .inr fun x ⟨q, hq, b, sz, hb, _⟩ => ?_
    simp only [List.mem_singleton] at hq
    subst hq
    have : (c.regions g)[26]? = none := by
      rw [Cut.regions_get, List.getElem?_eq_none (by rw [h.length])]; rfl
    exact absurd hb (by show (c.regions g)[26]? ≠ _; rw [this]; simp)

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
  have e41 : gOf σ (A.envAt k g d) 41 = g 41 := by
    unfold gOf sv; rw [show σ.lookup 41 = none from h41]; rfl
  refine ⟨(24, 0, 1), by rw [hB.dirty]; simp, b, sz, ?_, h1, h2⟩
  rw [eA] at hb
  show (B.regions _)[24]? = _
  rw [Cut.regions_get, hB.rs, rs_24, ← hb]
  show some (gOf σ (A.envAt k g d) 41, 1) = _
  rw [e41]

/-- **A leaf of parts c and d at a `Plain` cut**: `pstep` with the edge's check `hok` and `B`'s own
facts `hQ`. -/
theorem cd_next (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A B : Cut2} (hAp : Plain A) (hBp : Plain B) {Q Q' : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 26 Sy CD.lims = true) (hkeys : KeepsBase σ = true)
    (h41 : σ.lookup taskG = none) (hQ : Q' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) B (fun g d => Base m0 g d ∧ Q' g d)
      (gOf σ (A.envAt k g st.data)) st' :=
  pstep hpre hS hAp.std hBp.std hA hm hpc hok hkeys (by
      rw [hAp.dirty]
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · simp only [List.tail_cons, List.mem_singleton] at hq
        subst hq
        exact .inr fun x hx => .inl (hAp.task_dirty hBp h41 hx)
      · exact (hAp.lims g st.data q hq).imp_right fun h x hx => .inr (h x hx))
    (fresh2_none (le_of_eq hBp.length)) (hBp.alias _ _)
    (fun q hq => by rw [hBp.bounds_drop] at hq; exact absurd hq (List.not_mem_nil)) hQ

/-- A cut a walk of parts c and d reaches: the cut and the ghosts its edges set (`srcσ`). -/
structure Tgt where
  c : Cut2
  gs : List (Nat × Src)

/-- A cut a call of a walk of parts c and d returns to: the cut, the ghosts its edges set, the
callee's results and the ranges it writes. -/
structure CTgt where
  c : Cut2
  gs : List (Nat × Src)
  res : List (Reg64 × Nat) := []
  resM : List (Nat × Nat × Nat) := []
  clim : List (Nat × Nat × Nat) := []

/-- A leaf of a walk from `A`: at a panic's call (`panicSites`), RSP the local area's base; at a cut
of `Ts`, its edge on the ranges `lims`; at a call returning to `A.ret`, a cut of `Cs`, the call's
edge. -/
def leafCD (A : Cut2) (Ts : List Tgt) (Cs : List CTgt) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at n => (panicSites.contains n && lf.S.reg .rsp == some (.ptr 8 0)) ||
      Ts.any fun T => T.c.i == n && edgeOk2 (srcσ lf.S T.gs) A T.c 26 lf.S lims
  | .call _ n => n == A.ret && Cs.any fun C => C.c.i == n &&
      callOk2 (srcσ lf.S C.gs) C.res C.resM A C.c 26 lf.S lims C.clim []
  | _ => false

/-- A walk from `A` whose every leaf is `leafCD`. -/
def walkCD (A : Cut2) (Ts : List Tgt) (Cs : List CTgt) : Option (List Leaf) → Bool
  | some lv => lv.all (leafCD A Ts Cs)
  | none => false

/-- The ghosts the facts of parts c and d read and no edge of theirs sets: `PR`'s (`D`, `IN_TASK`'s
address and byte, the `Leaves`', the trees' states) and the `SplitEq`'s (`loBits`, 1000 to 1012). -/
def keepB (j : Nat) : Bool :=
  j == 26 || j == 40 || j == 41 || j == 295 || (420 ≤ j && j < 427) || (1000 ≤ j && j < 1013) ||
    (1700 ≤ j && j < 1730)

omit [Host] in
theorem srcσ_lookup {S : SState} {gs : List (Nat × Src)} {j : Nat} (h : gs.lookup j = none) :
    (srcσ S gs).lookup j = none := by
  induction gs with
  | nil => rfl
  | cons q gs ih =>
    obtain ⟨u, s⟩ := q
    by_cases hju : j = u
    · subst hju; simp [List.lookup] at h
    · have e : (j == u) = false := beq_false_of_ne hju
      simp only [srcσ, List.map_cons, List.lookup, e] at h ⊢
      exact ih h

omit [Host] in
theorem lookup_of_all {gs : List (Nat × Src)} (hgs : gs.all (fun q => !keepB q.1) = true) {j : Nat}
    (hj : keepB j = true) : gs.lookup j = none := by
  induction gs with
  | nil => rfl
  | cons q gs ih =>
    obtain ⟨u, s⟩ := q
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hgs
    simp only [List.lookup_cons]
    have : (j == u) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [hj] at hgs; exact absurd hgs.1 (by decide)
    simp only [this]
    exact ih hgs.2

omit [Host] in
theorem keepsBase_srcσ {S : SState} {gs : List (Nat × Src)} (h : gs.all (fun q => keyOk q.1) = true) :
    KeepsBase (srcσ S gs) = true := by
  unfold KeepsBase srcσ
  rw [List.all_map]
  exact h

/-- A leaf's writes in `lims` from a `Plain` cut are the entry's stack. -/
theorem Plain.lims_stack (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {c : Cut2} (h : Plain c) {g : Nat → BitVec 64} (hfx : Fixed m0 48 g) {d : MachineData} (hb : Base m0 g d)
    {x : BitVec 64} (hx : InLim (c.envAt k g d) CD.lims x) : scratchRet m0 S x := by
  obtain ⟨q, hq, b, sz, hrb, h1, h2⟩ := hx
  simp only [CD.lims, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact E.stackLim_scratch hpre hS h.std hfx hb (fun q hq => by simp at hq; subst hq; rfl)
      ⟨_, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩
  · exact E.stackLim_scratch hpre hS h.std hfx hb (fun q hq => by simp at hq; subst hq; rfl)
      ⟨_, List.mem_singleton_self _, b, sz, hrb, h1, h2⟩
  · have : (c.regions g)[26]? = none := by
      rw [Cut.regions_get, List.getElem?_eq_none (by rw [h.length])]; rfl
    exact absurd hrb (by show (c.regions g)[26]? ≠ _; rw [this]; simp)

/-- The ghosts a target's edges set: none a base ghost nor one of `keepB`'s. -/
def gsOk (gs : List (Nat × Src)) : Bool := gs.all fun q => keyOk q.1 && !keepB q.1

/-- At a cut of parts c and d with `PR`, `X` its part's facts. -/
abbrev CDAt (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (A : Cut2)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A
    (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st

/-- **A walk of parts c and d**: from a `Plain` cut `A` with `PR`, a `walkCD` walk reaches what
`R` holds of. A leaf at a panic's call reaches a stop (`hstop`); one at a `Plain` cut of `Ts` is at
it with `PR` (the leaves write only the stack), its part's facts carried by `hX` (`hnext`); one at a
call returning to a cut of `Cs` is left to `hcall`, with the call's check. -/
theorem cd_walk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} (hAp : Plain A) {Ts : List Tgt} {Cs : List CTgt}
    (hTp : ∀ U ∈ Ts, Plain U.c) (hgs : Ts.all (fun U => gsOk U.gs) = true)
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {X' : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hall : walkCD A Ts Cs (some lv) = true)
    (hX : ∀ U ∈ Ts, ∀ σ (g' : Nat → BitVec 64) (d' : MachineData), (∀ j, keepB j = true → g' j = g j) →
      Kept st.data.dmem d'.dmem → X σ g st.data → X' U.c σ g' d')
    {R : MachineState → Prop} (hstop : ∀ s, AtStop s → R s)
    (hnext : ∀ U ∈ Ts, ∀ s, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 U.c (X' U.c) s →
      Eventually (step1 Host.exe) R s)
    (hcall : ∀ C ∈ Cs, ∀ (l : Label) (Sy : SState) (st1 : MachineState), Match (A.envAt k g st.data) Sy st1.data →
      Stop.Ok (A.envAt k g st.data) k st1 (.call l C.c.i) →
      callOk2 (srcσ Sy C.gs) C.res C.resM A C.c 26 Sy lims C.clim [] = true → Eventually (step1 Host.exe) R st1) :
    Eventually (step1 Host.exe) R st := by
  have hleaf : ∀ lf ∈ lv, leafCD A Ts Cs lf = true := fun lf hlf => List.all_eq_true.mp hall lf hlf
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ => ?_)
  · have h := hleaf lf hlf
    unfold leafCD at h
    split at h
    next n hs => rw [hs]; trivial
    next l n hs =>
      rw [hs]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      show _ = _
      rw [h.1]
      rfl
    next => exact absurd h (by decide)
  have h := hleaf lf hlf
  unfold leafCD at h
  split at h
  next n hs =>
    rw [hs] at hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, List.any_eq_true] at h
    rcases h with ⟨hd, hrsp⟩ | ⟨U, hU, hi, hok⟩
    · exact Eventually.mono (panic_leaf hp hpre hS hAp.std hA hm hrsp hd hpc) hstop
    rw [← hi] at hpc
    have hgo := List.all_eq_true.mp hgs U hU
    simp only [gsOk, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hgo
    have hgk : U.gs.all (fun q => keyOk q.1) = true := List.all_eq_true.mpr fun q hq => (hgo q hq).1
    have hgs' : U.gs.all (fun q => !keepB q.1) = true :=
      List.all_eq_true.mpr fun q hq => by rw [(hgo q hq).2]; rfl
    have hBp := hTp U hU
    let env := A.envAt k g st.data
    have hb := hA.p.1
    have hkeep : ∀ j, keepB j = true → gOf (srcσ lf.S U.gs) env j = g j := fun j hj => by
      unfold gOf sv; rw [srcσ_lookup (lookup_of_all hgs' hj)]; rfl
    have hkeys := keepsBase_srcσ (S := lf.S) hgk
    have hgg : ∀ j, BaseG j → gOf (srcσ lf.S U.gs) env j = g j := fun j hj => gOf_base hkeys hj
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hso := hm.sameOutside_within hA.wf (E.writes_of_edge hok)
    have hR : ∀ x, InLim env CD.lims x → scratchRet m0 S x :=
      fun x hx => hAp.lims_stack hpre hS hA.fixed hb hx
    have hb' : Base m0 (gOf (srcσ lf.S U.gs) env) st'.data := hb.next hgg (hm.df.trans hb.df)
    have hPR := PR.stack hpre hA.p.2 hb' (fun j hj => hkeep j (by
      simp only [keepB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)) hk hso
      (fun x hx => hR x hx) (fun σ _ hx => hX U hU σ _ _ hkeep hk hx)
    exact hnext U hU _ ⟨_, cd_next hpre hS hAp hBp hA hm hpc hok hkeys
      (srcσ_lookup (lookup_of_all hgs' rfl)) hPR⟩
  next l n hs =>
    rw [hs] at hpc
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
    obtain ⟨-, C, hC, hi, hok⟩ := h
    rw [← hi] at hpc
    exact hcall C hC l _ st' hm hpc hok
  next => exact absurd h (by decide)

/-- **A walk of parts c and d with no call**: at one of the `Plain` cuts `Ts` with `PR`, or at a stop. -/
theorem cd_walk_to (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} (hAp : Plain A) {Ts : List Tgt}
    (hTp : ∀ U ∈ Ts, Plain U.c) (hgs : Ts.all (fun U => gsOk U.gs) = true)
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    {X' : Cut2 → RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hall : walkCD A Ts [] (some lv) = true)
    (hX : ∀ U ∈ Ts, ∀ σ (g' : Nat → BitVec 64) (d' : MachineData), (∀ j, keepB j = true → g' j = g j) →
      Kept st.data.dmem d'.dmem → X σ g st.data → X' U.c σ g' d') :
    Eventually (step1 Host.exe)
      (fun s => (∃ U ∈ Ts, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 U.c (X' U.c) s) ∨ AtStop s) st :=
  cd_walk hp hpre hS hAp hTp hgs hA hw hall hX (fun _ h => .inr h)
    (fun U hU _ h => .done _ (.inl ⟨U, hU, h⟩)) (fun _ hC => absurd hC List.not_mem_nil)

end

/-! ## The cuts with no region of their own -/

theorem c0_plain : Plain c0 := cutL_plain
theorem h721_plain : Plain h721 := cutL_plain
theorem cf0_plain : Plain cf0 := cutL_plain.withRet _
theorem fr0_plain : Plain fr0 := cutL_plain.withRet _
theorem pm0_plain : Plain pm0 := cutL_plain
theorem cf1_plain : Plain cf1 := cutL_plain.withRet _
theorem fr1_plain : Plain fr1 := cutL_plain.withRet _
theorem pm1_plain : Plain pm1 := cutL_plain
theorem cf2_plain : Plain cf2 := cutL_plain.withRet _
theorem fr2_plain : Plain fr2 := cutL_plain.withRet _
theorem pm2_plain : Plain pm2 := cutL_plain
theorem d0_plain : Plain d0 := cutL_plain.withRet _
theorem chA_plain (k : Nat) : Plain (chA k) := cutL_plain
theorem chG_plain (k : Nat) : Plain (chG k) := cutL_plain
theorem cc0_plain : Plain cc0 := cutL_plain.withRet _
theorem co0_plain : Plain co0 := cutL_plain.withRet _
theorem co1_plain : Plain co1 := cutL_plain.withRet _
theorem co2_plain : Plain co2 := cutL_plain

end

end ProverAsm.Bus.X64.Products.RL.CD
