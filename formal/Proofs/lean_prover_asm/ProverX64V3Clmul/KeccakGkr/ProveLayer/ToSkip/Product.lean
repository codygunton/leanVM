module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Kit
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Rows.Words
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Stage
public import ProverX64V3Clmul.KeccakGkr.RowsSums.TermsSpec
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Vals
public import ProverX64V3Clmul.KeccakGkr.RowsSums.SlotKit
import ProverAsm.Heavy

/-!
# Inlined products that write no memory (x86-64)

The code of a product reads its factors from registers and from memory, and the words that it makes are in registers. Here a walk is between two templates (`Cut2`) whose regions are all read-only, so they may
lie in the frame and may overlap.

- `RoAt`: a place at a template; `RoAt.mk'`: from the state's facts;
- `RoAt.next`: the run to the next template, with the terms of its ghosts from `200` on (`stepTab`); `RoAt.leaves`: the run to the leaves of the last walk;
- `limbT_sound`: a word that the walk leaves is the limb of `x * y + z`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul F192.toE toE_mul toE_add)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.KeccakGkr.Prove (add_add_ofNat)
open LeanVM.Parameters

@[expose] public section

/-- **At the template `A`**, whose regions are read-only. -/
structure RoAt [Host] (k : Nat) (A : Cut2) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + A.i)
  wf : (A.envAt k g st.data).WFRo
  m : Match (A.envAt k g st.data) A.S st.data

/-- The registers `rs` have their first values. -/
def keepsR (rs : List Reg64) (S : SState) : Bool := rs.all fun r ↦ decide (S.reg r = some (.reg r))

/-- The check of an edge with the same regions and no write. -/
def roStage (nm : List (Nat × List Nat)) (gs : List Nat) (rs : List Reg64) (A B : Cut2) (S : SState) (eA eB : Tab) : Bool :=
  let σ := mkσ B S
  σ.all (fun q ↦ decide (200 ≤ q.1)) && B.regs.all (regOk σ [] A.toCut B.toCut S) && B.vregs.all (vregOk σ [] A.toCut B.toCut S) && B.words.all (wordOk σ [] A.toCut B.toCut S) &&
    inherits σ [] A.toCut B.toCut B.rs.length && roOk σ [] A.toCut B.toCut B.rs.length && B.aliases.all (keepA σ A B) && B.bounds.isEmpty && B.labels.isEmpty && S.mem.isEmpty && keepsR rs S &&
    decide (stepTab (fun i ↦ [(0, .v i)]) nm σ gs eA = some eB)

/-- The ghosts named in `e` have the values of their terms, over the elements `inG g`. -/
def TabOk (b : Nat → BitVec 64) (e : Tab) (g : Nat → BitVec 64) : Prop := ∀ j l, look e j = some l → g j = den b l

/-- Limb `k` of `x * y + z`, by the elements' names. -/
def limbT (xs ys zs : List Nat) (k : Nat) : List Term := redT xs ys k ++ zs.map fun z ↦ (0, .v (3 * z + k))

/-- The word `s` has the terms of limb `k` of `x * y + z`. -/
def isLimb (e : Tab) (xs ys zs : List Nat) (k : Nat) (s : Sym) : Bool := match nf (look e) s with
  | some l => decide (addT l (limbT xs ys zs k) = [])
  | none => false

end

public section

theorem den_self (b : Nat → BitVec 64) (i : Nat) : den b [(0, .v i)] = b i := by rw [den_v]; exact BitVec.xor_zero

theorem den_limbT {el : Nat → F192} (xs ys zs : List Nat) {k : Nat} (hk : k < 3) :
    den (limbN el) (limbT xs ys zs k) = limb ((mul (sumE el xs) (sumE el ys)).add (sumE el zs)) k := by
  rw [limbT, den_append, den_redT _ _ hk, limb_add]
  congr 1
  rw [← xorN_limbs hk, limbs]
  induction zs with
  | nil => rfl
  | cons z zs ih => rw [List.map_cons, den_v, ih]; rfl

/-- **A word that the walk leaves is a limb of `x * y + z`.** -/
theorem isLimb_sound [Kraken.Labels] {env : Env} {el : Nat → F192} {e : Tab} (he : TabOk (limbN el) e env.vars) {xs ys zs : List Nat} {k : Nat} (hk : k < 3) {s : Sym} (h : isLimb e xs ys zs k s = true) :
    s.eval env = limb ((mul (sumE el xs) (sumE el ys)).add (sumE el zs)) k := by
  unfold isLimb at h
  split at h
  · rename_i l hl
    rw [nf_sound he hl, eq_of_addT (of_decide_eq_true h), den_limbT _ _ _ hk]
  · cases h

/-- The ghosts `100` to `171` are the limbs of the elements `inG g`. -/
theorem tabOk_nil (g : Nat → BitVec 64) : TabOk (limbN (inG g)) [] g := fun j l hj ↦ by
  unfold look at hj
  split at hj
  · rename_i hc
    cases hj
    rw [den_self]
    unfold limbN limb inG
    split
    · exact congrArg g (show j = 100 + 3 * ((j - 100) / 3) by omega)
    · split
      · exact congrArg g (show j = 101 + 3 * ((j - 100) / 3) by omega)
      · exact congrArg g (show j = 102 + 3 * ((j - 100) / 3) by omega)
  · cases hj

/-- The limbs of an element give it. -/
theorem limbs_ext {x y : F192} (h0 : limb x 0 = limb y 0) (h1 : limb x 1 = limb y 1) (h2 : limb x 2 = limb y 2) : x = y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  cases h0; cases h1; cases h2; rfl

variable [Host] {k : Nat} {A B : Cut2} {g : Nat → BitVec 64} {st : MachineState} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}

/-- **A place from the state's facts.** -/
theorem RoAt.mk' (hpc : st.pc = Host.addrOf (k + A.i)) (hro : (List.range A.rs.length).all (fun r ↦ A.ro.contains r) = true) (hl : A.labels = []) (hb : A.bounds = [])
    (hrs : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.regions g)[r]? = some (b, n) → NoWrap b n ∧ Mapped st.data.dmem b n)
    (hreg : ∀ p ∈ A.regs, st.data.regs.get64 p.1 = p.2.eval (A.envAt k g st.data))
    (hk : ∀ w ∈ A.words, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i))
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) : RoAt k A g st := by
  refine ⟨hpc, ⟨fun r b n h ↦ (hrs r b n h).1, fun r b n h ↦ (hrs r b n h).2, fun r r' b b' n n' hr _ h _ ↦ absurd ?_ hr⟩,
    Cut2.match_of hreg hk (fun p hp ↦ by rw [hl] at hp; cases hp) hal hv fun p hp ↦ by rw [hb] at hp; cases hp⟩
  have h : (A.regions g)[r]? = some (b, n) := h
  rw [Cut.regions_get] at h
  cases hc : A.rs[r]? with
  | none => rw [hc] at h; cases h
  | some q =>
    have := List.all_eq_true.mp hro r (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hc).1)
    exact (by simpa using this : r ∈ A.ro)

/-- A walk that writes nothing leaves the memory. -/
theorem same_of_noWrite {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) (hwf : env.WFRo) (h : S.mem.isEmpty = true) : d.dmem = env.mem0 := by
  have hw : writesWithin S [] = true := by unfold writesWithin; rw [List.isEmpty_iff.mp h]; rfl
  refine Std.ExtHashMap.ext_getElem? fun q ↦ ?_
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  exact hm.sameOutside_within hwf hw q fun ⟨_, h, _⟩ ↦ absurd h List.not_mem_nil

/-- **From a template to the next one.** -/
theorem RoAt.next (hp : Placed code k) (h : RoAt k A g st) {S : SState} (hw : run code jt cuts A.i A.S = some [⟨[], S, .at B.i⟩]) {nm : List (Nat × List Nat)} {gs : List Nat} {rs : List Reg64} {eA eB : Tab}
    (hs : roStage nm gs rs A B S eA eB = true) {b : Nat → BitVec 64} (hb : TabOk b eA g) {Q : MachineState → Prop}
    (cont : ∀ g' st', RoAt k B g' st' → (∀ j < 200, g' j = g j) → TabOk b eB g' → st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → (∀ r ∈ rs, reg st'.data r = reg st.data r) → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  refine walk_then hp hw h.wf ⟨trivial, trivial⟩ h.pc h.m ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  simp only [roStage, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hs
  have hmem : st1.data.dmem = st.data.dmem := same_of_noWrite hm h.wf h10
  have hv : GOk (mkσ B S) [] (A.envAt k g st.data) (gOf (mkσ B S) (A.envAt k g st.data)) := fun _ _ ↦ rfl
  have hlow : ∀ j < 200, gOf (mkσ B S) (A.envAt k g st.data) j = g j := fun j hj ↦ by
    have : (mkσ B S).lookup j = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp
      have := of_decide_eq_true (List.all_eq_true.mp h1 p hp)
      simpa using (by omega : j ≠ p.1)
    unfold gOf sv
    rw [this]; rfl
  have hwf : (B.envAt k (gOf (mkσ B S) (A.envAt k g st.data)) st1.data).WFRo :=
    wf_inherit2 (m0 := st1.data) (Out := fun _ ↦ False) (d' := st1.data) hv h.wf h5 h6 (fun r b n hb ↦ .inr (by rw [hmem]; exact h.wf.mapped r b n hb)) (fresh2_none (Nat.le_refl _))
  refine cont _ _ ⟨hpc, hwf, Cut2.match_of (fun p hp ↦ regOk_eval hv hm (List.all_eq_true.mp h2 p hp)) (fun w hw i hi ↦ ?_) (fun p hp ↦ by rw [List.isEmpty_iff.mp h9] at hp; cases hp) (fun q hq ↦ ?_)
    (fun p hp ↦ vregOk_eval hv hm (List.all_eq_true.mp h3 p hp)) fun p hp ↦ by rw [List.isEmpty_iff.mp h8] at hp; cases hp⟩ hlow (fun j l hj ↦ ?_) hmem hm.df
    fun r hr ↦ (hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp h11 r hr))).trans rfl
  · obtain ⟨r', b', nA, -, -, -, e, hb'⟩ := wordOk_bytes (d' := st1.data) (ret' := (Host.addrOf (k + B.ret)).toBitVec) hv hm (List.all_eq_true.mp h4 w hw)
    rw [show (B.env (gOf (mkσ B S) (A.envAt k g st.data)) st1.data _).base w.r = b' from e]
    exact hb' i hi
  · have h := List.all_eq_true.mp h7 q hq
    unfold keepA at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [show q.1.eval (B.env (gOf (mkσ B S) (A.envAt k g st.data)) st1.data _) = q.1.eval (A.envAt k g st.data) from tsub_eval hv h.1.2]
    exact (RoAt.m ‹RoAt k A g st›).aliases _ _ _ h.1.1 |>.trans (congrArg (· + _) (base_keep (k := k) h.2).symm)
  · by_cases hc : 100 ≤ j ∧ j < 172
    · refine (hlow j (by omega)).trans (hb j l ?_)
      unfold look at hj ⊢
      rw [ite_eq_left hc] at hj ⊢
      exact hj
    · unfold look at hj
      rw [ite_eq_right hc] at hj
      exact stepTab_sound (env := A.envAt k g st.data) (fun i ↦ den_self b i) hb h12 j l hj

/-- **From the last template to the leaves.** -/
theorem RoAt.leaves (hp : Placed code k) (h : RoAt k A g st) {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hs : lv.all (fun lf ↦ lf.S.mem.isEmpty && match lf.stop with | .at _ => true | _ => false) = true)
    {Q : MachineState → Prop} (cont : ∀ lf ∈ lv, ∀ st', lf.Holds (A.envAt k g st.data) k st' → st'.data.dmem = st.data.dmem → Eventually (step1 Host.exe) Q st') :
    Eventually (step1 Host.exe) Q st := by
  refine walk_cases hp hw h.wf (fun lf hlf ↦ ?_) h.pc h.m fun lf hlf st' hst ↦ cont lf hlf st' hst (same_of_noWrite hst.1 h.wf (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs lf hlf)).1)
  have := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hs lf hlf)).2
  split at this
  · rename_i h'; rw [h']; trivial
  · cases this

end

/-! ## The loop of a polynomial's evaluation -/

@[expose] public section

/-- The reduction's table as a vector register has it. -/
def tabS : List Sym := [.lit ProverAsm.Field.Lanes.tab0, .lit ProverAsm.Field.Lanes.tab1]

def xV (a b : Nat) : Sym := .bin .xor .W64 (.var a) (.var b)

/-- **The shape of a loop** `acc = acc * s + c` over the coefficients from the last to the first: head `i`, the cut `j` before the reduction, end `e`. `acc`, `hi` are the accumulator, `s` the three registers of
`s`, `tab` the table. The coefficient is read at `bs + ix`, less `off`; `ix` goes down by `24` to `z`. `mid` are the vector registers of the cut; the loop keeps `xv` and `xr`. -/
structure HL where
  i : Nat
  j : Nat
  e : Nat
  acc : RegMm
  hi : Reg64
  s0 : RegMm
  s1 : RegMm
  s2 : RegMm
  tab : RegMm
  bs : Reg64
  ix : Reg64
  off : Int
  z : Nat
  mid : List (RegMm × List Sym)
  xv : List RegMm
  xr : List Reg64

/-- The registers that the loop only reads. -/
def HL.fixV (L : HL) : List (RegMm × List Sym) :=
  (L.s0, [.var 103, .var 104]) :: (L.s1, [.var 105, xV 103 104]) :: (L.s2, [xV 103 105, xV 104 105]) :: (L.tab, tabS) :: L.xv.zipIdx.map fun p ↦ (p.1, [.var (62 + 2 * p.2), .var (63 + 2 * p.2)])

def HL.head (L : HL) : Cut2 where
  i := L.i
  rs := [(60, 24)]
  ro := [0]
  regs := [(L.bs, .var 59), (L.ix, .var 61), (L.hi, .var 102)]
  vregs := (L.acc, [.var 100, .var 101]) :: L.fixV
  words := [⟨0, 0, 8, .var 106⟩, ⟨0, 8, 8, .var 107⟩, ⟨0, 16, 8, .var 108⟩]
  aliases := [(.bin .add .W64 (.var 59) (.var 61), 0, L.off)]

def HL.midC (L : HL) : Cut2 := { L.head with i := L.j, regs := [(L.bs, .var 59), (L.ix, .var 61)], vregs := L.mid ++ L.fixV }

/-- `ix` after a pass. -/
def HL.ixS : Sym := .bin .add .W64 (.lit 18446744073709551592) (.var 61)

/-- A leaf of a pass: at the head or at the end, by `ix`. -/
def HL.leafOk (L : HL) (e : Tab) (lf : Leaf) : Bool :=
  lf.S.mem.isEmpty &&
    (match lf.conds with
      | [(c, b)] => decide (c = .not (.cmp .eq .W64 HL.ixS (.lit L.z))) && decide (lf.stop = .at (if b then L.i else L.e))
      | _ => false) &&
    decide (lf.S.reg L.bs = some (.var 59)) && decide (lf.S.reg L.ix = some HL.ixS) && keepsR L.xr lf.S && L.fixV.all (fun p ↦ decide (lf.S.vreg p.1 = some p.2)) &&
    (match lf.S.vreg L.acc with
      | some [a, b] => isLimb e [0] [1] [2] 0 a && isLimb e [0] [1] [2] 1 b
      | _ => false) &&
    match lf.S.reg L.hi with
      | some c => isLimb e [0] [1] [2] 2 c
      | none => false

/-- The ghosts of the cut. -/
def HL.gs : List Nat := [200, 201, 202, 203, 204, 205]

/-- **The checks of the loop's walks.** -/
def HL.Ok [Kraken.Labels] (L : HL) (code : List Directive) (jt : List (Nat × Nat)) : Prop :=
  ∃ S lv e, run code jt [L.j] L.head.i L.head.S = some [⟨[], S, .at L.midC.i⟩] ∧ roStage [] HL.gs L.xr L.head L.midC S [] e = true ∧ run code jt [L.i, L.e] L.midC.i L.midC.S = some lv ∧ lv.all (L.leafOk e) = true

/-- The vector register has the words `a`, `b`, and zero above. -/
def XmmAt (d : MachineData) (r : RegMm) (a b : BitVec 64) : Prop := ∀ j, 64 * j < 512 → lane64 (d.zmms.get512 r) j = [a, b].getD j 0

/-- **The registers that the loop reads**: `s`, the reduction's table. -/
structure HL.Fixed (L : HL) (d : MachineData) (s : F192) : Prop where
  v0 : XmmAt d L.s0 s.c0 s.c1
  v1 : XmmAt d L.s1 s.c2 (s.c0 ^^^ s.c1)
  v2 : XmmAt d L.s2 (s.c0 ^^^ s.c2) (s.c1 ^^^ s.c2)
  t : XmmAt d L.tab (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0) (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1)

/-- The accumulator. -/
def HL.Acc (L : HL) (d : MachineData) (x : F192) : Prop := XmmAt d L.acc x.c0 x.c1 ∧ reg d L.hi = x.c2

end

public section

theorem vecOk_xmm [Kraken.Labels] {env : Env} {d : MachineData} {r : RegMm} {a b : Sym} (h : VecOk env [a, b] (d.zmms.get512 r)) : XmmAt d r (a.eval env) (b.eval env) := fun j hj ↦ by
  rw [h j hj]
  have : j < 8 := by have h512 : AvxWidth.W512.bits = 512 := rfl; omega
  interval_cases j <;> rfl

theorem xmm_vecOk [Kraken.Labels] {env : Env} {d : MachineData} {r : RegMm} {a b : Sym} {x y : BitVec 64} (h : XmmAt d r x y) (ha : a.eval env = x) (hb : b.eval env = y) : VecOk env [a, b] (d.zmms.get512 r) := fun j hj ↦ by
  rw [h j hj]
  have : j < 8 := by have h512 : AvxWidth.W512.bits = 512 := rfl; omega
  subst ha hb
  interval_cases j <;> rfl

theorem ev_xV [Kraken.Labels] (a b : Nat) (env : Env) : (xV a b).eval env = env.vars a ^^^ env.vars b := by
  show BinOp.apply .xor .W64 _ _ = _
  simp [BinOp.apply, Sym.eval]

variable [Host] {k : Nat} {st : MachineState} {code : List Directive} {jt : List (Nat × Nat)} {L : HL}

/-- The ghosts at the head. -/
@[expose] def gh (b i a : BitVec 64) (x s c : F192) (v : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 59 then b else if j = 60 then a else if j = 61 then i else if j < 100 then v j else
    limb (if j < 103 then x else if j < 106 then s else c) ((j - 100) % 3)

/-- The words of the registers that the loop keeps, as ghosts. -/
@[expose] def HL.keepsV (L : HL) (d : MachineData) (v : Nat → BitVec 64) : Prop := ∀ p ∈ L.xv.zipIdx, XmmAt d p.1 (v (62 + 2 * p.2)) (v (63 + 2 * p.2))

omit [Host] in
/-- One step on the limbs. -/
theorem toF_step (a s c : E) : toF (a * s + c) = (mul (toF a) (toF s)).add (toF c) := by
  have h : ((mul (toF a) (toF s)).add (toF c)).toE = a * s + c := by rw [toE_add, toE_mul, ProverAsm.Model.KeccakGkr.Callees.toE_toF, ProverAsm.Model.KeccakGkr.Callees.toE_toF, ProverAsm.Model.KeccakGkr.Callees.toE_toF]
  rw [← h, Rows.toF_toE]

/-- **One pass.** -/
theorem HL.pass (hp : Placed code k) (hok : L.Ok code jt) (hxv : L.xv.length ≤ 19) {b i a : BitVec 64} {x s c : F192} {v : Nat → BitVec 64} (hpc : st.pc = Host.addrOf (k + L.i)) (hb : reg st.data L.bs = b) (hi : reg st.data L.ix = i)
    (hx : L.Acc st.data x) (hs : L.Fixed st.data s) (hv : L.keepsV st.data v) (ha : b + i = a + BitVec.ofInt 64 L.off) (hnw : NoWrap a 24)
    (hc : KeccakF.WordAt st.data.dmem a c.c0 ∧ KeccakF.WordAt st.data.dmem (a + 8#64) c.c1 ∧ KeccakF.WordAt st.data.dmem (a + 16#64) c.c2) {Q : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + if i - 24#64 = BitVec.ofNat 64 L.z then L.e else L.i) → reg st'.data L.bs = b → reg st'.data L.ix = i - 24#64 → L.Acc st'.data ((mul x s).add c) → L.Fixed st'.data s →
      L.keepsV st'.data v → st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → (∀ r ∈ L.xr, reg st'.data r = reg st.data r) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨S, lv, e, w1, e1, w2, e2⟩ := hok
  let g := gh b i a x s c v
  have gv : ∀ n < 38, g (62 + n) = v (62 + n) := fun n hn ↦ by
    show gh b i a x s c v (62 + n) = _
    unfold gh
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have hg : g 59 = b ∧ g 60 = a ∧ g 61 = i := ⟨rfl, rfl, rfl⟩
  have gx : g 100 = x.c0 ∧ g 101 = x.c1 ∧ g 102 = x.c2 := ⟨rfl, rfl, rfl⟩
  have gs : g 103 = s.c0 ∧ g 104 = s.c1 ∧ g 105 = s.c2 := ⟨rfl, rfl, rfl⟩
  have gc : g 106 = c.c0 ∧ g 107 = c.c1 ∧ g 108 = c.c2 := ⟨rfl, rfl, rfl⟩
  have fixI : ∀ {C : Cut2} {d : MachineData}, L.Fixed d s → L.keepsV d v → ∀ p ∈ L.fixV, VecOk (C.envAt k g d) p.2 (d.zmms.get512 p.1) := fun {C d} hs hv p hp ↦ by
    simp only [HL.fixV, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | rfl | rfl | rfl | ⟨q, hq, rfl⟩
    · exact xmm_vecOk hs.v0 rfl rfl
    · exact xmm_vecOk hs.v1 rfl (ev_xV ..)
    · exact xmm_vecOk hs.v2 (ev_xV ..) (ev_xV ..)
    · exact xmm_vecOk hs.t rfl rfl
    · have hl : q.2 < L.xv.length := by have := List.mem_zipIdx hq; omega
      have h := hv q hq
      refine xmm_vecOk h ?_ ?_
      · exact gv (2 * q.2) (by omega)
      · have := gv (1 + 2 * q.2) (by omega)
        rw [show 62 + (1 + 2 * q.2) = 63 + 2 * q.2 by omega] at this
        exact this
  have hmap : Mapped st.data.dmem a 24 := by
    have w : ∀ {p : BitVec 64} {y : BitVec 64}, KeccakF.WordAt st.data.dmem p y → ∀ j < 8, (st.data.dmem.get? (p + BitVec.ofNat 64 j)).isSome := fun h j hj ↦ by rw [h j (by simpa using hj)]; rfl
    intro j hj
    rcases Nat.lt_or_ge j 8 with h | h
    · exact w hc.1 j h
    · rcases Nat.lt_or_ge j 16 with h' | h'
      · have := w hc.2.1 (j - 8) (by omega)
        rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat, show 8 + (j - 8) = j by omega] at this
      · have := w hc.2.2 (j - 16) (by omega)
        rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat, show 16 + (j - 16) = j by omega] at this
  have A0 : RoAt k L.head g st := by
    refine RoAt.mk' hpc rfl rfl rfl (fun r b' n hr ↦ ?_) (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ ?_) fun p hp ↦ ?_
    · rw [Cut.regions_get] at hr
      match r, hr with
      | 0, hr => cases hr; exact ⟨hnw, hmap⟩
    · simp only [HL.head, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hb
      · exact hi
      · exact hx.2
    · have hb0 : (L.head.envAt k g st.data).base 0 = a := rfl
      have kw : ∀ {o : Nat} {y : BitVec 64}, KeccakF.WordAt st.data.dmem (a + BitVec.ofNat 64 o) y → ∀ j < 8, st.data.dmem.get? (a + BitVec.ofNat 64 (o + j)) = some (Sym.byteOf y j) := fun {o y} h j hj ↦ by
        have := h j (by simpa using hj)
        rw [add_add_ofNat, List.getElem_map, List.getElem_range] at this
        exact this
      simp only [HL.head, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · rw [hb0]; exact kw (o := 0) (by rw [BitVec.add_zero]; exact hc.1) j hj
      · rw [hb0]; exact kw (o := 8) hc.2.1 j hj
      · rw [hb0]; exact kw (o := 16) hc.2.2 j hj
    · simp only [HL.head, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      show BinOp.apply .add .W64 b i = a + _
      rw [← ha]
      simp [BinOp.apply]
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact xmm_vecOk hx.1 rfl rfl
      · exact fixI hs hv p hp
  refine A0.next hp w1 e1 (tabOk_nil g) fun g1 st1 A1 low tab m1 d1 k1 ↦ ?_
  refine A1.leaves hp w2 (List.all_eq_true.mpr fun lf hlf ↦ ?_) fun lf hlf st2 ⟨hm, hco, hst⟩ m2 ↦ ?_
  · have h := List.all_eq_true.mp e2 lf hlf
    simp only [HL.leafOk, Bool.and_eq_true] at h
    refine Bool.and_eq_true_iff.mpr ⟨h.1.1.1.1.1.1.1, ?_⟩
    have h' := h.1.1.1.1.1.1.2
    split at h'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      rw [h'.2]
    · cases h'
  have h := List.all_eq_true.mp e2 lf hlf
  simp only [HL.leafOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have hix : HL.ixS.eval (L.midC.envAt k g1 st1.data) = i - 24#64 := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (g1 61) = _
    rw [low 61 (by decide), hg.2.2]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, show BitVec.ofNat 64 18446744073709551592 = -24#64 from rfl]
    exact (BitVec.sub_eq_add_neg _ _).symm
  have s0 : sumE (inG g) [0] = x := sumE_one 0
  have s1 : sumE (inG g) [1] = s := sumE_one 1
  have s2 : sumE (inG g) [2] = c := sumE_one 2
  have lim : ∀ {q : Nat} {y : Sym}, q < 3 → isLimb e [0] [1] [2] q y = true → y.eval (L.midC.envAt k g1 st1.data) = limb ((mul x s).add c) q := fun hq hy ↦ by
    have := isLimb_sound (env := L.midC.envAt k g1 st1.data) (el := inG g) tab hq hy
    rwa [s0, s1, s2] at this
  have fx : ∀ p ∈ L.fixV, VecOk (L.midC.envAt k g1 st1.data) p.2 (st2.data.zmms.get512 p.1) := fun p hp ↦ hm.vregs _ _ (of_decide_eq_true (List.all_eq_true.mp h5 p hp))
  have lo : ∀ j < 200, (Sym.var j).eval (L.midC.envAt k g1 st1.data) = g j := low
  have lx : ∀ {a b : Nat}, a < 200 → b < 200 → (xV a b).eval (L.midC.envAt k g1 st1.data) = g a ^^^ g b := fun {a b} ha hb ↦ by
    rw [ev_xV]; exact congrArg₂ (· ^^^ ·) (low a ha) (low b hb)
  refine cont st2 ?_ ((hm.regs _ _ h2).trans (lo 59 (by decide))) ((hm.regs _ _ h3).trans hix) ?_ ?_ (fun q hq ↦ ?_) (m2.trans m1) (hm.df.trans d1)
    fun r hr ↦ ((hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp h4 r hr))).trans rfl).trans (k1 r hr)
  · split at h1
    · rename_i c' b' hcd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨rfl, h1⟩ := h1
      rw [hcd] at hco
      have hco := hco.1
      rw [h1] at hst
      have hev : (SBool.not (.cmp .eq .W64 HL.ixS (.lit L.z))).eval (L.midC.envAt k g1 st1.data) = !decide (i - 24#64 = BitVec.ofNat 64 L.z) := by
        rw [← hix]
        simp [SBool.eval, CmpOp.apply, Sym.eval, beq_eq_decide]
      have hco : b' = !decide (i - 24#64 = BitVec.ofNat 64 L.z) := hco.symm.trans hev
      have hst : st2.pc = Host.addrOf (k + if b' then L.i else L.e) := hst
      rw [hst, hco]
      by_cases hq : i - 24#64 = BitVec.ofNat 64 L.z <;> simp [hq]
    · cases h1
  · constructor
    · split at h6
      · rename_i ya yb hy
        rw [Bool.and_eq_true] at h6
        have := vecOk_xmm (hm.vregs _ _ hy)
        rwa [lim (by decide) h6.1, lim (by decide) h6.2] at this
      · cases h6
    · split at h7
      · rename_i y hy
        exact (hm.regs _ _ hy).trans (lim (by decide) h7)
      · cases h7
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have := vecOk_xmm (fx (L.s0, [.var 103, .var 104]) (by simp [HL.fixV]))
      rwa [lo 103 (by decide), lo 104 (by decide)] at this
    · have := vecOk_xmm (fx (L.s1, [.var 105, xV 103 104]) (by simp [HL.fixV]))
      rwa [lo 105 (by decide), lx (by decide) (by decide)] at this
    · have := vecOk_xmm (fx (L.s2, [xV 103 105, xV 104 105]) (by simp [HL.fixV]))
      rwa [lx (by decide) (by decide), lx (by decide) (by decide)] at this
    · exact vecOk_xmm (fx (L.tab, tabS) (by simp [HL.fixV]))
  · have hl : q.2 < L.xv.length := by have := List.mem_zipIdx hq; omega
    have := vecOk_xmm (fx (q.1, [.var (62 + 2 * q.2), .var (63 + 2 * q.2)]) (by simp only [HL.fixV, List.mem_cons, List.mem_map]; exact .inr (.inr (.inr (.inr ⟨q, hq, rfl⟩)))))
    have g1' := gv (2 * q.2) (by omega)
    have g2' := gv (1 + 2 * q.2) (by omega)
    rw [show 62 + (1 + 2 * q.2) = 63 + 2 * q.2 by omega] at g2'
    rwa [lo _ (by omega), lo _ (by omega), g1', g2'] at this

omit [Host] in
theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : ¬BitVec.ofNat 64 a = BitVec.ofNat 64 b := fun e ↦ h <| by
  have e := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at e

omit [Host] in
/-- A step from the coefficients past `n`. -/
theorem horner_drop (s : E) : ∀ (l : List E) (n : Nat), n < l.length → LeanVM.Protocol.Verifier.polyEval (l.drop n) s = LeanVM.Protocol.Verifier.polyEval (l.drop (n + 1)) s * s + l.getD n 0
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, h => horner_drop s l n (Nat.lt_of_succ_lt_succ h)

/-- **The whole loop**: the accumulator is the polynomial's value at `s`. The `n` coefficients `l` are at `p`. -/
theorem HL.loop (hp : Placed code k) (hok : L.Ok code jt) (hxv : L.xv.length ≤ 19) {b p : BitVec 64} {s : E} {l : List E} {v : Nat → BitVec 64} (hn : 0 < l.length) (hl : L.z + 24 * l.length < 2 ^ 64) (hpn : NoWrap p (24 * l.length))
    (ha : b + BitVec.ofNat 64 (L.z + 24) = p + BitVec.ofInt 64 L.off) {Q : MachineState → Prop} : ∀ (m : Nat), m < l.length → ∀ {st : MachineState}, ElemsAt st.data.dmem p l.length (fun i ↦ l.getD i 0) →
    st.pc = Host.addrOf (k + L.i) → reg st.data L.bs = b → reg st.data L.ix = BitVec.ofNat 64 (L.z + 24 * (m + 1)) → L.Acc st.data (toF (LeanVM.Protocol.Verifier.polyEval (l.drop (m + 1)) s)) → L.Fixed st.data (toF s) →
    L.keepsV st.data v →
    (∀ st', st'.pc = Host.addrOf (k + L.e) → reg st'.data L.bs = b → L.Acc st'.data (toF (LeanVM.Protocol.Verifier.polyEval l s)) → L.Fixed st'.data (toF s) → L.keepsV st'.data v → st'.data.dmem = st.data.dmem →
      st'.data.df = st.data.df → (∀ r ∈ L.xr, reg st'.data r = reg st.data r) → Eventually (step1 Host.exe) Q st') → Eventually (step1 Host.exe) Q st := by
  intro m
  induction m with
  | zero =>
    intro hm st hc hpc hb hi hx hs hv cont
    rw [show L.z + 24 * (0 + 1) = L.z + 24 by omega] at hi
    rw [Nat.zero_add] at hx
    refine HL.pass hp hok hxv (a := p) (c := toF (l.getD 0 0)) hpc hb hi hx hs hv ha ?_ ?_ fun st' pc' b' i' x' s' v' m' d' r' ↦ ?_
    · exact Nat.le_trans (Nat.add_le_add_left (by omega) _) hpn
    · have := hc 0 hn
      rw [Nat.mul_zero, BitVec.add_zero] at this
      exact this
    · have hz : BitVec.ofNat 64 (L.z + 24) - 24#64 = BitVec.ofNat 64 L.z := by rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
      rw [ite_eq_left hz] at pc'
      refine cont st' pc' b' ?_ s' v' m' d' r'
      rw [show l = l.drop 0 from rfl, horner_drop s l 0 hn, toF_step]; exact x'
  | succ m ih =>
    intro hm st hc hpc hb hi hx hs hv cont
    refine HL.pass hp hok hxv (a := p + BitVec.ofNat 64 (24 * (m + 1))) (c := toF (l.getD (m + 1) 0)) hpc hb hi hx hs hv ?_ ?_ (hc (m + 1) hm) fun st' pc' b' i' x' s' v' m' d' r' ↦ ?_
    · rw [show L.z + 24 * (m + 1 + 1) = (L.z + 24) + 24 * (m + 1) by omega, BitVec.ofNat_add, ← BitVec.add_assoc, ha]
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofInt 64 L.off)]
    · unfold NoWrap at hpn ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · have hz : BitVec.ofNat 64 (L.z + 24 * (m + 1 + 1)) - 24#64 = BitVec.ofNat 64 (L.z + 24 * (m + 1)) := by
        rw [show L.z + 24 * (m + 1 + 1) = L.z + 24 * (m + 1) + 24 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
      have hne := ofNat_ne (a := L.z + 24 * (m + 1)) (b := L.z) (by omega) (by omega) (by omega)
      rw [hz, ite_eq_right hne] at pc'
      rw [hz] at i'
      refine ih (by omega) (by rw [m']; exact hc) pc' b' i' ?_ s' v' fun st2 a1 a2 a3 a4 a5 a6 a7 a8 ↦ cont st2 a1 a2 a3 a4 a5 (a6.trans m') (a7.trans d') fun r hr ↦ (a8 r hr).trans (r' r hr)
      rw [horner_drop s l (m + 1) (by omega), toF_step]; exact x'

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.RoAt.next
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.RoAt.leaves
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.isLimb_sound
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.HL.pass
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.HL.loop
