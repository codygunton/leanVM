module

public import ProverAsm.Bus.X64.Fams.Run
public import ProverAsm.Bus.X64.Fams.Body.W1
public import ProverAsm.Bus.X64.Fams.Body.W2
public import ProverAsm.Bus.X64.Fams.Body.W3
public import ProverAsm.Bus.X64.Fams.Body.W4
public import ProverAsm.Bus.X64.Fams.Body.W5
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Bus.X64.FoldWindow.Inv
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage

/-!
# `fold_and_message_scalar`'s task: a gap's row folded

A gap's row `row` at `fo` (`FoQ`): its left half the rows' scalars `8 row .. 8 row + 4` (region 18),
its right half the next four or the identity row past the rows (`rightA`, region 19), its output the
stage's elements `4 (row - 2 first) ..` (region 17). Through the body's cuts (`body_next`) the
ghosts' facts over `famsArith (rowX values row) r` (`FB`); at 323 the four children stored.

Memory: a scalar of the rows (`esAt_get`), loaded limb by limb (`load_elem`), kept from the entry
outside what the task writes (`esAt_cut`, `lab_kept`).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_lookup add_toNat Ahead esAt_keep ptr_word RA rowVal rowArith)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64 ult64 and64)
open ProverAsm.Bus.X64.LayoutTables (E_toBytes_length esAt_limb load_of_bytes esBytes_length flatMap_one ofNat_toNat
  esAt_of_limbs)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

/-! ## Scalars in memory -/

public section

theorem esBytes_get? : ∀ (xs : List E) (i j : Nat) {x : E}, xs[i]? = some x → j < 24 →
    (xs.flatMap E.toBytes)[24 * i + j]? = x.toBytes[j]?
  | [], _, _, _, h, _ => by simp at h
  | y :: xs, 0, j, x, h, hj => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [E_toBytes_length]; omega)]
    simp
  | y :: xs, i + 1, j, x, h, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [E_toBytes_length]; omega), E_toBytes_length,
      show 24 * (i + 1) + j - 24 = 24 * i + j by omega]
    exact esBytes_get? xs i j (by simpa using h) hj

/-- **A scalar of a list in memory.** -/
theorem esAt_get {d : DataMem} {a : BitVec 64} {xs : List E} {i : Nat} {x : E} (h : EsAt d a xs)
    (hx : xs[i]? = some x) : EsAt d (a + BitVec.ofNat 64 (24 * i)) [x] := by
  have hi : i < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hnw := h.1
  unfold NoWrap at hnw
  refine ⟨by unfold NoWrap; simp only [List.length_singleton]; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    fun j hj => ?_⟩
  have hj' : j < 24 := by simpa [E_toBytes_length] using hj
  have h2 := h.2 (24 * i + j) (by rw [esBytes_length]; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h2]
  congr 1
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, flatMap_one]
  exact esBytes_get? xs i j hx hj'

/-- **A scalar's limb, loaded** from a region at offset `o + 8 j`. -/
theorem load_elem [Kraken.Labels] {env : Env} {r o : Nat} {a : BitVec 64} {x : E}
    (hb : env.base r + BitVec.ofNat 64 o = a) (hx : EsAt env.mem0 a [x]) {j : Nat} (hj : j < 3) :
    env.load r (o + 8 * j) 8 = lwk j x := by
  rw [lwk_eq hj, ProverAsm.Bus.X64.ProductsInto.limbW, ← ofNat_toNat]
  refine load_of_bytes fun i hi => ?_
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, hb]
  exact ProverAsm.Bus.X64.bytes_of_usizeAt (esAt_limb hx ⟨j, hj⟩) i hi

theorem toBytes_one : (1 : E).toBytes = wordsLE [1, 0, 0] := by decide

theorem ones_bytes : [(1 : E), 1, 1, 1].flatMap E.toBytes = wordsLE [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0] := by
  decide

end

/-! ## The task's inputs -/

@[expose] public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

/-- The rows' buffer, as the entry's memory holds it. -/
def valsP (m0 : MachineData) : BitVec 64 := word m0.dmem (off (objA m0 3) 8)

/-- The rows' `Vec` and the challenge at the entry. -/
theorem vals_facts (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) :
    VecAt m0.dmem (objA m0 3) (valsP m0) values.toList.length ∧ EsAt m0.dmem (valsP m0) values.toList ∧
      Within inp (objA m0 3) 24 ∧ Within inp (valsP m0) (24 * values.size) ∧
      EsAt m0.dmem (objA m0 4) [r] ∧ Within inp (objA m0 4) 24 := by
  obtain ⟨a, b, c, v, x, ip, e, o, -, -, -, h3, h4, -, -, -, -, -, -, ⟨p, ⟨hva, hes⟩, hvw, hpw⟩, hx, -, -, -,
    -, -, -, -, -, hnx, -, -, -, -, -, -, hwx, -⟩ := env_m0 hpre
  have e3 : objA m0 3 = v := ptr_word h3
  have e4 : objA m0 4 = x := ptr_word h4
  have ep : valsP m0 = p := by
    obtain ⟨_, -, h8, -⟩ := hva; rw [valsP, e3]; exact ptr_word h8
  rw [e3, e4, ep]
  refine ⟨hva, hes, hvw, by simpa using hpw, ⟨by simpa using hnx, by rw [flatMap_one]; exact hx⟩, hwx⟩

/-- An input's scalars at a cut from `f` on: as at the entry. -/
theorem esAt_cut {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d)
    {a : BitVec 64} {xs : List E} (h : EsAt m0.dmem a xs)
    (hnot : ∀ i < 24 * xs.length, ¬Wr S (outs pairs rows identity values r identityPairs eq dst index m0) m0
      (a + BitVec.ofNat 64 i)) : EsAt d.dmem a xs :=
  esAt_keep h fun i hi => hB.mem _ (hnot i hi)

/-- A byte of a label region: none the task writes. -/
theorem lab_kept (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) {x : BitVec 64 × Nat}
    (hx : x ∈ labRs) {i : Nat} (hi : i < x.2) :
    ¬Wr S (outs pairs rows identity values r identityPairs eq dst index m0) m0 (x.1 + BitVec.ofNat 64 i) := by
  obtain ⟨hnw, -, hap, har⟩ := labs_ok hpre x hx
  have hst := TaskPre.stack hpre.1
  have hS0 := TaskPre.rsp_sub_toNat hpre.1 (le_refl S)
  unfold NoWrap at hnw
  have ea := toNat_add_ofNat x.1 i (by omega)
  rintro (h | ⟨q, hq, h⟩)
  · rw [scratch_iff hpre] at h
    unfold Apart at hap
    rw [hS0] at hap
    omega
  · obtain ⟨-, hqn, -⟩ := hpre.1.2.2.2.2.2.2.1 q hq
    unfold NoWrap at hqn
    rw [inRange_iff hqn] at h
    have := har q hq (by omega)
    unfold Apart at this
    omega

/-- The identity row at its label: four `ONE`s. -/
theorem ones_at (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) :
    EsAt d.dmem (Kraken.label! onesL).toBitVec [1, 1, 1, 1] := by
  obtain ⟨hb, -, hnw, -⟩ := const_facts hpre (t := (onesL, wordsLE [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]))
    (by simp [consts])
  rw [show (wordsLE [1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0]).length = 96 by decide] at hnw
  refine esAt_cut hB ⟨by simpa using hnw, by rw [ones_bytes]; exact hb⟩ fun i hi =>
    lab_kept hpre (x := ((Kraken.label! onesL).toBitVec, 96)) (by simp [labRs]) (by simpa using hi)

/-- `ONE` at its label. -/
theorem one_at (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) :
    EsAt d.dmem (Kraken.label! oneL).toBitVec [1] := by
  obtain ⟨hb, -, hnw, -⟩ := const_facts hpre (t := (oneL, wordsLE [1, 0, 0])) (by simp [consts])
  rw [show (wordsLE [1, 0, 0]).length = 24 by decide] at hnw
  refine esAt_cut hB ⟨by simpa using hnw, by rw [flatMap_one, toBytes_one]; exact hb⟩ fun i hi =>
    lab_kept hpre (x := ((Kraken.label! oneL).toBitVec, 24)) (by simp [labRs]) (by simpa using hi)

/-- The rows' scalar `i` at a cut from `f` on. -/
theorem val_at (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d)
    {i : Nat} (hi : i < values.size) :
    EsAt d.dmem (valsP m0 + BitVec.ofNat 64 (24 * i)) [values.getD i 0] := by
  obtain ⟨-, hes, -, hpw, -, -⟩ := vals_facts hpre
  have hx : values.toList[i]? = some (values.getD i 0) := by
    simp [Array.getD_eq_getD_getElem?, hi]
  refine esAt_cut hB (esAt_get hes hx) fun j hj => inp_not_wr hpre (by omega) ?_
  have := hpw (24 * i + j) (by simp at hj; omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The challenge at a cut from `f` on. -/
theorem chal_at (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {g : Nat → BitVec 64} {d : MachineData} (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) :
    EsAt d.dmem (objA m0 4) [r] := by
  obtain ⟨-, -, -, -, hx, hw⟩ := vals_facts hpre
  exact esAt_cut hB hx fun j hj => inp_not_wr hpre hS (hw j (by simpa using hj))

end

/-! ## A gap's row -/

@[expose] public section

/-- A row's scalars: its left half the rows', its right half the rows' when they hold it, else the
identity's. -/
def rowX (values : Array E) (row c : Nat) : E :=
  if c < 4 ∨ 8 * row + 8 ≤ values.size then values.getD (8 * row + c) 0 else 1

/-- The row's right half's address: the rows' scalars `8 row + 4 ..`, or the identity row. -/
def rightA [Kraken.Labels] (values : Array E) (m0 : MachineData) (row : Nat) : BitVec 64 :=
  if 8 * row + 8 ≤ values.size then valsP m0 + BitVec.ofNat 64 (192 * row + 96) else (Kraken.label! onesL).toBitVec

/-- A gap's row `row` at `fo` and the body's cuts: the segment `pos .. seg` (ghosts 40, 51) it lies in
(no row of it the identity's), the rows left (53), the row's offsets (54, 55), its output (58, 56,
the stage's elements from `4 (row - 2 first)`), its halves (59, 57), the rows' buffer and count (65,
66); the runs read from `seg` on; the stage written up to the row. -/
def FoR [Kraken.Labels] (values : Array E) (r : E) (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData)
    (row : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 54).toNat = 8 * row ∧ 32 * index ≤ (g 40).toNat ∧ (g 40).toNat ≤ row ∧ row < (g 51).toNat ∧
    (g 51).toNat ≤ (g 33).toNat ∧ (g 53).toNat = (g 51).toNat - row ∧
    (∀ p, (g 40).toNat ≤ p → p < (g 51).toNat → ¬Covered identity p) ∧
    ((g 51).toNat < (g 33).toNat → RunsAt identity m0 g (g 51).toNat ((g 48).getLsbD 0)) ∧
    8 * row + 4 ≤ values.size ∧ g 65 = valsP m0 ∧ (g 66).toNat = values.size ∧
    g 55 = BitVec.ofNat 64 (192 * row + 96) ∧ g 58 = stg g + BitVec.ofNat 64 (96 * (row - 32 * index)) ∧
    g 56 = g 58 + BitVec.ofNat 64 64 ∧ g 59 = valsP m0 + BitVec.ofNat 64 (192 * row) ∧
    g 57 = rightA values m0 row ∧
    StageAt d.dmem (stg g) (4 * (row - 32 * index)) (stageVal values r identity index)

/-- The row of `fo`'s ghosts: `RAX / 8`. -/
def rowOf (g : Nat → BitVec 64) : Nat := (g 54).toNat / 8

/-- `fo`'s facts. -/
def FoQ [Kraken.Labels] (values : Array E) (r : E) (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FoR values r identity index m0 (rowOf g) g d

/-- The body's cuts' facts: `fo`'s and the ghosts' `F` over the row's arithmetic. -/
def FB [Kraken.Labels] (values : Array E) (r : E) (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData)
    (F : List (Nat × Fact RA)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  FoQ values r identity index m0 g d ∧ FactsHold (famsArith (rowX values (rowOf g)) r) F g

/-- `fo`'s facts depend on the ghosts below `100`, and on the stage. -/
theorem FoR.congr [Kraken.Labels] {values : Array E} {r : E} {identity : List (Nat × Nat)} {index : Nat}
    {m0 : MachineData} {row : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (e : ∀ j < 100, g' j = g j)
    (h : FoR values r identity index m0 row g d)
    (hs : StageAt d'.dmem (stg g') (4 * (row - 32 * index)) (stageVal values r identity index)) :
    FoR values r identity index m0 row g' d' := by
  have es : stg g' = stg g := by rw [stg, stg, e 22 (by decide)]
  have hr : ∀ {p κ}, RunsAt identity m0 g p κ → RunsAt identity m0 g' p κ := fun {p κ} h => by
    unfold RunsAt at h ⊢; rwa [e 42 (by decide), e 43 (by decide)]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hs⟩ <;>
    simp only [e 54 (by decide), e 40 (by decide), e 51 (by decide), e 33 (by decide), e 53 (by decide),
      e 48 (by decide), e 65 (by decide), e 66 (by decide), e 55 (by decide), e 58 (by decide), e 56 (by decide),
      e 59 (by decide), e 57 (by decide), es]
  all_goals first | assumption | exact fun h => hr (h8 h)

theorem rowOf_congr {g g' : Nat → BitVec 64} (e : ∀ j < 100, g' j = g j) : rowOf g' = rowOf g := by
  rw [rowOf, rowOf, e 54 (by decide)]

end

/-! ## `fo`'s regions, aliases and loads -/

public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

/-- The rows' bytes `o .. o + n`: read-only data. -/
theorem vals_inK (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) {o n : Nat}
    (hn : 0 < n) (h : o + n ≤ 24 * values.size) :
    InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 .rd
      (valsP m0 + BitVec.ofNat 64 o) n := by
  obtain ⟨-, hes, -, hpw, -, -⟩ := vals_facts hpre
  have hnw := hes.1
  have hm := bytesAt_mapped hes.2
  simp only [Array.length_toList, esBytes_length] at hnw hm
  unfold NoWrap at hnw
  refine inK_inp (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) (fun i hi => ?_)
    (within_sub hpw h)
  have := hm (o + i) (by omega)
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Host] in
/-- The task's rows' end: within the stage. -/
theorem g33_le {g : Nat → BitVec 64} (tq : TQ pairs rows index m0 g) : (g 33).toNat ≤ 32 * index + 32 := by
  rw [tq.2.1, LayerState.pairsPerTask]; omega

/-- `fo`'s regions `17` to `19`: of the kinds `ksFo`. -/
theorem fo_new (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {B : Cut2} (hBr : B.rs = fo.rs) {g : Nat → BitVec 64} {d : MachineData}
    (h22 : g 22 = g 17 - BitVec.ofNat 64 3784) (hf : Fixed m0 48 g)
    (tq : TQ pairs rows index m0 g) {row : Nat} (hq : FoR values r identity index m0 row g d) :
    ∀ j b len, 17 ≤ j → (B.regions g)[j]? = some (b, len) →
      InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 (ksFo.getD j .frm) b len ∧
        0 < len := by
  obtain ⟨-, h40, h40r, hr51, h51, -, -, -, h4, -, -, -, h58, -, h59, h57, -⟩ := hq
  have h33 := g33_le tq
  intro j b len hj h
  rw [Cut.regions_get, hBr] at h
  match j, hj, h with
  | 17, _, h =>
    cases h
    obtain ⟨ts, -⟩ := stg_toNat hpre hS hf h22
    have hst := TaskPre.stack hpre.1
    have e : (g 58).toNat = (rspOf m0).toNat - 3120 + 96 * (row - 32 * index) := by
      rw [h58, toNat_add_ofNat _ _ (by omega), ts]
    exact ⟨inK_stk hpre.1 (by omega) le_rfl (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega), by decide⟩
  | 18, _, h =>
    cases h
    rw [h59]
    exact ⟨vals_inK hpre (by decide) (by omega), by decide⟩
  | 19, _, h =>
    cases h
    rw [h57, rightA]
    split
    · exact ⟨vals_inK hpre (by decide) (by omega), by decide⟩
    · exact ⟨inK_lab (labs_ok hpre) (x := ((Kraken.label! onesL).toBitVec, 96)) (by simp [labRs]) le_rfl le_rfl,
        by decide⟩
  | j + 20, _, h => simp [fo, mk, baseRs] at h

/-- `fo`'s regions' bases. -/
theorem fo_base {B : Cut2} (hBr : B.rs = fo.rs) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).base 17 = g 58 ∧ (B.envAt k g d).base 18 = g 59 ∧ (B.envAt k g d).base 19 = g 57 := by
  refine ⟨Env.base_eq (n := 96) ?_, Env.base_eq (n := 96) ?_, Env.base_eq (n := 96) ?_⟩ <;>
    · show (B.regions g)[_]? = _; rw [Cut.regions_get, hBr]; rfl

/-- `fo`'s aliases: the fold's, the row's output, its halves. -/
theorem fo_alias {B : Cut2} (hBr : B.rs = fo.rs) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d)
    (tq : TQ pairs rows index m0 g) (fa : FA identity index m0 g) {row : Nat}
    (hq : FoR values r identity index m0 row g d) :
    ∀ q ∈ foldAl ++ [(Sym.var 56, 17, (64 : Int)), (.bin .add .W64 (.var 65) (.var 55), 18, 96), (.var 57, 19, 0)],
      q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h65, -, h55, -, h56, h59, -, -⟩ := hq
  obtain ⟨b17, b18, b19⟩ := fo_base (k := k) hBr (g := g) (d := d)
  have hBr' : B.rs.take 17 = baseRs 712 := by rw [hBr]; rfl
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact fold_alias hBr' hB tq.2.2 fa.g63 fa.g64 q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · show g 56 = _ + BitVec.ofInt 64 64
    rw [b17, h56]; rfl
  · show BinOp.apply .add .W64 (g 65) (g 55) = _ + BitVec.ofInt 64 96
    rw [add64, b18, h59, h65, h55, show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, BitVec.add_assoc,
      ← BitVec.ofNat_add]
  · show g 57 = _ + BitVec.ofInt 64 0
    rw [b19, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **The row's loads**: its scalars and the challenge, limb by limb. -/
theorem fo_load (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {A : Cut2} (hAr : A.rs = fo.rs) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) {row : Nat}
    (hq : FoR values r identity index m0 row g d) :
    ∀ rg o q, (famsArith (rowX values row) r).load rg o = some q →
      (A.envAt k g d).load rg o 8 = lwk q.2.1 ((famsArith (rowX values row) r).val q.1 q.2.2) := by
  obtain ⟨-, -, -, -, -, -, -, -, h4, -, -, -, -, -, h59, h57, -⟩ := hq
  obtain ⟨-, b18, b19⟩ := fo_base (k := k) hAr (g := g) (d := d)
  intro rg o q h
  change famsLoad rg o = some q at h
  unfold famsLoad at h
  split_ifs at h with h18 h19 h13 <;> cases h
  · obtain ⟨rfl, ho, h8⟩ := h18
    show _ = lwk (o % 24 / 8) (rowX values row (o / 24))
    have hb : (A.envAt k g d).base 18 + BitVec.ofNat 64 (24 * (o / 24)) =
        valsP m0 + BitVec.ofNat 64 (24 * (8 * row + o / 24)) := by
      rw [b18, h59, BitVec.add_assoc, ← BitVec.ofNat_add, show 192 * row + 24 * (o / 24) = 24 * (8 * row + o / 24) by
        omega]
    have := load_elem hb (val_at hpre hS hB (i := 8 * row + o / 24) (by omega)) (j := o % 24 / 8) (by omega)
    rw [show 24 * (o / 24) + 8 * (o % 24 / 8) = o by omega] at this
    rw [this]; simp only [rowX, show o / 24 < 4 by omega, true_or, ↓reduceIte]
  · obtain ⟨rfl, ho, h8⟩ := h19
    show _ = lwk (o % 24 / 8) (rowX values row (4 + o / 24))
    have eo : 24 * (o / 24) + 8 * (o % 24 / 8) = o := by omega
    by_cases hr : 8 * row + 8 ≤ values.size
    · have hb : (A.envAt k g d).base 19 + BitVec.ofNat 64 (24 * (o / 24)) =
          valsP m0 + BitVec.ofNat 64 (24 * (8 * row + (4 + o / 24))) := by
        rw [b19, h57]; simp only [rightA, hr, ↓reduceIte]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show 192 * row + 96 + 24 * (o / 24) = 24 * (8 * row + (4 + o / 24)) by omega]
      have := load_elem hb (val_at hpre hS hB (i := 8 * row + (4 + o / 24)) (by omega)) (j := o % 24 / 8) (by omega)
      rw [eo] at this
      rw [this]; simp only [rowX, hr, or_true, ↓reduceIte]
    · have hb : (A.envAt k g d).base 19 + BitVec.ofNat 64 (24 * (o / 24)) =
          (Kraken.label! onesL).toBitVec + BitVec.ofNat 64 (24 * (o / 24)) := by
        rw [b19, h57]; simp only [rightA, hr, ↓reduceIte]
      have h1 : [(1 : E), 1, 1, 1][o / 24]? = some 1 := by
        have : o / 24 < 4 := by omega
        interval_cases (o / 24) <;> rfl
      have := load_elem hb (esAt_get (ones_at hpre hB) h1) (j := o % 24 / 8) (by omega)
      rw [eo] at this
      rw [this]; simp only [rowX, show ¬(4 + o / 24 < 4) by omega, hr, or_self, ↓reduceIte]
  · obtain ⟨rfl, ho, h8⟩ := h13
    show _ = lwk (o / 8) r
    have hb : (A.envAt k g d).base 13 + BitVec.ofNat 64 0 = objA m0 4 := by
      rw [base_of (show A.rs.take 17 = baseRs 712 by rw [hAr]; rfl) (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hB.obj 4 (by decide)
    have := load_elem hb (chal_at hpre hS hB) (j := o / 8) (by omega)
    rwa [show 0 + 8 * (o / 8) = o by omega] at this

end

/-! ## Through the body -/

public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

/-- **A step of the body** (`fo` to 248, … to 323): the edge sets no ghost below `100`, the stage and
`fo`'s facts kept, the ghosts' facts checked. -/
theorem body_next (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {A B : Cut2} {F F' : List (Nat × Fact RA)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) A
      (FoldP pairs rows identity values r identityPairs eq dst index S m0 (FB values r identity index m0 F)) g st)
    (hAr : A.rs = fo.rs) (hBr : B.rs = fo.rs) (hBal : B.aliases = fo.aliases) (hBbd : B.bounds = fo.bounds)
    (hks : kindsOk B ksFo 17 = true) {Sy : SState} {st' : MachineState}
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 17 Sy limF = true)
    (hkc : (((List.range 100).all fun j => σ.lookup j == none) &&
      (A.dirty ++ limF).all (covered σ [] A B)) = true)
    (hfa : factsOk FX σ F F' (fun _ _ _ => []) = true) :
    At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) B
      (FoldP pairs rows identity values r identityPairs eq dst index S m0 (FB values r identity index m0 F'))
      (gOf σ (A.envAt k g st.data)) st' := by
  obtain ⟨hB, tq, fa, hq, hF⟩ := hA.p
  have hf := hA.fixed
  rw [Bool.and_eq_true] at hkc
  have hlow : ∀ j < 100, σ.lookup j = none := fun j hj =>
    beq_iff_eq.mp (List.all_eq_true.mp hkc.1 j (List.mem_range.mpr hj))
  have e : ∀ j < 100, gOf σ (A.envAt k g st.data) j = g j := fun j hj => by rw [gOf_keep (hlow j hj)]; rfl
  have hAr' : A.rs.take 17 = baseRs 712 := by rw [hAr]; rfl
  obtain ⟨tq', fa'⟩ := tqfa_keep (σ := σ) (env := A.envAt k g st.data) rfl
    (by simp only [List.all_cons, List.all_nil, hlow _ (by decide : (22 : Nat) < 100), hlow _ (by decide : (32 : Nat) < 100),
      hlow _ (by decide : (33 : Nat) < 100), hlow _ (by decide : (44 : Nat) < 100), hlow _ (by decide : (45 : Nat) < 100),
      hlow _ (by decide : (46 : Nat) < 100), hlow _ (by decide : (60 : Nat) < 100), hlow _ (by decide : (63 : Nat) < 100),
      hlow _ (by decide : (64 : Nat) < 100)]; rfl) tq fa
  have hrow := rowOf_congr e
  have hstg := hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hst := wq_keep (k := k) hpre hS (A := A) hAr' hA.wf hf hB.g22 hm hok (hlow 22 (by decide)) hstg
  have hq' : FoQ values r identity index m0 (gOf σ (A.envAt k g st.data)) st'.data := by
    unfold FoQ; rw [hrow]; exact FoR.congr e hq hst
  have hf' : Fixed m0 48 (gOf σ (A.envAt k g st.data)) := hf.of_low fun j hj => e j (by omega)
  have h22 : gOf σ (A.envAt k g st.data) 22 = gOf σ (A.envAt k g st.data) 17 - BitVec.ofNat 64 3784 := by
    rw [e 22 (by decide), e 17 (by decide)]; exact hB.g22
  refine fstep hpre hS hA (fun h => h.1) hAr' (by rw [hBr]; rfl) ⟨by decide, by decide⟩ (hBal.trans rfl)
    (hBbd.trans rfl) hm hpc hok (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
    (List.all_eq_true.mpr fun j hj => by rw [hlow _ (by simp at hj; omega)]; rfl) (by decide) hkc.2 ksFo hks rfl
    (fo_new hpre hS hBr h22 hf' tq' hq') (fun hB' => fo_alias hBr hB' tq' fa' hq') (fun q hq => by cases hq)
    ⟨tq', fa', hq', ?_⟩
  rw [hrow]
  exact factsOk_inv (env := A.envAt k g st.data) (famsArith_ok _ r) (by rw [factsOk_fams]; exact hfa) hF
    (fo_load hpre (by omega) hAr hB hq)

omit [Host] in
/-- A step of the body keeps the row. -/
theorem body_row [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {b : Bool}
    (hkc : (((List.range 100).all fun j => σ.lookup j == none) && b) = true) : rowOf (gOf σ env) = rowOf env.vars := by
  rw [Bool.and_eq_true] at hkc
  rw [rowOf, rowOf, gOf_keep (beq_iff_eq.mp (List.all_eq_true.mp hkc.1 54 (by simp)))]

omit [Host] in
theorem c248_kinds : kindsOk c248 ksFo 17 = true := fo_kinds
omit [Host] in
theorem c271_kinds : kindsOk c271 ksFo 17 = true := fo_kinds
omit [Host] in
theorem c296_kinds : kindsOk c296 ksFo 17 = true := fo_kinds
omit [Host] in
theorem c323_kinds : kindsOk c323 ksFo 17 = true := fo_kinds

/-- **What a walk of the row's fold writes**: the local area's and the row in the stage. -/
theorem wr_fo (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {A : Cut2} {F : List (Nat × Fact RA)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) A
      (FoldP pairs rows identity values r identityPairs eq dst index S m0 (FB values r identity index m0 F)) g st)
    (hAr : A.rs = fo.rs)
    (h : wrIn A.toCut ([(17, 56), (5, 96), (22, 712), (22, 3784), (23, 8)] ++ [(58, 96)]) = true := by decide) :
    A.toCut.WIn C.Wr g :=
  wr_at hS hA.fixed hA.p.1 [(58, 96)] h fun p hp => by
    rw [List.mem_singleton.mp hp]
    obtain ⟨hB, tq, -, hq, -⟩ := hA.p
    have := fo_new hpre hS hAr (d := st.data) hB.g22 hA.fixed tq hq 17 (g 58) 96 le_rfl (by rw [Cut.regions_get, hAr]; rfl)
    exact wIn_kind (S := S) hpre.1 (by omega) (kd := .stk 48 3120) rfl this.1

/-- **A row's fold to its four children** (`fo` to 323). -/
theorem fo_body (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) fo
      (FoldP pairs rows identity values r identityPairs eq dst index S m0 (FB values r identity index m0 [])) g st) :
    Eventually C.tr (fun st' => ∃ g', rowOf g' = rowOf g ∧
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) c323
        (FoldP pairs rows identity values r identityPairs eq dst index S m0 (FB values r identity index m0 F323))
        g' st') st := by
  refine At2.walkWr hp hA (wr_fo hpre hS hA rfl) (cuts := cuts) (jt := jumpTargets) wB1 ⟨trivial, trivial⟩ ⟨fun s1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have h1 := body_next hpre hS hA (A := fo) (B := c248) rfl rfl rfl rfl c248_kinds hm1 hpc1 eB1 kB1 fB1
  refine At2.walkWr hp h1 (wr_fo hpre hS h1 rfl) (cuts := cuts) (jt := jumpTargets) wB2 ⟨trivial, trivial⟩ ⟨fun s2 ⟨hm2, _, hpc2⟩ => ?_, trivial⟩
  have h2 := body_next hpre hS h1 (A := c248) (B := c271) rfl rfl rfl rfl c271_kinds hm2 hpc2 eB2 kB2 fB2
  refine At2.walkWr hp h2 (wr_fo hpre hS h2 rfl) (cuts := cuts) (jt := jumpTargets) wB3 ⟨trivial, trivial⟩ ⟨fun s3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have h3 := body_next hpre hS h2 (A := c271) (B := c296) rfl rfl rfl rfl c296_kinds hm3 hpc3 eB3 kB3 fB3
  refine At2.walkWr hp h3 (wr_fo hpre hS h3 rfl) (cuts := cuts) (jt := jumpTargets) wB4 ⟨trivial, trivial⟩ ⟨fun s4 ⟨hm4, _, hpc4⟩ => ?_, trivial⟩
  exact .done _ ⟨_, (body_row kB4).trans ((body_row kB3).trans ((body_row kB2).trans (body_row kB1))),
    body_next hpre hS h3 (A := c296) (B := c323) rfl rfl rfl rfl c323_kinds hm4 hpc4 eB4 kB4 fB4⟩

end

/-! ## The row's children -/

public section

/-- A child's word from the facts at 323: limb `m` of `v[c]` plus its product. -/
theorem child_word [Kraken.Labels] {x : Nat → E} {r : E} {F : List (Nat × Fact RA)} {g : Nat → BitVec 64}
    (hF : FactsHold (famsArith x r) F g) {j c m : Nat} (hmem : (j, Fact.lim [.prd c, .lo c] m 0) ∈ F) :
    g j = lwk m ((x c + x (4 + c)) * r + x c) := by
  have := hF _ hmem
  simp only at this
  rw [this, xsD_lims]
  simp [Arith.sum, famsArith, rowArith, rowVal]

/-- The stored words' facts at 323. -/
theorem st_facts : ((List.range 12).all fun j =>
    F323.contains (stG.getD j 0, .lim [.prd (j / 3), .lo (j / 3)] (j % 3) 0)) = true := by decide

/-- The stage's element of a gap's row: its child folded. -/
theorem stageVal_gap {values : Array E} {r : E} {identity : List (Nat × Nat)} {index row c : Nat}
    (hrow : 32 * index ≤ row) (hc : c < 4) (hnot : ¬Covered identity row) :
    stageVal values r identity index (4 * (row - 32 * index) + c) =
      (rowX values row c + rowX values row (4 + c)) * r + rowX values row c := by
  have e1 : 32 * index + (4 * (row - 32 * index) + c) / 4 = row := by omega
  have e2 : (4 * (row - 32 * index) + c) % 4 = c := by omega
  unfold stageVal rowOut
  rw [e1, e2, decide_eq_false hnot]
  simp only [LayerState.foldRowStaged, Bool.false_eq_true, ↓reduceIte, rowX, hc, true_or,
    show ¬(4 + c < 4) by omega, false_or]
  simp [Array.getD_eq_getD_getElem?, hc, Nat.add_assoc, add_comm]

end

/-! ## The row stored -/

public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

/-- A leaf's writes to a range `b .. b + n` of the stage (region 17 of `A`): in `Wr`, and in the local
area's dirty range at `B`. -/
theorem stage_lim (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {A B : Cut2} {g g' : Nat → BitVec 64} {d d' : MachineData} (hf : Fixed m0 48 g)
    (h22 : g 22 = g 17 - BitVec.ofNat 64 3784) (hBr : B.rs.take 17 = baseRs 712) (hBd : (7, 0, 3784) ∈ B.dirty)
    (e22 : g' 22 = g 22) {b : BitVec 64} {n : Nat} (hb : (A.envAt k g d).regions[17]? = some (b, n))
    (hin : (stg g).toNat ≤ b.toNat ∧ b.toNat + n ≤ (stg g).toNat + 3072) :
    ∀ a, InLim (A.envAt k g d) [(17, 0, n)] a →
      Wr S (outs pairs rows identity values r identityPairs eq dst index m0) m0 a ∧
        InLim (B.envAt k g' d') B.dirty a := by
  intro a ⟨q, hq, b', sz, hb', h1, h2⟩
  simp only [List.mem_singleton] at hq
  subst hq
  rw [hb, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf h22
  have hst := TaskPre.stack hpre.1
  dsimp only at h1 h2
  refine ⟨.inl ((scratch_iff hpre).mpr ⟨by omega, by omega⟩), ⟨(7, 0, 3784), hBd, g' 22, 712, ?_, ?_, ?_⟩⟩
  · show (B.regions g')[7]? = _
    rw [Cut.regions_get, ← List.getElem?_take_of_lt (show 7 < 17 by decide), hBr]; rfl
  · dsimp only; rw [e22, t22]; omega
  · dsimp only; rw [e22, t22]; omega

/-- **The row's four children stored**: the stage written one row further. -/
theorem stage_row (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) c323
      (FoldP pairs rows identity values r identityPairs eq dst index S m0 (FB values r identity index m0 F323)) g st)
    {Sy : SState} {st' : MachineState} (hm : Match (c323.envAt k g st.data) Sy st'.data)
    (hw : writesWithin Sy limR = true)
    (hst : ∀ j < 12, ∀ t < 8, findWrite 17 (8 * j + t) Sy.mem = some (.var (stG.getD j 0), t)) :
    StageAt st'.data.dmem (stg g) (4 * (rowOf g - 32 * index) + 4) (stageVal values r identity index) := by
  obtain ⟨hB, tq, -, hq, hF⟩ := hA.p
  have hf := hA.fixed
  obtain ⟨-, h40, h40r, hr51, h51, -, hgap, -, -, -, -, -, h58, -, -, -, hstg⟩ := hq
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf hB.g22
  have h33 := g33_le tq
  have hstk := TaskPre.stack hpre.1
  have hso := hm.sameOutside_within hA.wf hw
  have b17 : (c323.envAt k g st.data).regions[17]? = some (g 58, 96) := by
    show (c323.regions g)[17]? = _; rw [Cut.regions_get]; rfl
  have t58 : (g 58).toNat = (stg g).toNat + 96 * (rowOf g - 32 * index) := by
    rw [h58, toNat_add_ofNat _ _ (by omega)]
  have ea : ∀ e i, e < 128 → i < 24 → (stg g + BitVec.ofNat 64 (24 * e) + BitVec.ofNat 64 i).toNat =
      (stg g).toNat + 24 * e + i := fun e i he hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
  intro e he
  by_cases hnew : 4 * (rowOf g - 32 * index) ≤ e ∧ e < 4 * (rowOf g - 32 * index) + 4
  · obtain ⟨c, rfl⟩ : ∃ c, e = 4 * (rowOf g - 32 * index) + c := ⟨e - 4 * (rowOf g - 32 * index), by omega⟩
    have hc : c < 4 := by omega
    simp only [show 4 * (rowOf g - 32 * index) + c < 4 * (rowOf g - 32 * index) + 4 by omega, ↓reduceIte]
    rw [stageVal_gap (by omega) hc (hgap _ h40r hr51)]
    refine esAt_of_limbs (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) fun m => ?_
    have hj : 3 * c + m.val < 12 := by omega
    have hb := word_at hm b17 (off := 8 * (3 * c + m.val)) (by omega) (hst _ hj)
    have hu := ProverAsm.Bus.X64.LayoutTables.usizeAt_of_bytes hb
    have hmem : (stG.getD (3 * c + m.val) 0, Fact.lim [RA.prd c, .lo c] m.val 0) ∈ F323 := by
      have := List.all_eq_true.mp st_facts (3 * c + m.val) (List.mem_range.mpr hj)
      rw [show (3 * c + m.val) / 3 = c by omega, show (3 * c + m.val) % 3 = m.val by omega] at this
      simpa using this
    have hv := child_word hF hmem
    have ev : (Sym.var (stG.getD (3 * c + m.val) 0)).eval (c323.envAt k g st.data) = g (stG.getD (3 * c + m.val) 0) := rfl
    rw [ev, hv, lwk_eq m.isLt, ProverAsm.Bus.X64.ProductsInto.limbW] at hu
    rw [show stg g + BitVec.ofNat 64 (24 * (4 * (rowOf g - 32 * index) + c)) + BitVec.ofNat 64 (8 * m.val) =
        g 58 + BitVec.ofNat 64 (8 * (3 * c + m.val)) by
      rw [h58, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        show 24 * (4 * (rowOf g - 32 * index) + c) + 8 * m.val = 96 * (rowOf g - 32 * index) + 8 * (3 * c + m.val) by
          omega]]
    simpa using hu
  · have hc : (e < 4 * (rowOf g - 32 * index) + 4 ↔ e < 4 * (rowOf g - 32 * index)) := by omega
    have := hstg e he
    simp only [hc]
    refine esAt_keep this fun i hi => hso _ ?_
    have hi' : i < 24 := by simpa using hi
    rintro ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [limR, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [ea e i he hi'] at h1 h2
    rcases hq with rfl | rfl
    · have eb : b = g 22 := (base_get (c := c323) rfl (by decide) hb).1
      rw [eb, t22] at h1 h2
      dsimp only at h1 h2
      omega
    · rw [b17, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [t58] at h1 h2
      dsimp only at h1 h2
      omega

end

/-! ## From the row's children -/

@[expose] public section

/-- `σRf` and `σN` keep the ghosts they do not name. -/
def keepRf : List Nat := (List.range 53) ++ [60, 61, 62, 63, 64, 66]
def keepN : List Nat := (List.range 40) ++ (List.range 58).drop 42 ++ [58, 59, 60, 61, 62, 63, 64, 65, 66]

theorem keepRf_ok : keepRf.all (fun j => σRf.lookup j == none) = true := by decide
theorem keepN_ok : keepN.all (fun j => σN.lookup j == none) = true := by decide

theorem gOf_keepL [Kraken.Labels] {σ : List (Nat × Sym)} {L : List Nat} (h : L.all (fun j => σ.lookup j == none) = true)
    {env : Env} {j : Nat} (hj : j ∈ L := by decide) : gOf σ env j = env.vars j :=
  gOf_keep (beq_iff_eq.mp (List.all_eq_true.mp h j hj))

/-- `RunsAt` reads the ghosts 42 and 43. -/
theorem RunsAt.congr {identity : List (Nat × Nat)} {m0 : MachineData} {g g' : Nat → BitVec 64} {p : Nat} {κ : Bool}
    (e42 : g' 42 = g 42) (e43 : g' 43 = g 43) (h : RunsAt identity m0 g p κ) : RunsAt identity m0 g' p κ := by
  unfold RunsAt at h ⊢; rwa [e42, e43]

theorem sub_one_eq_zero {x : BitVec 64} (h1 : 1 ≤ x.toNat) :
    CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 x (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (x.toNat = 1) := by
  rw [eq64, sub64]
  by_cases h : x.toNat = 1
  · simp only [h, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat h1, h]; rfl
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro he
    have := congrArg BitVec.toNat he
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat h1] at this
    simp at this; omega

end

public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

/-- The rows' buffer, loaded from the rows' `Vec` (region 12). -/
theorem valsP_load (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {A : Cut2} {loc : Nat} (hA : A.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) :
    (A.envAt k g d).load 12 8 8 = valsP m0 := by
  obtain ⟨⟨cap, -, h8, -⟩, -, hw, -⟩ := vals_facts hpre
  rw [load_inp hpre hS hB rfl (a := off (objA m0 3) 8)
    (by rw [base_of hA (by decide)]; exact congrArg (· + BitVec.ofNat 64 8) (hB.obj 3 (by decide)))
    (within_sub hw (by omega)) h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **From a row's children**: the next row, or the segment done. -/
theorem c323_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) c323
      (FoldP pairs rows identity values r identityPairs eq dst index S m0 (FB values r identity index m0 F323)) g st) :
    Eventually C.tr (fun st' => ∃ g',
      (rowOf g' = rowOf g + 1 ∧
        At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) fo
          (FoldP pairs rows identity values r identityPairs eq dst index S m0 (FB values r identity index m0 [])) g' st') ∨
      ((g' 40).toNat = rowOf g + 1 ∧
        At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) nx
          (FoldP pairs rows identity values r identityPairs eq dst index S m0
            (fun g d => NQ identity index m0 g ∧ WQ values r identity index g d)) g' st')) st := by
  have hP := hA.p
  obtain ⟨hB, tq, fa, hq, -⟩ := hP
  have hf := hA.fixed
  let env := c323.envAt k g st.data
  have hv : env.vars = g := rfl
  obtain ⟨h54, h40, h40r, hr51, h51, h53, hgap, hruns, h4, h65, h66, h55, h58, h56, h59, h57, -⟩ := hq
  have hsz := hpre.2.2.2.1
  have h33 := g33_le tq
  have hstk := TaskPre.stack hpre.1
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf hB.g22
  have hw : ∀ {Sy : SState} {σ : List (Nat × Sym)} {B : Cut2}, edgeOk2 σ c323 B 17 Sy limR = true →
      writesWithin Sy limR = true := fun h => writesWithin_of h
  have sB : ∀ j < 12, ∀ t < 8, findWrite 17 (8 * j + t) wB5.S1.mem = some (.var (stG.getD j 0), t) ∧
      findWrite 17 (8 * j + t) wB5.S2.mem = some (.var (stG.getD j 0), t) := fun j hj t ht => by
    have := List.all_eq_true.mp (List.all_eq_true.mp sB5 j (List.mem_range.mpr hj)) t (List.mem_range.mpr ht)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this
  have b17 : (c323.envAt k g st.data).regions[17]? = some (g 58, 96) := by
    show (c323.regions g)[17]? = _; rw [Cut.regions_get]; rfl
  have t58 : (g 58).toNat = (stg g).toNat + 96 * (rowOf g - 32 * index) := by
    rw [h58, toNat_add_ofNat _ _ (by omega)]
  have h53' : 1 ≤ (g 53).toNat := by omega
  refine At2.walkWr hp hA (wr_fo hpre hS hA rfl) (cuts := cuts) (jt := jumpTargets) wB5 ⟨rfl, trivial, trivial, trivial⟩ ?_
  have next_lt : (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 53) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = true →
      rowOf g + 1 < (g 51).toNat := fun this => by
    rw [sub_one_eq_zero h53'] at this
    simp at this; omega
  have e54 : (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 54)).toNat = 8 * (rowOf g + 1) := by
    rw [add64, BitVec.add_comm, toNat_add_ofNat _ _ (by omega), h54]; ring
  refine ⟨fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next row past the scalars: none
    have h4' : 8 * (rowOf g + 1) + 4 ≤ values.size := row_vals hpre tq (by have := next_lt hc.2.1; omega)
    have := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 54))
      (BitVec.ofNat 64 4)) (g 66) && !CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64
      (BitVec.ofNat 64 8) (g 54)) (BitVec.ofNat 64 4)) (g 66)) = true at this
    have ex : (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 54)) (BitVec.ofNat 64 4)).toNat =
        8 * (rowOf g + 1) + 4 := by
      rw [add64 _ (BitVec.ofNat 64 4), toNat_add_ofNat _ _ (by rw [e54]; omega), e54]
    rw [ult64, eq64, ex, h66] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at this
    exact absurd (BitVec.eq_of_toNat_eq (by rw [ex, h66]; omega)) this.2
  · -- the next row
    have hnext := next_lt hc.2.1
    have h4' : 8 * (rowOf g + 1) + 4 ≤ values.size := row_vals hpre tq (by omega)
    have hso : st'.pc = Host.addrOf (k + fo.i) := hpc
    let g' := gOf σRf env
    have kp : ∀ j ∈ keepRf, g' j = g j := fun j hj => gOf_keepL keepRf_ok hj
    obtain ⟨tq', fa'⟩ := tqfa_keep (σ := σRf) hv (by decide) tq fa
    have e54' : (g' 54).toNat = 8 * (rowOf g + 1) := e54
    have hrow : rowOf g' = rowOf g + 1 := by rw [rowOf, e54']; omega
    have e22 : g' 22 = g 22 := kp 22 (by decide)
    have es : stg g' = stg g := by rw [stg, stg, e22]
    have hP' := valsP_load (k := k) hpre (by omega) (A := c323) (loc := 712) rfl hB (d := st.data)
    have h22 : g' 22 = g' 17 - BitVec.ofNat 64 3784 := by rw [e22, kp 17 (by decide)]; exact hB.g22
    have hf' : Fixed m0 48 g' := hf.of_low fun j hj => kp j (by simp [keepRf]; omega)
    have hstg := stage_row hpre hS hA hm (hw eB5r) fun j hj t ht => (sB j hj t ht).1
    have hq' : FoR values r identity index m0 (rowOf g + 1) g' st'.data := by
      refine ⟨e54', by rw [kp 40 (by decide)]; exact h40, by rw [kp 40 (by decide)]; omega,
        by rw [kp 51 (by decide)]; exact hnext, by rw [kp 51 (by decide), kp 33 (by decide)]; exact h51, ?_,
        by rw [kp 40 (by decide), kp 51 (by decide)]; exact hgap,
        fun h => by
          rw [kp 51 (by decide), kp 48 (by decide)]
          rw [kp 51 (by decide), kp 33 (by decide)] at h
          exact RunsAt.congr (kp 42 (by decide)) (kp 43 (by decide)) (hruns h),
        h4', ?_, by rw [kp 66 (by decide)]; exact h66, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (BinOp.apply .sub .W64 (g 53) (BitVec.ofNat 64 1)).toNat = _
        rw [sub64, ProverAsm.Commit.X64.toNat_sub_ofNat h53', h53, kp 51 (by decide)]; omega
      · show env.load 12 8 8 = _; exact hP'
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 55) = _
        rw [add64, h55, ← BitVec.ofNat_add, show 192 + (192 * rowOf g + 96) = 192 * (rowOf g + 1) + 96 by omega]
      · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 96) (g 56)) (BitVec.ofNat 64 64) = _
        rw [sub64, add64, h56, h58, es, ← BitVec.add_assoc (BitVec.ofNat 64 96), BitVec.add_sub_cancel,
          BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
          show 96 * (rowOf g - 32 * index) + 96 = 96 * (rowOf g + 1 - 32 * index) by omega]
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (g 56) =
          BinOp.apply .sub .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 96) (g 56)) (BitVec.ofNat 64 64) +
            BitVec.ofNat 64 64
        rw [sub64, BitVec.sub_add_cancel]
      · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (env.load 12 8 8)
          (BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 55))) (BitVec.ofNat 64 96) = _
        rw [sub64, add64, add64, hP', h55, ← BitVec.ofNat_add,
          show 192 + (192 * rowOf g + 96) = 192 * (rowOf g + 1) + 96 by omega, BitVec.ofNat_add,
          ← BitVec.add_assoc, BitVec.add_sub_cancel]
      · show (if (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 54))
            (BitVec.ofNat 64 7)) (g 66)) = true then (Kraken.label! onesL).toBitVec
          else BinOp.apply .add .W64 (env.load 12 8 8) (BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 55))) = _
        have ex : (BinOp.apply .add .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 54)) (BitVec.ofNat 64 7)).toNat =
            8 * (rowOf g + 1) + 7 := by
          rw [add64 _ (BitVec.ofNat 64 7), toNat_add_ofNat _ _ (by rw [e54]; omega), e54]
        rw [ult64, ex, h66, rightA, add64, add64, hP', h55, ← BitVec.ofNat_add,
          show 192 + (192 * rowOf g + 96) = 192 * (rowOf g + 1) + 96 by omega]
        by_cases hr : 8 * (rowOf g + 1) + 8 ≤ values.size
        · simp only [show 8 * (rowOf g + 1) + 7 < values.size by omega, decide_true, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, hr]
        · simp only [show ¬(8 * (rowOf g + 1) + 7 < values.size) by omega, decide_false, Bool.not_false,
            ↓reduceIte, hr]
      · rw [es, show 4 * (rowOf g + 1 - 32 * index) = 4 * (rowOf g - 32 * index) + 4 by omega]; exact hstg
    refine .done _ ⟨g', .inl ⟨hrow, fstep hpre hS hA (fun h => h.1) (A := c323) (B := fo) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc eB5r (limB := limF) (limX := [(17, 0, 96)]) rfl
      (stage_lim hpre hS hf hB.g22 rfl (by decide) e22 b17 ⟨by rw [t58]; omega, by rw [t58]; omega⟩)
      (by decide) (by decide) (by decide) ksFo fo_kinds rfl (fo_new hpre hS rfl h22 hf' tq' (by rw [← hrow] at hq'; exact hq'))
      (fun hB' => fo_alias rfl hB' tq' fa' hq') (fun q hq => by cases hq)
      ⟨tq', fa', by unfold FoQ; rw [hrow]; exact hq', fun q hq => absurd hq List.not_mem_nil⟩⟩⟩
  · -- the segment done
    have hend : rowOf g + 1 = (g 51).toNat := by
      have := hc.1
      change (!CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (g 53) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = false
        at this
      rw [sub_one_eq_zero h53'] at this
      simp at this; omega
    have kp : ∀ j ∈ keepN, (gOf σN (c323.envAt k g st.data)) j = g j := fun j hj => gOf_keepL keepN_ok hj
    obtain ⟨tq', fa'⟩ := tqfa_keep (σ := σN) hv (by decide) tq fa
    have e22 : (gOf σN (c323.envAt k g st.data)) 22 = g 22 := kp 22 (by decide)
    have es : stg (gOf σN (c323.envAt k g st.data)) = stg g := by rw [stg, stg, e22]
    have e40 : (gOf σN (c323.envAt k g st.data)) 40 = g 51 := rfl
    have e41 : (gOf σN (c323.envAt k g st.data)) 41 = g 48 := rfl
    have hstg := stage_row hpre hS hA hm (hw eB5n) fun j hj t ht => (sB j hj t ht).2
    refine .done _ ⟨(gOf σN (c323.envAt k g st.data)), .inr ⟨by show (g 51).toNat = _; omega,
      fstep hpre hS hA (fun h => h.1) (A := c323) (B := nx) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc eB5n (limB := limF) (limX := [(17, 0, 96)]) rfl
      (stage_lim hpre hS hf hB.g22 rfl (by decide) e22 b17 ⟨by rw [t58]; omega, by rw [t58]; omega⟩)
      (by decide) (by decide) (by decide) (ksL 712) nx_kinds rfl
      (fun j b len hj hh => absurd (no_new (B := nx) rfl hj hh) id)
      (fun hB' => fold_alias rfl hB' tq'.2.2 fa'.g63 fa'.g64) (fun q hq => by cases hq)
      ⟨tq', fa', ⟨?_, ?_, ?_⟩, ?_⟩⟩⟩
    · rw [e40]; omega
    · rw [e40, kp 33 (by decide)]; exact h51
    · intro h
      rw [e40, kp 33 (by decide)] at h
      rw [e40, e41]
      exact RunsAt.congr (kp 42 (by decide)) (kp 43 (by decide)) (hruns h)
    · show StageAt _ (stg (gOf σN (c323.envAt k g st.data))) (4 * (((gOf σN (c323.envAt k g st.data)) 40).toNat - 32 * index)) _
      rw [es, e40, ← hend, show 4 * (rowOf g + 1 - 32 * index) = 4 * (rowOf g - 32 * index) + 4 by omega]
      exact hstg

end

end ProverAsm.Bus.X64.Fams
