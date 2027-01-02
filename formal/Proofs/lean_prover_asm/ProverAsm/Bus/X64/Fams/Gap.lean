module

public import ProverAsm.Bus.X64.Fams.Row

/-!
# `fold_and_message_scalar`'s task: from a segment

From a segment found (`sg_step`): a gap's first row to fold (`fo`; it has its scalars, `row_vals`, so
`slice_index_fail` is not reached), or an identity run's first element (`on`, `OQ`). From an
identity run's element (`on_step`): its next element, or the segment done (`nx`).

An identity run's element `e` of the stage (`OQ`): RAX `3072 index + 24 e` (ghost 49), RDX `96 ·` the
segment's end (50), the element's address `RBX + RAX` (52, region 17); the words compared modulo
`2 ^ 64`, their difference below it (`ofNat_eq_of_le`).
-/

namespace ProverAsm.Bus.X64.Fams

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.FoldWindow (gOf_keep gOf_lookup add_toNat Ahead esAt_keep)
open ProverAsm.Bus.X64.Coarsen (add64 sub64 eq64 ult64 and64)
open ProverAsm.Bus.X64.LayoutTables (esAt_of_limbs)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq)
open ProverAsm.Model.Gkr
open ProverX64V3Clmul.Bus.FoldAndMessageScalarClosure0

set_option Elab.async false

/-! ## Words -/

public section

/-- A shift left by a literal count. -/
theorem shl_lit (x : BitVec 64) (n : Nat) (hc : shiftCount .W64 (BitVec.ofNat 64 n) = n) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 n) = BitVec.ofNat 64 (2 ^ n * x.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  exact shl_ofNat x n

/-- A shift right by a literal count. -/
theorem shr_lit_toNat (x : BitVec 64) (n : Nat) (hc : shiftCount .W64 (BitVec.ofNat 64 n) = n) :
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 n)).toNat = x.toNat / 2 ^ n := by
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  show (x >>> n).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem ofNat_toNat_lt {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `3 x`, as the code computes it. -/
theorem t3_eval (x : BitVec 64) :
    BinOp.apply .add .W64 x (BinOp.apply .mul .W64 x 2#64) = BitVec.ofNat 64 (3 * x.toNat) := by
  rw [add64, mul2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) % 2 ^ 64 = 2 from rfl, Nat.add_mod_mod]
  rw [show x.toNat + x.toNat * 2 = 3 * x.toNat by ring]

/-- `96 x`, as the code computes it. -/
theorem t96_eval (x : BitVec 64) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 x 5#64) (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 x 5#64) 2#64) =
      BitVec.ofNat 64 (96 * x.toNat) := by
  rw [show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, shl_lit _ 5 (by decide), add64, mul2,
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1; ring

/-- Words equal modulo `2 ^ 64`, their difference below it, are equal. -/
theorem ofNat_eq_of_le {a b : Nat} (h : b ≤ a) (h2 : a - b < 2 ^ 64)
    (he : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have hm := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hm
  have hd : 2 ^ 64 ∣ a - b := (Nat.modEq_iff_dvd' h).mp hm.symm
  have := Nat.eq_zero_of_dvd_of_lt hd h2
  omega

end

/-! ## The stage's addresses -/

public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

omit [Host] in
/-- RBX plus an offset past `3072 index`: the stage's byte. -/
theorem stg_off {g : Nat → BitVec 64} (fa : FA identity index m0 g) {n : Nat} (h : 3072 * index ≤ n) :
    g 44 + BitVec.ofNat 64 n = stg g + BitVec.ofNat 64 (n - 3072 * index) := by
  rw [fa.g44, show n = (n - 3072 * index) + 3072 * index by omega, BitVec.ofNat_add, BitVec.add_comm
    (BitVec.ofNat 64 (n - 3072 * index)), ← BitVec.add_assoc, BitVec.sub_add_cancel,
    show n - 3072 * index + 3072 * index - 3072 * index = n - 3072 * index by omega]

/-- The task's bounds on rows: the rows' end within the stage and the scalars. -/
theorem row_bounds (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    {g : Nat → BitVec 64} (tq : TQ pairs rows index m0 g) :
    (g 33).toNat ≤ 32 * index + 32 ∧ 32 * index + 32 ≤ 2 * values.size + 32 ∧ 24 * values.size < 2 ^ 63 := by
  have h1 := hpre.2.2.1
  have h2 := hpre.2.2.2.1
  have h3 := pairs_le hpre
  exact ⟨g33_le tq, by omega, h2⟩

omit [Host] in
/-- `4 (x - 2 first)`, as the code computes it at `sg`. -/
theorem q4_toNat [Kraken.Labels] {env : Env} (h3 : (env.vars 3).toNat = index) (hi : 32 * index < 2 ^ 62)
    {x : Sym} (h1 : 32 * index ≤ (x.eval env).toNat) (h2 : (x.eval env).toNat ≤ 32 * index + 32) :
    ((q4 x).eval env).toNat = 4 * ((x.eval env).toNat - 32 * index) := by
  have hr : row0.eval env = BitVec.ofNat 64 (32 * index) := by
    apply BitVec.eq_of_toNat_eq
    rw [row0_toNat (env := env) h3 (by omega), ofNat_toNat_lt (by omega)]
  show (BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (x.eval env) (row0.eval env)) (BitVec.ofNat 64 2)).toNat = _
  rw [shl_lit _ 2 (by decide), sub64, hr, ProverAsm.Commit.X64.toNat_sub_ofNat h1, ofNat_toNat_lt (by omega)]
  omega

end

/-! ## From a segment -/

@[expose] public section

/-- The gap's rows, the smaller of the two counts (R14, RSI at `sg`'s rows' loop). -/
def mS : Sym := .ite (.cmp .ult .W64 leftS gapS) leftS gapS

/-- An identity run's element `e` of the stage (`on`): the segment `pos .. seg` (ghosts 40, 51) the
identity's, the runs read from `seg` on, RAX `3072 index + 24 e` (49), RDX `96 seg` (50), the
element's address (52); the stage written up to `e`. -/
def OQ (values : Array E) (r : E) (identity : List (Nat × Nat)) (index : Nat) (m0 : MachineData) (e : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  32 * index ≤ (g 40).toNat ∧ (g 40).toNat < (g 51).toNat ∧ (g 51).toNat ≤ (g 33).toNat ∧
    (∀ p, (g 40).toNat ≤ p → p < (g 51).toNat → Covered identity p) ∧
    ((g 51).toNat < (g 33).toNat → RunsAt identity m0 g (g 51).toNat ((g 48).getLsbD 0)) ∧
    4 * ((g 40).toNat - 32 * index) ≤ e ∧ e < 4 * ((g 51).toNat - 32 * index) ∧
    g 49 = BitVec.ofNat 64 (3072 * index + 24 * e) ∧ g 50 = BitVec.ofNat 64 (96 * (g 51).toNat) ∧
    g 52 = g 44 + g 49 ∧ StageAt d.dmem (stg g) e (stageVal values r identity index)

/-- The ghosts `σSf`, `σSo` keep. -/
def keepSf : List Nat := (List.range 53) ++ [60, 61, 62, 63, 64]
def keepSo : List Nat := (List.range 49) ++ [51] ++ (List.range 67).drop 53

theorem keepSf_ok : keepSf.all (fun j => σSf.lookup j == none) = true := by decide
theorem keepSo_ok : keepSo.all (fun j => σSo.lookup j == none) = true := by decide

/-- The ghosts `σOo` keeps. -/
def keepOo : List Nat := (List.range 49) ++ [50, 51] ++ (List.range 67).drop 53

theorem keepOo_ok : keepOo.all (fun j => σOo.lookup j == none) = true := by decide

end

public section
variable [Host] {rt : Runtime} {S pairs rows : Nat} {identity identityPairs : List (Nat × Nat)} {values : Array E} {r : E}
  {eq : SplitEq} {dst : BitVec 64} {index : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs pairs rows identity values r identityPairs eq dst index m0) m0)]

/-- The rows' count, loaded from the rows' `Vec` (region 12). -/
theorem size_load (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 48 ≤ S)
    {A : Cut2} {loc : Nat} (hA : A.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d) :
    (A.envAt k g d).load 12 16 8 = BitVec.ofNat 64 values.size := by
  obtain ⟨⟨cap, -, -, h16, -⟩, -, hw, -⟩ := vals_facts hpre
  rw [load_inp hpre hS hB rfl (rr := 12) (o := 16) (a := off (objA m0 3) 16)
    (by rw [base_of hA (by decide)]; exact congrArg (· + BitVec.ofNat 64 16) (hB.obj 3 (by decide)))
    (within_sub hw (by omega)) h16]
  simp

omit [Host] in
/-- The row's right half's address, as the code computes it: the identity row when the rows hold no
`8 row + 8`. -/
theorem rightS_eval [Kraken.Labels] {env : Env} {row : Nat} {o8 o192 n : Sym} (hsz : values.size < 2 ^ 60)
    (h8 : (o8.eval env).toNat = 8 * row) (hr : 8 * row + 4 ≤ values.size)
    (h192 : o192.eval env = BitVec.ofNat 64 (192 * row + 96)) (hn : n.eval env = BitVec.ofNat 64 values.size)
    (hp : env.load 12 8 8 = valsP m0) : (rightS o8 o192 n).eval env = rightA values m0 row := by
  show (if (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (o8.eval env) (BitVec.ofNat 64 7)) (n.eval env)) = true
    then (Kraken.label! onesL).toBitVec else BinOp.apply .add .W64 (env.load 12 8 8) (o192.eval env)) = _
  rw [ult64, add64, toNat_add_ofNat _ _ (by rw [h8]; omega), h8, hn, ofNat_toNat_lt (by omega), hp, h192, rightA]
  by_cases h : 8 * row + 8 ≤ values.size
  · simp only [show 8 * row + 7 < values.size by omega, decide_true, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, h, add64]
  · simp only [show ¬(8 * row + 7 < values.size) by omega, decide_false, Bool.not_false, ↓reduceIte, h]

/-- An identity element's region (17 of `on`): in the stage. -/
theorem on_new (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {g : Nat → BitVec 64} (hf : Fixed m0 48 g) (h22 : g 22 = g 17 - BitVec.ofNat 64 3784)
    (fa : FA identity index m0 g) {e : Nat} (he : e < 128)
    (h52 : g 52 = g 44 + BitVec.ofNat 64 (3072 * index + 24 * e)) :
    ∀ j b len, 17 ≤ j → (on.regions g)[j]? = some (b, len) →
      InK S inp (outs pairs rows identity values r identityPairs eq dst index m0) labRs m0 (ksOn.getD j .frm) b len ∧
        0 < len := by
  obtain ⟨ts, -⟩ := stg_toNat hpre hS hf h22
  have hst := TaskPre.stack hpre.1
  intro j b len hj h
  rw [Cut.regions_get] at h
  match j, hj, h with
  | 17, _, h =>
    cases h
    have e52 : (g 52).toNat = (stg g).toNat + 24 * e := by
      rw [h52, stg_off fa (by omega), show 3072 * index + 24 * e - 3072 * index = 24 * e by omega,
        toNat_add_ofNat _ _ (by omega)]
    exact ⟨inK_stk hpre.1 (by omega) le_rfl (by rw [e52]; omega) (by rw [e52]; omega) (by rw [e52]; omega), by decide⟩
  | j + 18, _, h => simp [on, mk, baseRs] at h

/-- `on`'s aliases: the fold's, the element's. -/
theorem on_alias {g : Nat → BitVec 64} {d : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d)
    (tq : TQ pairs rows index m0 g) (fa : FA identity index m0 g) (h52 : g 52 = g 44 + g 49) :
    ∀ q ∈ foldAl ++ [(Sym.bin .add .W64 (.var 44) (.var 49), 17, (0 : Int))],
      q.1.eval (on.envAt k g d) = (on.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact fold_alias (B := on) rfl hB tq.2.2 fa.g63 fa.g64 q hq
  simp only [List.mem_singleton] at hq
  subst hq
  have b17 : (on.envAt k g d).base 17 = g 52 := Env.base_eq (n := 24) (by show (on.regions g)[17]? = _; rfl)
  show BinOp.apply .add .W64 (g 44) (g 49) = _ + BitVec.ofInt 64 0
  rw [add64, b17, h52, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **One element written**: the stage one element further, the leaf's writes the local area's first
712 bytes and the element. -/
theorem stage_one (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0) (hS : 3840 ≤ S)
    {A : Cut2} {loc : Nat} (hAr : A.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {d d' : MachineData}
    (hf : Fixed m0 48 g) (h22 : g 22 = g 17 - BitVec.ofNat 64 3784) {e : Nat} (he : e < 128)
    (hb17 : (A.envAt k g d).regions[17]? = some (stg g + BitVec.ofNat 64 (24 * e), 24))
    (hso : SameOutside d.dmem d'.dmem (InLim (A.envAt k g d) [(7, 0, 712), (17, 0, 24)])) {val : Nat → E}
    (h : StageAt d.dmem (stg g) e val) (hx : EsAt d'.dmem (stg g + BitVec.ofNat 64 (24 * e)) [val e]) :
    StageAt d'.dmem (stg g) (e + 1) val := by
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf h22
  have hstk := TaskPre.stack hpre.1
  intro e' he'
  by_cases hn : e' = e
  · subst hn; simpa using hx
  · have hc : (e' < e + 1 ↔ e' < e) := by omega
    simp only [hc]
    refine esAt_keep (h e' he') fun i hi => hso _ ?_
    have hi' : i < 24 := by simpa using hi
    rintro ⟨q, hq, b, sz, hb, h1, h2⟩
    have ea : (stg g + BitVec.ofNat 64 (24 * e') + BitVec.ofNat 64 i).toNat = (stg g).toNat + 24 * e' + i := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]; omega
    rw [ea] at h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · have eb : b = g 22 := (base_get hAr (by decide) hb).1
      rw [eb, t22] at h1 h2
      dsimp only at h1 h2
      omega
    · rw [hb17, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [toNat_add_ofNat _ _ (by omega)] at h1 h2
      dsimp only at h1 h2
      omega

/-- `ONE` stored by an identity element's words (`oneW`). -/
theorem one_stored (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    {A : Cut2} {loc : Nat} (hAr : A.rs.take 17 = baseRs loc) {g : Nat → BitVec 64} {d d' : MachineData}
    (hB : Bs S (outs pairs rows identity values r identityPairs eq dst index m0) m0 g d)
    {Sy : SState} (hm : Match (A.envAt k g d) Sy d') {b : BitVec 64} (hnw : NoWrap b 24)
    (hb17 : (A.envAt k g d).regions[17]? = some (b, 24))
    (hw : ∀ j < 3, ∀ t < 8, findWrite 17 (8 * j + t) Sy.mem = some (oneW.getD j (.lit 0), t)) :
    EsAt d'.dmem b [1] := by
  have hb6 : (A.envAt k g d).base 6 + BitVec.ofNat 64 0 = (Kraken.label! oneL).toBitVec := by
    rw [base_of hAr (by decide), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hB.lab 3 (by decide)
  have h1 := one_at hpre hB
  refine esAt_of_limbs hnw fun m => ?_
  have hu := ProverAsm.Bus.X64.LayoutTables.usizeAt_of_bytes
    (word_at hm hb17 (off := 8 * m.val) (by omega) (hw m.val m.isLt))
  have ev : (oneW.getD m.val (.lit 0)).eval (A.envAt k g d) = lwk m.val 1 := by
    match m with
    | ⟨0, _⟩ => exact load_elem (o := 0) hb6 h1 (j := 0) (by decide)
    | ⟨1, _⟩ => exact load_elem (o := 0) hb6 h1 (j := 1) (by decide)
    | ⟨2, _⟩ => rfl
  rw [ev, lwk_eq m.isLt, ProverAsm.Bus.X64.ProductsInto.limbW] at hu
  simpa using hu

omit [Host] in
/-- The stage's element of an identity row: `ONE`. -/
theorem stageVal_one {values : Array E} {r : E} {identity : List (Nat × Nat)} {index e : Nat}
    (h : Covered identity (32 * index + e / 4)) : stageVal values r identity index e = 1 := by
  unfold stageVal rowOut
  rw [decide_eq_true h]
  simp only [LayerState.foldRowStaged, ↓reduceIte]
  have : e % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases (e % 4) <;> rfl

/-- **From a segment**: a gap's first row, or an identity run's first element. -/
theorem sg_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) sg
      (FoldP pairs rows identity values r identityPairs eq dst index S m0
        (fun g d => GQ identity index m0 g ∧ WQ values r identity index g d)) g st) :
    Eventually C.tr (fun st' => ∃ g',
      (rowOf g' = (g 40).toNat ∧
        At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) fo
          (FoldP pairs rows identity values r identityPairs eq dst index S m0 (FB values r identity index m0 [])) g' st') ∨
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) on
        (FoldP pairs rows identity values r identityPairs eq dst index S m0
          (OQ values r identity index m0 (4 * ((g 40).toNat - 32 * index)))) g' st') st := by
  obtain ⟨hB, tq, fa, ⟨h40, hlt, h51, hid, hruns⟩, hst⟩ := hA.p
  have hf := hA.fixed
  let env := sg.envAt k g st.data
  have hv : env.vars = g := rfl
  obtain ⟨h33, hidx, hsz⟩ := row_bounds hpre tq
  have h3 := g3_index hpre hf
  have q51 : ((q4 (.var 51)).eval env).toNat = 4 * ((g 51).toNat - 32 * index) :=
    q4_toNat h3 (by omega) (by show _ ≤ (g 51).toNat; omega) (by show (g 51).toNat ≤ _; omega)
  have q40 : ((q4 (.var 40)).eval env).toNat = 4 * ((g 40).toNat - 32 * index) :=
    q4_toNat h3 (by omega) (by show _ ≤ (g 40).toNat; omega) (by show (g 40).toNat ≤ _; omega)
  have eL : (leftS.eval env).toNat = (g 51).toNat - (g 40).toNat := by
    show (BinOp.apply .shr .W64 (BinOp.apply .sub .W64 ((q4 (.var 51)).eval env) ((q4 (.var 40)).eval env))
      (BitVec.ofNat 64 2)).toNat = _
    rw [shr_lit_toNat _ 2 (by decide), sub64, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, q51, q40]; omega), q51, q40]
    omega
  have eG : (gapS.eval env).toNat = (g 51).toNat - (g 40).toNat := by
    show (if (!CmpOp.apply .ult .W64 (g 51) (g 40)) = true then BinOp.apply .sub .W64 (g 51) (g 40)
      else BitVec.ofNat 64 0).toNat = _
    rw [ult64, sub64]
    simp only [show ¬((g 51).toNat < (g 40).toNat) by omega, decide_false, Bool.not_false, ↓reduceIte]
    exact BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)
  have eM : (mS.eval env).toNat = (g 51).toNat - (g 40).toNat := by
    show (if CmpOp.apply .ult .W64 (leftS.eval env) (gapS.eval env) = true then leftS.eval env else gapS.eval env).toNat = _
    rw [ite_ult_toNat, eL, eG, Nat.min_self]
  have h4 : 8 * (g 40).toNat + 4 ≤ values.size := row_vals hpre tq (by omega)
  have hsl := size_load (k := k) hpre (by omega) (A := sg) (loc := 712) rfl hB (d := st.data)
  have e54 : BinOp.apply .shl .W64 (g 40) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * (g 40).toNat) :=
    shl_lit _ 3 (by decide)
  have t54 : (BinOp.apply .shl .W64 (g 40) (BitVec.ofNat 64 3)).toNat = 8 * (g 40).toNat := by
    rw [e54, ofNat_toNat_lt (by omega)]
  have tX : (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 40) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 4)).toNat =
      8 * (g 40).toNat + 4 := by
    rw [add64, toNat_add_ofNat _ _ (by rw [t54]; omega), t54]
  refine At2.walkWr hp hA (wr_at hS hA.fixed hA.p.1) (cuts := cuts) (jt := jumpTargets) wSg ⟨trivial, trivial, trivial, rfl, trivial, trivial,
    trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the segment's end before its start: none
    have := hc.1
    change CmpOp.apply .ult .W64 ((q4 (.var 51)).eval env) ((q4 (.var 40)).eval env) = true at this
    rw [ult64, q51, q40] at this
    simp only [decide_eq_true_eq] at this
    omega
  · -- the segment past the stage: none
    have := hc.1
    change (!CmpOp.apply .ult .W64 ((q4 (.var 51)).eval env) (BitVec.ofNat 64 129)) = true at this
    rw [ult64, q51, ofNat_toNat_lt (by decide)] at this
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    omega
  · -- a gap of no row: none
    have := zero_cond (x := mS.eval env) hc.1
    have h0 := congrArg BitVec.toNat this
    rw [eM] at h0
    simp at h0
    omega
  · -- a gap's row past the scalars: none
    have := hc.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 40) (BitVec.ofNat 64 3))
      (BitVec.ofNat 64 4)) (env.load 12 16 8) && !CmpOp.apply .eq .W64 (BinOp.apply .add .W64
      (BinOp.apply .shl .W64 (g 40) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 4)) (env.load 12 16 8)) = true at this
    rw [hsl, ult64, eq64, tX, ofNat_toNat_lt (a := values.size) (by omega)] at this
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at this
    exact absurd (BitVec.eq_of_toNat_eq (by rw [tX, ofNat_toNat_lt (a := values.size) (by omega)]; omega)) this.2
  · -- a gap's first row
    have hid0 : idf (g 41) = false := by
      have := hc.2.2.1
      change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 41) (g 41)) (BitVec.ofNat 64 0) = true at this
      simp [idf, this]
    have hvp := valsP_load (k := k) hpre (by omega) (A := sg) (loc := 712) rfl hB (d := st.data)
    have e192 : BinOp.apply .add .W64 (BitVec.ofNat 64 96) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 40)
        (BinOp.apply .mul .W64 (g 40) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) =
        BitVec.ofNat 64 (192 * (g 40).toNat + 96) := by
      rw [show BitVec.ofNat 64 2 = 2#64 from rfl, t3_eval, shl_lit _ 6 (by decide),
        ofNat_toNat_lt (a := 3 * (g 40).toNat) (by omega), add64, ← BitVec.ofNat_add]
      congr 1; omega
    let g' := gOf σSf env
    have kp : ∀ j ∈ keepSf, g' j = g j := fun j hj => gOf_keepL keepSf_ok hj
    obtain ⟨tq', fa'⟩ := tqfa_keep (σ := σSf) hv (by decide) tq fa
    have e22 : g' 22 = g 22 := kp 22 (by decide)
    have es : stg g' = stg g := by rw [stg, stg, e22]
    have h22 : g' 22 = g' 17 - BitVec.ofNat 64 3784 := by rw [e22, kp 17 (by decide)]; exact hB.g22
    have hf' : Fixed m0 48 g' := hf.of_low fun j hj => kp j (by simp [keepSf]; omega)
    have e54' : (g' 54).toNat = 8 * (g 40).toNat := t54
    have hrow : rowOf g' = (g 40).toNat := by rw [rowOf, e54']; omega
    have hst' := wq_keep (k := k) hpre hS (A := sg) rfl hA.wf hf hB.g22 hm eSf rfl hst
    have hq' : FoR values r identity index m0 (g 40).toNat g' st'.data := by
      refine ⟨e54', by rw [kp 40 (by decide)]; exact h40, by rw [kp 40 (by decide)], by rw [kp 51 (by decide)]; exact hlt,
        by rw [kp 51 (by decide), kp 33 (by decide)]; exact h51, by rw [kp 51 (by decide)]; exact eM,
        fun p h1 h2 => by
          rw [kp 40 (by decide)] at h1; rw [kp 51 (by decide)] at h2
          rw [hid p h1 h2, hid0]; simp,
        fun h => by
          rw [kp 51 (by decide), kp 48 (by decide)]
          rw [kp 51 (by decide), kp 33 (by decide)] at h
          exact RunsAt.congr (kp 42 (by decide)) (kp 43 (by decide)) (hruns h),
        h4, hvp, by show (env.load 12 16 8).toNat = _; rw [hsl, ofNat_toNat_lt (by omega)], e192, ?_, ?_, ?_,
        rightS_eval (env := env) (by omega) t54 h4 e192 hsl hvp, ?_⟩
      · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 45) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 40)
          (BinOp.apply .mul .W64 (g 40) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 64) = _
        rw [show BitVec.ofNat 64 2 = 2#64 from rfl, t3_eval, shl_lit _ 5 (by decide),
          ofNat_toNat_lt (a := 3 * (g 40).toNat) (by omega), sub64, add64, fa.g45, BitVec.add_assoc,
          BitVec.add_comm (BitVec.ofNat 64 64), ← BitVec.add_assoc, BitVec.add_sub_cancel,
          show 2 ^ 5 * (3 * (g 40).toNat) = 96 * (g 40).toNat by ring, stg_off fa (by omega), es,
          show 96 * (g 40).toNat - 3072 * index = 96 * ((g 40).toNat - 32 * index) by omega]
      · show BinOp.apply .add .W64 (g 45) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 40)
          (BinOp.apply .mul .W64 (g 40) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 5)) =
          BinOp.apply .sub .W64 (BinOp.apply .add .W64 (g 45) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 40)
          (BinOp.apply .mul .W64 (g 40) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 64) +
            BitVec.ofNat 64 64
        rw [sub64, BitVec.sub_add_cancel]
      · show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (env.load 12 8 8) (BinOp.apply .add .W64 (BitVec.ofNat 64 96)
          (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (g 40) (BinOp.apply .mul .W64 (g 40) (BitVec.ofNat 64 2)))
          (BitVec.ofNat 64 6)))) (BitVec.ofNat 64 96) = _
        rw [e192, sub64, add64, hvp, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
      · exact hst'
    refine .done _ ⟨g', .inl ⟨hrow, fstep hpre hS hA (fun h => h.1) (A := sg) (B := fo) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc eSf (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) ksFo fo_kinds rfl (fo_new hpre hS rfl h22 hf' tq' hq')
      (fun hB' => fo_alias rfl hB' tq' fa' hq') (fun q hq => by cases hq)
      ⟨tq', fa', by unfold FoQ; rw [hrow]; exact hq', fun q hq => absurd hq List.not_mem_nil⟩⟩⟩
  · -- an empty identity segment: none
    have := hc.1
    change CmpOp.apply .eq .W64 ((q4 (.var 51)).eval env) ((q4 (.var 40)).eval env) = true at this
    rw [eq64, beq_iff_eq] at this
    have := congrArg BitVec.toNat this
    rw [q51, q40] at this
    omega
  · -- an identity run's first element
    have hid1 : idf (g 41) = true := by
      have := hc.2.1
      change CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 41) (g 41)) (BitVec.ofNat 64 0) = false at this
      simp [idf, this]
    let g' := gOf σSo env
    have kp : ∀ j ∈ keepSo, g' j = g j := fun j hj => gOf_keepL keepSo_ok hj
    obtain ⟨tq', fa'⟩ := tqfa_keep (σ := σSo) hv (by decide) tq fa
    have e22 : g' 22 = g 22 := kp 22 (by decide)
    have es : stg g' = stg g := by rw [stg, stg, e22]
    have h22 : g' 22 = g' 17 - BitVec.ofNat 64 3784 := by rw [e22, kp 17 (by decide)]; exact hB.g22
    have hf' : Fixed m0 48 g' := hf.of_low fun j hj => kp j (by simp [keepSo]; omega)
    have hst' := wq_keep (k := k) hpre hS (A := sg) rfl hA.wf hf hB.g22 hm eSo rfl hst
    have e49 : g' 49 = BitVec.ofNat 64 (3072 * index + 24 * (4 * ((g 40).toNat - 32 * index))) := by
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 40) 5#64)
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g 40) 5#64) 2#64) = _
      rw [t96_eval]; congr 1; omega
    have e52 : g' 52 = g' 44 + g' 49 := by
      show BinOp.apply .add .W64 (g 44) _ = g 44 + _
      exact add64 _ _
    have e50 : g' 50 = BitVec.ofNat 64 (96 * (g 51).toNat) := by
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (g 51) 5#64)
        (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (g 51) 5#64) 2#64) = _
      rw [t96_eval]
    have hr' : (g 51).toNat < (g 33).toNat → RunsAt identity m0 g' (g 51).toNat ((g 48).getLsbD 0) := fun h =>
      RunsAt.congr (kp 42 (by decide)) (kp 43 (by decide)) (hruns h)
    have hoq : OQ values r identity index m0 (4 * ((g 40).toNat - 32 * index)) g' st'.data :=
      ⟨h40, hlt, h51, fun p h1 h2 => (hid p h1 h2).mpr hid1, hr', le_rfl,
        by show 4 * ((g 40).toNat - 32 * index) < 4 * ((g 51).toNat - 32 * index); omega, e49, e50, e52, hst'⟩
    refine .done _ ⟨g', .inr (fstep hpre hS hA (fun h => h.1) (A := sg) (B := on) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc eSo (List.append_nil _).symm (fun _ ⟨_, hq, _⟩ => nomatch hq)
      (by decide) (by decide) (by decide) ksOn on_kinds rfl
      (on_new hpre hS hf' h22 fa' (e := 4 * ((g 40).toNat - 32 * index)) (by omega) (e52.trans (congrArg _ e49)))
      (fun hB' => on_alias hB' tq' fa' e52) (fun q hq => by cases hq) ⟨tq', fa', hoq⟩)⟩

/-- **From an identity element**: the next element, or the segment done. -/
theorem on_step (hp : Placed code k) (hpre : FamsPre rt S pairs rows identity values r identityPairs eq dst index inp m0)
    (hS : 3840 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    {e : Nat} (hA : At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) on
      (FoldP pairs rows identity values r identityPairs eq dst index S m0 (OQ values r identity index m0 e)) g st) :
    Eventually C.tr (fun st' => ∃ g',
      At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) on
        (FoldP pairs rows identity values r identityPairs eq dst index S m0 (OQ values r identity index m0 (e + 1))) g' st' ∨
      (4 * ((g' 40).toNat - 32 * index) = e + 1 ∧
        At2 k m0 48 (Out S m0) (Hw pairs rows identity values r identityPairs eq dst index m0) nx
          (FoldP pairs rows identity values r identityPairs eq dst index S m0
            (fun g d => NQ identity index m0 g ∧ WQ values r identity index g d)) g' st')) st := by
  obtain ⟨hB, tq, fa, ⟨h40, hlt, h51, hid, hruns, he1, he2, h49, h50, h52, hst⟩⟩ := hA.p
  have hf := hA.fixed
  let env := on.envAt k g st.data
  have hv : env.vars = g := rfl
  obtain ⟨h33, hidx, hsz⟩ := row_bounds hpre tq
  obtain ⟨ts, t22⟩ := stg_toNat hpre hS hf hB.g22
  have hstk := TaskPre.stack hpre.1
  have hx : g 52 = stg g + BitVec.ofNat 64 (24 * e) := by
    rw [h52, h49, stg_off fa (by omega), show 3072 * index + 24 * e - 3072 * index = 24 * e by omega]
  have b17 : (on.envAt k g st.data).regions[17]? = some (stg g + BitVec.ofNat 64 (24 * e), 24) := by
    rw [← hx]; rfl
  have he : e < 128 := by omega
  have sw : ∀ j < 3, ∀ t < 8, findWrite 17 (8 * j + t) wOn.S0.mem = some (oneW.getD j (.lit 0), t) :=
    fun j hj t ht => beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp sOn j (List.mem_range.mpr hj)) t
      (List.mem_range.mpr ht))
  -- the element written, the stage one further
  have stage : ∀ {st' : MachineState}, Match env wOn.S0 st'.data →
      StageAt st'.data.dmem (stg g) (e + 1) (stageVal values r identity index) := fun {st'} hm => by
    have hso := hm.sameOutside_within hA.wf (writesWithin_of eOo)
    refine stage_one hpre hS (A := on) rfl hf hB.g22 he b17 hso hst ?_
    rw [stageVal_one (hid _ (by omega) (by omega))]
    exact one_stored hpre (A := on) rfl hB hm (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) b17 sw
  have hX : ∀ {B : Cut2} {σ : List (Nat × Sym)} {st' : MachineState}, B.rs.take 17 = baseRs 712 →
      (7, 0, 3784) ∈ B.dirty → σ.lookup 22 = none → ∀ a, InLim env [(17, 0, 24)] a →
        Wr S (outs pairs rows identity values r identityPairs eq dst index m0) m0 a ∧
          InLim (B.envAt k (gOf σ env) st'.data) B.dirty a := fun {B σ st'} hBr hBd h22 =>
    stage_lim hpre hS hf hB.g22 hBr hBd (by rw [gOf_keep h22]; rfl) b17
      ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have e24 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 49) = BitVec.ofNat 64 (3072 * index + 24 * (e + 1)) := by
    rw [add64, h49, ← BitVec.ofNat_add, show 24 + (3072 * index + 24 * e) = 3072 * index + 24 * (e + 1) by ring]
  refine At2.walkWr hp hA (wr_at hS hf hB [(52, 24)] (by decide) fun p hp => by
    rw [List.mem_singleton.mp hp]
    refine wIn_kind (S := S) hpre.1 (by omega) (kd := .stk 48 3120) rfl (on_new hpre hS hf hB.g22 fa he ?_ 17 (g 52) 24 le_rfl rfl).1
    rw [h52, h49]) (cuts := cuts) (jt := jumpTargets) wOn ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the next element
    have hlt' : e + 1 < 4 * ((g 51).toNat - 32 * index) := by
      have := hc.1
      change (!CmpOp.apply .eq .W64 (g 50) (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 49))) = true at this
      rw [eq64, e24, h50] at this
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq] at this
      by_contra hn
      exact this (congrArg _ (by omega))
    let g' := gOf σOo env
    have kp : ∀ j ∈ keepOo, g' j = g j := fun j hj => gOf_keepL keepOo_ok hj
    obtain ⟨tq', fa'⟩ := tqfa_keep (σ := σOo) hv (by decide) tq fa
    have h22 : g' 22 = g' 17 - BitVec.ofNat 64 3784 := by rw [kp 22 (by decide), kp 17 (by decide)]; exact hB.g22
    have hf' : Fixed m0 48 g' := hf.of_low fun j hj => kp j (by simp [keepOo]; omega)
    have e49 : g' 49 = BitVec.ofNat 64 (3072 * index + 24 * (e + 1)) := e24
    have e52 : g' 52 = g' 44 + g' 49 := by
      show BinOp.apply .add .W64 (g 44) _ = g 44 + _
      exact add64 _ _
    have hoq : OQ values r identity index m0 (e + 1) g' st'.data :=
      ⟨h40, hlt, h51, hid, fun h => RunsAt.congr (kp 42 (by decide)) (kp 43 (by decide)) (hruns h),
        by show 4 * ((g 40).toNat - 32 * index) ≤ e + 1; omega, hlt', e49, h50, e52, stage hm⟩
    refine .done _ ⟨g', .inl (fstep hpre hS hA (fun h => h.1) (A := on) (B := on) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc eOo (limB := limF) (limX := [(17, 0, 24)]) rfl
      (hX rfl (by decide) rfl) (by decide) (by decide) (by decide) ksOn on_kinds rfl
      (on_new hpre hS hf' h22 fa' (e := e + 1) (by omega) (e52.trans (congrArg _ e49)))
      (fun hB' => on_alias hB' tq' fa' e52) (fun q hq => by cases hq) ⟨tq', fa', hoq⟩)⟩
  · -- the segment done
    have heq : e + 1 = 4 * ((g 51).toNat - 32 * index) := by
      have := hc.1
      change (!CmpOp.apply .eq .W64 (g 50) (BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 49))) = false at this
      rw [eq64, e24, h50] at this
      simp only [Bool.not_eq_eq_eq_not, Bool.not_false, beq_iff_eq] at this
      have := ofNat_eq_of_le (by omega) (by omega) this
      omega
    obtain ⟨tq', fa'⟩ := tqfa_keep (σ := σN) hv (by decide) tq fa
    have hnq : NQ identity index m0 (gOf σN env) ∧ WQ values r identity index (gOf σN env) st'.data := by
      refine ⟨⟨by show _ ≤ (g 51).toNat; omega, h51, fun h => ?_⟩, ?_⟩
      · exact RunsAt.congr (gOf_keepL keepN_ok (j := 42)) (gOf_keepL keepN_ok (j := 43)) (hruns h)
      · show StageAt _ (stg g) (4 * ((g 51).toNat - 32 * index)) _
        rw [← heq]; exact stage hm
    refine .done _ ⟨_, .inr ⟨by show 4 * ((g 51).toNat - 32 * index) = e + 1; omega,
      fstep hpre hS hA (fun h => h.1) (A := on) (B := nx) (locA := 712) (locB := 712)
      rfl rfl ⟨by decide, by decide⟩ rfl rfl hm hpc eOn (limB := limF) (limX := [(17, 0, 24)]) rfl
      (hX rfl (by decide) rfl) (by decide) (by decide) (by decide) (ksL 712) nx_kinds rfl
      (fun j b len hj hh => absurd (no_new (B := nx) rfl hj hh) id)
      (fun hB' => fold_alias rfl hB' tq'.2.2 fa'.g63 fa'.g64) (fun q hq => by cases hq) ⟨tq', fa', hnq⟩⟩⟩

end

end ProverAsm.Bus.X64.Fams
