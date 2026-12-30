module

public import ProverAsm.Layout.FillJob.Jump.RowStepsC
public import ProverAsm.Layout.FillJob.Block.Tables
public import ProverAsm.Layout.FillJob.Block.Op
public import ProverAsm.Bus.X64.Coarsen.Exit

/-!
# `JUMP`'s row loop: what the lookups' steps share

Each of a row's nine `g_at`s ends at the next one's cut: the load of `gpow[i]` (`cG`, `i` below `gpow`'s length), of
`TABLES.0[i]` (`cZ`, `i < 2^16`) or of both tables' words (`cT`); `TABLES` is built, so no leaf calls
`OnceLock::initialize` (`once_cond`); a leaf at a panic block stops. This module gives what such an edge asks beyond
its
walk and its checks:

- `ren`, `gOf_ren`, `keep_ren`, `done_ren`, `cells_ren`, `pend_ren`: the ghosts a leaf keeps or renames, as one
  `svIs` check states them (`Jump.Walks`);
- `alNew`, `aliases_lk`: the aliases of a lookup cut, its new regions' keys as the edge gives them;
- `gKey`, `zKey`, `tKey`, `lo16`, `hi16` and their values (`eval_key`, `eval_lo16`, `eval_hi16`, `hi16_cond`): the
  addresses the walks compute;
- `idx_lt`: a row's indices are below `2^32`;
- `tword_leaf`: a word of `TABLES`' tables; `gpow_loads`: `gpow` in the context;
- `to_G`, `to_Z`, `to_T`: a leaf at a lookup's load cut, given the ghosts kept and the index.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables
open ProverAsm.Contract.Layout.FillJobJump (code frameSize bufOff FrameAt)
open LeanVM.Parameters (K)

@[expose] public section

/-! ## The ghosts a leaf keeps -/

/-- The ghosts every lookup edge keeps: the start's, the frame's base, the row's, the row's address, the spill
table's base. -/
def lkKeep : List Nat := 17 :: keepG ++ rowG ++ [200, 26]

section
variable [Kraken.Labels]

theorem gOf_ren {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true) {env : Env}
    {x y : Nat} (hq : (x, y) ∈ R) : gOf σ env x = env.vars y :=
  gOf_svIs h (List.mem_map.mpr ⟨(x, y), hq, rfl⟩)

/-- **A renamed ghost** at a cut's environment. -/
theorem gOf_ren_at [Host] {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true) {c : Cut2}
    {kk : Nat}
    {g : Nat → BitVec 64} {d : MachineData} {x y : Nat} (hq : (x, y) ∈ R) : gOf σ (c.envAt kk g d) x = g y :=
  gOf_ren h hq

end

theorem svKeep_ren {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true) {l : List Nat}
    (hl : l.all (fun x => (x, x) ∈ R) = true) : svKeep σ l = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h (x, .var x)
    (List.mem_map.mpr ⟨(x, x), of_decide_eq_true (List.all_eq_true.mp hl x hx), rfl⟩)

/-- **The start's ghosts kept**, from the renames. -/
theorem keepOk_ren {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true)
    (hl : lkKeep.all (fun x => (x, x) ∈ R) = true) : keepOk σ = true :=
  svKeep_ren h (List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hl x (by
    simp only [lkKeep, List.cons_append, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with h | h
    · exact .inl h
    · exact .inr (.inl (.inl h))))

theorem rowG_ren {σ : List (Nat × Sym)} {R : List (Nat × Nat)} (h : svIs σ (ren R) = true)
    (hl : lkKeep.all (fun x => (x, x) ∈ R) = true) : svKeep σ rowG = true :=
  svKeep_ren h (List.all_eq_true.mpr fun x hx => List.all_eq_true.mp hl x (by
    simp only [lkKeep, List.cons_append, List.mem_cons, List.mem_append]
    exact .inr (.inl (.inr hx))))

section
variable {J : Job}

/-- **The lookups done, kept.** -/
theorem done_ren {j s : Nat} {g g' : Nat → BitVec 64} (hD : Done J j s g) {R : List (Nat × Nat)}
    (hR : ∀ x y, (x, y) ∈ R → g' x = g y) (hs : (List.range s).all (fun i => (slotG i, slotG i) ∈ R) = true) :
    Done J j s g' := fun i hi =>
  (hR _ _ (of_decide_eq_true (List.all_eq_true.mp hs i (List.mem_range.mpr hi)))).trans (hD i hi)

theorem pend_nil {j : Nat} {g : Nat → BitVec 64} : Pend J j [] g := fun _ h => absurd h List.not_mem_nil

theorem pend_one {j x i : Nat} {g : Nat → BitVec 64} (h : g x = BitVec.ofNat 64 (J.idx j i)) :
    Pend J j [(x, i)] g := fun p hp => by
  rw [List.mem_singleton] at hp
  subst hp
  exact h

/-- **One more lookup done.** -/
theorem done_succ {j s : Nat} {g : Nat → BitVec 64} (hD : Done J j s g) (hv : g (slotG s) = J.gw j s) :
    Done J j (s + 1) g := fun i hi => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
  · exact hD i h
  · exact hv

/-- **The cells read, kept.** -/
theorem cells_ren {j c c' : Nat} {g g' : Nat → BitVec 64} (hC : Cells J j c g) (hc : c' ≤ c)
    {R : List (Nat × Nat)} (hR : ∀ x y, (x, y) ∈ R → g' x = g y)
    (hs : ([228, 227, 201].take c').all (fun x => (x, x) ∈ R) = true) : Cells J j c' g' := by
  have hm := fun x (hx : x ∈ [228, 227, 201].take c') => hR x x (of_decide_eq_true (List.all_eq_true.mp hs x hx))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hm 228 (by rcases c' with _ | _ <;> simp_all)]; exact hC.1 (by omega)
  · rw [hm 227 (by rcases c' with _ | _ | _ <;> simp_all)]; exact hC.2.1 (by omega)
  · rw [hm 201 (by rcases c' with _ | _ | _ | _ <;> simp_all)]; exact hC.2.2 (by omega)

/-- **The indices still needed, renamed.** -/
theorem pend_ren {j : Nat} {L L' : List (Nat × Nat)} {g g' : Nat → BitVec 64} (hP : Pend J j L g)
    {R : List (Nat × Nat)} (hR : ∀ x y, (x, y) ∈ R → g' x = g y)
    (hs : L'.all (fun p => R.any fun q => q.1 == p.1 && L.contains (q.2, p.2)) = true) : Pend J j L' g' :=
  fun p hp => by
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp (List.all_eq_true.mp hs p hp)
    simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hq'
    obtain ⟨e1, e2⟩ := hq'
    rw [← e1, hR q.1 q.2 hq]
    exact hP (q.2, p.2) e2

end

/-! ## The aliases of a lookup cut -/

section
variable [Kraken.Labels]

theorem eval_subst {σ : List (Nat × Sym)} {envA envB : Env} (hB : ∀ x, envB.vars x = gOf σ envA x) :
    ∀ e : Sym, varsOnly e = true → e.eval envB = (subst σ e).eval envA
  | .var x, _ => hB x
  | .lit _, _ => rfl
  | .bin op w a b, h => by
    simp only [varsOnly, Bool.and_eq_true] at h
    simp only [Sym.eval, subst, eval_subst hB a h.1, eval_subst hB b h.2]
  | .un op w a, h => by
    simp only [varsOnly] at h
    simp only [Sym.eval, subst, eval_subst hB a h]
  | .reg _, h | .ptr _ _, h | .label _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h
  | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [varsOnly] at h

/-- **A new region's alias** at `B`, from `alNew`. -/
theorem alias_newOf [Host] {σ : List (Nat × Sym)} {B : Cut2} (h : alNew σ B = true) {kk : Nat} {envA : Env}
    {d : MachineData} {q : Sym × Nat × Int} (hq : q ∈ B.aliases) (h13 : 13 ≤ q.2.1) :
    q.1.eval (B.envAt kk (gOf σ envA) d) = (B.envAt kk (gOf σ envA) d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hq' := List.all_eq_true.mp h q hq
  simp only [show decide (q.2.1 < 13) = false from decide_eq_false (by omega), Bool.false_or, Bool.and_eq_true,
    beq_iff_eq] at hq'
  obtain ⟨⟨ho, hv⟩, hm⟩ := hq'
  cases hr : B.rs[q.2.1]? with
  | none => rw [hr] at hm; cases hm
  | some p =>
    rw [hr] at hm
    have hm' : sv σ p.1 = subst σ q.1 := beq_iff_eq.mp hm
    rw [base_envAt hr, ho, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      eval_subst (fun _ => rfl) q.1 hv]
    show _ = (sv σ p.1).eval envA
    rw [hm']

end

/-- A cut of the row loop past its head: `JUMP`'s shape, the spill table its region 9, the row
11, the row loop's bounds, the row's address an alias of region 11. -/
structure LoopCut (c : Cut2) : Prop where
  cut : RowCut c
  r9 : c.rs[9]? = some (26, 16)
  r11 : c.rs[11]? = some (33, 24)
  bounds : c.bounds = rowBounds
  al : c.S.aliases.lookup (.var 200) = some (11, 0)
  als : ∀ q ∈ c.aliases, q = (.var 200, 11, 0) ∨ 13 ≤ q.2.1

section
variable [Host] {k : Nat} {J : Job}

/-- **A lookup cut's aliases**: the row's address kept, the new regions' keys the edge's. -/
theorem aliases_lk {A B : Cut2} (hcA : LoopCut A) (hcB : LoopCut B) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 A P g st) {σ : List (Nat × Sym)}
    (hal : alNew σ B = true) (h33 : gOf σ (A.envAt k g st.data) 33 = g 33)
    (h200 : gOf σ (A.envAt k g st.data) 200 = g 200) {d : MachineData} :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) d) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rcases hcB.als q hq with rfl | h13
  · exact alias_keep hA hcA.al hcA.r11 hcB.r11 h33
      (by rw [eval_var_envAt, eval_var_envAt, h200])
  · exact alias_newOf hal hq h13

end

/-! ## The walks' addresses -/

section
variable [Kraken.Labels] {env : Env}

theorem eval_redS {lo hi : Sym} {a b : BitVec 64} (ha : lo.eval env = a) (hb : hi.eval env = b) :
    (redS lo hi).eval env = reduceTail a b := by
  have hs : (sS hi).eval env = b ^^^ b >>> 60 ^^^ b >>> 61 := by
    simp only [sS, Sym.eval, hb, BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq]
    show b >>> 60 ^^^ b >>> 61 ^^^ b = _
    ac_rfl
  simp only [redS, Sym.eval, ha, hs, BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.setWidth_eq,
    reduceTail]
  generalize b ^^^ b >>> 60 ^^^ b >>> 61 = x
  show x + x ^^^ a ^^^ (x <<< 4 ^^^ x * 8#64) ^^^ x = _
  have h1 : x + x = x <<< 1 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 1 = 2#64 by decide, BitVec.mul_two]
  have h3 : x * 8#64 = x <<< 3 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = 8#64 by decide]
  rw [h1, h3]
  ac_rfl

theorem eval_key {r o : Nat} {b : BitVec 64} {ix : Sym} {n : Nat} (hb : env.load r o 8 = b)
    (hx : ix.eval env = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 (.load r o 8) (.bin .mul .W64 ix (.lit 8))).eval env = b + BitVec.ofNat 64 (8 * n) := by
  simp only [Sym.eval, hb, hx, BinOp.apply, ext, low, Width.bits, BitVec.setWidth_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod]
  rw [Nat.mul_comm, show (8 : Nat) % 2 ^ 64 = 8 from rfl]

theorem eval_lo16 {ix : Sym} {n : Nat} (hx : ix.eval env = BitVec.ofNat 64 n) :
    (lo16 ix).eval env = BitVec.ofNat 64 (n % 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [lo16, Sym.eval, hx, UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd n (by decide : 2 ^ 16 ∣ 2 ^ 64), Nat.mod_eq_of_lt (a := n % 2 ^ 16) (by omega)]

theorem eval_hi16 {ix : Sym} {n : Nat} (hx : ix.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    (hi16 ix).eval env = BitVec.ofNat 64 (n / 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [hi16, Sym.eval, hx, BinOp.apply, UnOp.apply, ext, low, shiftCount, shiftMask, Width.bits,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show BitVec.ushiftRight (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 n))))
      (16 % 2 ^ 64 % 2 ^ 8 &&& 31) = BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
          (BitVec.ofNat 64 n))) >>> 16
    from rfl, BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hn]

theorem eval_hi16L {ix : Sym} {n : Nat} (hx : ix.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 32) :
    (hi16L ix).eval env = BitVec.ofNat 64 (n / 2 ^ 16) := by
  apply BitVec.eq_of_toNat_eq
  simp only [hi16L, Sym.eval, hx, BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show BitVec.ushiftRight (BitVec.setWidth 32 (BitVec.ofNat 64 n)) (16 % 2 ^ 64 % 2 ^ 8 &&& 31) =
      BitVec.setWidth 32 (BitVec.ofNat 64 n) >>> 16 from rfl, BitVec.toNat_ushiftRight]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn]

/-- **The test `i / 2^16 = 0`**, `hi` the value `i / 2^16` of a `u32`. -/
theorem hi16_cond {hi : Sym} {n : Nat} (hh : hi.eval env = BitVec.ofNat 64 (n / 2 ^ 16)) (hn : n < 2 ^ 32) :
    (SBool.cmp .eq .W32 hi (.lit 0)).eval env = decide (n < 2 ^ 16) := by
  simp only [SBool.eval, Sym.eval, hh]
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : n < 2 ^ 16
  · simp only [h, decide_true, Nat.div_eq_of_lt h]
    decide
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro e
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (a := n / 2 ^ 16) (by omega), Nat.mod_eq_of_lt (a := n / 2 ^ 16) (by omega)] at this
    omega

end

/-! ## A row's indices -/

section
variable [Kraken.Labels] {J : Job}

/-- **A row's indices are below `2^32`**: the row's fields and its `Jump`'s offsets are `u32`s. -/
theorem idx_lt {j : Nat} {g : Nat → BitVec 64} {m : MachineData} (h : RowIn J j g m) (i : Nat) :
    J.idx j i < 2 ^ 32 := by
  have hrow : JrowAt J.m0.dmem (g 33) (J.r j) := h.1.2.2.2.2.2.2.1
  obtain ⟨-, -, hprog, -, hOp⟩ := h
  rw [hprog] at hOp
  obtain ⟨-, -, -, h2, h3, h4⟩ := hOp
  obtain ⟨h0, h1, h5, h6, h7, h8⟩ := hrow
  match i with
  | 0 => exact u32_lt h0
  | 1 => exact u32_lt h1
  | 2 => exact u32_lt h2
  | 3 => exact u32_lt h3
  | 4 => exact u32_lt h4
  | 5 => exact u32_lt h5
  | 6 => exact u32_lt h6
  | 7 => exact u32_lt h7
  | _ + 8 => exact u32_lt h8

end


/-! ## `TABLES`' words -/

section
variable [Host] {k : Nat} {J : Job}

/-- **A word of `TABLES`' table `kk`**, at a cut and after its leaf: the buffer as region 5's word `24 kk + 8` loads
it at the
cut; word `n`'s 8 bytes at the leaf's state, mapped, not wrapping, bytes of `TABLES`' buffers, `g^(2^(16 kk) n)`. -/
theorem tword_leaf (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st) (hC : Common J g st.data)
    {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data) (hw : shape.frameOk true Sy = true) {kk : Nat}
    (hk : kk < 2) {n : Nat} (hn : n < 2 ^ 16) :
    ∃ buf : BitVec 64, (c.envAt k g st.data).load 5 (24 * kk + 8) 8 = buf ∧
      Mapped st'.data.dmem (buf + BitVec.ofNat 64 (8 * n)) 8 ∧ NoWrap (buf + BitVec.ofNat 64 (8 * n)) 8 ∧
      (∀ i < 8, InRegions J.tb (buf + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 i)) ∧
      ∀ u < 8, st'.data.dmem.get? (buf + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 u) =
        some (Sym.byteOf (kWord (LeanVM.Parameters.g ^ (2 ^ (16 * kk) * n))) u) := by
  have hcom' := com_leaf hJ.pre hc hA hC.com hm hw
  obtain ⟨buf, hu, hmap, hnw, hby, -, hin⟩ := tables_buf hJ.pre hJ.s8 hcom'.2.1 hk
  have hu0 := t56_usize hJ.pre hJ.s8 hcom' hC.com (by omega) hu
  have e : ∀ i, buf + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 i = buf + BitVec.ofNat 64 (8 * n + i) := fun i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine ⟨buf, tables_load hc (hC.2.2 22 (by decide)) hu0 rfl, fun i hi => ?_, sub_noWrap hnw (by omega) (by omega),
    fun i hi => ?_, fun u hu => ?_⟩
  · rw [e]; exact hmap _ (by omega)
  · rw [e]; exact hin _ (by omega)
  · have := hby n hn u (by rw [length_wordBytes8]; exact hu)
    rw [show off buf (8 * n) = buf + BitVec.ofNat 64 (8 * n) from rfl] at this
    rw [this]
    exact congrArg some (toBytes_getElem _ (by rw [length_toBytes]; exact hu))

end

/-! ## A leaf at a lookup's load cut -/

/-- A lookup's load cut of one word: region 13. -/
structure ZCut (B : Cut2) : Prop extends LoopCut B where
  len : B.rs.length = 14
  r13 : B.rs[13]? = some (35, 8)

/-- A lookup's two tables' load cut: regions 13 and 14 their words. -/
structure TCut (B : Cut2) : Prop extends LoopCut B where
  len : B.rs.length = 15
  r13 : B.rs[13]? = some (35, 8)
  r14 : B.rs[14]? = some (36, 8)

section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
/-- **`g_at` past `gpow`, as a word**: `g^i`. -/
theorem gw_pow {j i : Nat} (hle : J.a.gpow.size ≤ J.idx j i) :
    J.gw j i = kWord (LeanVM.Parameters.g ^ J.idx j i) := by
  rw [Job.gw, gAt_of_le (jctx J.a) hle]

/-- **A leaf at a lookup's `TABLES.0` load cut** (the index `ix` past `gpow` and below `2^16`), given
the ghosts it keeps (`R`, with `lkKeep`) and the lookups done, cells read and indices needed after it. -/
theorem to_Z (hJ : Start J) {A : Cut2} (hcA : LoopCut A) {i : Nat} (hcB : ZCut (lkCut i .Z))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (lkCut i .Z).i))
    (hok : edgeOk2 (mkσ edgeCap [] A (lkCut i .Z) S) A (lkCut i .Z) 13 S dirtyAll = true) {R : List (Nat × Nat)}
    (hR : svIs (mkσ edgeCap [] A (lkCut i .Z) S) (ren R) = true) {X : List (Nat × Sym)}
    (hX : svIs (mkσ edgeCap [] A (lkCut i .Z) S) X = true) {ix : Sym} (h35 : (35, zKey ix) ∈ X)
    (hal : alNew (mkσ edgeCap [] A (lkCut i .Z) S) (lkCut i .Z) = true) (hwb : shape.frameOk true S = true)
    (hkR : lkKeep.all (fun x => (x, x) ∈ R) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hix : ix.eval (A.envAt k g st.data) = BitVec.ofNat 64 (J.idx j i))
    (hle : J.a.gpow.size ≤ J.idx j i) (h16 : J.idx j i < 2 ^ 16)
    (hD : Done J j i (gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data)))
    (hCl : Cells J j (if i < 5 then 1 else 3) (gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data)))
    (hPd : Pend J j (pendOf i .Z) (gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data))) :
    At2 k J.m0 8 J.Out H0 (lkCut i .Z) (LkAt J i .Z) (gOf (mkσ edgeCap [] A (lkCut i .Z) S)
        (A.envAt k g st.data)) st' := by
  have ek : ∀ x ∈ lkKeep, gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data) x = g x := fun x hx =>
    gOf_ren_at hR (of_decide_eq_true (List.all_eq_true.mp hkR x hx))
  have hkp := keepOk_ren hR hkR
  have hC := hRI.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  obtain ⟨buf, hl, hmp, hnw', hin, hbytes⟩ := tword_leaf hJ hcA.cut hA hC hm hwb (kk := 0) (by decide) h16
  have e35 : gOf (mkσ edgeCap [] A (lkCut i .Z) S) (A.envAt k g st.data) 35 = buf + BitVec.ofNat 64 (8 * J.idx j i) :=
    (gOf_svIs hX h35).trans (eval_key hl hix)
  refine row_next hcA.cut hcB.cut hA hm hpc hok hkp ?_ (aliases_lk hcA hcB.toLoopCut hA hal
    (ek 33 (by decide)) (ek 200 (by decide))) (bounds_row hA hcA.bounds hcB.bounds hcA.cut.r0 hcB.cut.r0 hcA.r9 hcB.r9
    (ek 27 (by decide)) (ek 17 (by decide)) (ek 26 (by decide))) ?_
  · refine fresh_bytesN hJ.pre hJ.s8 hcB.cut (by decide) ((ek 17 (by decide)).trans h17) fun r hr b n hb => ?_
    obtain rfl : r = 13 := by
      have := regions_lt (B := (lkCut i .Z).toCut) hb
      rw [show (lkCut i .Z).toCut.rs.length = 14 from hcB.len] at this
      omega
    rw [Cut.regions_get, hcB.r13, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [e35]
    exact ⟨by decide, hnw', hmp, fun u hu => .inr (hin u hu)⟩
  · refine ⟨j, rowIn_leaf hJ hcA.cut hA hm hwb hkp (rowG_ren hR hkR) hRI, hD, hCl, hPd, fun u hu => ?_⟩
    rw [e35, hbytes u hu, gw_pow hle]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul]

/-- **A leaf at a lookup's two tables' load cut** (the index `ix` past `gpow`). -/
theorem to_T (hJ : Start J) {A : Cut2} (hcA : LoopCut A) {i : Nat} (hcB : TCut (lkCut i .T))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (lkCut i .T).i))
    (hok : edgeOk2 (mkσ edgeCap [] A (lkCut i .T) S) A (lkCut i .T) 13 S dirtyAll = true) {R : List (Nat × Nat)}
    (hR : svIs (mkσ edgeCap [] A (lkCut i .T) S) (ren R) = true) {X : List (Nat × Sym)}
    (hX : svIs (mkσ edgeCap [] A (lkCut i .T) S) X = true) {ix hi : Sym} (h35 : (35, zKey (lo16 ix)) ∈ X)
    (h36 : (36, tKey hi) ∈ X)
    (hal : alNew (mkσ edgeCap [] A (lkCut i .T) S) (lkCut i .T) = true) (hwb : shape.frameOk true S = true)
    (hkR : lkKeep.all (fun x => (x, x) ∈ R) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hix : ix.eval (A.envAt k g st.data) = BitVec.ofNat 64 (J.idx j i))
    (hhi : hi.eval (A.envAt k g st.data) = BitVec.ofNat 64 (J.idx j i / 2 ^ 16)) (hle : J.a.gpow.size ≤ J.idx j i)
    (hD : Done J j i (gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data)))
    (hCl : Cells J j (if i < 5 then 1 else 3) (gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data)))
    (hPd : Pend J j (pendOf i .T) (gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data))) :
    At2 k J.m0 8 J.Out H0 (lkCut i .T) (LkAt J i .T) (gOf (mkσ edgeCap [] A (lkCut i .T) S)
        (A.envAt k g st.data)) st' := by
  have ek : ∀ x ∈ lkKeep, gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data) x = g x := fun x hx =>
    gOf_ren_at hR (of_decide_eq_true (List.all_eq_true.mp hkR x hx))
  have hkp := keepOk_ren hR hkR
  have hC := hRI.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have h32 := idx_lt hRI i
  have hlo : J.idx j i % 2 ^ 16 < 2 ^ 16 := Nat.mod_lt _ (by decide)
  have hhi' : J.idx j i / 2 ^ 16 < 2 ^ 16 := by omega
  obtain ⟨b0, hl0, hmp0, hnw0, hin0, hbytes0⟩ := tword_leaf hJ hcA.cut hA hC hm hwb (kk := 0) (by decide) hlo
  obtain ⟨b1, hl1, hmp1, hnw1, hin1, hbytes1⟩ := tword_leaf hJ hcA.cut hA hC hm hwb (kk := 1) (by decide) hhi'
  have e35 : gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data) 35 = b0 + BitVec.ofNat 64 (8 *
      (J.idx j i % 2 ^ 16)) :=
    (gOf_svIs hX h35).trans (eval_key hl0 (eval_lo16 hix))
  have e36 : gOf (mkσ edgeCap [] A (lkCut i .T) S) (A.envAt k g st.data) 36 = b1 + BitVec.ofNat 64 (8 *
      (J.idx j i / 2 ^ 16)) :=
    (gOf_svIs hX h36).trans (eval_key hl1 hhi)
  refine row_next hcA.cut hcB.cut hA hm hpc hok hkp ?_ (aliases_lk hcA hcB.toLoopCut hA hal
    (ek 33 (by decide)) (ek 200 (by decide))) (bounds_row hA hcA.bounds hcB.bounds hcA.cut.r0 hcB.cut.r0 hcA.r9 hcB.r9
    (ek 27 (by decide)) (ek 17 (by decide)) (ek 26 (by decide))) ?_
  · refine fresh_bytesN hJ.pre hJ.s8 hcB.cut (by decide) ((ek 17 (by decide)).trans h17) fun r hr b n hb => ?_
    have hr : r = 13 ∨ r = 14 := by
      have := regions_lt (B := (lkCut i .T).toCut) hb
      rw [show (lkCut i .T).toCut.rs.length = 15 from hcB.len] at this
      omega
    rcases hr with rfl | rfl
    · rw [Cut.regions_get, hcB.r13, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [e35]
      exact ⟨by decide, hnw0, hmp0, fun u hu => .inr (hin0 u hu)⟩
    · rw [Cut.regions_get, hcB.r14, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [e36]
      exact ⟨by decide, hnw1, hmp1, fun u hu => .inr (hin1 u hu)⟩
  · refine ⟨j, rowIn_leaf hJ hcA.cut hA hm hwb hkp (rowG_ren hR hkR) hRI, hD, hCl, hPd, _, _,
      fun u hu => by rw [e35, hbytes0 u hu], fun u hu => by rw [e36, hbytes1 u hu], ?_⟩
    rw [gw_pow hle, kWord_gPow_split (J.idx j i)]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.mul_one]

/-- **A leaf at a lookup's `gpow` load cut** (the index `ix` below `gpow`'s length, `gpow`'s buffer `gb`). -/
theorem to_G (hJ : Start J) {A : Cut2} (hcA : LoopCut A) {i : Nat} (hcB : ZCut (lkCut i .G))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 A P g st) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (lkCut i .G).i))
    (hok : edgeOk2 (mkσ edgeCap [] A (lkCut i .G) S) A (lkCut i .G) 13 S dirtyAll = true) {R : List (Nat × Nat)}
    (hR : svIs (mkσ edgeCap [] A (lkCut i .G) S) (ren R) = true) {X : List (Nat × Sym)}
    (hX : svIs (mkσ edgeCap [] A (lkCut i .G) S) X = true) {ix : Sym} (h35 : (35, gKey ix) ∈ X)
    (hal : alNew (mkσ edgeCap [] A (lkCut i .G) S) (lkCut i .G) = true) (hwb : shape.frameOk true S = true)
    (hkR : lkKeep.all (fun x => (x, x) ∈ R) = true) {j : Nat} (hRI : RowIn J j g st.data)
    (hix : ix.eval (A.envAt k g st.data) = BitVec.ofNat 64 (J.idx j i)) (hlt : J.idx j i < J.a.gpow.size)
    {gb : BitVec 64} (hgb : (A.envAt k g st.data).load 7 40 8 = gb) (hks : KsAt J.m0.dmem gb J.a.gpow.toList)
    (hksR : ∀ u < 8 * J.a.gpow.size, J.a.reads (gb + BitVec.ofNat 64 u))
    (hD : Done J j i (gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data)))
    (hCl : Cells J j (if i < 5 then 1 else 3) (gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data)))
    (hPd : Pend J j (pendOf i .G) (gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data)))
    (h100 : i ≠ 4 ∧ i < 8 → gOf (mkσ edgeCap [] A (lkCut i .G) S)
        (A.envAt k g st.data) 100 = BitVec.ofNat 64 J.a.gpow.size) :
    At2 k J.m0 8 J.Out H0 (lkCut i .G) (LkAt J i .G) (gOf (mkσ edgeCap [] A (lkCut i .G) S)
        (A.envAt k g st.data)) st' := by
  have ek : ∀ x ∈ lkKeep, gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data) x = g x := fun x hx =>
    gOf_ren_at hR (of_decide_eq_true (List.all_eq_true.mp hkR x hx))
  have hkp := keepOk_ren hR hkR
  have hC := hRI.1.1
  have h17 : g 17 = Fragment.fragBase J.m0 := Fragment.base17 hA
  have e35 : gOf (mkσ edgeCap [] A (lkCut i .G) S) (A.envAt k g st.data) 35 = gb + BitVec.ofNat 64 (8 * J.idx j i) :=
    (gOf_svIs hX h35).trans (eval_key hgb hix)
  have hsz : 8 * J.a.gpow.toList.length = 8 * J.a.gpow.size := by simp
  have hgnw : NoWrap gb (8 * J.a.gpow.size) := by have := hks.1; rwa [hsz] at this
  have hnw : NoWrap (gb + BitVec.ofNat 64 (8 * J.idx j i)) 8 := sub_noWrap hgnw (by decide) (by omega)
  have e : ∀ u, gb + BitVec.ofNat 64 (8 * J.idx j i) + BitVec.ofNat 64 u = gb + BitVec.ofNat 64 (8 * J.idx j i + u) :=
    fun u => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hrd : ∀ u < 8, Rd J (gb + BitVec.ofNat 64 (8 * J.idx j i) + BitVec.ofNat 64 u) := fun u hu =>
    .inr (by rw [e]; exact hksR _ (by omega))
  have hk' : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  refine row_next hcA.cut hcB.cut hA hm hpc hok hkp
    (fresh13 hJ hcB.cut hcB.len hcB.r13 hk' ((ek 17 (by decide)).trans h17) (by rw [e35]; exact hnw)
        (by rw [e35]; exact hrd))
    (aliases_lk hcA hcB.toLoopCut hA hal (ek 33 (by decide)) (ek 200 (by decide)))
    (bounds_row hA hcA.bounds hcB.bounds hcA.cut.r0 hcB.cut.r0 hcA.r9 hcB.r9 (ek 27 (by decide)) (ek 17 (by decide))
      (ek 26 (by decide))) ?_
  refine ⟨j, rowIn_leaf hJ hcA.cut hA hm hwb hkp (rowG_ren hR hkR) hRI, hD, hCl, hPd,
    ld_leaf hJ hcA.cut hA hC hm hwb e35 hrd fun u hu => ?_, h100⟩
  have hw := gpow_word hks hlt u (by rw [length_wordBytes8]; exact hu)
  rw [show off gb (8 * J.idx j i) = gb + BitVec.ofNat 64 (8 * J.idx j i) from rfl] at hw
  rw [hw, Job.gw, gAt_of_lt (jctx J.a) hlt]
  exact congrArg some (toBytes_getElem _ (by rw [length_toBytes]; exact hu))

end

section
variable [Host] {k : Nat} {J : Job}

/-- **`RowIn` with other ghosts and memory**: the row's ghosts kept, `Common` and the buffer at the new state. -/
theorem rowIn_move {j : Nat} {g g' : Nat → BitVec 64} {d d' : MachineData} (h : RowIn J j g d)
    (e : ∀ x ∈ rowG, g' x = g x) (hC : Common J g' d') (hbuf : ∀ buf, J.BufIs d buf → J.BufIs d' buf) :
    RowIn J j g' d' := by
  obtain ⟨⟨-, h27, hjl, h220, h225, hb, hrow, hrr⟩, h229, hprog, h34, hOp⟩ := h
  exact ⟨⟨hC, by rw [e 27 (by decide)]; exact h27, hjl, by rw [e 220 (by decide)]; exact h220,
    by rw [e 225 (by decide)]; exact h225, hbuf _ hb, by rw [e 33 (by decide)]; exact hrow,
    by rw [e 33 (by decide)]; exact hrr⟩, by rw [e 229 (by decide)]; exact h229, hprog,
    by rw [e 34 (by decide)]; exact h34, by rw [e 34 (by decide)]; exact hOp⟩

end

/-! ## What the walks read -/

section
variable [Host] {k : Nat} {J : Job}

/-- **A word the claims read** at a lookup cut, as a load of region `r` (base ghost `x`) reads it. -/
theorem load_reads (hJ : Start J) {c : Cut2} (hc : RowCut c) {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 c P g st)
    {r x n o w nb : Nat} (hr : c.rs[r]? = some (x, n)) (hn : nb ≤ 8)
    (hw : WordAt J.m0.dmem (g x + BitVec.ofNat 64 o) nb w)
    (hrd : ∀ u < nb, Rd J (g x + BitVec.ofNat 64 o + BitVec.ofNat 64 u)) :
    (c.envAt k g st.data).load r o nb = BitVec.ofNat 64 w := by
  refine ProverAsm.Commit.X64.LeafHash.load_of_wordAt hn ?_
  rw [base_envAt hr]
  exact wordAt_agree hw fun u hu => reads_same hJ hc hA (hrd u hu)

/-- **`gpow`'s buffer and length** at a lookup cut: the context's words 40 and 48 (region 7). -/
theorem gpow_loads (hJ : Start J) {c : Cut2} (hc : RowCut c) (h7 : c.rs[7]? = some (24, 56))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 c P g st) (hC : Common J g st.data) :
    ∃ gb : BitVec 64, (c.envAt k g st.data).load 7 40 8 = gb ∧
      (c.envAt k g st.data).load 7 48 8 = BitVec.ofNat 64 J.a.gpow.size ∧ J.a.gpow.size < 2 ^ 64 ∧
      KsAt J.m0.dmem gb J.a.gpow.toList ∧ ∀ u < 8 * J.a.gpow.size, J.a.reads (gb + BitVec.ofNat 64 u) := by
  obtain ⟨gb, hgb, hlen, hks, hksR⟩ := gpow_reads hJ.pre
  obtain ⟨hgb, hr1⟩ := UsizeAt.of_restrictTo hgb
  obtain ⟨hlen, hr2⟩ := UsizeAt.of_restrictTo hlen
  have h24 : g 24 = J.y.ctx := hC.2.2 24 (by decide)
  have hr7 : (c.envAt k g st.data).regions[7]? = some (g 24, 56) := by
    show (c.regions g)[7]? = _
    rw [Cut.regions_get, h7, Option.map_some]
  have hmv : ∀ {o v : Nat}, UsizeAt J.m0.dmem (off J.y.ctx o) v → (∀ u < 8, J.a.reads
      (off J.y.ctx o + BitVec.ofNat 64 u)) →
      (c.envAt k g st.data).load 7 o 8 = BitVec.ofNat 64 v := fun hu hr =>
    ProverAsm.Bus.X64.Coarsen.load_usize hr7 (by
      rw [h24]
      exact usizeAt_agree hu fun u hu' => reads_same hJ hc hA (.inr (hr u hu')))
  refine ⟨gb, ?_, hmv hlen hr2, hlen.1, hks, hksR⟩
  rw [hmv hgb hr1, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A field of the row** (region 11, the `Jrow` at ghost 33), a `u32` at `o`. -/
theorem row_load {c : Cut2} (hc : RowCut c) (hJ : Start J) (h11 : c.rs[11]? = some (33, 24))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 c P g st)
    (hrr : ∀ u < 24, J.a.reads (g 33 + BitVec.ofNat 64 u)) {o v : Nat} (ho : o + 4 ≤ 24)
    (hv : U32At J.m0.dmem (off (g 33) o) v) : (Sym.load 11 o 4).eval (c.envAt k g st.data) = BitVec.ofNat 64 v :=
  load_reads hJ hc hA h11 (by decide) hv fun u hu => .inr (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hrr _ (by omega))

end

/-! ## The walks' tests -/

section
variable [Kraken.Labels] {env : Env}

/-- **An unsigned `>` test on 64 bits** (`cmp`, `ja`), of two values below `2^64`. -/
theorem gtCond_eval {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x)
    (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))).eval env = decide (y < x) := by
  have h := leCond_eval ha hb hx hy
  simp only [SBool.eval] at h ⊢
  rw [← Bool.not_or, h]
  by_cases hxy : x ≤ y
  · simp [hxy, Nat.not_lt.mpr hxy]
  · simp [hxy, Nat.lt_of_not_le hxy]

end

section
variable [Host] {k : Nat} {J : Job}

/-- **`TABLES`' `Once` test** at a cut: `TABLES` is built. -/
theorem once_cond (hJ : Start J) {c : Cut2} (hc : RowCut c) {g : Nat → BitVec 64} {st : MachineState}
    (hC : Common J g st.data) (h : onceS.eval (c.envAt k g st.data) = true) : False := by
  rw [once_cut hJ.pre hJ.s8 hc (hC.2.2 22 (by decide)) hC.com] at h
  cases h

/-- **The product's slot after `clmul`**: the inlined reduction of RAX, RDX is the lookup's word. -/
theorem redS_word {j i : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : LkFact J j i .M g d) {c : Cut2}
    {kk : Nat} : (redS (.var 100) (.var 102)).eval (c.envAt kk g d) = J.gw j i := by
  obtain ⟨w1, w2, h100, h102, hk⟩ := h
  rw [eval_redS (a := g 100) (b := g 102) rfl rfl, h100, h102, reduceTail_clmul, hk]

end

end

end ProverAsm.Layout.FillJob.Jump
