module

public import ProverX64V3Clmul.Shim.ProgramNew.GPow.Facts
public import ProverX64V3Clmul.Shim.ProgramNew.GPow.Walk
public import ProverAsm.Bus.X64.LayoutTables.EMul.Arith
public import ProverAsm.Bus.X64.LayoutTables.FieldSym

/-!
# `g_pow`'s steps

From the entry (`entry_step`): `TABLES`' initializer's call when its `Once` word is not `0`
(`GInitCall`, back at `ini`), else the bounds checks, to `lo true` (`e >> 16` not `0`) or `l3 true`.
From `ini` (`ini_step`): the same checks, to `lo false` or `l3 false`. Every bounds check's panic is
dead: each table's length is `2^16`, its index `e & 0xffff`, `e >> 16` or `e < 2^16` (`no_panic`).
From `lo b` (`lo_step`): `clmul` of the two tables' words, back at `cl`. From `cl` (`cl_step`) and
`l3 b` (`l3_step`): the return, RAX `g^e`'s word: the product's reduction (`gW_mul`) or the first
table's word.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.GPow

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Enc (Built GInitCall TabPost CallPre rtIn_after edge_writes env_load)
open ProverAsm.Bus.X64.LayoutTables (ClmulSpec ClmulPost)
open ProverAsm.Bus.X64.Coarsen (load_usize)
open ProverX64V3Clmul.Isa.ProgramGPow (code)
open NativeRustcVm.Field (clmul reduce kmul)

set_option Elab.async false

@[expose] public section

/-! ## Words -/

section
variable [Kraken.Labels]

/-- **The tables' words** at an environment whose region `1` is `TABLES`, built: table `k`'s
buffer (the load of `TABLES + 24 k + 8`), its length `2^16`, its words. -/
theorem tab_buf {env : Env} (hb1 : env.regions[1]? = some (addrOf gPowTablesLabel, 56)) {σ : RtState}
    (ht : GPowTablesAt σ env.mem0) (hB : WordAt env.mem0 (addrOf gPowTablesLabel + 48#64) 4 0)
    {k : Nat} (hk : k < 2) :
    ∃ (buf : BitVec 64) (cap : Nat), env.load 1 (24 * k + 8) 8 = buf ∧
      env.load 1 (24 * k + 16) 8 = BitVec.ofNat 64 (2 ^ 16) ∧ 2 ^ 16 ≤ cap ∧
      (buf, 8 * cap) ∈ gPowBlocks env.mem0 ∧
      ∀ i < 2 ^ 16, UsizeAt env.mem0 (buf + BitVec.ofNat 64 (8 * i))
        (LeanVM.Parameters.g ^ (2 ^ (16 * k) * i)).lane.toNat := by
  obtain ⟨buf, cap, hp, hl, hc, hm, hw⟩ := built_table ht hB hk
  refine ⟨buf, cap, ?_, load_usize hb1 hl, hc, hm, hw⟩
  rw [load_usize hb1 hp, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **An indexed load** of a word: the word at `8 i` from the region's base. -/
theorem loadx_eval {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    {x : Sym} {i : Nat} (hx : (x.eval env).toNat = i) (hi : i < 2 ^ 16) {v : Nat}
    (h : UsizeAt env.mem0 (b + BitVec.ofNat 64 (8 * i)) v) :
    (Sym.loadx r 0 (.bin .mul .W64 x (.lit 8)) 8).eval env = BitVec.ofNat 64 v := by
  have hm : ((Sym.bin .mul .W64 x (.lit 8)).eval env).toNat = 8 * i := by
    have hl : i * 8 < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : i * 8 < 2 ^ 19) (by decide)
    simp only [Sym.eval, BinOp.apply, ext, low, BitVec.setWidth_eq, BitVec.toNat_mul, hx,
      BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 8 < 2 ^ 64) (le_refl _)), Nat.mod_eq_of_lt hl]
    omega
  show env.load r (0 + ((Sym.bin .mul .W64 x (.lit 8)).eval env).toNat) 8 = _
  rw [hm, Nat.zero_add]
  exact load_usize hb h

omit [Kraken.Labels] in
/-- A word of 64 bits from its value. -/
theorem bv_of_toNat {x : BitVec 64} {v : Nat} (h : x.toNat = v) (hv : v < 2 ^ 64) :
    x = BitVec.ofNat 64 v :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])

omit [Kraken.Labels] in
theorem lt64_of_lt32 {v : Nat} (h : v < 2 ^ 32) : v < 2 ^ 64 := Nat.lt_of_lt_of_le h (by decide)

omit [Kraken.Labels] in
/-- `g^j`'s word, as `gPowWord` reads it. -/
theorem gW_toNat (j : Nat) : (gW j).toNat = ProverAsm.Model.Shim.gPowWord j := rfl

omit [Kraken.Labels] in
/-- **The product of the tables' words** is `g^e`'s: the high table's word is `g^(2^16 (e >> 16))`,
the low table's `g^(e & 0xffff)`, their product `g^e`. -/
theorem gW_mul (e : Nat) :
    kmul (gW (e % 2 ^ 16)) (gW (2 ^ 16 * (e / 2 ^ 16))) = gW e := by
  rw [gW, gW, gW, NativeRustcVm.Field.kmul_lane, ← pow_add]
  congr 3
  omega

end

/-! ## The steps -/

section
variable [Host] {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {e : Nat} {m0 : MachineData} {k : Nat}

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) : Nat → BitVec 64 := entryG m0 fsz [(gPowTablesLabel, 56)]

theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8), (addrOf gPowTablesLabel, 56)] := by
  show [(g0 m0 17, fsz + 8), (g0 m0 18, 56)] = _
  have h17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 fsz := by rw [g0, entryG_low (by decide)]; rfl
  have h18 : g0 m0 18 = addrOf gPowTablesLabel := by
    unfold g0 entryG
    rw [dite_eq_left (by decide)]
    rfl
  rw [h17, h18]

/-- **The entry's environment is well formed**: the frame and `TABLES`, apart. -/
theorem entry_wf (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) :
    (entry.envAt k (g0 m0) m0).WFRo := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨⟨-, hmT, hnwT, -⟩, hoT, -⟩ := (pre_tables hpre)
  have hlo := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
  unfold NoWrap at hnwT
  have hap : Apart (addrOf gPowTablesLabel) 56 (rspOf m0 - BitVec.ofNat 64 fsz) (fsz + 8) := by
    obtain ⟨-, hap⟩ := hoT
    simp only [tablesRegion] at hap
    unfold Apart at hap ⊢
    rw [toNat_sub_ofNat hS0] at hap
    rw [hlo]
    omega
  refine ⟨fun r b n hb => ?_, fun r b n hb i hi => ?_, fun r r' b b' n n' _ hne hb hb' => ?_⟩
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb => cases hb; show _ + (fsz + 8) ≤ _; rw [hlo]; omega
    | 1, hb => cases hb; exact hnwT
  · rw [entry_regions] at hb
    match r, hb with
    | 0, hb =>
      cases hb
      have := hrt.1.2.2 (S - fsz + i) (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - fsz + i) =
        rspOf m0 - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0,
            toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo]
          omega] at this
    | 1, hb => cases hb; exact hmT i hi
  · rw [entry_regions] at hb hb'
    unfold Apart at hap
    match r, r', hb, hb' with
    | 0, 1, hb, hb' => cases hb; cases hb'; omega
    | 1, 0, hb, hb' => cases hb; cases hb'; omega
    | 0, 0, _, _ => exact absurd rfl hne
    | 1, 1, _, _ => exact absurd rfl hne

/-- A byte none of the runtime's and off the call's stack is not outer memory. -/
theorem not_out {a : BitVec 64} (hpre : GPowPre rt S σ0 e m0) (hno : ¬σ0.own a)
    (hns : ¬scratchRet m0 S a) : ¬Out σ0 S m0 a := fun h => by
  obtain ⟨hS0, hS1⟩ := stack_facts (pre_rt hpre)
  rcases h with h | h
  · exact hno h
  · refine hns ?_
    unfold scratchRet
    rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega)] at h ⊢
    omega

/-- **At the entry.** -/
theorem entry_at (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) :
    AtG k σ0 S m0 entry (fun _ _ => True) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  have hrt := pre_rt hpre
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  refine At2.toRel (At2.entry2 (P := fun _ _ => True) (entry_wf hpre hS) (fun w hw => by cases hw) (fun r b n hr i hi => ?_)
    trivial)
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
  rw [entry_regions] at hr'
  match r, hr' with
  | 0, hr =>
    cases hr
    have hlo := toNat_sub_ofNat (x := rspOf m0) (n := fsz) (by omega)
    refine (frame_ok hrt hS ⟨?_, ?_⟩).2.2 <;>
      rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo] <;> omega
  | 1, hr =>
    cases hr
    exact not_out hpre ((pre_tables hpre).1.1 i hi) (tables_off hpre hi)

/-! ## The edges to `lo b` and `l3 b` -/

omit [Host] in
/-- The cuts past the push hold their frame in region `0`. -/
theorem lo_rs0 (b : Bool) : (lo b).rs[0]? = some (17, fsz + 8) := by cases b <;> rfl
omit [Host] in
theorem l3_rs0 (b : Bool) : (l3 b).rs[0]? = some (17, fsz + 8) := by cases b <;> rfl

/-- **A leaf at `lo b`** from a cut `A` past `TABLES`' check (`Rt` at `st`), under `σLo x y`, `x`
and `y` `e`'s halves. -/
theorem lo_edge (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) {A : Cut2}
    {Pa : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtG k σ0 S m0 A Pa g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hA1 : A.rs[1]? = some (18, 56)) (hAl : A.labels.lookup gPowTablesLabel = some 1)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {b : Bool}
    (hpc : st'.pc = Host.addrOf (k + (lo b).i)) {x y : Sym}
    (hok : edgeOk2 (σLo x y) A (lo b) 2 Sy limF = true)
    (hcov : (A.dirty ++ limF).all (covered (σLo x y) [] A (lo b)) = true)
    (hRt : Rt rt σ0 m0 st.data) (hbm : b = true ↔ Built m0) (he32 : e < 2 ^ 32)
    (hx : (x.eval (A.envAt k g st.data)).toNat = e % 2 ^ 16)
    (hy : (y.eval (A.envAt k g st.data)).toNat = e / 2 ^ 16) :
    AtG k σ0 S m0 (lo b) (PLo rt σ0 m0 e b) (gOf (σLo x y) (A.envAt k g st.data)) st' := by
  have hrt := pre_rt hpre
  set E := A.envAt k g st.data with hE
  obtain ⟨hs, hk, hdf⟩ := frame_leaf hpre hS hA hA0 hm (edge_writes hok)
  have hRt' : Rt rt σ0 m0 st'.data := Rt.frame hpre hRt hs hk hdf fun a h => frame_stack hrt hS h
  have hb1 : E.regions[1]? = some (addrOf gPowTablesLabel, 56) := region1 hA hA1 hAl
  obtain ⟨⟨-, σ, -, htab, -⟩, hB, -⟩ := hRt
  obtain ⟨buf0, c0, hl0, -, hc0, hm0, -⟩ := tab_buf hb1 htab hB (k := 0) (by decide)
  obtain ⟨buf1, c1, hl1, -, hc1, hm1, -⟩ := tab_buf hb1 htab hB (k := 1) (by decide)
  have hT : ∀ i < 56, st'.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      st.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi =>
    hs _ (not_frame hrt hS (tables_off hpre hi))
  have hgb : gPowBlocks st'.data.dmem = gPowBlocks st.data.dmem := gPowBlocks_frame hT
  set g' := gOf (σLo x y) E with hg'
  have g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 fsz := by show g 17 = _; exact base17 hA
  have g18 : g' 18 = addrOf gPowTablesLabel := by
    show g 18 = _
    exact (Env.base_eq (env := E) (r := 1) (n := 56) (b := g 18)
      (by show (A.regions g)[1]? = _; rw [Cut.regions_get, hA1]; rfl)).symm.trans (Env.base_eq hb1)
  have g23 : g' 23 = buf0 := hl0
  have g24 : g' 24 = buf1 := hl1
  have hregs : (lo b).regions g' =
      [(g' 17, fsz + 8), (g' 18, 56), (g' 23, 2 ^ 19), (g' 24, 2 ^ 19)] := by cases b <;> rfl
  -- a load of `TABLES` at `st'` is the load at `st`
  have hload : ∀ o, o + 8 ≤ 56 →
      ((lo b).envAt k g' st'.data).load 1 o 8 = E.load 1 o 8 := fun o ho => by
    have hB1 : ((lo b).envAt k g' st'.data).base 1 = addrOf gPowTablesLabel := by
      rw [Env.base_eq (n := 56) (b := g' 18) (by show ((lo b).regions g')[1]? = _; rw [hregs]; rfl), g18]
    rw [env_load, env_load, hB1, Env.base_eq hb1]
    congr 1
    exact ProverX64V3Clmul.Shim.ProgramNew.wordOf_eq (n := 8) fun i hi => by
      have h := hT (o + i) (by omega)
      rw [← ProverAsm.Model.End.Repr.addr_add] at h
      exact h
  refine At2.next hA hm hpc hok ?_ ?_ ?_
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr)
    ⟨hRt', hbm, he32, bv_of_toNat (x := g' 21) hx (lt64_of_lt32 (by omega)),
      bv_of_toNat (x := g' 22) hy (lt64_of_lt32 (by omega))⟩
  · refine fresh_bufs hpre hS hRt' hbm (fun r h1 h2 => ?_) (fun r h1 h2 => ?_)
      (by rw [hregs, g17]; rfl) (fun r hr => ?_) (fun r hr x' n hx' => ?_)
    · have : r = 2 ∨ r = 3 := by
        have hl : (lo b).rs.length = 4 := by cases b <;> rfl
        omega
      rcases this with rfl | rfl <;> cases b <;> decide
    · have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl
      · rfl
      · exact absurd (by cases b <;> decide) h2
    · have hl : (lo b).rs.length = 4 := by cases b <;> rfl
      intro hlt
      rw [hl] at hlt
      have : r = 2 ∨ r = 3 := by omega
      cases b <;> rcases this with rfl | rfl <;> decide
    · rw [hregs] at hx'
      have hlt : r < 4 := by simpa using (List.getElem?_eq_some_iff.mp hx').1
      have : r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl
      · cases hx'
        exact ⟨rfl, _, hgb ▸ hm0, g23.symm, by omega⟩
      · cases hx'
        exact ⟨rfl, _, hgb ▸ hm1, g24.symm, by omega⟩
  · intro q hq
    have hq' : q = (.load 1 8 8, 2, 0) ∨ q = (.load 1 32 8, 3, 0) := by
      cases b <;> simpa [lo, gcut] using hq
    rcases hq' with rfl | rfl
    · show ((lo b).envAt k g' st'.data).load 1 8 8 = _ + BitVec.ofInt 64 0
      rw [hload 8 (by omega), Env.base_eq (n := 2 ^ 19) (b := g' 23)
        (by show ((lo b).regions g')[2]? = _; rw [hregs]; rfl), g23,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hl0
    · show ((lo b).envAt k g' st'.data).load 1 32 8 = _ + BitVec.ofInt 64 0
      rw [hload 32 (by omega), Env.base_eq (n := 2 ^ 19) (b := g' 24)
        (by show ((lo b).regions g')[3]? = _; rw [hregs]; rfl), g24,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hl1
  · intro q hq
    have hq' : q = (.var 21, 2 ^ 16) ∨ q = (.var 22, 2 ^ 16) := by
      cases b <;> simpa [lo, gcut] using hq
    rcases hq' with rfl | rfl
    · show (x.eval E).toNat < 2 ^ 16
      rw [hx]; omega
    · show (y.eval E).toNat < 2 ^ 16
      rw [hy]; omega

/-- **A leaf at `l3 b`** from a cut `A` past `TABLES`' check (`Rt` at `st`), under `σL3 x`, `x`
`e`, below `2^16`. -/
theorem l3_edge (hpre : GPowPre rt S σ0 e m0) (hS : fsz ≤ S) {A : Cut2}
    {Pa : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtG k σ0 S m0 A Pa g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hA1 : A.rs[1]? = some (18, 56)) (hAl : A.labels.lookup gPowTablesLabel = some 1)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {b : Bool}
    (hpc : st'.pc = Host.addrOf (k + (l3 b).i)) {x : Sym}
    (hok : edgeOk2 (σL3 x) A (l3 b) 2 Sy limF = true)
    (hcov : (A.dirty ++ limF).all (covered (σL3 x) [] A (l3 b)) = true)
    (hRt : Rt rt σ0 m0 st.data) (hbm : b = true ↔ Built m0) (he16 : e < 2 ^ 16)
    (hx : (x.eval (A.envAt k g st.data)).toNat = e) :
    AtG k σ0 S m0 (l3 b) (PL3 rt σ0 m0 e b) (gOf (σL3 x) (A.envAt k g st.data)) st' := by
  have hrt := pre_rt hpre
  set E := A.envAt k g st.data with hE
  obtain ⟨hs, hk, hdf⟩ := frame_leaf hpre hS hA hA0 hm (edge_writes hok)
  have hRt' : Rt rt σ0 m0 st'.data := Rt.frame hpre hRt hs hk hdf fun a h => frame_stack hrt hS h
  have hb1 : E.regions[1]? = some (addrOf gPowTablesLabel, 56) := region1 hA hA1 hAl
  obtain ⟨⟨-, σ, -, htab, -⟩, hB, -⟩ := hRt
  obtain ⟨buf0, c0, hl0, -, hc0, hm0, -⟩ := tab_buf hb1 htab hB (k := 0) (by decide)
  have hT : ∀ i < 56, st'.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      st.data.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi =>
    hs _ (not_frame hrt hS (tables_off hpre hi))
  have hgb : gPowBlocks st'.data.dmem = gPowBlocks st.data.dmem := gPowBlocks_frame hT
  set g' := gOf (σL3 x) E with hg'
  have g17 : g' 17 = rspOf m0 - BitVec.ofNat 64 fsz := by show g 17 = _; exact base17 hA
  have g18 : g' 18 = addrOf gPowTablesLabel := by
    show g 18 = _
    exact (Env.base_eq (env := E) (r := 1) (n := 56) (b := g 18)
      (by show (A.regions g)[1]? = _; rw [Cut.regions_get, hA1]; rfl)).symm.trans (Env.base_eq hb1)
  have g23 : g' 23 = buf0 := hl0
  have hregs : (l3 b).regions g' = [(g' 17, fsz + 8), (g' 18, 56), (g' 23, 2 ^ 19)] := by
    cases b <;> rfl
  have hload : ((l3 b).envAt k g' st'.data).load 1 8 8 = E.load 1 8 8 := by
    have hB1 : ((l3 b).envAt k g' st'.data).base 1 = addrOf gPowTablesLabel := by
      rw [Env.base_eq (n := 56) (b := g' 18) (by show ((l3 b).regions g')[1]? = _; rw [hregs]; rfl), g18]
    rw [env_load, env_load, hB1, Env.base_eq hb1]
    congr 1
    exact ProverX64V3Clmul.Shim.ProgramNew.wordOf_eq (n := 8) fun i hi => by
      have h := hT (8 + i) (by omega)
      rw [← ProverAsm.Model.End.Repr.addr_add] at h
      exact h
  refine At2.next hA hm hpc hok ?_ ?_ ?_
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcov h)) .inr)
    ⟨hRt', hbm, he16, bv_of_toNat (x := g' 21) hx (lt64_of_lt32 (by omega))⟩
  · refine fresh_bufs hpre hS hRt' hbm (fun r h1 h2 => ?_) (fun r h1 h2 => ?_)
      (by rw [hregs, g17]; rfl) (fun r hr => ?_) (fun r hr x' n hx' => ?_)
    · have : r = 2 := by
        have hl : (l3 b).rs.length = 3 := by cases b <;> rfl
        omega
      subst this
      cases b <;> decide
    · have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl
      · rfl
      · exact absurd (by cases b <;> decide) h2
    · have hl : (l3 b).rs.length = 3 := by cases b <;> rfl
      intro hlt
      rw [hl] at hlt
      have : r = 2 := by omega
      subst this
      cases b <;> decide
    · rw [hregs] at hx'
      have hlt : r < 3 := by simpa using (List.getElem?_eq_some_iff.mp hx').1
      obtain rfl : r = 2 := by omega
      cases hx'
      exact ⟨rfl, _, hgb ▸ hm0, g23.symm, by omega⟩
  · intro q hq
    have hq' : q = (.load 1 8 8, 2, 0) := by
      cases b <;> simpa [l3, gcut] using hq
    subst hq'
    show ((l3 b).envAt k g' st'.data).load 1 8 8 = _ + BitVec.ofInt 64 0
    rw [hload, Env.base_eq (n := 2 ^ 19) (b := g' 23)
      (by show ((l3 b).regions g')[2]? = _; rw [hregs]; rfl), g23,
      show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hl0
  · intro q hq
    have hq' : q = (.var 21, 2 ^ 16) := by
      cases b <;> simpa [l3, gcut] using hq
    subst hq'
    show (x.eval E).toNat < 2 ^ 16
    rw [hx]; exact he16

end

end

end ProverX64V3Clmul.Shim.ProgramNew.GPow
