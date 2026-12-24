module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Entry
public import ProverAsm.Bus.X64.ProductsInto.Facts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer

/-!
# `prove_layer`'s prologue: the walks, their leaf checks and the steps (x86-64)

- `wE`: from the entry (directive `0`) through the pushes and the realignment to `f` (`10`);
  `entry_step` takes the machine there, the local area new at the edge (`σF`), its base `LocOk`;
- `wF`: from `f` through the stack probe's `18` pages (the loop `.LBB228_1` of constant trip
  count, unrolled by the walk) and the frame's reservation to `body` (`19`); `probe_step` takes the
  machine there, the probe's writes in the local area, outer memory.

The edges' checks (`edgeOk2`) are decided here, beside their walks (rule 14).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (tableAlign)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverAsm.Bus.X64.ProductsInto (bsub)

set_option Elab.async false

@[expose] public section

sym_walk wE := run code jt prologueCuts entry.i entry.S

sym_walk wF := run code jt prologueCuts f.i f.S

/-- The realigned RSP: the pushes' base rounded down to `32`, less `32`. -/
def rspF : Sym :=
  .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 32)

/-- The edge to `f`: the local area's base, `74448` below the realigned RSP. -/
def σF : List (Nat × Sym) := [(locG, .bin .sub .W64 rspF (.lit 74448))]

/-- At `f` and at `body`: the direction flag clear, the local area's base (ghost `locG`). -/
def PF [Kraken.Labels] (c : LCall) : (Nat → BitVec 64) → MachineData → Prop :=
  fun g d ↦ d.df = false ∧ LocOk c (g locG)

end

/-! ## The regions from `f` on -/

public section

theorem entry_rs_ghosts : ∀ p ∈ entry.rs, p.1 < 64 := by decide +kernel

theorem entry_rs_length : entry.rs.length = 52 := by decide +kernel

theorem f_rs : f.rs = entry.rs ++ [(locG, locBytes)] := rfl

theorem body_rs : body.rs = entry.rs ++ [(locG, locBytes)] := rfl

/-- Rounding down to `32`. -/
theorem and_neg32 (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 18446744073709551584).toNat = x.toNat - x.toNat % 32 := by
  have hx := x.isLt
  have e1 : x.toNat - x.toNat % 32 = (x.toNat >>> 5) <<< 5 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  have e2 : (BitVec.ofNat 64 18446744073709551584).toNat = (2 ^ 59 - 1) <<< 5 := by decide
  rw [BitVec.toNat_and, e1, e2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases h5 : 5 ≤ i
  · by_cases h64 : i < 64
    · simp [h5, show i - 5 < 59 by omega, show 5 + (i - 5) = i by omega]
    · have : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h5, this, show ¬ i - 5 < 59 by omega, show 5 + (i - 5) = i by omega]
  · simp [h5]

variable [Kraken.Labels] {c : LCall}

/-- The regions of a cut from `f` on, below the local area: the entry's, when the ghosts agree. -/
theorem fb_regions_lt {B : Cut2} (hB : B.rs = entry.rs ++ [(locG, locBytes)])
    {g' : Nat → BitVec 64} (hg : ∀ j < 64, g' j = gE c j) {r : Nat} (hr : r < 52) :
    (B.regions g')[r]? = (RL c)[r]? := by
  rw [Cut.regions_get, hB, List.getElem?_append_left (by rw [entry_rs_length]; exact hr),
    ← entry_regions c, Cut.regions_get]
  cases h : entry.rs[r]? with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
    exact hg p.1 (entry_rs_ghosts p (List.mem_of_getElem? h))

omit [Kraken.Labels] in
/-- The local area, the last region of a cut from `f` on. -/
theorem fb_region_52 {B : Cut2} (hB : B.rs = entry.rs ++ [(locG, locBytes)])
    {g' : Nat → BitVec 64} : (B.regions g')[52]? = some (g' locG, 74480) := by
  rw [Cut.regions_get, hB, List.getElem?_append_right (by rw [entry_rs_length]),
    entry_rs_length]
  rfl

omit [Kraken.Labels] in
theorem fb_regions_ge {B : Cut2} (hB : B.rs = entry.rs ++ [(locG, locBytes)])
    {g' : Nat → BitVec 64} {r : Nat} (hr : 53 ≤ r) : (B.regions g')[r]? = none := by
  rw [Cut.regions_get, hB, List.getElem?_eq_none (by simp [entry_rs_length]; omega)]
  rfl

end

/-! ## The local area's facts -/

public section

variable [Kraken.Labels] {c : LCall}

namespace LEntry

variable (he : LEntry c)
include he

/-- A byte of the local area is on the call's stack below the frame's region: outer memory. -/
theorem loc_bytes {l : BitVec 64} (hl : LocOk c l) : ∀ i < 74480,
    scratchRet c.m0 c.N (l + BitVec.ofNat 64 i) ∧ Out c (l + BitVec.ofNat 64 i) ∧
      (l + BitVec.ofNat 64 i).toNat + 48 < (rspOf c.m0).toNat := by
  intro i hi
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  obtain ⟨-, -, hl3, hl4⟩ := hl
  have hb : (l + BitVec.ofNat 64 i).toNat = l.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, .inr (.inl ?_), by omega⟩
  · rw [he.stack_iff, hb]; omega
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb]; omega

/-- A region of the entry but the frame is off the call's stack. -/
theorem rl_off {r : Nat} {b : BitVec 64} {n : Nat} (h : (RL c)[r]? = some (b, n)) (hr : r ≠ 0) :
    0 < n ∧ ∀ i < n, ¬scratchRet c.m0 c.N (b + BitVec.ofNat 64 i) := by
  have hrs : c.rs = (c.out, 456) :: (c.scr, 48) :: (c.ca, 456) ::
      (ProverX64V3Clmul.KeccakGkr.Prove.scratchBlocks c.tb c.pdb ++
        ProverX64V3Clmul.KeccakGkr.Prove.claimBlocks c.pb c.wb) := rfl
  have mo : (c.out, 456) ∈ c.rs := by rw [hrs]; simp
  have ms : (c.scr, 48) ∈ c.rs := by rw [hrs]; simp
  have mc : (c.ca, 456) ∈ c.rs := by rw [hrs]; simp
  match r, h with
  | 0, _ => exact absurd rfl hr
  | 1, h =>
    cases h; exact ⟨by decide, fun i hi hs ↦ he.d0R hs (LEntry.rs_bytes mo i hi)⟩
  | 2, h =>
    cases h
    exact ⟨by decide, fun i hi hs ↦ he.d0P hs (ProverX64V3Clmul.KeccakGkr.Prove.inRange_of_lt _ hi)⟩
  | 3, h => cases h; exact ⟨by decide, fun i hi hs ↦ he.d0D hs (he.witObj.2 i hi).1⟩
  | 4, h => cases h; exact ⟨by decide, fun i hi hs ↦ he.d0R hs (LEntry.rs_bytes ms i hi)⟩
  | 5, h => cases h; exact ⟨by decide, fun i hi hs ↦ he.d0R hs (LEntry.rs_bytes mc i hi)⟩
  | j + 6, h =>
    obtain ⟨hn, -, -, -, hk⟩ := he.lab_bytes (List.mem_of_getElem? h)
    refine ⟨hn, fun i hi hs ↦ ?_⟩
    rcases hk with hg | hd
    · exact he.d0G hs (hg i hi)
    · exact he.d0D hs (hd i hi)

end LEntry

omit [Kraken.Labels] in
/-- A value `2 ^ n`-aligned, `n ≤ 6`: its alignment fact's value is `0`. -/
theorem and_mask_any {x : BitVec 64} {n : Nat} (hn : n ≤ 6) (h : x.toNat % 2 ^ n = 0) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 (2 ^ n - 1))).toNat < 1 := by
  simp only [BinOp.apply, low, ext, BitVec.setWidth_eq]
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
    Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem eval_alignFact {env : Env} {r n : Nat} :
    ((alignFact r n).1.eval env) =
      BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 0) (BitVec.ofNat 64 (n - 1)) := rfl

theorem eval_alignFactAt {env : Env} {r o n : Nat} :
    ((alignFactAt r o n).1.eval env) =
      BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 (n - 1)) := rfl

/-- The local area's alignment and the constants' alignment, in an environment whose regions from
`13` are the constants at their labels and whose region `52` is the local area. -/
theorem fb_bounds (he : LEntry c) {env : Env} {l : BitVec 64} (hl : LocOk c l)
    (hb : ∀ r, r < 52 → ∀ x, (RL c)[r]? = some x → env.base r = x.1)
    (h52 : env.base locR = l) : ∀ q ∈ constAl constR ++ locAlign, (q.1.eval env).toNat < q.2 := by
  intro q hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hq
    obtain ⟨n, hn, he2⟩ := tableAlign_pow (consts[j]'hj).1
    have hj7 : 7 + j < elabs.length := by
      simp only [elabs, List.length_append, gotLabs, gots, List.length_map, consts_length] at hj ⊢
      simp only [List.length_cons, List.length_nil] at hj ⊢
      omega
    have hel : (elabs[7 + j]'hj7).1 = (consts[j]'hj).1 := by
      simp only [elabs, List.getElem_append_right (show (gotLabs gots).length ≤ 7 + j by
        simp [gotLabs, gots])]
      congr 2
      simp [gotLabs, gots]
    have hjlt : j < 39 := by rw [consts_length] at hj; exact hj
    show (BinOp.apply .and .W64 (env.base (constR + j) + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 (tableAlign (consts[j]'hj).1 - 1))).toNat < 1
    have hRL : (RL c)[constR + j]? = some (addrOf (elabs[7 + j]'hj7).1, (elabs[7 + j]'hj7).2) := by
      rw [show constR + j = (7 + j) + 6 by unfold constR; omega]
      simp only [RL, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem hj7,
        Option.map_some]
    rw [hb (constR + j) (by unfold constR; omega) _ hRL, hel, he2]
    have hjt : j < ProverAsm.Statement.KeccakGkr.proveLayerTables.length := by
      simpa only [consts, List.length_map] using hj
    have ht := (he.tables _ (List.getElem_mem hjt)).1.2
    have e : (consts[j]'hj).1 = (ProverAsm.Statement.KeccakGkr.proveLayerTables[j]'hjt).1 := by
      simp only [consts, List.getElem_map]
    rw [e] at he2 ⊢
    exact and_mask_lt (by omega) (he2 ▸ ht)
  · obtain ⟨hl1, hl2, -, -⟩ := hl
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [eval_alignFact, h52]
      exact and_mask_lt (n := 4) (by decide) hl1
    rcases List.mem_cons.mp hq with rfl | hq
    · rw [eval_alignFactAt, h52]
      have h16 : (BitVec.ofInt 64 ((16 : Nat) : Int)).toNat = 16 := by decide
      have hl16 : (l + BitVec.ofInt 64 ((16 : Nat) : Int)).toNat % 2 ^ 5 = 0 := by
        rw [BitVec.toNat_add, h16, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 5 ∣ 2 ^ 64)]
        omega
      exact and_mask_any (n := 5) (by decide) hl16
    · cases hq

end

/-! ## The steps -/

public section

variable [Host] {k : Nat} {c : LCall}

/-- **From the entry to the realignment**: at `f`, the local area new, its base `LocOk`. -/
theorem entry_step (hp : Placed code k) (he : LEntry c) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, At2 k c.m0 48 (Out c) (Hl c) f (PF c) g st)
      ⟨c.m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) (H := Hl c) he
  obtain ⟨h1, h2, h3, h4, hN⟩ := he.rsp_toNat
  have h16 := he.rsp16
  refine At2.walk hp hA (cuts := prologueCuts) (jt := jt) wE ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := entry.envAt k (gE c) c.m0
  have hb0 : env.base 0 = c.base := entry_base c.m0 (r := 0) rfl
  have hrF : rspF.eval env =
      (c.base &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 32 := by
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 32) = _
    rw [bsub, hb0]
    simp [BinOp.apply, low, ext]
  obtain ⟨l, hl_def⟩ : ∃ l, gOf σF env locG = l := ⟨_, rfl⟩
  have hlv : l = (c.base &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 32 -
      BitVec.ofNat 64 74448 := by
    rw [← hl_def]
    show BinOp.apply .sub .W64 (rspF.eval env) (BitVec.ofNat 64 74448) = _
    rw [bsub, hrF]
  have ha := and_neg32 c.base
  have hlok : LocOk c l := by
    rw [hlv]
    unfold LocOk
    have hA32 : 32 ≤ (c.base &&& BitVec.ofNat 64 18446744073709551584).toNat := by rw [ha]; omega
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by
        rw [ProverAsm.Commit.X64.toNat_sub_ofNat hA32, ha]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat hA32, ha]
    omega
  have hglow : ∀ j < 64, gOf σF env j = gE c j := fun j hj ↦ by
    show ((σF.lookup j).getD (.var j)).eval env = _
    rw [σF, List.lookup_cons, show (j == locG) = false by simp only [locG]; simp; omega]
    rfl
  have hk : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hregs : ∀ r b n, (f.regions (gOf σF env))[r]? = some (b, n) →
      (r < 52 ∧ (RL c)[r]? = some (b, n)) ∨ (r = 52 ∧ b = l ∧ n = 74480) := by
    intro r b n h
    rcases (by omega : r < 52 ∨ r = 52 ∨ 53 ≤ r) with hr | rfl | hr
    · exact .inl ⟨hr, by rw [← fb_regions_lt f_rs hglow hr]; exact h⟩
    · rw [fb_region_52 f_rs, hl_def] at h
      cases h
      exact .inr ⟨rfl, rfl, rfl⟩
    · rw [fb_regions_ge f_rs hr] at h; cases h
  have hlb := he.loc_bytes hlok
  refine .done _ ⟨_, hA.next (B := f) hm hpc (σ := σF) (p := 52) (lim := [(0, 0, 48)])
    (by decide +kernel) ?_ (fun q hq ↦ by cases hq) ?_ ?_ ⟨(hm.df).trans he.df, by rw [hl_def]; exact hlok⟩⟩
  · -- the local area is new: on the stack below the frame, outer memory
    intro r hr b n hb
    rcases hregs r b n hb with ⟨hr', -⟩ | ⟨rfl, rfl, rfl⟩
    · omega
    refine ⟨fun i hi ↦ hk _ (he.stack_mapped (hlb i hi).1), ?_, fun r2 b2 n2 hne hb2 _ ↦ ?_,
      fun h ↦ absurd (show (52 : Nat) ∈ f.born from List.mem_singleton_self _) h,
      fun _ i hi ↦ .inl (hlb i hi).2.1⟩
    · obtain ⟨-, -, hl3, -⟩ := hlok
      unfold NoWrap; omega
    · rcases hregs r2 b2 n2 hb2 with ⟨hr2, h2'⟩ | ⟨rfl, -, -⟩
      · by_cases h0 : r2 = 0
        · subst h0
          simp only [RL, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h2'
          obtain ⟨rfl, rfl⟩ := h2'
          obtain ⟨-, -, hl3, -⟩ := hlok
          unfold Apart; omega
        · obtain ⟨hn2, hoff⟩ := he.rl_off h2' h0
          exact apart_kinds (P := fun p ↦ scratchRet c.m0 c.N p) (Q := fun p ↦ ¬scratchRet c.m0 c.N p)
            (by decide) hn2 (fun i hi ↦ (hlb i hi).1) hoff fun a b ↦ b a
      · exact absurd rfl hne
  · -- the bounds
    refine fb_bounds he hlok (fun r hr x hx ↦ ?_) ?_
    · show (((f.regions (gOf σF env))[r]?).map (·.1)).getD 0 = x.1
      rw [fb_regions_lt f_rs hglow hr, hx]
      rfl
    · show (((f.regions (gOf σF env))[locR]?).map (·.1)).getD 0 = l
      rw [show locR = 52 from rfl, fb_region_52 f_rs, hl_def]
      rfl
  · -- the pushes' writes
    intro x h
    rcases h with h | h
    · exact .inl (covered_all (σ := σF) (ex := []) (B := f) (fun _ _ ↦ rfl) (by decide +kernel) h)
    · exact .inr h

/-- **Through the stack probe**: from `f` to `body`, the probe's writes in the local area. -/
theorem probe_step (hp : Placed code k) (he : LEntry c) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 48 (Out c) (Hl c) f (PF c) g st) :
    Eventually (step1 Host.exe) (fun st ↦ ∃ g, At2 k c.m0 48 (Out c) (Hl c) body (PF c) g st) st := by
  refine At2.walk hp hA (cuts := prologueCuts) (jt := jt) wF ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := f.envAt k g st.data
  obtain ⟨hdf, hlok⟩ := hA.p
  have hgl : ∀ j, gOf [] env j = g j := fun j ↦ rfl
  have hlb := he.loc_bytes hlok
  refine .done _ ⟨_, hA.next_out (B := body) hm hpc (σ := []) (p := 53)
    (lim := [(0, 0, 48), (locR, 0, 74480)]) (by decide +kernel) (fresh2_none (by decide +kernel))
    (fun q hq ↦ by cases hq) ?_ ?_ ⟨(hm.df).trans hdf, hlok⟩⟩
  · -- the bounds: `f`'s, in the same regions
    intro q hq
    obtain ⟨r, o, n, hq1⟩ : ∃ r o n, q.1 = .bin .and .W64 (.ptr r o) (.lit n) := by
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨j, -, rfl⟩ := List.mem_mapIdx.mp hq
        exact ⟨_, _, _, rfl⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨_, _, _, rfl⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨_, _, _, rfl⟩
        cases hq
    have := hA.m.bounds q.1 q.2 hq
    rw [hq1] at this ⊢
    exact this
  · -- the writes: the frame's pushes and the local area, outer memory
    intro x h
    rcases h with h | h
    · rcases inLim_append.mp h with h | h
      · exact .inl (covered_all (σ := []) (ex := []) (B := body) (fun _ _ ↦ rfl) (by decide +kernel) h)
      · obtain ⟨q, hq, b, sz, hb, hx1, hx2⟩ := h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact .inl (covered_all (σ := []) (ex := []) (B := body) (fun _ _ ↦ rfl) (by decide +kernel)
            ⟨_, List.mem_singleton_self _, b, sz, hb, hx1, hx2⟩)
        · refine .inr (.inr ?_)
          have hb' : (f.regions g)[52]? = some (b, sz) := hb
          rw [fb_region_52 f_rs] at hb'
          cases hb'
          obtain ⟨i, hi, rfl⟩ : ∃ i < 74480, x = g locG + BitVec.ofNat 64 i :=
            ⟨x.toNat - (g locG).toNat, by simp at hx1 hx2; omega, by
              apply BitVec.eq_of_toNat_eq
              simp at hx1 hx2
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
              have := x.isLt
              rw [Nat.mod_eq_of_lt (b := 2 ^ 64) (by omega), Nat.mod_eq_of_lt (by omega)]
              omega⟩
          exact (hlb i hi).2.1
    · exact .inr (.inl h)

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer
