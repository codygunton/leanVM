module

public import ProverX64V3Clmul.Whir.RunReplica.Start

/-!
# `run_replica`: the rows

- `TW.grow`: a tile whose first words are known, after the next ones are written.
- `row`: one row, copied from `stage` by `memcpy` or filled with zeros. `rows`: all of them.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.SumStrips ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of ofNat_inj conds_mem ev_eq ev_ult ev_ptr add64 sub64 mul64 and64 or64 shr64 shl64 wordAt_of_bytes byte_of_word
  leafAt limb byte_toBytes length_eBytes limb_zero stores_get)

@[expose] public section

/-- **After the rows.** -/
structure Sk (R : RepAt) (D : SumData) (c rep : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Bs R D rep g where
  done : TW R (w0 D c rep) (48 * D.rows) d

/-- After a row: the next row's start, or the steps' part. -/
def RowEnd [Host] (R : RepAt) (D : SumData) (c rep : Nat) (m0 : MachineData) (S k : Nat) (b : Bool) (r : Nat) (st : MachineState) : Prop :=
  (r + 1 < D.rows ∧ ∃ g, At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cW (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (Wk R D c rep (r + 1))) g st) ∨
    (r + 1 = D.rows ∧ ∃ g, At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cS (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (Sk R D c rep)) g st)

end

public section

variable {R : RepAt} {D : SumData} {c rep r : Nat} {m0 : MachineData} {S : Nat}

/-- A word of the tile is the tile's. -/
theorem inTile (hN : NoWrap R.tile (384 * D.rows)) {i o : Nat} (hi : 8 * i + o < 384 * D.rows) :
    repOwn R D (R.tile + BitVec.ofNat 64 (8 * i + o)) ∧ (R.tile + BitVec.ofNat 64 (8 * i + o)).toNat = R.tile.toNat + (8 * i + o) := by
  have e := ChunkWalk.toNat_off hN hi
  exact ⟨by unfold repOwn; rw [inRange_iff hN, e]; omega, e⟩

/-- **The next words of the tile.** -/
theorem TW.grow {w : Nat → BitVec 64} {n m : Nat} {d d' : DataMem} (h : TW R w n d)
    (same : ∀ i < n, ∀ o < 8, d'.get? (R.tile + BitVec.ofNat 64 (8 * i + o)) = d.get? (R.tile + BitVec.ofNat 64 (8 * i + o)))
    (new : ∀ s < m, ∀ o < 8, d'.get? (R.tile + BitVec.ofNat 64 (8 * (n + s) + o)) = some (byteOf (w (n + s)) o)) : TW R w (n + m) d' := by
  intro i hi
  refine wordAt_of_bytes fun o ho ↦ ?_
  rw [add_ofNat_add]
  by_cases hn : i < n
  · rw [same i hn o ho, ← add_ofNat_add]; exact byte_of_word (h i hn) rfl ho
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    exact new s (by omega) o ho

/-- **A word of a row.** -/
theorem w0_row (hr : r < D.rows) {s : Nat} (hs : s < 48) :
    w0 D c rep (48 * r + s) = limb (rowE D.occ D.stage D.rows c rep r (s / 3)) (s % 3) := by
  show limb ((rowsT _ _ _ _ _ _).getD ((48 * r + s) / 3) 0) ((48 * r + s) % 3) = _
  rw [show (48 * r + s) / 3 = r * 16 + s / 3 by omega, show (48 * r + s) % 3 = s % 3 by omega, rowsT_get _ _ _ _ _ _ (by simp) hr (by omega)]

/-- The strip's place in `stage`, as the model has it. -/
theorem at_row (hr : r < D.rows) (e : Nat) : D.at' (rep * D.rows + r) c e = rep * D.keep + (c * D.rows + r) * 16 + e := by
  have h1 : (rep * 2 ^ D.k + r) / 2 ^ D.k = rep := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hr, Nat.zero_add]
  have h2 : (rep * 2 ^ D.k + r) % 2 ^ D.k = r := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  show (rep * 2 ^ D.k + r) / 2 ^ D.k * (2 ^ D.k * 1024) + (c * 2 ^ D.k + (rep * 2 ^ D.k + r) % 2 ^ D.k) * 16 + e = _
  rw [h1, h2]

/-- The strip lies in `stage`. -/
theorem strip_le (hN : Nums D c rep) (hr : r < D.rows) : rep * D.keep + (c * D.rows + r) * 16 + 16 ≤ D.stage.size ∧ (c * D.rows + r) * 16 + 16 ≤ D.keep := by
  have h1 := hN.stage
  have h2 : c * D.rows + D.rows ≤ 64 * D.rows := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hN.c64
  have e : D.keep = D.rows * 1024 := rfl
  omega

/-- **The bytes of a row's strip.** -/
theorem strip_bytes [Kraken.Labels] {d : DataMem} (src : SumSrc R.A D d) (hN : Nums D c rep) (hr : r < D.rows) (ho : D.occ.getD (rep * D.rows + r) false = true)
    {s o : Nat} (hs : s < 48) (h8 : o < 8) :
    d.get? (R.A.stageB + BitVec.ofNat 64 (24 * (rep * D.keep + (c * D.rows + r) * 16)) + BitVec.ofNat 64 (8 * s + o)) = some (byteOf (w0 D c rep (48 * r + s)) o) := by
  have hb := src.stage (rep * D.rows + r) (by have := hN.occ; omega) ho c hN.c64 (s / 3) (by omega) (8 * (s % 3) + o) (by rw [length_eBytes]; omega)
  rw [at_row hr] at hb
  rw [add_ofNat_add, show 24 * (rep * D.keep + (c * D.rows + r) * 16) + (8 * s + o) =
    24 * (rep * D.keep + (c * D.rows + r) * 16 + s / 3) + (8 * (s % 3) + o) by omega, ← add_ofNat_add, hb, w0_row hr hs, rowE, ite_eq_left ho,
    ← List.getD_eq_getElem (d := 0), byte_toBytes _ (by omega), show (8 * (s % 3) + o) / 8 = s % 3 by omega, show (8 * (s % 3) + o) % 8 = o by omega]

/-- The word of a row without a nonzero. -/
theorem w0_zero (hr : r < D.rows) (ho : D.occ.getD (rep * D.rows + r) false = false) {s : Nat} (hs : s < 48) : w0 D c rep (48 * r + s) = 0 := by
  rw [w0_row hr hs, rowE, ite_eq_right (by rw [ho]; decide), limb_zero]

section
variable [Kraken.Labels] {env : Env}

/-- **The test of a window.** -/
theorem zero_eval {a : BitVec 64} {v : Bool} (hb : env.base 15 = a) (h : env.mem0.get? a = some (if v then 1 else 0)) : zeroS.eval env = !v := by
  have e : env.load 15 0 1 = if v then 1#64 else 0#64 := by
    have h' : env.mem0.get? (env.base 15 + BitVec.ofNat 64 0) = some (if v then 1 else 0) := by rw [hb, BitVec.add_zero]; exact h
    rw [Env.load, show List.range 1 = [0] from rfl, List.map_singleton, Nat.zero_add, h', Option.getD_some]
    cases v <;> decide
  show CmpOp.apply .eq .W8 (env.load 15 0 1) (BitVec.ofNat 64 0) = _
  rw [e]
  cases v <;> decide

/-- The strip's first element in `stage`, and the two limits. -/
theorem from_eval (e2 : env.vars 2 = BitVec.ofNat 64 rep) (e46 : env.vars 46 = BitVec.ofNat 64 D.keep)
    (e50 : env.vars 50 = BitVec.ofNat 64 r) (e40 : env.vars 40 = BitVec.ofNat 64 c) (e38 : env.vars 38 = BitVec.ofNat 64 D.rows) :
    fromS.eval env = BitVec.ofNat 64 (rep * D.keep + (c * D.rows + r) * 16) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (env.vars 46) (env.vars 2)) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (env.vars 50)
    (BinOp.apply .mul .W64 (env.vars 40) (env.vars 38))) (BitVec.ofNat 64 16)) = _
  rw [add64, add64, mul64, mul64, mul64, e2, e46, e50, e40, e38, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
    Nat.mul_comm D.keep, Nat.add_comm r]

/-- A test for room, of `16` in `m`. -/
theorem room_eval {s : Sym} {m : Nat} (hs : s.eval env = BitVec.ofNat 64 m) (hm : m < 2 ^ 64) :
    (SBool.and (.not (.cmp .ult .W64 (.lit 16) s)) (.not (.cmp .eq .W64 (.lit 16) s))).eval env = decide (m < 16) := by
  show ((!(SBool.cmp .ult .W64 (.lit 16) s).eval env) && !(SBool.cmp .eq .W64 (.lit 16) s).eval env) = _
  rw [ev_ult, ev_eq, hs, show (Sym.lit 16).eval env = BitVec.ofNat 64 16 from rfl, toNat_ofNat_of hm, toNat_ofNat_of (by decide)]
  rcases (by omega : m < 16 ∨ m = 16 ∨ 16 < m) with h | h | h
  · have hne : ¬ BitVec.ofNat 64 16 = BitVec.ofNat 64 m := fun e ↦ by have := ofNat_inj (by decide) hm e; omega
    rw [decide_eq_false (show ¬ 16 < m by omega), decide_eq_false hne, decide_eq_true h]; rfl
  · subst h; decide
  · rw [decide_eq_true h, decide_eq_false (show ¬ m < 16 by omega)]; rfl

end

/-! ## One row -/

section
variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {g : Nat → BitVec 64} {st : MachineState} {b : Bool} {rt : Runtime}
  (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx R D m0 S).Rd (Cx R D m0 S).Wr Host.exe s P → tr s P)
  (hmc : ∀ s P, MemCallIn rt.loose (Cx R D m0 S).Rd (Cx R D m0 S).Wr s P → tr s P) (hS : (L (pd b)).F + rt.budget ≤ S)
  (h : Ok (L (pd b)).F (Cx R D m0 S)) (hi : RepInv R D c m0.dmem) (hN : Nums D c rep)

/-- What a cut inside a row knows, `s` words of the row written. -/
structure Rk (R : RepAt) (D : SumData) (c rep r s : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Bs R D rep g where
  lt : r < D.rows
  g50 : g 50 = BitVec.ofNat 64 r
  g51 : g 51 = BitVec.ofNat 64 ((D.rows - r) * 16)
  g52 : g 52 = R.tile + BitVec.ofNat 64 (384 * r)
  g57 : g 57 = R.A.occB + BitVec.ofNat 64 (rep * D.rows + r)
  done : TW R (w0 D c rep) (48 * r + s) d

omit [Host] in
theorem rows64 (hN : Nums D c rep) : D.rows * 16 < 2 ^ 64 := by
  have := hN.stage; have := hN.stage64; have := hN.rows0
  have e : D.keep = D.rows * 1024 := rfl
  omega

omit [Host] in
/-- **The test of the last row.** -/
theorem last_eval [Kraken.Labels] {env : Env} (hN : Nums D c rep) (hr : r < D.rows) (e51 : env.vars 51 = BitVec.ofNat 64 ((D.rows - r) * 16)) :
    lastS.eval env = decide (r + 1 = D.rows) := by
  have h64 := rows64 hN
  have e : (Sym.bin .sub .W64 (.var 51) (.lit 16)).eval env = BitVec.ofNat 64 ((D.rows - (r + 1)) * 16) := by
    show BinOp.apply .sub .W64 (env.vars 51) (BitVec.ofNat 64 16) = _
    rw [sub64, e51, show (D.rows - r) * 16 = (D.rows - (r + 1)) * 16 + 16 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
  refine (room_eval e (by omega)).trans ?_
  by_cases hc : r + 1 = D.rows
  · rw [decide_eq_true hc, decide_eq_true (by omega)]
  · rw [decide_eq_false hc, decide_eq_false (by omega)]

omit [Host] in
/-- **The table's alignment**, as the cuts of the steps ask for it. -/
theorem tabBd [Kraken.Labels] {env : Env} {d : DataMem} {N : Nat} {g : Nat → BitVec 64} (src : SumSrc R.A D d) (hb : env.base 13 = g 18)
    (hc : ∀ j, 18 ≤ j → j < N → g j = Gj R D c j) (hN : 18 < N := by decide) : ∀ q ∈ [alignFact 13 32], (q.1.eval env).toNat < q.2 := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  refine ChunkWalk.align_eval (e := 5) (by decide) ?_
  rw [hb, hc 18 (by decide) hN]
  exact (tabN src.tab).2

/-- **After a row**: the edges to the next row and to the steps. -/
theorem rowEnd {A : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop} {st' : MachineState} {SS : SState} {lim : List (Nat × Nat × Nat)} {cs : List (SBool × Bool)}
    {i : Nat} (h : Ok (L (pd b)).F (Cx R D m0 S)) (hi : RepInv R D c m0.dmem) (hN : Nums D c rep) (hr : r < D.rows)
    (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH A (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) P) g st)
    (hsA : Shape (L (pd b)) [(57, 1)] [(52, 384)] A) (hoA : OwnOk (Cx R D m0 S) [(52, 384)] g)
    (hg : Bs R D rep g) (g50 : g 50 = BitVec.ofNat 64 r) (g51 : g 51 = BitVec.ofNat 64 ((D.rows - r) * 16)) (g52 : g 52 = R.tile + BitVec.ofNat 64 (384 * r))
    (g57 : g 57 = R.A.occB + BitVec.ofNat 64 (rep * D.rows + r))
    (hm : Match (A.envAt k g st.data) SS st'.data) (hcs : CondsOk (A.envAt k g st.data) cs) (hpc : st'.pc = Host.addrOf (k + i))
    (hlim : ∀ q ∈ lim, ∀ b n, (A.regions g)[q.1]? = some (b, n) → q.2.2 ≤ n)
    (hk : (cs.contains (lastS, true) = true ∧ i = 38 ∧ edge (L (pd b)) [] A (cS (pd b)) SS lim = true) ∨
      (cs.contains (lastS, false) = true ∧ i = 556 ∧ edge (L (pd b)) σW A (cW (pd b)) SS lim = true))
    (hP : (∀ q, ¬ scratch m0 S q → ¬ InLim (A.envAt k g st.data) lim q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      TW R (w0 D c rep) (48 * r + 48) st'.data.dmem) : RowEnd R D c rep m0 S k b r st' := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hla := last_eval (env := A.envAt k g st.data) hN hr g51
  rcases hk with ⟨hk1, rfl, hk⟩ | ⟨hk1, rfl, hk⟩
  · have e := of_decide_eq_true (hla.symm.trans (conds_mem hcs hk1))
    refine .inr ⟨e, _, step h hC hA hsA hoA sCut hm hpc hk hlim (by simp) noOwn (fun _ hq ↦ by cases hq) (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hs ↦
      ⟨⟨hg.g2, hg.g3, hg.g4⟩, by rw [show 48 * D.rows = 48 * r + 48 by omega]; exact hP hs⟩⟩
  · have e := of_decide_eq_false (hla.symm.trans (conds_mem hcs hk1))
    have hr' : r + 1 < D.rows := by omega
    have hc := hA.p.con
    have q50 : gOf σW (A.envAt k g st.data) 50 = BitVec.ofNat 64 (r + 1) := by
      show BinOp.apply .add .W64 (g 50) (BitVec.ofNat 64 1) = _
      rw [add64, g50, ← BitVec.ofNat_add]
    have q51 : gOf σW (A.envAt k g st.data) 51 = BitVec.ofNat 64 ((D.rows - (r + 1)) * 16) := by
      show BinOp.apply .sub .W64 (g 51) (BitVec.ofNat 64 16) = _
      rw [sub64, g51, show (D.rows - r) * 16 = (D.rows - (r + 1)) * 16 + 16 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
    have q52 : gOf σW (A.envAt k g st.data) 52 = R.tile + BitVec.ofNat 64 (384 * (r + 1)) := by
      show BinOp.apply .add .W64 (g 52) (BitVec.ofNat 64 384) = _
      rw [add64, g52, add_ofNat_add, Nat.mul_succ]
    have q57 : gOf σW (A.envAt k g st.data) 57 = R.A.occB + BitVec.ofNat 64 (rep * D.rows + (r + 1)) := by
      show BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 1) = _
      rw [add64, g57, add_ofNat_add, Nat.add_assoc]
    obtain ⟨hx, ho⟩ := rowReg (S := S) (m0 := m0) hi hN hr' q52 q57
    exact .inl ⟨hr', _, step h hC hA hsA hoA (sW _) hm hpc hk hlim hx ho
      (rowAl (D := D) (R := R) hg.g2 (hc 38 (by decide) (show 38 < 47 by decide)) (hc 32 (by decide) (show 32 < 47 by decide)) q50 q57) (fun _ hq ↦ by cases hq)
      fun hs ↦ ⟨⟨hg.g2, hg.g3, hg.g4⟩, hr', q50, q51, q52, q57, by rw [Nat.mul_succ]; exact hP hs⟩⟩

section
include hp hl hmc hS h hi hN

omit hmc hS in
/-- **The zeros of a row.** -/
theorem zeros (hr : r < D.rows) (ho : D.occ.getD (rep * D.rows + r) false = false)
    (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cZ 0 (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (Rk R D c rep r 0)) g st) : Eventually tr (RowEnd R D c rep m0 S k b r) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  -- what both halves need: the row's bytes, and the words written
  have hgrow : ∀ {z n : Nat} {A : Cut2} {st st' : MachineState} {SS : SState} {g : Nat → BitVec 64} {P : (Nat → BitVec 64) → DataMem → Prop},
      At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH A (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) P) g st →
      Shape (L (pd b)) [(57, 1)] [(52, 384)] A → g 52 = R.tile + BitVec.ofNat 64 (384 * r) → TW R (w0 D c rep) (48 * r + z) st.data.dmem →
      Match (A.envAt k g st.data) SS st'.data → storesAt 16 z n (fun _ ↦ .lit 0) SS = true → z + n ≤ 48 →
      (∀ q, ¬ scratch m0 S q → ¬ InLim (A.envAt k g st.data) [(16, 8 * z, 8 * (z + n))] q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      TW R (w0 D c rep) (48 * r + z + n) st'.data.dmem := by
    intro z n A st st' SS g P hA hsA g52 hT hm hst hzn hs
    have hb : (A.envAt k g st.data).regions[16]? = some (g 52, 384) := hsA.own_get (i := 0) rfl g
    refine hT.grow (fun i hi' o h8 ↦ ?_) fun s hs' o h8 ↦ ?_
    · obtain ⟨i1, i2⟩ := inTile (D := D) hW (i := i) (o := o) (by omega)
      refine hs _ (fun hsc ↦ (h.off _ (LibcWitness.scratch_scratchRet hsc)).2 i1) ?_
      rintro ⟨q, hq, bb, sz, hq', h1, h2⟩
      rw [List.mem_singleton] at hq
      subst hq
      rw [hb] at hq'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq')
      have e : (g 52).toNat = R.tile.toNat + 384 * r := by rw [g52, ChunkWalk.toNat_off hW (by omega)]
      rw [i2, e] at h1
      simp only at h1
      omega
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp hst s (List.mem_range.mpr hs')) o (List.mem_range.mpr h8)
      have h2 := hm.mem 16 (g 52) 384 hb (8 * (z + s) + o) (by omega)
      rw [memByte, beq_iff_eq.mp h1, g52, add_ofNat_add, show 384 * r + (8 * (z + s) + o) = 8 * (48 * r + z + s) + o by omega] at h2
      rw [h2, show 48 * r + z + s = 48 * r + (z + s) by omega, w0_zero hr ho (by omega)]
      rfl
  have hP := hA.p.p
  obtain ⟨hx, hoA⟩ := rowReg (S := S) (m0 := m0) hi hN hr hP.g52 hP.g57
  -- the first half
  refine Eventually.bindR (P := fun st ↦ ∃ g, At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cZ 192 (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (Rk R D c rep r 24)) g st) ?_ fun st1 ⟨g1, hA1⟩ ↦ ?_
  · have hne : (moreZ 0).eval ((cZ 0 (pd b)).envAt k g st.data) = true := by
      show (!(SBool.cmp .eq .W64 _ _).eval _) = true
      rw [ev_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      intro e
      have e : BinOp.apply .add .W64 (g 52) (BitVec.ofNat 64 192) = BinOp.apply .add .W64 (g 52) (BitVec.ofNat 64 384) := e
      rw [add64, add64] at e
      exact absurd (BitVec.add_right_inj _ |>.mp e) (by decide)
    refine walkAt hl hp h hC sCut hA hx hoA (wZ0 b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with hk | ⟨⟨rfl, hst⟩, hk⟩
    · exact absurd (hne.symm.trans (conds_mem hcs hk)) (by decide)
    · refine .done _ ⟨_, step h hC hA sCut hoA sCut hm hpc hk ?_ hx hoA ?_ (fun _ hq ↦ by cases hq) fun hs ↦
        ⟨⟨hP.g2, hP.g3, hP.g4⟩, hr, hP.g50, hP.g51, hP.g52, hP.g57, hgrow (z := 0) (n := 24) hA sCut hP.g52 hP.done hm hst (by decide) hs⟩⟩
      · intro q hq bb n hq'
        rw [List.mem_singleton] at hq
        subst hq
        have e := (Shape.own_get (L := L (pd b)) (rx := [(57, 1)]) (own := [(52, 384)]) (B := cZ 0 (pd b)) sCut (i := 0) rfl g).symm.trans hq'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
        decide
      · intro q hq
        have hq : q ∈ [(Sym.var 52, 16, (0 : Int))] := hq
        rw [List.mem_singleton] at hq
        subst hq
        exact (BitVec.add_zero _).symm
  -- the second half
  · have hP := hA1.p.p
    obtain ⟨hx, hoA⟩ := rowReg (S := S) (m0 := m0) hi hN hr hP.g52 hP.g57
    have hne : (moreZ 192).eval ((cZ 192 (pd b)).envAt k g1 st1.data) = false := by
      show (!(SBool.cmp .eq .W64 _ _).eval _) = false
      rw [ev_eq, Bool.not_eq_false', decide_eq_true_iff]
    refine walkAt hl hp h hC sCut hA1 hx hoA (wZ1 b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with hk | ⟨hst, hk⟩
    · exact absurd (hne.symm.trans (conds_mem hcs hk)) (by decide)
    · refine .done _ (rowEnd (lim := [(16, 192, 384)]) h hi hN hr hA1 sCut hoA ⟨hP.g2, hP.g3, hP.g4⟩ hP.g50 hP.g51 hP.g52 hP.g57 hm hcs hpc ?_
        (hk.imp (fun q ↦ ⟨q.1.1, q.1.2, q.2⟩) fun q ↦ ⟨q.1.1, q.1.2, q.2⟩) fun hs ↦ hgrow (z := 24) (n := 24) hA1 sCut hP.g52 hP.done hm hst (by decide) hs)
      intro q hq bb n hq'
      rw [List.mem_singleton] at hq
      subst hq
      have e := (Shape.own_get (L := L (pd b)) (rx := [(57, 1)]) (own := [(52, 384)]) (B := cZ 192 (pd b)) sCut (i := 0) rfl g1).symm.trans hq'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      decide

/-- **A row**, from its start to its end. -/
theorem row (h16 : (rspOf m0).toNat % 16 = 8) (hF : pd b = pd (padOf m0))
    (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cW (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (Wk R D c rep r)) g st) : Eventually tr (RowEnd R D c rep m0 S k b r) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  have hP := hA.p.p
  have hc := hA.p.con
  have hr := hP.lt
  obtain ⟨hx, hoA⟩ := rowReg (S := S) (m0 := m0) hi hN hr hP.g52 hP.g57
  let env := (cW (pd b)).envAt k g st.data
  have g32 : g 32 = R.A.occB := hc 32 (by decide) (show 32 < 47 by decide)
  have g33 : g 33 = R.A.stageB := hc 33 (by decide) (show 33 < 47 by decide)
  have g38 : g 38 = BitVec.ofNat 64 D.rows := hc 38 (by decide) (show 38 < 47 by decide)
  have g40 : g 40 = BitVec.ofNat 64 c := hc 40 (by decide) (show 40 < 47 by decide)
  have g41 : g 41 = BitVec.ofNat 64 D.occ.size := hc 41 (by decide) (show 41 < 47 by decide)
  have g42 : g 42 = BitVec.ofNat 64 D.stage.size := hc 42 (by decide) (show 42 < 47 by decide)
  have g46 : g 46 = BitVec.ofNat 64 D.keep := hc 46 (by decide) (show 46 < 47 by decide)
  have no := hN.occ
  have no64 := hN.occ64
  have ns := hN.stage64
  obtain ⟨n1, -⟩ := strip_le hN hr
  have occ64 : D.occ.size < 2 ^ 64 := ChunkWalk.word_lt (hi.src.vecs (R.A.occV, R.A.occB, D.occ.size) (by simp)).2.2
  have ef : fromS.eval env = BitVec.ofNat 64 (rep * D.keep + (c * D.rows + r) * 16) := from_eval (env := env) hP.g2 g46 hP.g50 g40 g38
  -- the checks
  have c1 : noOccS.eval env = false := by
    show (!(SBool.cmp .ult .W64 _ _).eval env) = false
    have e : (Sym.bin .add .W64 rowsW.firstW (.var 50)).eval env = BitVec.ofNat 64 (rep * D.rows + r) := by
      show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (g 38) (g 2)) (g 50) = _
      rw [add64, mul64, g38, hP.g2, hP.g50, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]
    rw [ev_ult, e, show (Sym.var 41).eval env = _ from g41, toNat_ofNat_of (by omega), toNat_ofNat_of occ64, decide_eq_true (by omega)]
    rfl
  have c2 : pastS.eval env = false := by
    rw [pastS, ev_ult, ef, show (Sym.var 42).eval env = _ from g42, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    exact decide_eq_false (by omega)
  have c3 : shortS.eval env = false := by
    have e : (Sym.bin .sub .W64 (.var 42) fromS).eval env = BitVec.ofNat 64 (D.stage.size - (rep * D.keep + (c * D.rows + r) * 16)) := by
      show BinOp.apply .sub .W64 (g 42) (fromS.eval env) = _
      rw [sub64, g42, ef]
      apply BitVec.eq_of_toNat_eq
      rw [ChunkWalk.toNat_sub (by rw [toNat_ofNat_of (by omega)]; omega), toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    exact (room_eval e (by omega)).trans (decide_eq_false (by omega))
  have hz : zeroS.eval env = !D.occ.getD (rep * D.rows + r) false := by
    refine zero_eval (show env.base 15 = R.A.occB + BitVec.ofNat 64 (rep * D.rows + r) from hP.g57) ?_
    have hlt : rep * D.rows + r < D.occ.size := by omega
    have h1 := hi.src.occ (rep * D.rows + r) (by simpa using hlt)
    have h2 := hA.p.fix (R.A.occB + BitVec.ofNat 64 (rep * D.rows + r)) (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by
      rw [inRange_iff hi.place.occ, ChunkWalk.toNat_off hi.place.occ hlt]; omega))))))))
    show st.data.dmem.get? _ = _
    rw [h2, h1]
    simp [Array.getD_eq_getD_getElem?, hlt]
  refine walkAt hl hp h hC (sW _) hA hx hoA (wW b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · unfold okW at hk
    split at hk
    · rename_i hs; rw [hs]; trivial
    · rename_i l i hs
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      have e : i = 587 := hk.1.1.1.1.1.1.2
      rw [hs, e]; rfl
    · cases hk
  unfold okW at hk
  split at hk
  -- a window without a nonzero
  · rename_i i hs
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    rcases hk with ((hk | hk) | hk) | ⟨⟨hk1, rfl⟩, hk⟩
    · exact absurd (c1.symm.trans (conds_mem hcs hk)) (by decide)
    · exact absurd (c2.symm.trans (conds_mem hcs hk)) (by decide)
    · exact absurd (c3.symm.trans (conds_mem hcs hk)) (by decide)
    · have ho : D.occ.getD (rep * D.rows + r) false = false := by
        have := hz.symm.trans (conds_mem hcs hk1)
        simpa using this
      refine zeros hp hl h hi hN hr ho (step h hC hA (sW _) hoA sCut hm hpc hk (by simp) hx hoA ?_ (fun _ hq ↦ by cases hq) fun hs ↦
        ⟨⟨hP.g2, hP.g3, hP.g4⟩, hr, hP.g50, hP.g51, hP.g52, hP.g57, hP.done.grow (m := 0) (fun i hi' o h8 ↦ ?_) fun s hs ↦ absurd hs (by omega)⟩)
      · intro q hq
        have hq : q ∈ [(Sym.var 52, 16, (0 : Int))] := hq
        rw [List.mem_singleton] at hq
        subst hq
        exact (BitVec.add_zero _).symm
      · exact hs _ (fun hsc ↦ (h.off _ (LibcWitness.scratch_scratchRet hsc)).2 (inTile (D := D) hW (by omega)).1) (by rintro ⟨_, h, _⟩; cases h)
  -- a window with a nonzero: its strip is copied
  · rename_i l i hs
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hz1⟩, hcp⟩, r1⟩, r2⟩, r3⟩, r4⟩ := hk
    have ho : D.occ.getD (rep * D.rows + r) false = true := by
      have := hz.symm.trans (conds_mem hcs hz1)
      simpa using this
    have hpc : Stop.Ok env k st' (.call "memcpy" 587) := by rw [← hs]; exact hpc
    have p16 := (pad_eq h (by rw [← hF]; rfl) h16 hA.fixed).2.2.2
    have v1 : rspOf st'.data = g 17 := ((hm.regs _ _ r1).trans ev_ptr).trans (BitVec.add_zero _)
    have v2 : reg st'.data .rdi = g 52 := hm.regs _ _ r2
    have v4 : reg st'.data .rsi = R.A.stageB + BitVec.ofNat 64 (24 * (rep * D.keep + (c * D.rows + r) * 16)) := by
      refine (hm.regs _ _ r4).trans ?_
      show BinOp.apply .add .W64 (g 33) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (fromS.eval env) (BinOp.apply .mul .W64 (fromS.eval env) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 3)) = _
      rw [shl64 _ (by decide), add64, add64, mul64, g33, ef, BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 3 = BitVec.ofNat 64 8 by decide,
        ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
      congr 2; omega
    have hsrc := reg_sub (X := repFix R D) hi.place.stage (o := 24 * (rep * D.keep + (c * D.rows + r) * 16)) (n := 384) (by omega) (by decide)
      fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
    have hdst := hoA.reg (52, 384) (by simp)
    have src : SumSrc R.A D m0.dmem := hi.src
    have e52 : (g 52).toNat = R.tile.toNat + 384 * r := by rw [hP.g52, ChunkWalk.toNat_off hW (by omega)]
    refine Eventually.bindR (memcpyL (A := cW (pd b)) (B := cK (pd b)) (rx := [(57, 1)]) (own := [(52, 384)]) (M := Rk R D c rep r 48) h hC hmc hS p16 hA (sW _) sCut hx hoA hm
      hpc rfl (r := 0) (p := (52, 384)) rfl hcp v1 (n := 384) v2 v4 ((congrArg BitVec.toNat (hm.regs _ _ r3)).trans (show (BitVec.ofNat 64 384).toNat = 384 by decide)) ?_ hdst.1 hsrc.1 (fun i hi ↦ .inl (hsrc.2.2 i hi)) ?_
      (fun e ↦ absurd e (by decide)) ?_ (fun _ _ hq ↦ by cases hq) ?_) fun st1 hA1 ↦ ?_
    · intro i hi'
      rw [inRange_iff hdst.1, ChunkWalk.toNat_off hdst.1 hi']; omega
    · have := ChunkWalk.apart_of (a := g 52) (b := R.A.stageB + BitVec.ofNat 64 (24 * (rep * D.keep + (c * D.rows + r) * 16))) (n := 384) (m := 384) (by decide) (by decide)
        fun i hi1 j hj e ↦ h.apart _ (hsrc.2.2 j hj) (by rw [← e]; exact hdst.2.2 i hi1)
      exact this
    · intro d q hq
      have hq : q ∈ [(Sym.var 52, 16, (0 : Int))] := hq
      rw [List.mem_singleton] at hq
      subst hq
      exact (BitVec.add_zero _).symm
    · intro d hnew hsame
      refine ⟨⟨hP.g2, hP.g3, hP.g4⟩, hr, hP.g50, hP.g51, hP.g52, hP.g57, hP.done.grow (fun i hi' o h8 ↦ ?_) fun s hs' o h8 ↦ ?_⟩
      · obtain ⟨i1, i2⟩ := inTile (D := D) hW (i := i) (o := o) (by omega)
        refine hsame _ (fun hsc ↦ (h.off _ (LibcWitness.scratch_scratchRet hsc)).2 i1) ?_
        rw [inRange_iff hdst.1, i2, e52]; omega
      · have h1 := hnew (8 * s + o) (by omega)
        rw [hP.g52, add_ofNat_add, show 384 * r + (8 * s + o) = 8 * (48 * r + s) + o by omega] at h1
        rw [h1, hA.p.fix _ (hsrc.2.2 _ (by omega)), strip_bytes src hN hr ho hs' h8]
    · have hQ := hA1.p.p
      refine walkAt hl hp h hC sCut hA1 hx hoA (wK b) (fun lf hk ↦ ?_) fun lf st2 hk hm2 hcs2 hpc2 ↦ ?_
      · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
      obtain ⟨i, hs2, hk⟩ := at_of hk
      have hpc2 : st2.pc = Host.addrOf (k + i) := by rw [hs2] at hpc2; exact hpc2
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
      refine .done _ (rowEnd (lim := []) h hi hN hr hA1 sCut hoA ⟨hQ.g2, hQ.g3, hQ.g4⟩ hQ.g50 hQ.g51 hQ.g52 hQ.g57 hm2 hcs2 hpc2 (by simp)
        (hk.imp (fun q ↦ ⟨q.1.1, q.1.2, q.2⟩) fun q ↦ ⟨q.1.1, q.1.2, q.2⟩) fun hs ↦ hQ.done.grow (m := 0) (fun i hi' o h8 ↦ ?_) fun s hs ↦ absurd hs (by omega))
      exact hs _ (fun hsc ↦ (h.off _ (LibcWitness.scratch_scratchRet hsc)).2 (inTile (D := D) hW (by omega)).1) (by rintro ⟨_, h, _⟩; cases h)
  · cases hk

/-- **All rows.** -/
theorem rows (h16 : (rspOf m0).toNat % 16 = 8) (hF : pd b = pd (padOf m0)) : ∀ n r g st, r + n + 1 = D.rows →
    At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cW (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (Wk R D c rep r)) g st →
    Eventually tr (fun st ↦ ∃ g, At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cS (pd b))
      (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (Sk R D c rep)) g st) st := by
  intro n
  induction n with
  | zero =>
    intro r g st hr hA
    refine Eventually.bindR (row hp hl hmc hS h hi hN h16 hF hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨h1, -⟩ | ⟨-, h1⟩
    · omega
    · exact .done _ h1
  | succ n ih =>
    intro r g st hr hA
    refine Eventually.bindR (row hp hl hmc hS h hi hN h16 hF hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨-, g1, h1⟩ | ⟨h1, -⟩
    · exact ih (r + 1) g1 st1 (by omega) h1
    · omega

end

end

end

end ProverX64V3Clmul.Whir.RunReplica
