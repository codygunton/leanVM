module

public import ProverX64V3Clmul.Whir.RunReplica.Turn

/-!
# `run_replica`: a block's three loops

- `Js`, `Blk`: the ghosts of a step, and of a block. `BT`: after the block.
- `mulLoop`, `xorLoop`, `vecLoop`: each loop, from its first turn to the block's end.
-/

namespace ProverX64V3Clmul.Whir.RunReplica

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.SumStrips ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of ofNat_inj conds_mem ev_eq ev_ult add64 sub64 mul64 xor64 gOf_none)
open ProverAsm.Field.Lanes (rp)

@[expose] public section

/-- **The ghosts of step `j`.** -/
structure Js (R : RepAt) (D : SumData) (rep j : Nat) (g : Nat → BitVec 64) : Prop extends Bs R D rep g where
  lt : j < D.k
  g50 : g 50 = BitVec.ofNat 64 j
  g51 : g 51 = BitVec.ofNat 64 (rep * D.k + j)
  g53 : g 53 = BitVec.ofNat 64 (D.steps.length + 1 - rep * D.k)

/-- The elements of half a block of step `j`. -/
abbrev hf (j : Nat) : Nat := 2 ^ j * 16

/-- **The ghosts of block `i` of step `j`.** -/
structure Blk (R : RepAt) (D : SumData) (rep j i : Nat) (g : Nat → BitVec 64) : Prop extends Js R D rep j g, Sz (hf j) g where
  lti : i < (bls D rep j).length
  g54 : g 54 = R.A.planB + BitVec.ofNat 64 (16 * (fst D rep j + i))
  g55 : g 55 = R.A.planB + BitVec.ofNat 64 (16 * (fst D rep j + (bls D rep j).length))

/-- These ghosts. -/
def blkG : List Nat := [2, 3, 4, 50, 51, 53, 54, 55, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75]

/-- The first word of a block, and its twiddle. -/
abbrev lo0 (D : SumData) (rep j i : Nat) : Nat := 3 * (((bls D rep j).getD i (0, 0)).1 * len j)
abbrev tw0 (D : SumData) (rep j i : Nat) : BitVec 64 := ((bls D rep j).getD i (0, 0)).2.lane.toBitVec

/-- The tile's words after `i` blocks of step `j`. -/
abbrev wBl (D : SumData) (c rep j i : Nat) : Nat → BitVec 64 :=
  tw (blocks j ((bls D rep j).take i) (steps (D.plans.getD rep []) (rowsT D.occ D.stage D.rows c rep (Array.replicate (D.rows * 16) 0)) j))

/-- **After block `i`.** -/
structure BT (R : RepAt) (D : SumData) (c rep j i : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop extends Blk R D rep j i g where
  done : TW R (wBl D c rep j (i + 1)) (48 * D.rows) d

/-- **In a loop**, `m` words of each half done by the twiddle `t`. -/
structure BL (R : RepAt) (D : SumData) (c rep j i m : Nat) (t : BitVec 64) (g : Nat → BitVec 64) (d : DataMem) : Prop
    extends Blk R D rep j i g, Pl R (lo0 D rep j i) (3 * hf j) m g where
  tile : TW R (bw (wBl D c rep j i) t (lo0 D rep j i) (3 * hf j) m) (48 * D.rows) d

/-- At the block's end. -/
def AtT [Host] (R : RepAt) (D : SumData) (c rep j i : Nat) (m0 : MachineData) (S k : Nat) (b : Bool) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cT (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (BT R D c rep j i)) g st

end

public section

variable {R : RepAt} {D : SumData} {c rep j i : Nat} {m0 : MachineData} {S : Nat} {g : Nat → BitVec 64}

theorem Blk.congr {g' : Nat → BitVec 64} (h : Blk R D rep j i g) (e : ∀ n ∈ blkG, g' n = g n) : Blk R D rep j i g' := by
  have e := fun n (hn : blkG.contains n = true) ↦ e n (by simpa using hn)
  exact
    { g2 := (e 2 rfl).trans h.g2, g3 := (e 3 rfl).trans h.g3, g4 := (e 4 rfl).trans h.g4, lt := h.lt, g50 := (e 50 rfl).trans h.g50,
      g51 := (e 51 rfl).trans h.g51, g53 := (e 53 rfl).trans h.g53, g62 := (e 62 rfl).trans h.g62, g63 := (e 63 rfl).trans h.g63,
      g65 := (e 65 rfl).trans h.g65, g66 := (e 66 rfl).trans h.g66, g67 := (e 67 rfl).trans h.g67, g68 := (e 68 rfl).trans h.g68,
      g69 := (e 69 rfl).trans h.g69, g70 := (e 70 rfl).trans h.g70, g71 := (e 71 rfl).trans h.g71, g72 := (e 72 rfl).trans h.g72,
      g73 := (e 73 rfl).trans h.g73, g74 := (e 74 rfl).trans h.g74, g75 := (e 75 rfl).trans h.g75, lti := h.lti, g54 := (e 54 rfl).trans h.g54,
      g55 := (e 55 rfl).trans h.g55 }

/-- The rows are few. -/
theorem rows_small (hN : Nums D c rep) : D.k < 50 ∧ D.rows < 2 ^ 50 := by
  have h1 := hN.stage
  have h2 := hN.stage64
  have e : D.keep = D.rows * 1024 := rfl
  have h3 : D.rows < 2 ^ 50 := by omega
  exact ⟨(Nat.pow_lt_pow_iff_right (by decide)).mp h3, h3⟩

/-- **The sizes of a half**: at least `16`, a multiple of `16`, and the block's words in the tile. -/
theorem half_le (f : D.Fit) (hN : Nums D c rep) (hr : rep < 2 ^ D.R) (hj : j < D.k) (hi : i < (bls D rep j).length) :
    16 ≤ hf j ∧ hf j % 16 = 0 ∧ lo0 D rep j i + 2 * (3 * hf j) ≤ 48 * D.rows ∧ 2 * hf j ≤ D.rows * 16 ∧ D.rows < 2 ^ 50 := by
  have h1 := blk_le f hr hj hi
  have h2 := Nat.two_pow_pos j
  have e : len j = 2 * hf j := rfl
  rw [Nat.succ_mul] at h1
  exact ⟨by unfold hf; omega, Nat.mul_mod_left _ _, by unfold lo0; omega, by omega, (rows_small hN).2⟩

/-- **The next block's words**, from the loop's last. -/
theorem wBl_done {c : Nat} (hs : lo0 D rep j i + 2 * (3 * hf j) ≤ 48 * D.rows) (hi : i < (bls D rep j).length) :
    bw (wBl D c rep j i) (tw0 D rep j i) (lo0 D rep j i) (3 * hf j) (3 * hf j) = wBl D c rep j (i + 1) := by
  have hz : (blocks j ((bls D rep j).take i) (steps (D.plans.getD rep []) (rowsT D.occ D.stage D.rows c rep (Array.replicate (D.rows * 16) 0)) j)).size =
      D.rows * 16 := by rw [blocks_size, steps_size, rowsT_size, Array.size_replicate]
  have h1 : lo0 D rep j i = 3 * (((bls D rep j).getD i (0, 0)).1 * len j) := rfl
  rw [show 3 * hf j = 3 * (2 ^ j * 16) from rfl] at hs ⊢
  refine (bw_done _ _ _ _ (by rw [hz]; omega)).trans (congrArg tw ?_)
  rw [List.take_add_one, List.getElem?_eq_getElem hi, blocks, blocks, List.foldl_append, List.getD_eq_getElem _ _ hi]
  rfl

theorem σ_keep : ∀ n ∈ blkG, σM'.lookup n = none ∧ σX'.lookup n = none ∧ σV'.lookup n = none := by decide +kernel

section
variable [Host] {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {st : MachineState} {b : Bool}
  (hp : Placed code k) (hl : ∀ s P, step1Acc (Cx R D m0 S).Rd (Cx R D m0 S).Wr Host.exe s P → tr s P)
  (h : Ok (L (pd b)).F (Cx R D m0 S)) (hi : RepInv R D c m0.dmem) (hN : Nums D c rep) (hr : rep < 2 ^ D.R)

omit [Host] in
/-- The limits of a turn lie in its regions. -/
theorem lim_ok {A : Cut2} {p n : Nat} (hsA : Shape (L p) [] [(57, 8 * n), (59, 8 * n)] A) :
    ∀ q ∈ [(15, 0, 8 * n), (16, 0, 8 * n)], ∀ b n', (A.regions g)[q.1]? = some (b, n') → q.2.2 ≤ n' := by
  intro q hq bb n' hq'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((hsA.own_get (i := 0) rfl g).symm.trans hq')); exact Nat.le_refl _
  · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((hsA.own_get (i := 1) rfl g).symm.trans hq')); exact Nat.le_refl _

/-- A leaf that is no call asks for no return address. -/
theorem ret_ok {env : Env} {lf : Leaf} (h : noCall lf = true) : lf.stop.RetOk env k := by
  unfold noCall at h
  split at h
  · cases h
  · cases h
  · rename_i h1 h2
    cases hs : lf.stop <;> first | trivial | exact absurd hs (h1 _ _) | exact absurd hs (h2 _ _)

omit [Host] in
/-- A ghost moved by a turn. -/
theorem move {a b' : BitVec 64} {x y n : Nat} (e : a = b' + BitVec.ofNat 64 x) (hy : y = x + n) : BinOp.apply .add .W64 a (BitVec.ofNat 64 n) = b' + BitVec.ofNat 64 y := by
  rw [add64, e, add_ofNat_add, hy]

/-- Where the loops with halves `56` and `58` read and write: `o` bytes of each half are done. -/
theorem halfAl {G : Nat → BitVec 64} {env : Env} {s1 s2 : Sym} {B o x y : Nat} (e15 : env.base 15 = G 57) (e16 : env.base 16 = G 59)
    (h57 : G 57 = R.tile + BitVec.ofNat 64 (8 * (B + o))) (h59 : G 59 = R.tile + BitVec.ofNat 64 (8 * (B + 3 * hf j + o)))
    (e1 : s1.eval env = R.tile + BitVec.ofNat 64 x) (e2 : s2.eval env = R.tile + BitVec.ofNat 64 y) (d : Nat) (hx : x = 8 * (B + o) + d) (hy : y = 8 * (B + 3 * hf j + o) + d) :
    ∀ q ∈ [(s1, 15, (d : Int)), (s2, 16, (d : Int))], q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show s1.eval env = env.base 15 + BitVec.ofInt 64 (d : Int)
    rw [e1, e15, h57, BitVec.ofInt_natCast, add_ofNat_add, hx]
  · show s2.eval env = env.base 16 + BitVec.ofInt 64 (d : Int)
    rw [e2, e16, h59, BitVec.ofInt_natCast, add_ofNat_add, hy]

/-! ## The product's loop -/

/-- **At turn `u` of the product's loop.** -/
@[expose] def MI (R : RepAt) (D : SumData) (c rep j i u : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  BL R D c rep j i (4 * u) (tw0 D rep j i) g d ∧ g 76 = BitVec.ofNat 64 (4 * u) ∧ g 77 = BitVec.ofNat 64 u ∧ g 78 = tw0 D rep j i ∧
    g 56 = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i) ∧ g 58 = R.tile + BitVec.ofNat 64 (8 * (lo0 D rep j i + 3 * hf j))

/-- The places of the loops with halves `56` and `58`, `x` bytes done. -/
theorem idx_eval {env : Env} {p B : Nat} {s : Sym} {x : Nat} (e : env.vars p = R.tile + BitVec.ofNat 64 B) (hs : s.eval env = BitVec.ofNat 64 x) :
    (Sym.bin .add .W64 (.var p) s).eval env = R.tile + BitVec.ofNat 64 (B + x) := by
  show BinOp.apply .add .W64 (env.vars p) (s.eval env) = _
  rw [add64, e, hs, add_ofNat_add]

include hp hl h hi hN hr

theorem mulTurn {u : Nat} (hlt : i < (bls D rep j).length) (hj : j < D.k) (hu : 4 * (u + 1) ≤ 3 * hf j)
    (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cM (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (MI R D c rep j i u)) g st) :
    Eventually tr (fun st' ↦ (4 * (u + 1) = 3 * hf j ∧ AtT R D c rep j i m0 S k b st') ∨ (4 * (u + 1) < 3 * hf j ∧ ∃ g',
      At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cM (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (MI R D c rep j i (u + 1))) g' st')) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  obtain ⟨z1, z2, z3, z4, z5⟩ := half_le hi.fit hN hr hj hlt
  obtain ⟨hP, g76, g77, g78, g56, g58⟩ := hA.p.p
  have hsA : Shape (L (pd b)) [] [(57, 8 * 4), (59, 8 * 4)] (cM (pd b)) := sCut
  have hoA := turnOwn (S := S) (m0 := m0) hW hP.toPl (n := 4) (by omega) (by decide) z3
  have hload := fun l hl ↦ turn_load (k := k) (st := st) hsA hP.toPl (n := 4) (by omega) z3 hP.tile (l := l) hl
  let env := (cM (pd b)).envAt k g st.data
  have hne : ∀ {p q x y : Nat}, g p = BitVec.ofNat 64 x → g q = BitVec.ofNat 64 y → x < 2 ^ 64 → y < 2 ^ 64 → x ≠ y →
      (SBool.cmp .eq .W64 (.var p) (.var q)).eval env = false := fun {p q x y} e1 e2 hx hy hxy ↦ by
    rw [ev_eq]; refine decide_eq_false fun e ↦ hxy ?_
    have e : g p = g q := e
    rw [e1, e2] at e
    exact ofNat_inj hx hy e
  have c1 := hne hP.g65 g76 (by omega) (by omega) (by omega)
  have c2 := hne hP.g66 g77 (by omega) (by omega) (by omega)
  have c3 := hne hP.g67 g77 (by omega) (by omega) (by omega)
  have c4 : tailM.eval env = true := by
    rw [tailM, ev_eq]; exact decide_eq_true hP.g70
  have c5 : moreM.eval env = !decide (4 * (u + 1) = 3 * hf j) := by
    show (!(SBool.cmp .eq .W64 (.var 69) (.bin .add .W64 (.lit 4) (.var 76))).eval env) = _
    rw [ev_eq]
    congr 1
    refine decide_eq_decide.mpr ?_
    show g 69 = BinOp.apply .add .W64 (BitVec.ofNat 64 4) (g 76) ↔ _
    rw [add64, hP.g69, g76, ← BitVec.ofNat_add]
    exact ⟨fun e ↦ by have := ofNat_inj (by omega) (by omega) e; omega, fun e ↦ by rw [← e]; congr 1; omega⟩
  have hat : ∀ lf, okM (pd b) lf = true → CondsOk env lf.conds → ∃ i', lf.stop = .at i' ∧ storesAt 15 0 4 sM lf.S = true ∧ storesAt 16 0 4 pM lf.S = true ∧
      ((lf.conds.contains (moreM, true) = true ∧ i' = 224 ∧ edge (L (pd b)) σM' (cM (pd b)) (cM (pd b)) lf.S [(15, 0, 32), (16, 0, 32)] = true) ∨
        (lf.conds.contains (moreM, false) = true ∧ i' = 195 ∧ edge (L (pd b)) [] (cM (pd b)) (cT (pd b)) lf.S [(15, 0, 32), (16, 0, 32)] = true)) := by
    intro lf hk hcs
    unfold okM at hk
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hk
    rcases hk with hk | hk
    · exact absurd (c4.symm.trans (conds_mem hcs hk.1.2)) (by decide)
    · obtain ⟨i', hs, hk⟩ := at_of hk
      simp only [badM, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
      rcases hk with ((hk | hk) | hk) | hk
      · exact absurd (c1.symm.trans (conds_mem hcs hk)) (by decide)
      · exact absurd (c2.symm.trans (conds_mem hcs hk)) (by decide)
      · exact absurd (c3.symm.trans (conds_mem hcs hk)) (by decide)
      · exact ⟨i', hs, hk.1.1, hk.1.2, hk.2.imp (fun q ↦ ⟨q.1.1, q.1.2, q.2⟩) fun q ↦ ⟨q.1.1, q.1.2, q.2⟩⟩
  refine walkAt hl hp h hC sCut hA (by simp) hoA (wM b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · exact ret_ok (by
      unfold okM at hk
      rw [Bool.or_eq_true, Bool.and_eq_true] at hk
      rcases hk with hk | hk
      · exact hk.2
      · obtain ⟨i', hs, -⟩ := at_of hk; unfold noCall; rw [hs])
  obtain ⟨i', hs, s1, s2, hk⟩ := hat lf hk hcs
  have hpc : st'.pc = Host.addrOf (k + i') := by rw [hs] at hpc; exact hpc
  have hT := fun hsm ↦ turn_tw (S := S) (m0 := m0) (lim := [(15, 0, 32), (16, 0, 32)]) h hW hsA hP.toPl (n := 4) (by omega) z3 hP.tile hm s1
    (fun l hl ↦ by
      obtain ⟨l1, l2⟩ := hload l hl
      show BinOp.apply .xor .W64 _ _ = _
      rw [xor64, l1, l2, BitVec.xor_comm]
      exact (bw_next (by omega) (by omega)).1.symm)
    (.inl ⟨rfl, s2, fun l hl ↦ by
      obtain ⟨l1, l2⟩ := hload l hl
      rw [pM_eval hl l1 l2 g78]
      exact (bw_next (by omega) (by omega)).2.symm⟩) hsm
  rcases hk with ⟨hk1, rfl, hk⟩ | ⟨hk1, rfl, hk⟩
  · have hu' : 4 * (u + 1) < 3 * hf j := by
      have := c5.symm.trans (conds_mem hcs hk1)
      have : ¬ 4 * (u + 1) = 3 * hf j := by simpa using this
      omega
    have hB : Blk R D rep j i (gOf σM' env) := hP.toBlk.congr fun n hn ↦ gOf_none (σ_keep n hn).1
    have hPl : Pl R (lo0 D rep j i) (3 * hf j) (4 * (u + 1)) (gOf σM' env) := ⟨move hP.g57 (by omega), move hP.g59 (by omega)⟩
    have q76 : gOf σM' env 76 = BitVec.ofNat 64 (4 * (u + 1)) := by
      show BinOp.apply .add .W64 (g 76) (BitVec.ofNat 64 4) = _
      rw [add64, g76, ← BitVec.ofNat_add]; rfl
    have q77 : gOf σM' env 77 = BitVec.ofNat 64 (u + 1) := by
      show BinOp.apply .add .W64 (g 77) (BitVec.ofNat 64 1) = _
      rw [add64, g77, ← BitVec.ofNat_add]
    refine .done _ (.inr ⟨hu', _, step h hC hA hsA hoA sCut hm hpc hk (lim_ok (n := 4) hsA) (by simp) (turnOwn hW hPl (n := 4) (by omega) (by decide) z3) ?_
      (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦ ⟨⟨hB, hPl, hT hsm⟩, q76, q77, g78, g56, g58⟩⟩)
    have m8 : ∀ env' : Env, env'.vars 76 = BitVec.ofNat 64 (4 * (u + 1)) → (Sym.bin .mul .W64 (.var 76) (.lit 8)).eval env' = BitVec.ofNat 64 (4 * (u + 1) * 8) := fun _ e ↦ mulS_eval e
    exact halfAl (env := (cM (pd b)).envAt k (gOf σM' env) st'.data) (o := 4 * (u + 1))
      rfl rfl hPl.g57 hPl.g59 (idx_eval (p := 56) (B := 8 * lo0 D rep j i) g56 (m8 _ q76)) (idx_eval (p := 58) (B := 8 * (lo0 D rep j i + 3 * hf j)) g58 (m8 _ q76)) 0 (by omega)
      (by omega)
  · have hu' : 4 * (u + 1) = 3 * hf j := by
      have := c5.symm.trans (conds_mem hcs hk1)
      simpa using this
    refine .done _ (.inl ⟨hu', _, step h hC hA hsA hoA sCut hm hpc hk (lim_ok (n := 4) hsA) (by simp) noOwn (fun _ hq ↦ by cases hq)
      (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦ ⟨hP.toBlk.congr fun _ _ ↦ rfl, ?_⟩⟩)
    have := hT hsm
    rw [show 4 * u + 4 = 3 * hf j by omega, wBl_done z3 hlt] at this
    exact this

/-- **The loop with a product**, to the block's end. -/
theorem mulLoop (hlt : i < (bls D rep j).length) (hj : j < D.k) : ∀ r u g st, 4 * (u + r + 1) = 3 * hf j →
    At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cM (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (MI R D c rep j i u)) g st →
    Eventually tr (AtT R D c rep j i m0 S k b) st := by
  intro r
  induction r with
  | zero =>
    intro u g st hu hA
    refine Eventually.bindR (mulTurn hp hl h hi hN hr hlt hj (by omega) hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact .done _ h1
    · omega
  | succ r ih =>
    intro u g st hu hA
    refine Eventually.bindR (mulTurn hp hl h hi hN hr hlt hj (by omega) hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨h1, -⟩ | ⟨-, g1, h1⟩
    · omega
    · exact ih (u + 1) g1 st1 (by omega) h1

/-! ## The loops without a product -/

/-- **At element `e` of the loop without a product.** -/
@[expose] def XI (R : RepAt) (D : SumData) (c rep j i e : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  BL R D c rep j i (3 * e) 0 g d ∧ g 76 = BitVec.ofNat 64 (hf j - e) ∧ g 77 = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i + 24 * e + 16)

/-- **At turn `v` of its vector form.** -/
@[expose] def VI (R : RepAt) (D : SumData) (c rep j i v : Nat) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  BL R D c rep j i (12 * v) 0 g d ∧ g 76 = BitVec.ofNat 64 (96 * v) ∧
    g 56 = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i) ∧ g 58 = R.tile + BitVec.ofNat 64 (8 * (lo0 D rep j i + 3 * hf j))

theorem xorTurn {e : Nat} (hlt : i < (bls D rep j).length) (hj : j < D.k) (h0 : tw0 D rep j i = 0) (hu : e + 1 ≤ hf j)
    (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cX (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (XI R D c rep j i e)) g st) :
    Eventually tr (fun st' ↦ (e + 1 = hf j ∧ AtT R D c rep j i m0 S k b st') ∨ (e + 1 < hf j ∧ ∃ g',
      At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cX (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (XI R D c rep j i (e + 1))) g' st')) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  obtain ⟨z1, z2, z3, z4, z5⟩ := half_le hi.fit hN hr hj hlt
  obtain ⟨hP, g76, g77⟩ := hA.p.p
  have hsA : Shape (L (pd b)) [] [(57, 8 * 3), (59, 8 * 3)] (cX (pd b)) := sCut
  have hoA := turnOwn (S := S) (m0 := m0) hW hP.toPl (n := 3) (by omega) (by decide) z3
  have hload := fun l hl ↦ turn_load (k := k) (st := st) hsA hP.toPl (n := 3) (by omega) z3 hP.tile (l := l) hl
  let env := (cX (pd b)).envAt k g st.data
  have left : (Sym.bin .sub .W64 (.var 76) (.lit 1)).eval env = BitVec.ofNat 64 (hf j - (e + 1)) := by
    show BinOp.apply .sub .W64 (g 76) (BitVec.ofNat 64 1) = _
    rw [sub64, g76, show hf j - e = hf j - (e + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
  have c5 : moreX.eval env = !decide (e + 1 = hf j) := by
    show (!(SBool.cmp .eq .W64 _ _).eval env) = _
    rw [ev_eq, left]
    congr 1
    refine decide_eq_decide.mpr ⟨fun q ↦ ?_, fun q ↦ by rw [q, Nat.sub_self]; rfl⟩
    have := ofNat_inj (b := 0) (by omega) (by decide) q
    omega
  refine walkAt hl hp h hC sCut hA (by simp) hoA (wX b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i', hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i') := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  obtain ⟨s1, hk⟩ := hk
  have hT := fun hsm ↦ turn_tw (S := S) (m0 := m0) (lim := [(15, 0, 24)]) (f2 := sX) h hW hsA hP.toPl (n := 3) (by omega) z3 hP.tile hm s1
    (fun l hl ↦ by
      obtain ⟨l1, l2⟩ := hload l hl
      show BinOp.apply .xor .W64 _ _ = _
      rw [xor64, l1, l2]
      exact (bw_next (by omega) (by omega)).1.symm)
    (.inr ⟨rfl, fun l hl ↦ (bw_next0 (by omega) (by omega)).2⟩) hsm
  have hlim : ∀ q ∈ [(15, 0, 24)], ∀ b' n, ((cX (pd b)).regions g)[q.1]? = some (b', n) → q.2.2 ≤ n :=
    fun q hq ↦ lim_ok (n := 3) hsA q (List.mem_cons.mpr (.inl (List.mem_singleton.mp hq)))
  rcases hk with ⟨⟨hk1, rfl⟩, hk⟩ | ⟨⟨hk1, rfl⟩, hk⟩
  · have hu' : e + 1 < hf j := by
      have := c5.symm.trans (conds_mem hcs hk1)
      have : ¬ e + 1 = hf j := by simpa using this
      omega
    have hB : Blk R D rep j i (gOf σX' env) := hP.toBlk.congr fun n hn ↦ gOf_none (σ_keep n hn).2.1
    have hPl : Pl R (lo0 D rep j i) (3 * hf j) (3 * (e + 1)) (gOf σX' env) := ⟨move hP.g57 (by omega), move hP.g59 (by omega)⟩
    have q77 : gOf σX' env 77 = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i + 24 * (e + 1) + 16) := move g77 (by omega)
    refine .done _ (.inr ⟨hu', _, step h hC hA hsA hoA sCut hm hpc hk hlim (by simp) (turnOwn hW hPl (n := 3) (by omega) (by decide) z3) ?_
      (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦ ⟨⟨hB, hPl, hT hsm⟩, left, q77⟩⟩)
    exact halfAl (env := (cX (pd b)).envAt k (gOf σX' env) st'.data) (s1 := .var 77) (s2 := .bin .add .W64 (.var 77) (.var 72)) (o := 3 * (e + 1)) rfl rfl hPl.g57 hPl.g59 q77 (by
      show BinOp.apply .add .W64 (gOf σX' env 77) (g 72) = R.tile + BitVec.ofNat 64 (8 * lo0 D rep j i + 24 * (e + 1) + 16 + 24 * hf j)
      rw [q77, hP.g72]; exact move rfl rfl) 16 (by omega) (by omega)
  · have hu' : e + 1 = hf j := by
      have := c5.symm.trans (conds_mem hcs hk1)
      simpa using this
    refine .done _ (.inl ⟨hu', _, step h hC hA hsA hoA sCut hm hpc hk hlim (by simp) noOwn (fun _ hq ↦ by cases hq)
      (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦ ⟨hP.toBlk.congr fun _ _ ↦ rfl, ?_⟩⟩)
    have := hT hsm
    rw [show 3 * e + 3 = 3 * hf j by omega, ← h0, wBl_done z3 hlt] at this
    exact this

/-- **The loop without a product**, to the block's end. -/
theorem xorLoop (hlt : i < (bls D rep j).length) (hj : j < D.k) (h0 : tw0 D rep j i = 0) : ∀ r u g st, u + r + 1 = hf j →
    At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cX (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (XI R D c rep j i u)) g st →
    Eventually tr (AtT R D c rep j i m0 S k b) st := by
  intro r
  induction r with
  | zero =>
    intro u g st hu hA
    refine Eventually.bindR (xorTurn hp hl h hi hN hr hlt hj h0 (by omega) hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact .done _ h1
    · omega
  | succ r ih =>
    intro u g st hu hA
    refine Eventually.bindR (xorTurn hp hl h hi hN hr hlt hj h0 (by omega) hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨h1, -⟩ | ⟨-, g1, h1⟩
    · omega
    · exact ih (u + 1) g1 st1 (by omega) h1

theorem vecTurn {v : Nat} (hlt : i < (bls D rep j).length) (hj : j < D.k) (h0 : tw0 D rep j i = 0) (hu : 4 * (v + 1) ≤ hf j)
    (hA : At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cV (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (VI R D c rep j i v)) g st) :
    Eventually tr (fun st' ↦ (4 * (v + 1) = hf j ∧ AtT R D c rep j i m0 S k b st') ∨ (4 * (v + 1) < hf j ∧ ∃ g',
      At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cV (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (VI R D c rep j i (v + 1))) g' st')) st := by
  have hC := conOk (m0 := m0) (S := S) hi (pd b)
  have hW := hi.tileN
  obtain ⟨z1, z2, z3, z4, z5⟩ := half_le hi.fit hN hr hj hlt
  obtain ⟨hP, g76, g56, g58⟩ := hA.p.p
  have hsA : Shape (L (pd b)) [] [(57, 8 * 12), (59, 8 * 12)] (cV (pd b)) := sCut
  have hoA := turnOwn (S := S) (m0 := m0) hW hP.toPl (n := 12) (by omega) (by decide) z3
  have hload := fun l hl ↦ turn_load (k := k) (st := st) hsA hP.toPl (n := 12) (by omega) z3 hP.tile (l := l) hl
  let env := (cV (pd b)).envAt k g st.data
  have c4 : tailV.eval env = true := by
    rw [tailV, ev_eq]; exact decide_eq_true (hP.g71.trans hP.g75.symm)
  have c5 : moreV.eval env = !decide (4 * (v + 1) = hf j) := by
    show (!(SBool.cmp .eq .W64 (.var 74) (.bin .add .W64 (.lit 96) (.var 76))).eval env) = _
    rw [ev_eq]
    congr 1
    refine decide_eq_decide.mpr ?_
    show g 74 = BinOp.apply .add .W64 (BitVec.ofNat 64 96) (g 76) ↔ _
    rw [add64, hP.g74, g76, ← BitVec.ofNat_add]
    exact ⟨fun e ↦ by have := ofNat_inj (by omega) (by omega) e; omega, fun e ↦ by rw [← e]; congr 1; omega⟩
  refine walkAt hl hp h hC sCut hA (by simp) hoA (wV b) (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
  · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
  obtain ⟨i', hs, hk⟩ := at_of hk
  have hpc : st'.pc = Host.addrOf (k + i') := by rw [hs] at hpc; exact hpc
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
  rcases hk with hk | ⟨s1, hk⟩
  · exact absurd (c4.symm.trans (conds_mem hcs hk.2)) (by decide)
  have hT := fun hsm ↦ turn_tw (S := S) (m0 := m0) (lim := [(15, 0, 96)]) (f2 := sX) h hW hsA hP.toPl (n := 12) (by omega) z3 hP.tile hm s1
    (fun l hl ↦ by
      obtain ⟨l1, l2⟩ := hload l hl
      show BinOp.apply .xor .W64 _ _ = _
      rw [xor64, l1, l2]
      exact (bw_next (by omega) (by omega)).1.symm)
    (.inr ⟨rfl, fun l hl ↦ (bw_next0 (by omega) (by omega)).2⟩) hsm
  have hlim : ∀ q ∈ [(15, 0, 96)], ∀ b' n, ((cV (pd b)).regions g)[q.1]? = some (b', n) → q.2.2 ≤ n :=
    fun q hq ↦ lim_ok (n := 12) hsA q (List.mem_cons.mpr (.inl (List.mem_singleton.mp hq)))
  rcases hk with ⟨⟨hk1, rfl⟩, hk⟩ | ⟨⟨hk1, rfl⟩, hk⟩
  · have hu' : 4 * (v + 1) < hf j := by
      have := c5.symm.trans (conds_mem hcs hk1)
      have : ¬ 4 * (v + 1) = hf j := by simpa using this
      omega
    have hB : Blk R D rep j i (gOf σV' env) := hP.toBlk.congr fun n hn ↦ gOf_none (σ_keep n hn).2.2
    have hPl : Pl R (lo0 D rep j i) (3 * hf j) (12 * (v + 1)) (gOf σV' env) := ⟨move hP.g57 (by omega), move hP.g59 (by omega)⟩
    have q76 : gOf σV' env 76 = BitVec.ofNat 64 (96 * (v + 1)) := by
      show BinOp.apply .add .W64 (g 76) (BitVec.ofNat 64 96) = _
      rw [add64, g76, ← BitVec.ofNat_add]; rfl
    refine .done _ (.inr ⟨hu', _, step h hC hA hsA hoA sCut hm hpc hk hlim (by simp) (turnOwn hW hPl (n := 12) (by omega) (by decide) z3) ?_
      (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦ ⟨⟨hB, hPl, hT hsm⟩, q76, g56, g58⟩⟩)
    exact halfAl (env := (cV (pd b)).envAt k (gOf σV' env) st'.data) (o := 12 * (v + 1))
      rfl rfl hPl.g57 hPl.g59 (idx_eval (p := 56) (B := 8 * lo0 D rep j i) (s := .var 76) g56 q76) (idx_eval (p := 58) (B := 8 * (lo0 D rep j i + 3 * hf j)) (s := .var 76) g58 q76) 0 (by omega)
      (by omega)
  · have hu' : 4 * (v + 1) = hf j := by
      have := c5.symm.trans (conds_mem hcs hk1)
      simpa using this
    refine .done _ (.inl ⟨hu', _, step h hC hA hsA hoA sCut hm hpc hk hlim (by simp) noOwn (fun _ hq ↦ by cases hq)
      (tabBd hi.src rfl hA.p.con (show 18 < 47 by decide)) fun hsm ↦ ⟨hP.toBlk.congr fun _ _ ↦ rfl, ?_⟩⟩)
    have := hT hsm
    rw [show 12 * v + 12 = 3 * hf j by omega, ← h0, wBl_done z3 hlt] at this
    exact this

/-- **Its vector form**, to the block's end. -/
theorem vecLoop (hlt : i < (bls D rep j).length) (hj : j < D.k) (h0 : tw0 D rep j i = 0) : ∀ r u g st, 4 * (u + r + 1) = hf j →
    At2 k m0 (L (pd b)).F ((Cx R D m0 S).Out (L (pd b)).F) noH (cV (pd b)) (PB (Cx R D m0 S) (L (pd b)).N (Gj R D c) (VI R D c rep j i u)) g st →
    Eventually tr (AtT R D c rep j i m0 S k b) st := by
  intro r
  induction r with
  | zero =>
    intro u g st hu hA
    refine Eventually.bindR (vecTurn hp hl h hi hN hr hlt hj h0 (by omega) hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact .done _ h1
    · omega
  | succ r ih =>
    intro u g st hu hA
    refine Eventually.bindR (vecTurn hp hl h hi hN hr hlt hj h0 (by omega) hA) fun st1 h1 ↦ ?_
    rcases h1 with ⟨h1, -⟩ | ⟨-, g1, h1⟩
    · omega
    · exact ih (u + 1) g1 st1 (by omega) h1

end

end

end ProverX64V3Clmul.Whir.RunReplica
