module

public import ProverX64V3Clmul.Whir.SumStrips.Kit

/-!
# The sparse transform's second pass: the zero loops of a buffer

The code fills each new buffer with zeros. What the buffer then holds does not matter: `run_replica` writes all of it. `zeroRun`: the two loops and the last
element end, at the cut after them, for either buffer.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ofNat_inj conds_mem ev_eq ev_ult add64 sub64 mul64 and64)
open ProverX64V3Clmul.Whir.RunReplica (reg_sub noOwn at_of)

public section

variable {A : SumAt} {D : SumData} {c : Claim} {m : MachineData} {S : Nat} {bs : List (BitVec 64 × Nat)} {d : DataMem}

section
variable [Host] {k : Nat} {g : Nat → BitVec 64} {st : MachineState} {B : Cut2} {P : (Nat → BitVec 64) → DataMem → Prop}

/-- **A buffer's elements**, as the code computes them. -/
theorem nS_eval {env : Env} (h35 : env.vars 35 = BitVec.ofNat 64 D.rows) (h36 : env.vars 36 = BitVec.ofNat 64 16) : nS.eval env = BitVec.ofNat 64 (El D) := by
  show BinOp.apply .mul .W64 (env.vars 36) (env.vars 35) = _
  rw [mul64, h35, h36, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem nS_at (hA : AT A D c m S k bs d B P g st) : nS.eval (B.envAt k g st.data) = BitVec.ofNat 64 (El D) :=
  nS_eval (hA.p.con 35 (by decide) (show 35 < 40 by decide)) (hA.p.con 36 (by decide) (show 36 < 40 by decide))

omit [Host] in
/-- The rows are few. -/
theorem Clm.rows [Kraken.Labels] (h : Clm A D c m S) : 0 < D.rows ∧ D.rows < 2 ^ 50 := by
  have := h.inv.place.kept
  have e : D.keep = D.rows * 1024 := rfl
  exact ⟨Nat.two_pow_pos _, by omega⟩

omit [Host] in
/-- `n` bytes of a block are an own region. -/
theorem blkReg [Kraken.Labels] {b : BitVec 64 × Nat} (hb : b ∈ bs) (hN : NoWrap b.1 b.2) {o n : Nat} (hn : 0 < n) (ho : o + n ≤ b.2) :
    Reg (CX A D c m S bs d).Own (b.1 + BitVec.ofNat 64 o) n := reg_sub hN ho hn fun _ hq ↦ .inr ⟨b, hb, hq⟩

omit [Host] in
theorem own1 {x : Fx} {j n : Nat} {g : Nat → BitVec 64} (h : Reg x.Own (g j) n) : OwnOk x [(j, n)] g :=
  ⟨fun p hp ↦ by rw [List.mem_singleton] at hp; subst hp; exact h, List.pairwise_singleton ..⟩

omit [Host] in
/-- The limit of a cut's only own region. -/
theorem lim1 {B : Cut2} {j n o e : Nat} (hs : Shape L [] [(j, n)] B) (he : e ≤ n) : ∀ q ∈ [(13, o, e)], ∀ b n', (B.regions g)[q.1]? = some (b, n') → q.2.2 ≤ n' := by
  intro q hq b n' h
  rw [List.mem_singleton] at hq
  subst hq
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj ((hs.own_get (i := 0) rfl g).symm.trans h))
  exact he

theorem seven_eval {env : Env} {r : Nat} (h0 : 0 < r) (hr : r < 2 ^ 50) (h : nS.eval env = BitVec.ofNat 64 (r * 16)) : cA8.sevenS.eval env = BitVec.ofNat 64 7 := by
  show BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (nS.eval env) (BitVec.ofNat 64 (2 ^ 64 - 1)))) (BitVec.ofNat 64 7) = _
  rw [h, add64]
  have e : BitVec.ofNat 64 (r * 16) + BitVec.ofNat 64 (2 ^ 64 - 1) = BitVec.ofNat 64 (r * 16 - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_ofNat_of (by omega), toNat_ofNat_of (by decide), toNat_ofNat_of (by omega)]; omega
  rw [e]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, UnOp.apply, Sym.low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (7 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

variable {rt : Runtime} {ids : Prop} {tb : BitVec 64}

/-- **The zero loops of the block `b`**, at the cuts `A8`, `A7`, `A1`, to the cut `B`; `Q` is what else the ghosts say. -/
theorem zeroRun {A8 A7 A1 : Cut2} {b : BitVec 64 × Nat} {Q : (Nat → BitVec 64) → Prop} (hp : Placed code k) (hcl : Clm A D c m S) (hsg : Sg A D c m S bs d)
    (hb : b ∈ bs) (hbn : b.2 = 24 * El D) (hQ : ∀ g g', (∀ j, j ≠ 51 → j ≠ 52 → g' j = g j) → Q g → Q g')
    (w8 : walkOf A8 (ok8 A8 A7) = true) (w7 : walkOf A7 (ok7 A7 A1) = true) (w1 : walkOf A1 (okTo [] A1 B [(13, 0, 24)]) = true)
    (s8 : Shape L [] [(51, 192)] A8) (s7 : Shape L [] [(51, 24)] A7) (s1 : Shape L [] [(51, 24)] A1) (sB : Shape L [] [] B)
    (a8 : A8.aliases = [(.var 51, 13, 0)]) (a7 : A7.aliases = [(.var 51, 13, 0)]) (a1 : A1.aliases = [(.var 51, 13, 0)]) (aB : B.aliases = [])
    (b8 : A8.bounds = []) (b7 : A7.bounds = []) (b1 : A1.bounds = []) (bB : B.bounds = [])
    (hA : AT A D c m S k bs d A8 (fun g _ ↦ Q g ∧ g 51 = b.1 + BitVec.ofNat 64 (192 * 0) ∧ g 52 = BitVec.ofNat 64 (8 * (2 * D.rows - 1))) g st) :
    Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d B (fun g _ ↦ Q g) g st) st := by
  have hok := hcl.ok hsg hcl.mapped
  have hC : ConOk (CX A D c m S bs d) L (Gj A D) := conOk hcl
  obtain ⟨r0, r50⟩ := hcl.rows
  have hN := (hsg.blk b hb).1
  have e51 : El D = D.rows * 16 := rfl
  have hl := step_lift (rt := rt) (ids := ids) (tb := tb) (A := A) (D := D) (c := c) (m := m) (S := S) (bs := bs) (fun q ↦ sub_rd (d := d) (q := q)) (fun q ↦ sub_wr (d := d) (q := q))
  have al : ∀ {B' : Cut2} {n : Nat} (g : Nat → BitVec 64) (d' : MachineData), Shape L [] [(51, n)] B' → B'.aliases = [(.var 51, 13, 0)] →
      ∀ q ∈ B'.aliases, q.1.eval (B'.envAt k g d') = (B'.envAt k g d').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    intro B' n g d' hs ha q hq
    rw [ha, List.mem_singleton] at hq
    subst hq
    have e : (B'.envAt k g d').base 13 = g 51 := Env.base_eq (env := B'.envAt k g d') (hs.own_get (i := 0) rfl g)
    show g 51 = (B'.envAt k g d').base 13 + BitVec.ofInt 64 0
    rw [e]
    exact (BitVec.add_zero _).symm
  have keep : ∀ {σ : List (Nat × Sym)} {env : Env}, (∀ j, j ≠ 51 → j ≠ 52 → σ.lookup j = none) → Q env.vars → Q (gOf σ env) := fun {σ env} h hq ↦
    hQ _ _ (fun j h1 h2 ↦ ChunkWalk.gOf_none (h j h1 h2)) hq
  have k8 : ∀ j, j ≠ 51 → j ≠ 52 → σ8.lookup j = none := fun j h1 h2 ↦ by simp [σ8, List.lookup, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
  have k87 : ∀ j, j ≠ 51 → j ≠ 52 → σ87.lookup j = none := fun j h1 h2 ↦ by simp [σ87, List.lookup, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
  have k7 : ∀ j, j ≠ 51 → j ≠ 52 → σ7.lookup j = none := fun j h1 h2 ↦ by simp [σ7, List.lookup, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]
  have mv : ∀ {a : BitVec 64} {x n y : Nat}, a = b.1 + BitVec.ofNat 64 x → y = x + n → BinOp.apply .add .W64 a (BitVec.ofNat 64 n) = b.1 + BitVec.ofNat 64 y :=
    fun {a x n y} e hy ↦ by rw [add64, e, add_ofNat_add, hy]
  -- the last element
  have last : ∀ g st, AT A D c m S k bs d A1 (fun g _ ↦ Q g ∧ g 51 = b.1 + BitVec.ofNat 64 (24 * (El D - 1))) g st →
      Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d B (fun g _ ↦ Q g) g st) st := by
    intro g st hA
    obtain ⟨q0, g51⟩ := hA.p.p
    have ho : OwnOk (CX A D c m S bs d) [(51, 24)] g := own1 (by rw [g51]; exact blkReg hb hN (by decide) (by omega))
    refine walkAt hl hp hok hC s1 hA (by simp) ho w1 (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
    · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
    obtain ⟨i, hs, hk⟩ := at_of hk
    have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, hk⟩ := hk
    exact .done _ ⟨_, step hok hC hA s1 ho sB hm hpc hk (lim1 s1 (Nat.le_refl _)) (by simp) noOwn (fun q hq ↦ by rw [aB] at hq; cases hq) (fun q hq ↦ by rw [bB] at hq; cases hq)
      fun _ ↦ q0⟩
  -- the loop of one element at a turn
  have seven : ∀ r e g st, e + r + 1 = 7 → AT A D c m S k bs d A7 (fun g _ ↦ Q g ∧ g 51 = b.1 + BitVec.ofNat 64 (24 * (El D - 8 + e)) ∧ g 52 = BitVec.ofNat 64 (7 - e)) g st →
      Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d B (fun g _ ↦ Q g) g st) st := by
    intro r
    induction r with
    | zero => ?_
    | succ r ih => ?_
    all_goals
      intro e g st he hA
      obtain ⟨q0, g51, g52⟩ := hA.p.p
      have ho : OwnOk (CX A D c m S bs d) [(51, 24)] g := own1 (by rw [g51]; exact blkReg hb hN (by decide) (by omega))
      have left : (Sym.bin .sub .W64 (.var 52) (.lit 1)).eval (A7.envAt k g st.data) = BitVec.ofNat 64 (7 - (e + 1)) := by
        show BinOp.apply .sub .W64 (g 52) (BitVec.ofNat 64 1) = _
        rw [sub64, g52, show 7 - e = 7 - (e + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]
      have hc7 : more7.eval (A7.envAt k g st.data) = !decide (e + 1 = 7) := by
        show (!(SBool.cmp .eq .W64 _ _).eval _) = _
        rw [ev_eq, left]
        congr 1
        refine decide_eq_decide.mpr ⟨fun q ↦ ?_, fun q ↦ by rw [q]; rfl⟩
        have := ofNat_inj (b := 0) (by omega) (by decide) q
        omega
      have q51 : gOf σ7 (A7.envAt k g st.data) 51 = b.1 + BitVec.ofNat 64 (24 * (El D - 8 + (e + 1))) := mv g51 (by omega)
      refine walkAt hl hp hok hC s7 hA (by simp) ho w7 (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
      · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
      obtain ⟨i, hs, hk⟩ := at_of hk
      have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    · rcases hk with ⟨⟨h1, -⟩, -⟩ | ⟨⟨-, rfl⟩, hk⟩
      · have := hc7.symm.trans (conds_mem hcs h1)
        simp at this; omega
      · exact last _ _ (step hok hC hA s7 ho s1 hm hpc hk (lim1 s7 (Nat.le_refl _)) (by simp) (own1 (by rw [q51]; exact blkReg hb hN (by decide) (by omega)))
          (al _ _ s1 a1) (fun q hq ↦ by rw [b1] at hq; cases hq) fun _ ↦ ⟨keep k7 q0, by rw [q51]; congr 3; omega⟩)
    · rcases hk with ⟨⟨-, rfl⟩, hk⟩ | ⟨⟨h1, -⟩, -⟩
      · exact ih (e + 1) _ _ (by omega) (step hok hC hA s7 ho s7 hm hpc hk (lim1 s7 (Nat.le_refl _)) (by simp) (own1 (by rw [q51]; exact blkReg hb hN (by decide) (by omega)))
          (al _ _ s7 a7) (fun q hq ↦ by rw [b7] at hq; cases hq) fun _ ↦ ⟨keep k7 q0, q51, left⟩)
      · have := hc7.symm.trans (conds_mem hcs h1)
        simp at this; omega
  -- the loop of eight
  have eight : ∀ r u g st, u + r + 1 = 2 * D.rows - 1 →
      AT A D c m S k bs d A8 (fun g _ ↦ Q g ∧ g 51 = b.1 + BitVec.ofNat 64 (192 * u) ∧ g 52 = BitVec.ofNat 64 (8 * (2 * D.rows - 1 - u))) g st →
      Eventually (Tr rt A D c ids tb m S bs) (fun st ↦ ∃ g, AT A D c m S k bs d B (fun g _ ↦ Q g) g st) st := by
    intro r
    induction r with
    | zero => ?_
    | succ r ih => ?_
    all_goals
      intro u g st he hA
      obtain ⟨q0, g51, g52⟩ := hA.p.p
      have ho : OwnOk (CX A D c m S bs d) [(51, 192)] g := own1 (by rw [g51]; exact blkReg hb hN (by decide) (by omega))
      have left : (Sym.bin .add .W64 (.lit (2 ^ 64 - 8)) (.var 52)).eval (A8.envAt k g st.data) = BitVec.ofNat 64 (8 * (2 * D.rows - 1 - (u + 1))) := by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 8)) (g 52) = _
        rw [add64, g52]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, toNat_ofNat_of (by decide), toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]; omega
      have h7 := seven_eval r0 r50 (nS_at hA)
      have hns : noSeven.eval (A8.envAt k g st.data) = false := by
        rw [noSeven, ev_eq]
        show decide (BinOp.apply .and .W64 (cA8.sevenS.eval _) (cA8.sevenS.eval _) = BitVec.ofNat 64 0) = false
        rw [h7]; decide
      have hc8 : more8.eval (A8.envAt k g st.data) = !decide (u + 1 = 2 * D.rows - 1) := by
        show (!(SBool.cmp .eq .W64 _ _).eval _) = _
        rw [ev_eq, left]
        congr 1
        refine decide_eq_decide.mpr ⟨fun q ↦ ?_, fun q ↦ by rw [q, Nat.sub_self]; rfl⟩
        have := ofNat_inj (b := 0) (by omega) (by decide) q
        omega
      refine walkAt hl hp hok hC s8 hA (by simp) ho w8 (fun lf hk ↦ ?_) fun lf st' hk hm hcs hpc ↦ ?_
      · obtain ⟨i, hs, -⟩ := at_of hk; rw [hs]; trivial
      obtain ⟨i, hs, hk⟩ := at_of hk
      have hpc : st'.pc = Host.addrOf (k + i) := by rw [hs] at hpc; exact hpc
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hk
    · rcases hk with (hk | ⟨⟨h1, -⟩, -⟩) | ⟨⟨-, rfl⟩, hk⟩
      · exact absurd (hns.symm.trans (conds_mem hcs hk)) (by decide)
      · have := hc8.symm.trans (conds_mem hcs h1)
        simp at this; omega
      · have q51 : gOf σ87 (A8.envAt k g st.data) 51 = b.1 + BitVec.ofNat 64 (24 * (El D - 8 + 0)) := mv g51 (by omega)
        exact seven 6 0 _ _ (by omega) (step hok hC hA s8 ho s7 hm hpc hk (lim1 s8 (Nat.le_refl _)) (by simp) (own1 (by rw [q51]; exact blkReg hb hN (by decide) (by omega)))
          (al _ _ s7 a7) (fun q hq ↦ by rw [b7] at hq; cases hq) fun _ ↦ ⟨keep k87 q0, q51, h7⟩)
    · rcases hk with (hk | ⟨⟨-, rfl⟩, hk⟩) | ⟨⟨h1, -⟩, -⟩
      · exact absurd (hns.symm.trans (conds_mem hcs hk)) (by decide)
      · have q51 : gOf σ8 (A8.envAt k g st.data) 51 = b.1 + BitVec.ofNat 64 (192 * (u + 1)) := mv g51 (by omega)
        exact ih (u + 1) _ _ (by omega) (step hok hC hA s8 ho s8 hm hpc hk (lim1 s8 (Nat.le_refl _)) (by simp) (own1 (by rw [q51]; exact blkReg hb hN (by decide) (by omega)))
          (al _ _ s8 a8) (fun q hq ↦ by rw [b8] at hq; cases hq) fun _ ↦ ⟨keep k8 q0, q51, left⟩)
      · have := hc8.symm.trans (conds_mem hcs h1)
        simp at this; omega
  exact eight (2 * D.rows - 2) 0 g st (by omega) hA

end

end

end ProverX64V3Clmul.Whir.SumStrips
