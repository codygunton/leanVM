module

public import ProverX64V3Clmul.Whir.FillStrips.Start
public import ProverX64V3Clmul.Whir.FillStrips.Checks.Steps

/-!
# The sparse transform's first pass: the blocks of a step

- `bf`: the model's butterfly of a block. `DT`: the memory between two blocks.
- `sparseStep`: **a sparse step**, the blocks that `blocks` lists. `denseStep`: **a dense step**, all blocks of the window.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 sub64 mul64 xor64 ofNat_inj load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut tw bw bw_zero bw_done mulS_eval shrS_eval butterfly_size)
open ProverAsm.Model.Ntt (AdditiveNtt)
open ProverAsm.Model.Whir.Induce (transposeButterflyExt)

@[expose] public section

/-- **The model's butterfly** of block `j` of step `s`. -/
def bf (D : FillData) (w s : Nat) (T : Array E) (j : Nat) : Array E :=
  transposeButterflyExt ((AdditiveNtt.standard D.dim).twiddle (D.dim - 1 - s) (bn w s j)) T (2 * j * 2 ^ s) (2 ^ s)

/-- **The memory between two blocks.** -/
def DT (A : FillAt) (D : FillData) (c : Claim) (b1 b3 : BitVec 64 × Nat) (w : Nat) (f : Nat → BitVec 64) (n : Nat) (T : Array E) (d : DataMem) : Prop := Rst A D c b3 w f n d ∧ DW b1 (tw T) d

/-- **Before block `i` of a sparse step's `n`.** -/
structure BF (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w s n i : Nat) (g : Nat → BitVec 64) : Prop extends Stp D c b1 b2 b3 w false 0 s g where
  g57 : g 57 = b3.1 + BitVec.ofNat 64 (8 * i)
  g67 : g 67 = b3.1 + BitVec.ofNat 64 (8 * i)
  g68 : g 68 = b3.1 + BitVec.ofNat 64 (8 * n)

/-- **Before block `j` of a dense step.** -/
abbrev BD (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w s0 s j : Nat) (g : Nat → BitVec 64) : Prop :=
  Blk D c b1 b2 b3 w true s0 s j (BitVec.ofNat 64 j) (BitVec.ofNat 64 (1024 - 2 * 2 ^ s * j)) g

/-- **Before the dense step `s`**, `s0` the first one. -/
def BL (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w s0 s : Nat) (g : Nat → BitVec 64) : Prop := Bk D c b1 b2 b3 w g ∧ Nm ((98, 0, D.dim - s) :: deG D.dim s0 s) g

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b z : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w s s0 j n i : Nat} {g g' : Nat → BitVec 64}
  {f : Nat → BitVec 64} {T : Array E}

theorem cutI : ∀ b : Bool, ∀ s < 10, (cI0 s (pd b)).S.reg .rbx = some (v 81) ∧ (cI0 s (pd b)).S.reg .rdx = some (v 80) ∧
    ∀ q ∈ (cI false s (pd b)).regs, q = (.rbx, .lit (2 ^ s)) ∨ q = (.rdx, .lit (2 * 2 ^ s)) ∨ (cI0 s (pd b)).S.reg q.1 = some q.2 := by decide +kernel
theorem cutL : ∀ b : Bool, ∀ s < 10, (cL1 (v 103) s (pd b)).S.reg .rax = some (v 103) ∧
    (∀ q ∈ (cL1 (.lit (s + 1)) s (pd b)).regs, q = (.rax, .lit (s + 1)) ∨ (cL1 (v 103) s (pd b)).S.reg q.1 = some q.2) := by decide +kernel

theorem ble_f {x y : Nat} : Nat.ble x y = false ↔ ¬ x ≤ y := Bool.eq_false_iff.trans (not_congr (by rw [Nat.ble_eq]))

theorem dedup_len : ∀ l : List Nat, (ProverAsm.Model.Whir.Induce.dedupSorted l).length ≤ l.length
  | a :: b :: l => by
    have := dedup_len (b :: l)
    rw [ProverAsm.Model.Whir.Induce.dedupSorted]
    split
    · exact this.trans (Nat.le_succ _)
    · exact Nat.succ_le_succ this
  | [] => Nat.le_refl _
  | [_] => Nat.le_refl _

theorem bf_size (T : Array E) (j : Nat) : (bf D w s T j).size = T.size := butterfly_size _ _ _ _

theorem gOf_app {τ σ : List (Nat × Sym)} {i : Nat} [Kraken.Labels] {env : Env} (h : (τ.lookup i).isNone = true) : gOf (τ ++ σ) env i = gOf σ env i := by
  show (sv _ _).eval env = (sv _ _).eval env
  unfold sv; rw [List.lookup_append, Option.isNone_iff_eq_none.mp h]; rfl

/-- **The places that the walk leaves in the ghosts** it is read for. -/
theorem grabNum [Kraken.Labels] {env : Env} {X : Cut2} {SS : SState} {js : List Nat} {τ : List (Nat × Sym)} {N : Nat} {l f : List (Nat × Nat × Nat)} (h46 : env.vars 46 = BitVec.ofNat 64 N)
    (h49 : env.vars 49 = BitVec.ofNat 64 (N * (N + 1) / 2)) (hl : Nm l env.vars) (hx : numsOk (knT (kn0 N ++ l)) (grab X js SS) f = true)
    (hτ : (f.all fun q ↦ (τ.lookup q.1).isNone && Nat.ble q.2.1 54) = true) (hlow : ∀ i < 55, gOf (τ ++ grab X js SS) env i = env.vars i) : Nm f (gOf (τ ++ grab X js SS) env) := fun q hq ↦ by
  have h1 := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hτ q hq)
  obtain ⟨j, b, n⟩ := q
  have hk : ∀ i p, knT (kn0 N ++ l) i = some p → env.vars i = place env.vars p := fun i p hp ↦ by
    unfold knT at hp
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
    obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.mp hq
    have hm : (i, q) ∈ kn0 N ++ l := by rw [e]; simp
    rcases List.mem_append.mp hm with hm | hm
    · simp only [kn0, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h46.trans (place0 _ _).symm
      · exact h49.trans (place0 _ _).symm
    · exact hl _ hm
  refine (gOf_app h1.1).trans ((numsOk_at hk hx hq).trans ?_)
  show _ = place _ (b, _)
  unfold place; rw [hlow b (by have := Nat.ble_eq.mp h1.2; simp at this; omega)]

theorem allD_at {f : Nat → Bool} (h : allD f = true) (h1 : 10 ≤ n) (h2 : n ≤ 27) : f n = true := List.all_eq_true.mp h n (by rw [List.mem_range'_1]; omega)

theorem ofNat_sub' {x y : Nat} (h : y ≤ x) : BitVec.ofNat 64 x - BitVec.ofNat 64 y = BitVec.ofNat 64 (x - y) := by
  have e : BitVec.ofNat 64 x = BitVec.ofNat 64 (x - y) + BitVec.ofNat 64 y := by rw [← BitVec.ofNat_add]; congr 1; omega
  rw [e, BitVec.add_sub_cancel]

theorem subN_eval [Kraken.Labels] {env : Env} {a a' : Sym} {x y : Nat} (h : a.eval env = BitVec.ofNat 64 x) (h' : a'.eval env = BitVec.ofNat 64 y) (hy : y ≤ x) : (subS a a').eval env = BitVec.ofNat 64 (x - y) := by
  show BinOp.apply .sub .W64 _ _ = _
  rw [sub64, h, h', ofNat_sub' hy]

section
variable [Host]

theorem DT.keep (h : Hd A D c m S b1 b2 b3 w d) (hn : n ≤ cnt' D w) {d0 d' : DataMem} {env : Env} (hM : DT A D c b1 b3 w f n T d0) (hk : ∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = d0.get? q) :
    DT A D c b1 b3 w f n T d' :=
  have ks := keep0 (b1 := b1) (b2 := b2) (b3 := b3) h hk
  have := h.z1
  ⟨⟨hM.1.1.of h.clm (Nat.le_of_lt h.lt) fun q hq ↦ ks q (.inl hq), blk0 h hn hM.1.2 hk⟩, wa_keep hM.2 (h.sg.blk b1 (by simp)).1 (by omega) fun q hq ↦ ks q (.inr ⟨b1, by simp, hq⟩)⟩

omit [Host] in
theorem DT.bm (hM : DT A D c b1 b3 w f n T d) {t : BitVec 64} {B H : Nat} : BM (Rst A D c b3 w f n) b1 (tw T) t B H 0 d := ⟨hM.1, by rw [bw_zero]; exact hM.2⟩

omit [Host] in
/-- **The memory after a block.** -/
theorem DT.next (hT : T.size = 1024) (hs : s < 10) (hj : j < 2 ^ (9 - s)) (hM : BM (Rst A D c b3 w f n) b1 (tw T) (twd D s (bn w s j)) (3 * (2 * j * 2 ^ s)) (3 * 2 ^ s) (3 * 2 ^ s) d) :
    DT A D c b1 b3 w f n (bf D w s T j) d := by
  refine ⟨hM.1, ?_⟩
  have h1 := blk_le hs hj
  have := bw_done ((AdditiveNtt.standard D.dim).twiddle (D.dim - 1 - s) (bn w s j)) T (2 * j * 2 ^ s) (2 ^ s) (by omega)
  unfold bf; rw [← this]; exact hM.2

end

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {st st' : MachineState} {env : Env}

/-- The constants that the steps' numbers come from. -/
theorem num_consts (h : Clm A D c m S) (hc : ∀ j, 18 ≤ j → j < 50 → g j = Gj A D j) : g 46 = BitVec.ofNat 64 D.dim ∧ g 49 = BitVec.ofNat 64 (D.dim * (D.dim + 1) / 2) := by
  refine ⟨hc 46 (by decide) (by decide), (hc 49 (by decide) (by decide)).trans ?_⟩
  show BitVec.ofNat 64 (ProverAsm.Statement.Commit.nttEvals D.dim).length = _
  rw [evals_len, ProverAsm.Commit.X64.evalStart_eq _ _ (Nat.le_refl _)]
  congr 1
  have h27 := h.inv.fit.dim
  generalize D.dim = N at h27 ⊢
  interval_cases N <;> rfl

/-- The number of a step's first block in the layer. -/
theorem base_eval (h : Hd A D c m S b1 b2 b3 w d) (hs : s < 10) (e53 : env.vars 53 = BitVec.ofNat 64 w) : (base s).eval env = BitVec.ofNat 64 (w <<< 10 / 2 ^ (s + 1)) := by
  have hw := h.cnt.1
  have hl := (sizes h.clm.inv.fit).1
  have h27 := h.clm.inv.fit.dim
  have : D.wins ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) (by unfold FillData.dim at h27; omega)
  have e := shl_eval (env := env) (s := v 53) (n := 10) e53 (by decide) (by omega)
  rw [Nat.shiftLeft_eq]
  exact shrS_eval e (by omega) (by omega)

variable (hp : Placed code k) (h : Hd A D c m S b1 b2 b3 w d) (hb : padR m = b)
include hp h

/-- **A sparse step starts.** -/
theorem startU (hs : s < 10) (h0 : 0 < n) (hn : n ≤ cnt' D w) (hA : AT2 A D c m S k b b1 b2 b3 d (cU s (pd b)) (fun g d ↦ (Bk D c b1 b2 b3 w g ∧ g 62 = BitVec.ofNat 64 n) ∧ DT A D c b1 b3 w f n T d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cB false s (pd b)) (fun g d ↦ BF D c b1 b2 b3 w s n 0 g ∧ DT A D c b1 b3 w f n T d) g st) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sU : Shape (L (pd b)) [] [] (cU s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have sB : Shape (L (pd b)) [] [(57, 8)] (cB false s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨hB, g62⟩, hM⟩ := hA.p.p
  have h59 := h.cnt.2.2.1
  have h27 := h.clm.inv.fit.dim
  have nc := num_consts h.clm hA.p.con
  refine C0.run sU hA (by simp) noOwn (kU b s hs) ⟨?_, trivial⟩ ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  · refine (zero_eval (env := (cU s (pd b)).envAt k g st.data) (s := v 62)).trans (decide_eq_false fun e ↦ ?_)
    have e : BitVec.ofNat 64 n = BitVec.ofNat 64 0 := g62.symm.trans e
    exact absurd (ofNat_inj (by omega) (by omega) e) (by omega)
  · obtain ⟨hck, hx⟩ := (Bool.and_eq_true _ _).mp hck
    obtain ⟨hx1, hx2⟩ := (Bool.and_eq_true _ _).mp hx
    have low : ∀ i < 55, gOf ([(67, v 52), (57, v 52), (68, addS (v 52) (mulS (v 62) (.lit 8)))] ++ grab (cB false s (pd b)) (72 :: gsOf (stG false 0 0)) SS) ((cU s (pd b)).envAt k g st.data) i = g i := fun i hi ↦
      ChunkWalk.gOf_low (N := 55) (by rfl) _ hi
    have n1 := grabNum (τ := [(67, v 52), (57, v 52), (68, addS (v 52) (mulS (v 62) (.lit 8)))]) (env := (cU s (pd b)).envAt k g st.data) nc.1 nc.2 (l := []) (by intro _ h; cases h) (allD_at hx2 (by unfold FillData.dim; omega) h27) (by rfl) low
    have e0 : g 52 = b3.1 + BitVec.ofNat 64 (8 * 0) := hB.g52.trans (BitVec.add_zero _).symm
    have hF : BF D c b1 b2 b3 w s n 0 (gOf ([(67, v 52), (57, v 52), (68, addS (v 52) (mulS (v 62) (.lit 8)))] ++ grab (cB false s (pd b)) (72 :: gsOf (stG false 0 0)) SS) ((cU s (pd b)).envAt k g st.data)) :=
      { toBk := hB.of low, nm := n1, g72 := (congrArg (Sym.eval _) (beq_iff_eq.mp hx1)).trans (base_eval h hs hB.g53), dn := fun hz ↦ (by cases hz), g57 := e0, g67 := e0
        g68 := (addP (env := (cU s (pd b)).envAt k g st.data) (j := 52) e0 (mulS_eval (q := v 62) g62)).trans (by congr 2; omega) }
    refine .done _ (C0.to hA sU noOwn sB hm hpc hck (by simp) (by simp) (own3 h hF.g57 (n := 1) (by decide) (by omega)) (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨hF, hM.keep h hn hk⟩)
    have hq : q = (v 67, 22, 0) := List.mem_singleton.mp hq
    subst hq
    refine (hF.g67.trans hF.g57.symm).trans ?_
    show _ = Env.base _ 22 + BitVec.ofInt 64 0
    rw [Env.base_eq (sB.own_get (i := 0) rfl _)]; exact (BitVec.add_zero _).symm

include hb

/-- **A block of a sparse step.** -/
theorem blockF (hS : 1136 + rt.budget ≤ S) (hs : s < 10) (hi : i < n) (hn : n ≤ cnt' D w) (hf : f i = BitVec.ofNat 64 j) (hj : j < 2 ^ (9 - s))
    (hA : AT2 A D c m S k b b1 b2 b3 d (cB false s (pd b)) (fun g d ↦ BF D c b1 b2 b3 w s n i g ∧ DT A D c b1 b3 w f n T d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d false s (3 * (2 * j * 2 ^ s)) (twd D s (bn w s j))
      (fun g ↦ Blk D c b1 b2 b3 w false 0 s j (b3.1 + BitVec.ofNat 64 (8 * i)) (b3.1 + BitVec.ofNat 64 (8 * n)) g ∧ g 78 = twd D s (bn w s j)) (Rst A D c b3 w f n) (tw T)) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sB : Shape (L (pd b)) [] [(57, 8)] (cB false s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have s0' : Shape (L (pd b)) [(83, 8), (84, 8), (85, 8)] [] (cI0 s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have sI : Shape (L (pd b)) [(83, 8), (84, 8), (85, 8)] [] (cI false s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hF, hM⟩ := hA.p.p
  have hz3 := h.z3
  have h59 := h.cnt.2.2.1
  have hle := blk_le hs hj
  have hp2 := Nat.two_pow_pos s
  have hN := bn_lt h.cnt.1 hs hj
  have hN64 : bn w s j < 2 ^ 27 := Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by have := h.clm.inv.fit.dim; omega))
  have h73 := stp_at hF.toStp hA.p.con
  have hl : ld0.eval ((cB false s (pd b)).envAt k g st.data) = BitVec.ofNat 64 j := (ld3 sB hF.g57 (l := 0) (hM.1.2 i hi)).trans hf
  generalize hX : 2 * j * 2 ^ s = X at hle
  have d1 : (dbl s).eval ((cB false s (pd b)).envAt k g st.data) = BitVec.ofNat 64 X := by
    have e : (j + j) * 2 ^ s = X := by rw [← hX, Nat.two_mul]
    rw [← e]; exact shl_eval (add_eval hl hl) (by omega) (by omega)
  have d2 : (dbl2 s).eval ((cB false s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (X + 2 * 2 ^ s) := by
    have e : (j * 2 + 2) * 2 ^ s = X + 2 * 2 ^ s := by rw [← hX, Nat.add_mul, Nat.mul_comm j 2]
    rw [← e]; exact shl_eval (add_eval (mulS_eval hl) rfl) (by omega) (by omega)
  have d3 : (subS (dbl2 s) (dbl s)).eval ((cB false s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (2 * 2 ^ s) := Eq.trans (subN_eval d2 d1 (by omega)) (by congr 1; omega)
  have d4 : (el3 s).eval ((cB false s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (3 * X) := (add_eval d1 (mulS_eval d1)).trans (by congr 1; omega)
  have d5 : (hfS s).eval ((cB false s (pd b)).envAt k g st.data) = b1.1 + BitVec.ofNat 64 (8 * (3 * X)) := by
    refine (addP (x := 0) (hF.g50.trans (BitVec.add_zero _).symm) (mulS_eval d4)).trans ?_
    congr 2; omega
  refine C0.run sB hA (by simp) (own3 h hF.g57 (n := 1) (by decide) (by omega)) (kB b false s hs) ⟨?_, ?_, ?_, trivial⟩ ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  · exact (lt_eval d2 d1 (by omega) (by omega)).trans (decide_eq_false (by omega))
  · exact (gt_eval d2 (s' := .lit 1024) rfl (by omega) (by decide)).trans (decide_eq_false (by omega))
  · exact (lt_eval d3 (s' := .lit (2 ^ s)) rfl (by omega) (by omega)).trans (decide_eq_false (by omega))
  · have hi69 : (addS (v 72) ld0).eval ((cB false s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (bn w s j) := add_eval (env := (cB false s (pd b)).envAt k g st.data) (s := v 72) hF.g72 hl
    have hT := T3.new (env := (cB false s (pd b)).envAt k g st.data) (σ := [(56, hfS s), (58, lp (hfS s) (24 * 2 ^ s)), (80, subS (dbl2 s) (dbl s)), (81, subS (subS (dbl2 s) (dbl s)) (.lit (2 ^ s))), (82, dbl s),
      (92, el3 s), (69, addS (v 72) ld0)] ++ tab3 (addS (v 72) ld0) (v 73)) h73 hi69 (by omega) ⟨rfl, rfl, rfl, rfl⟩
    refine Exists.elim (C0.to (own := []) (P' := fun g d ↦ (T3 A s (bn w s j) g ∧ g 80 = BitVec.ofNat 64 (2 * 2 ^ s) ∧ g 81 = BitVec.ofNat 64 (2 ^ s)) ∧
      Blk D c b1 b2 b3 w false 0 s j (b3.1 + BitVec.ofNat 64 (8 * i)) (b3.1 + BitVec.ofNat 64 (8 * n)) g ∧ DT A D c b1 b3 w f n T d) hA sB (own3 h hF.g57 (n := 1) (by decide) (by omega)) s0' hm hpc
      ((Bool.and_eq_true _ _).mp hck).1 (by simp) (hT.reg h hs hN) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
      fun hk ↦ ⟨⟨hT, d3, (subN_eval d3 (a' := .lit (2 ^ s)) rfl (by omega)).trans (by congr 1; omega)⟩, ?_, hM.keep h hn hk⟩) fun g1 h1 ↦ ?_
    · refine ⟨hF.toStp.of fun i _ h2 h3 h4 h5 ↦ gOf_out pB (by rfl) ?_, by rw [hX]; exact d5, ?_, hF.g67, hF.g68, fun _ ↦ by rw [hX]; exact d4⟩
      · simp only [pB, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        have e : ∀ x y, Nat.ble x y = false ↔ ¬ x ≤ y := fun _ _ ↦ ble_f
        rw [e, e, e, e]; omega
      · show BinOp.apply .add .W64 ((hfS s).eval _) (BitVec.ofNat 64 (24 * 2 ^ s)) = _
        rw [hX, add64, d5, add_ofNat_add]; congr 2; omega
    · obtain ⟨⟨hT1, g80, g81⟩, hQ1, hM1⟩ := h1.p.p
      obtain ⟨r1, r2, r3⟩ := cutI b s hs
      have h2 := rewrite (regs := (cI false s (pd b)).regs) (words := (cI false s (pd b)).words) (al := (cI false s (pd b)).aliases) (bd := []) h1
        (fun p hp ↦ h1.m.labels p.1 p.2 ((by cases b <;> decide : ∀ p ∈ (L (pd b)).labs, (L (pd b)).labs.lookup p.1 = some p.2) p hp))
        (fun q hq ↦ by
          rcases r3 q hq with rfl | rfl | h
          · exact ⟨_, r1, g81⟩
          · exact ⟨_, r2, g80⟩
          · exact ⟨_, h, rfl⟩)
        (fun q hq ↦ ⟨q.v, hq, rfl⟩) (T3.al (z := false) s0' hT1 (by omega) (stp_at hQ1.toStp h1.p.con)) fun _ hq ↦ by cases hq
      subst hX
      exact fromI (z := false) hp h hb hS hs hj hn (weaken h2 fun q ↦ ⟨q.1.1, q.2.1, q.2.2.bm⟩)

omit hb in
/-- **After a block of a sparse step**: the next, or the step's end. -/
theorem endF (hs : s < 10) (hi : i < n) (hn : n ≤ cnt' D w)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cZ false s (pd b)) (fun g d ↦ BF D c b1 b2 b3 w s n i (fun x ↦ if x = 57 then g 67 else g x) ∧ DT A D c b1 b3 w f n T d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ (i + 1 < n ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cB false s (pd b)) (fun g d ↦ BF D c b1 b2 b3 w s n (i + 1) g ∧ DT A D c b1 b3 w f n T d) g st) ∨
      (i + 1 = n ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (if s < 9 then cT (s + 1) (pd b) else cF1 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w T d) g st)) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sZ : Shape (L (pd b)) [] [] (cZ false s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have sB : Shape (L (pd b)) [] [(57, 8)] (cB false s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hF, hM⟩ := hA.p.p
  have h59 := h.cnt.2.2.1
  have g67 : g 67 = b3.1 + BitVec.ofNat 64 (8 * i) := hF.g67
  have g68 : g 68 = b3.1 + BitVec.ofNat 64 (8 * n) := hF.g68
  have hB : Bk D c b1 b2 b3 w g := hF.toBk.of fun i hi ↦ (ite_eq_right (by omega)).symm
  have g46 : g 46 = BitVec.ofNat 64 D.dim := hA.p.con 46 (by decide) (show 46 < 50 by decide)
  have nx : (pl (v 67) 8).eval ((cZ false s (pd b)).envAt k g st.data) = b3.1 + BitVec.ofNat 64 (8 * (i + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 67) = _
    rw [add64, BitVec.add_comm, g67, add_ofNat_add]; congr 2
  have ce : (eqS (pl (v 67) 8) (v 68)).eval ((cZ false s (pd b)).envAt k g st.data) = decide (i + 1 = n) := by
    rw [ev_eq, nx]; refine decide_eq_decide.mpr ?_
    show _ = g 68 ↔ _
    rw [g68, BitVec.add_right_inj]
    exact ⟨fun e ↦ by have := ofNat_inj (by omega) (by omega) e; omega, fun e ↦ by rw [e]⟩
  have next : ∀ SS st', Match ((cZ false s (pd b)).envAt k g st.data) SS st'.data → (Ed.to (L (pd b)) (cZ false s (pd b)) (cB false s (pd b)) [(67, pl (v 67) 8), (57, pl (v 67) 8)] [(eqS (pl (v 67) 8) (v 68), false)]).chk SS = true →
      st'.pc = Host.addrOf (k + (cB false s (pd b)).i) → i + 1 < n → ∃ g, AT2 A D c m S k b b1 b2 b3 d (cB false s (pd b)) (fun g d ↦ BF D c b1 b2 b3 w s n (i + 1) g ∧ DT A D c b1 b3 w f n T d) g st' := fun SS st' hm hck hpc hi1 ↦ by
    have hF' : BF D c b1 b2 b3 w s n (i + 1) (gOf [(67, pl (v 67) 8), (57, pl (v 67) 8)] ((cZ false s (pd b)).envAt k g st.data)) :=
      { toStp := hF.toStp.of fun i _ h2 _ _ _ ↦ (ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr (show i ≠ 67 by omega), beq_eq_false_iff_ne.mpr (show i ≠ 57 by omega)])).trans (ite_eq_right (by omega)).symm
        g57 := nx, g67 := nx, g68 := g68 }
    refine C0.to hA sZ noOwn sB hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) (own3 h hF'.g57 (n := 1) (by decide) (by omega)) (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨hF', hM.keep h hn hk⟩
    have hq : q = (v 67, 22, 0) := List.mem_singleton.mp hq
    subst hq
    refine (hF'.g67.trans hF'.g57.symm).trans ?_
    show _ = Env.base _ 22 + BitVec.ofInt 64 0
    rw [Env.base_eq (sB.own_get (i := 0) rfl _)]; exact (BitVec.add_zero _).symm
  have cN : ∀ {P : Prop}, (i + 1 = n → P) → ((eqS (pl (v 67) 8) (v 68)).eval ((cZ false s (pd b)).envAt k g st.data) = true → P) := fun hP e ↦ hP (of_decide_eq_true (ce.symm.trans e))
  have cB' : (eqS (pl (v 67) 8) (v 68)).eval ((cZ false s (pd b)).envAt k g st.data) = false → i + 1 < n := fun e ↦ by have := of_decide_eq_false (ce.symm.trans e); omega
  have hZ := kZ b false s hs
  have hD : D.dim = D.R + D.k + 10 := rfl
  by_cases h9 : s < 9
  · rw [show dZ false s = [] by simp [dZ, show ¬ 9 ≤ s by omega], show eZ false s (pd b) = [.to (L (pd b)) (cZ false s (pd b)) (cT (s + 1) (pd b)) [] [(eqS (pl (v 67) 8) (v 68), true)],
      .to (L (pd b)) (cZ false s (pd b)) (cB false s (pd b)) [(67, pl (v 67) 8), (57, pl (v 67) 8)] [(eqS (pl (v 67) 8) (v 68), false)]] by simp [eZ, show ¬ 9 ≤ s by omega]] at hZ
    refine C0.run sZ hA (by simp) noOwn hZ trivial ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ .done _ (.inl ⟨cB' c1, next SS st' hm hck hpc (cB' c1)⟩)⟩, trivial⟩
    refine .done _ (.inr ⟨cN id c1, ?_⟩)
    rw [ite_eq_left h9]
    exact C0.to (own := []) hA sZ noOwn (show Shape (L (pd b)) [] [] (cT (s + 1) (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
      fun hk ↦ ⟨hB.of fun _ _ ↦ rfl, have := hM.keep h hn hk; ⟨this.1.1, this.2⟩⟩
  · obtain rfl : s = 9 := by omega
    refine C0.run sZ hA (by simp) noOwn hZ ⟨?_, trivial⟩ ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ .done _ (.inl ⟨cB' c1, next SS st' hm hck hpc (cB' c1)⟩)⟩, trivial⟩
    · have h27 := h.clm.inv.fit.dim
      have e1 := subN_eval (env := (cZ false 9 (pd b)).envAt k g st.data) (a := v 46) (a' := .lit 10) g46 rfl (by omega)
      exact congrArg (!·) ((lt_eval e1 e1 (by omega) (by omega)).trans (decide_eq_false (Nat.lt_irrefl _)))
    · refine .done _ (.inr ⟨cN id c1, ?_⟩)
      rw [ite_eq_right (by decide)]
      exact C0.to (own := []) hA sZ noOwn (show Shape (L (pd b)) [] [] (cF1 (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
        fun hk ↦ ⟨hB.of fun _ _ ↦ rfl, have := hM.keep h hn hk; ⟨this.1.1, this.2⟩⟩

/-- **The blocks of a sparse step**, `i` of them done. -/
theorem sparseLoop (hS : 1136 + rt.budget ≤ S) (hs : s < 10) {l : List Nat} (hl : l.length ≤ cnt' D w) (hlt : ∀ x ∈ l, x < 2 ^ (9 - s)) (hT : T.size = 1024) : ∀ r i g st, i + r + 1 = l.length →
    AT2 A D c m S k b b1 b2 b3 d (cB false s (pd b)) (fun g d ↦ BF D c b1 b2 b3 w s l.length i g ∧ DT A D c b1 b3 w (fun i ↦ BitVec.ofNat 64 (l.getD i 0)) l.length ((l.take i).foldl (bf D w s) T) d) g st →
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (if s < 9 then cT (s + 1) (pd b) else cF1 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w (l.foldl (bf D w s) T) d) g st) st := by
  intro r
  have sz : ∀ l' : List Nat, (l'.foldl (bf D w s) T).size = 1024 := fun l' ↦ by
    induction l' using List.reverseRecOn with
    | nil => exact hT
    | append_singleton l' x ih => rw [List.foldl_append, List.foldl_cons, List.foldl_nil, bf_size, ih]
  have tk : ∀ i, (hi : i < l.length) → bf D w s ((l.take i).foldl (bf D w s) T) (l.getD i 0) = (l.take (i + 1)).foldl (bf D w s) T := fun i hi ↦ by
    rw [List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons, List.foldl_nil, List.getD_eq_getElem _ _ hi]
  induction r with
  | zero | succ r ih =>
    intro i g st hr hA
    have hi : i < l.length := by omega
    have hj : l.getD i 0 < 2 ^ (9 - s) := by rw [List.getD_eq_getElem _ _ hi]; exact hlt _ (List.getElem_mem hi)
    refine Eventually.bindR (blockF (j := l.getD i 0) hp h hb hS hs hi hl rfl hj hA) fun st1 ⟨g1, h1⟩ ↦ ?_
    refine Eventually.bindR (endF (i := i) (n := l.length) hp h hs hi hl (weaken h1 fun ⟨⟨hQ, _⟩, hM⟩ ↦ ⟨?_, tk i hi ▸ DT.next (sz _) hs hj hM⟩)) fun st2 h2 ↦ ?_
    · exact { toStp := hQ.toStp.of fun i _ h2 _ _ _ ↦ ite_eq_right (by omega), g57 := hQ.g67, g67 := hQ.g67, g68 := hQ.g68 }
    · first
      | (rcases h2 with h2 | ⟨e, g2, h2⟩
         · omega
         · rw [e, List.take_length] at h2; exact .done _ ⟨g2, h2⟩)
      | (rcases h2 with ⟨-, g2, h2⟩ | ⟨e, -⟩
         · exact ih (i + 1) g2 st2 (by omega) h2
         · omega)

/-- **A sparse step.** -/
theorem sparseStep (hS : 1136 + rt.budget ≤ S) (hs : s < 10) (hT : T.size = 1024)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cU s (pd b)) (fun g d ↦ (Bk D c b1 b2 b3 w g ∧ g 62 = BitVec.ofNat 64 (bls D w s).length) ∧
      Mm A D c b1 w T d ∧ WA b3.1 (fun i ↦ BitVec.ofNat 64 ((bls D w s).getD i 0)) (bls D w s).length d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (if s < 9 then cT (s + 1) (pd b) else cF1 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w ((bls D w s).foldl (bf D w s) T) d) g st) st := by
  obtain ⟨-, hlt, -⟩ := h.bls hs
  have h0 : 0 < (bls D w s).length := by
    have hc := h.cnt.2.1
    have : lp' D w 0 / 2 ^ (s + 1) ∈ bls D w s := (ProverAsm.Model.Whir.Induce.mem_dedupSorted_mergeSort _ _).2 (by
      rw [h.loc_eq]; exact List.mem_map.2 ⟨0, List.mem_range.2 hc, rfl⟩)
    exact List.length_pos_of_mem this
  have hn : (bls D w s).length ≤ cnt' D w := by
    have := dedup_len ((locL D w).map (· >>> (s + 1))).mergeSort
    rw [List.length_mergeSort, List.length_map] at this
    unfold locL at this; rw [List.length_map, h.own_len] at this; exact this
  refine Eventually.bindR (startU hp h hs h0 hn (weaken hA fun q ↦ ⟨q.1, ⟨q.2.1.kd, q.2.2⟩, q.2.1.dw⟩)) fun st1 ⟨g1, h1⟩ ↦ ?_
  exact sparseLoop hp h hb hS hs hn hlt hT ((bls D w s).length - 1) 0 g1 st1 (by omega) h1

#guard_axioms sparseStep

omit hb in
/-- **The dense steps start.** -/
theorem startD (hs : s < 10) (hA : AT2 A D c m S k b b1 b2 b3 d (cD s (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ DT A D c b1 b3 w f 0 T d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cL s (pd b)) (fun g d ↦ BL D c b1 b2 b3 w s s g ∧ DT A D c b1 b3 w f 0 T d) g st) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  obtain ⟨hB, hM⟩ := hA.p.p
  have h27 := h.clm.inv.fit.dim
  have hD : D.dim = D.R + D.k + 10 := rfl
  have nc := num_consts h.clm hA.p.con
  refine C0.run (show Shape (L (pd b)) [] [] (cD s (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) hA (by simp) noOwn (kD b s hs) ⟨?_, trivial⟩ ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  · have e1 := subN_eval (env := (cD s (pd b)).envAt k g st.data) (a := v 46) (a' := .lit 10) nc.1 rfl (by omega)
    refine congrArg (!·) ?_
    by_cases h0 : s = 0
    · rw [ite_eq_left h0]; exact (lt_eval e1 (s' := v 46) nc.1 (by omega) (by omega)).trans (decide_eq_true (by omega))
    · rw [ite_eq_right h0]
      exact (lt_eval e1 (subN_eval (env := (cD s (pd b)).envAt k g st.data) (a := v 46) (a' := .lit s) nc.1 rfl (by omega)) (by omega) (by omega)).trans (decide_eq_true (by omega))
  · obtain ⟨hck, hx⟩ := (Bool.and_eq_true _ _).mp hck
    have low : ∀ i < 55, gOf ([] ++ grab (cL s (pd b)) [93, 94, 95, 96, 97, 98] SS) ((cD s (pd b)).envAt k g st.data) i = g i := fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi
    have n1 := grabNum (τ := []) (env := (cD s (pd b)).envAt k g st.data) nc.1 nc.2 (l := []) (by intro _ h; cases h) (allD_at hx (by omega) h27) (by rfl) low
    exact .done _ (C0.to (own := []) hA (show Shape (L (pd b)) [] [] (cD s (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) noOwn (show Shape (L (pd b)) [] [] (cL s (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) hm hpc hck (by simp) (by simp) noOwn
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨⟨hB.of low, n1⟩, hM.keep h (Nat.zero_le _) hk⟩)

omit hb in
/-- **A dense step starts.** -/
theorem startB (hs : s < 10) (h0 : s0 ≤ s) (hA : AT2 A D c m S k b b1 b2 b3 d (cL s (pd b)) (fun g d ↦ BL D c b1 b2 b3 w s0 s g ∧ DT A D c b1 b3 w f 0 T d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cB true s (pd b)) (fun g d ↦ BD D c b1 b2 b3 w s0 s 0 g ∧ DT A D c b1 b3 w f 0 T d) g st) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  obtain ⟨⟨hB, hN⟩, hM⟩ := hA.p.p
  have h27 := h.clm.inv.fit.dim
  have hD : D.dim = D.R + D.k + 10 := rfl
  have nc := num_consts h.clm hA.p.con
  have sL1 : Shape (L (pd b)) [] [] (cL1 (v 103) s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  refine C0.run (show Shape (L (pd b)) [] [] (cL s (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) hA (by simp) noOwn (kL b s hs) trivial ⟨⟨trivial, fun _ SS st1 hm hck hpc ↦ ?_⟩, trivial⟩
  obtain ⟨hck, hx⟩ := (Bool.and_eq_true _ _).mp hck
  have low : ∀ i < 99, gOf ([] ++ grab (cL1 (v 103) s (pd b)) [99, 103] SS) ((cL s (pd b)).envAt k g st.data) i = g i := fun i hi ↦ ChunkWalk.gOf_low (N := 99) (by rfl) _ hi
  have n1 := grabNum (τ := []) (env := (cL s (pd b)).envAt k g st.data) nc.1 nc.2 (l := [(98, 0, D.dim - s)]) (fun q hq ↦ hN q (by rw [List.mem_singleton.mp hq]; exact List.mem_cons_self)) (allD_at hx (by omega) h27) (by rfl)
    fun i hi ↦ low i (by omega)
  refine Exists.elim (C0.to (own := []) (P' := fun g d ↦ (Bk D c b1 b2 b3 w g ∧ Nm (dnS D.dim s0 s) g ∧ g 103 = BitVec.ofNat 64 (s + 1)) ∧ DT A D c b1 b3 w f 0 T d) hA
    (show Shape (L (pd b)) [] [] (cL s (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) noOwn sL1 hm hpc hck (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
    fun hk ↦ ⟨⟨hB.of fun i hi ↦ low i (by omega), ?_, (n1 (103, 0, s + 1) (by simp)).trans (place0 _ _)⟩, hM.keep h (Nat.zero_le _) hk⟩) fun g1 h1 ↦ ?_
  · have hN' : Nm ((98, 0, D.dim - s) :: deG D.dim s0 s) (gOf ([] ++ grab (cL1 (v 103) s (pd b)) [99, 103] SS) ((cL s (pd b)).envAt k g st.data)) := hN.of fun q hq ↦ by
      have : q.1 < 99 ∧ q.2.1 < 99 := by revert q; simp [deG]
      exact ⟨low _ this.1, low _ this.2⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hN' _ List.mem_cons_self
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact n1 _ (by simp)
      · exact hN' _ (List.mem_cons_of_mem _ hq)
  obtain ⟨⟨hB1, hN1, g103⟩, hM1⟩ := h1.p.p
  obtain ⟨r1, r2⟩ := cutL b s hs
  have h2 := rewrite (regs := (cL1 (.lit (s + 1)) s (pd b)).regs) (words := (cL1 (.lit (s + 1)) s (pd b)).words) (al := []) (bd := []) h1
    (fun p hp ↦ h1.m.labels p.1 p.2 ((by cases b <;> decide : ∀ p ∈ (L (pd b)).labs, (L (pd b)).labs.lookup p.1 = some p.2) p hp))
    (fun q hq ↦ by
      rcases r2 q hq with rfl | h
      · exact ⟨_, r1, g103⟩
      · exact ⟨_, h, rfl⟩)
    (fun q hq ↦ ⟨q.v, hq, rfl⟩) (fun _ hq ↦ by cases hq) fun _ hq ↦ by cases hq
  have h2 : AT2 A D c m S k b b1 b2 b3 d (cL1 (.lit (s + 1)) s (pd b)) (fun g d ↦ (Bk D c b1 b2 b3 w g ∧ Nm (dnS D.dim s0 s) g ∧ g 103 = BitVec.ofNat 64 (s + 1)) ∧ DT A D c b1 b3 w f 0 T d) g1 st1 := h2
  have sL : Shape (L (pd b)) [] [] (cL1 (.lit (s + 1)) s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have nc := num_consts h.clm h2.p.con
  refine C0.run sL h2 (by simp) noOwn (kL1 b s hs) trivial ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  obtain ⟨hck, hx⟩ := (Bool.and_eq_true _ _).mp hck
  obtain ⟨hx1, hx2⟩ := (Bool.and_eq_true _ _).mp hx
  have hx2 := List.all_eq_true.mp (allD_at hx2 (by omega) h27) s0 (List.mem_range.2 (by omega))
  have out : ∀ i, (Nat.ble 55 i && !(Nat.ble 93 i && Nat.ble i 99)) = false → gOf ([(67, .lit 0), (56, v 50)] ++ grab (cB true s (pd b)) (72 :: gsOf (stG true 0 0)) SS) ((cL1 (.lit (s + 1)) s (pd b)).envAt k g1 st1.data) i = g1 i :=
    fun i hi ↦ gOf_out (env := (cL1 (.lit (s + 1)) s (pd b)).envAt k g1 st1.data) (fun i ↦ Nat.ble 55 i && !(Nat.ble 93 i && Nat.ble i 99)) (by rfl) hi
  have low : ∀ i < 55, gOf ([(67, .lit 0), (56, v 50)] ++ grab (cB true s (pd b)) (72 :: gsOf (stG true 0 0)) SS) ((cL1 (.lit (s + 1)) s (pd b)).envAt k g1 st1.data) i = g1 i := fun i hi ↦
    out i (by rw [show Nat.ble 55 i = false from ble_f.mpr (by omega)]; rfl)
  have n1 := grabNum (τ := [(67, .lit 0), (56, v 50)]) (env := (cL1 (.lit (s + 1)) s (pd b)).envAt k g1 st1.data) nc.1 nc.2 (l := dnS D.dim s0 s) hN1 hx2 (by rfl) low
  have g50 := (low 50 (by decide)).trans hB1.g50
  have hF : BD D c b1 b2 b3 w s0 s 0 (gOf ([(67, .lit 0), (56, v 50)] ++ grab (cB true s (pd b)) (72 :: gsOf (stG true 0 0)) SS) ((cL1 (.lit (s + 1)) s (pd b)).envAt k g1 st1.data)) :=
    { toBk := hB1.of low
      nm := fun q hq ↦ n1 q (by revert q; simp [stS, stG])
      g72 := (congrArg (Sym.eval _) (beq_iff_eq.mp hx1)).trans (base_eval h hs hB1.g53)
      dn := fun _ ↦ hN1.of fun q hq ↦ by
        have : q.2.1 < 55 ∧ (Nat.ble 55 q.1 && !(Nat.ble 93 q.1 && Nat.ble q.1 99)) = false := by revert q; simp [dnS, deG]
        exact ⟨out _ this.2, low _ this.1⟩
      g56 := hB1.g50.trans (by rw [Nat.mul_zero, Nat.zero_mul]; exact (BitVec.add_zero _).symm)
      g58 := by
        refine (n1 (58, 50, 24 * 2 ^ s) (by simp [stG])).trans ?_
        show gOf _ _ 50 + _ = _
        have e : 24 * 2 ^ s = 8 * (3 * (2 * 0 * 2 ^ s) + 3 * 2 ^ s) := by rw [Nat.mul_zero, Nat.zero_mul]; omega
        rw [g50]; exact congrArg (b1.1 + BitVec.ofNat 64 ·) e
      g67 := rfl
      g68 := (n1 (68, 0, 1024) (by simp [stG])).trans ((place0 _ _).trans (by rw [Nat.mul_zero]))
      g92 := fun hz ↦ by cases hz }
  exact .done _ (C0.to (own := []) h2 sL noOwn (show Shape (L (pd b)) [] [] (cB true s (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) hm hpc hck (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
    fun hk ↦ ⟨hF, hM1.keep h (Nat.zero_le _) hk⟩)

/-- **A block of a dense step.** -/
theorem blockD (hS : 1136 + rt.budget ≤ S) (hs : s < 10) (hj : j < 2 ^ (9 - s))
    (hA : AT2 A D c m S k b b1 b2 b3 d (cB true s (pd b)) (fun g d ↦ BD D c b1 b2 b3 w s0 s j g ∧ DT A D c b1 b3 w f 0 T d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d true s (3 * (2 * j * 2 ^ s)) (twd D s (bn w s j))
      (fun g ↦ BD D c b1 b2 b3 w s0 s j g ∧ g 78 = twd D s (bn w s j)) (Rst A D c b3 w f 0) (tw T)) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sB : Shape (L (pd b)) [] [] (cB true s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have sI : Shape (L (pd b)) [(83, 8), (84, 8), (85, 8)] [] (cI true s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hF, hM⟩ := hA.p.p
  have hN := bn_lt h.cnt.1 hs hj
  have hN64 : bn w s j < 2 ^ 27 := Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by have := h.clm.inv.fit.dim; omega))
  have h73 := stp_at hF.toStp hA.p.con
  refine C0.run sB hA (by simp) noOwn (kB b true s hs) trivial ⟨⟨trivial, fun _ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  have hi69 : (addS (v 72) (v 67)).eval ((cB true s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (bn w s j) := add_eval (env := (cB true s (pd b)).envAt k g st.data) (s := v 72) (s' := v 67) hF.g72 hF.g67
  have hT := T3.new (env := (cB true s (pd b)).envAt k g st.data) (σ := (69, addS (v 72) (v 67)) :: tab3 (addS (v 72) (v 67)) (v 73)) h73 hi69 (by omega) ⟨rfl, rfl, rfl, rfl⟩
  have hF' : BD D c b1 b2 b3 w s0 s j (gOf ((69, addS (v 72) (v 67)) :: tab3 (addS (v 72) (v 67)) (v 73)) ((cB true s (pd b)).envAt k g st.data)) := hF.of fun i _ _ _ _ _ _ h7 h8 ↦
    gOf_out (env := (cB true s (pd b)).envAt k g st.data) (fun i ↦ i == 69 || i == 83 || i == 84 || i == 85) (by rfl) (by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega)
  exact Exists.elim (C0.to (own := []) (P' := fun g d ↦ T3 A s (bn w s j) g ∧ PW A D c b1 b2 b3 w true s0 s j _ _ f 0 (tw T) (twd D s (bn w s j)) g d) hA sB noOwn sI hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp)
    (hT.reg h hs hN) noOwn (T3.al (z := true) sI hT (by omega) (stp_at hF'.toStp fun j h1 h2 ↦ (ChunkWalk.gOf_low (N := 50) (by rfl) _ h2).trans (hA.p.con j h1 h2))) (fun _ hq ↦ by cases hq)
    fun hk ↦ ⟨hT, hF', (hM.keep h (Nat.zero_le _) hk).bm⟩) fun g1 h1 ↦ fromI (z := true) hp h hb hS hs hj (Nat.zero_le _) h1

omit hb in
/-- **After a block of a dense step**: the next, or the next step, or the steps' end. -/
theorem endD (hs : s < 10) (h0 : s0 ≤ s) (hj : j < 2 ^ (9 - s))
    (hA : AT2 A D c m S k b b1 b2 b3 d (cZ true s (pd b)) (fun g d ↦ BD D c b1 b2 b3 w s0 s j g ∧ DT A D c b1 b3 w f 0 T d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ (j + 1 < 2 ^ (9 - s) ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cB true s (pd b)) (fun g d ↦ BD D c b1 b2 b3 w s0 s (j + 1) g ∧ DT A D c b1 b3 w f 0 T d) g st) ∨
      (j + 1 = 2 ^ (9 - s) ∧ ((s < 9 ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cL (s + 1) (pd b)) (fun g d ↦ BL D c b1 b2 b3 w s0 (s + 1) g ∧ DT A D c b1 b3 w f 0 T d) g st) ∨
        (s = 9 ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cF1 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w T d) g st)))) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have sZ : Shape (L (pd b)) [] [] (cZ true s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hF, hM⟩ := hA.p.p
  have h27 := h.clm.inv.fit.dim
  have hD : D.dim = D.R + D.k + 10 := rfl
  have nc := num_consts h.clm hA.p.con
  have hp2 := Nat.two_pow_pos s
  have hM1 : 2 * 2 ^ s * 2 ^ (9 - s) = 1024 := by rw [← Nat.pow_succ', ← Nat.pow_add, show s + 1 + (9 - s) = 10 by omega]
  have hp9 : 2 ^ s ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
  have hjM : 2 * 2 ^ s * (j + 1) ≤ 1024 := hM1 ▸ Nat.mul_le_mul_left _ hj
  rw [Nat.mul_add, Nat.mul_one] at hjM
  have g99 : g 99 = BitVec.ofNat 64 (D.dim - 1 - s) := (hF.dn rfl (99, 0, D.dim - 1 - s) (by simp [dnS])).trans (place0 _ _)
  have left : (subS (v 68) (.lit (2 * 2 ^ s))).eval ((cZ true s (pd b)).envAt k g st.data) = BitVec.ofNat 64 (1024 - 2 * 2 ^ s * (j + 1)) :=
    (subN_eval (env := (cZ true s (pd b)).envAt k g st.data) (a := v 68) (a' := .lit (2 * 2 ^ s)) hF.g68 rfl (by omega)).trans (by rw [Nat.mul_add, Nat.mul_one]; congr 1; omega)
  have cw : (gtS (.lit (2 * 2 ^ s)) (subS (v 68) (.lit (2 * 2 ^ s)))).eval ((cZ true s (pd b)).envAt k g st.data) = decide (j + 1 = 2 ^ (9 - s)) := by
    refine (gt_eval (env := (cZ true s (pd b)).envAt k g st.data) (s := .lit (2 * 2 ^ s)) rfl left (by omega) (by omega)).trans (decide_eq_decide.mpr ⟨fun hlt ↦ ?_, fun e ↦ ?_⟩)
    · by_contra hne
      have : 2 * 2 ^ s * (j + 1 + 1) ≤ 1024 := hM1 ▸ Nat.mul_le_mul_left _ (show j + 1 + 1 ≤ 2 ^ (9 - s) by omega)
      rw [Nat.mul_add _ (j + 1), Nat.mul_one] at this; omega
    · rw [e, hM1]; omega
  have cm : (moreT (v 99)).eval ((cZ true s (pd b)).envAt k g st.data) = !decide (s < 9) := by
    have e1 := subN_eval (env := (cZ true s (pd b)).envAt k g st.data) (a := v 46) (a' := .lit 10) nc.1 rfl (by omega)
    exact congrArg (!·) ((lt_eval e1 (s' := v 99) g99 (by omega) (by omega)).trans (decide_eq_decide.mpr (by omega)))
  have next : ∀ SS st', Match ((cZ true s (pd b)).envAt k g st.data) SS st'.data → edge (L (pd b)) [(56, addS (.lit (48 * 2 ^ s)) (v 56)), (58, addS (.lit (48 * 2 ^ s)) (v 58)), (67, lp (v 67) 1), (68, subS (v 68) (.lit (2 * 2 ^ s)))]
      (cZ true s (pd b)) (cB true s (pd b)) SS [] = true → st'.pc = Host.addrOf (k + (cB true s (pd b)).i) → j + 1 < 2 ^ (9 - s) →
      ∃ g, AT2 A D c m S k b b1 b2 b3 d (cB true s (pd b)) (fun g d ↦ BD D c b1 b2 b3 w s0 s (j + 1) g ∧ DT A D c b1 b3 w f 0 T d) g st' := fun SS st' hm hck hpc hj1 ↦ by
    have eX : 2 * (j + 1) * 2 ^ s = 2 * j * 2 ^ s + 2 * 2 ^ s := by rw [Nat.mul_add, Nat.add_mul]
    have pl' : ∀ {i x : Nat}, g i = b1.1 + BitVec.ofNat 64 x → (addS (.lit (48 * 2 ^ s)) (v i)).eval ((cZ true s (pd b)).envAt k g st.data) = b1.1 + BitVec.ofNat 64 (x + 48 * 2 ^ s) := fun {i x} e ↦ by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 (48 * 2 ^ s)) (g i) = _
      rw [add64, BitVec.add_comm, e, add_ofNat_add]
    have hF' : BD D c b1 b2 b3 w s0 s (j + 1) (gOf [(56, addS (.lit (48 * 2 ^ s)) (v 56)), (58, addS (.lit (48 * 2 ^ s)) (v 58)), (67, lp (v 67) 1), (68, subS (v 68) (.lit (2 * 2 ^ s)))] ((cZ true s (pd b)).envAt k g st.data)) :=
      { toStp := hF.toStp.of fun i _ h2 _ _ _ ↦ gOf_out (env := (cZ true s (pd b)).envAt k g st.data) (fun i ↦ i == 56 || i == 58 || i == 67 || i == 68) (by rfl) (by simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega)
        g56 := (pl' hF.g56).trans (by rw [eX]; congr 2; omega)
        g58 := (pl' hF.g58).trans (by rw [eX]; congr 2; omega)
        g67 := add_eval (env := (cZ true s (pd b)).envAt k g st.data) (s := v 67) (s' := .lit 1) hF.g67 rfl
        g68 := left
        g92 := fun hz ↦ by cases hz }
    exact C0.to (own := []) hA sZ noOwn (show Shape (L (pd b)) [] [] (cB true s (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) hm hpc hck (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
      fun hk ↦ ⟨hF', hM.keep h (Nat.zero_le _) hk⟩
  refine C0.run sZ hA (by simp) noOwn (kZ b true s hs) ⟨cm, trivial⟩ ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ?_⟩
  · have hj1 : j + 1 < 2 ^ (9 - s) := by have := of_decide_eq_false (cw.symm.trans c1); omega
    exact .done _ (.inl ⟨hj1, next SS st' hm ((Bool.and_eq_true _ _).mp hck).1 hpc hj1⟩)
  · by_cases h9 : s < 9
    · rw [ite_eq_left h9]
      refine ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ .done _ (.inr ⟨of_decide_eq_true (cw.symm.trans c1), .inl ⟨h9, ?_⟩⟩)⟩, trivial⟩
      obtain ⟨hck, hx⟩ := (Bool.and_eq_true _ _).mp hck
      have hx := List.all_eq_true.mp (allD_at hx (by omega) h27) s0 (List.mem_range.2 (by omega))
      have low : ∀ i < 55, gOf ([(98, v 99)] ++ grab (cL (s + 1) (pd b)) [93, 94, 95, 96, 97] SS) ((cZ true s (pd b)).envAt k g st.data) i = g i := fun i hi ↦ ChunkWalk.gOf_low (N := 55) (by rfl) _ hi
      have n1 := grabNum (τ := [(98, v 99)]) (env := (cZ true s (pd b)).envAt k g st.data) nc.1 nc.2 (l := dnS D.dim s0 s) (hF.dn rfl) hx (by rfl) low
      refine C0.to (own := []) hA sZ noOwn (show Shape (L (pd b)) [] [] (cL (s + 1) (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) hm hpc hck (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
        fun hk ↦ ⟨⟨hF.toBk.of low, fun q hq ↦ ?_⟩, hM.keep h (Nat.zero_le _) hk⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · refine Eq.trans ?_ (place0 _ _).symm
        exact g99.trans (congrArg (BitVec.ofNat 64) (show D.dim - 1 - s = D.dim - (s + 1) by omega))
      · exact n1 q hq
    · obtain rfl : s = 9 := by omega
      rw [ite_eq_right (by decide)]
      refine ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ .done _ (.inr ⟨of_decide_eq_true (cw.symm.trans c1), .inr ⟨rfl, ?_⟩⟩)⟩, trivial⟩
      exact C0.to (own := []) hA sZ noOwn (show Shape (L (pd b)) [] [] (cF1 (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
        fun hk ↦ ⟨hF.toBk.of fun _ _ ↦ rfl, have := hM.keep h (Nat.zero_le _) hk; ⟨this.1.1, this.2⟩⟩

/-- **The blocks of a dense step**, `j` of them done. -/
theorem denseLoop (hS : 1136 + rt.budget ≤ S) (hs : s < 10) (h0 : s0 ≤ s) (hT : T.size = 1024) : ∀ r j g st, j + r + 1 = 2 ^ (9 - s) →
    AT2 A D c m S k b b1 b2 b3 d (cB true s (pd b)) (fun g d ↦ BD D c b1 b2 b3 w s0 s j g ∧ DT A D c b1 b3 w f 0 ((List.range j).foldl (bf D w s) T) d) g st →
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ (s < 9 ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cL (s + 1) (pd b)) (fun g d ↦ BL D c b1 b2 b3 w s0 (s + 1) g ∧ DT A D c b1 b3 w f 0 ((List.range (2 ^ (9 - s))).foldl (bf D w s) T) d) g st) ∨
        (s = 9 ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cF1 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w ((List.range (2 ^ (9 - s))).foldl (bf D w s) T) d) g st)) st := by
  intro r
  have nx : ∀ j, bf D w s ((List.range j).foldl (bf D w s) T) j = (List.range (j + 1)).foldl (bf D w s) T := fun j ↦ by rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have sz : ∀ j, ((List.range j).foldl (bf D w s) T).size = 1024 := fun j ↦ by
    induction j with
    | zero => exact hT
    | succ j ih => rw [← nx, bf_size, ih]
  induction r with
  | zero | succ r ih =>
    intro j g st hr hA
    have hj : j < 2 ^ (9 - s) := by omega
    refine Eventually.bindR (blockD hp h hb hS hs hj hA) fun st1 ⟨g1, h1⟩ ↦ ?_
    refine Eventually.bindR (endD hp h hs h0 hj (weaken h1 fun ⟨⟨hQ, _⟩, hM⟩ ↦ ⟨hQ, nx j ▸ DT.next (sz _) hs hj hM⟩)) fun st2 h2 ↦ ?_
    first
    | (rcases h2 with h2 | ⟨e, h2⟩
       · omega
       · rw [e] at h2; exact .done _ h2)
    | (rcases h2 with ⟨-, g2, h2⟩ | ⟨e, -⟩
       · exact ih (j + 1) g2 st2 (by omega) h2
       · omega)

/-- **A dense step.** -/
theorem denseStep (hS : 1136 + rt.budget ≤ S) (hs : s < 10) (h0 : s0 ≤ s) (hT : T.size = 1024)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cL s (pd b)) (fun g d ↦ BL D c b1 b2 b3 w s0 s g ∧ DT A D c b1 b3 w f 0 T d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (fun st ↦ (s < 9 ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cL (s + 1) (pd b)) (fun g d ↦ BL D c b1 b2 b3 w s0 (s + 1) g ∧ DT A D c b1 b3 w f 0 ((List.range (2 ^ (9 - s))).foldl (bf D w s) T) d) g st) ∨
        (s = 9 ∧ ∃ g, AT2 A D c m S k b b1 b2 b3 d (cF1 (pd b)) (fun g d ↦ Bk D c b1 b2 b3 w g ∧ Mm A D c b1 w ((List.range (2 ^ (9 - s))).foldl (bf D w s) T) d) g st)) st :=
  Eventually.bindR (startB hp h hs h0 hA) fun st1 ⟨g1, h1⟩ ↦ denseLoop hp h hb hS hs h0 hT (2 ^ (9 - s) - 1) 0 g1 st1 (by have := Nat.two_pow_pos (9 - s); omega) h1

#guard_axioms denseStep

end

end

end ProverX64V3Clmul.Whir.FillStrips
