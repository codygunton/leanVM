module

public import ProverX64V3Clmul.Whir.FillStrips.Block

/-!
# The sparse transform's first pass: a block, from its start

- `toI`: **a block's number in its layer and the places of its halves**, of both kinds of step.
- `toW`: **its twiddle**: from the byte tables below `2^24`, else from the step's row, whose cuts write the ghosts out (`toJ`).
- `blockRun`: **the whole block**.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 sub64 mul64 xor64 ofNat_inj load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub tw bw mulS_eval shrS_eval)
open ProverAsm.Commit.X64 (evalStart)
open ProverAsm.Statement.Commit (nttEvals nttTables nttTable)

@[expose] public section

/-- A value that names no memory, and no region past the constants. -/
def plain : Sym → Bool
  | .var _ | .lit _ | .label _ => true
  | .ptr r _ => Nat.blt r 22
  | .bin _ _ a b => plain a && plain b
  | _ => false

/-- What the cuts of the row's loops write for a ghost is its value, by the step's numbers. -/
def rowOk (z : Bool) (D s : Nat) (e : Nat × Sym) : Prop := match e.2 with
  | .lit n => ∃ r ∈ (99, 0, D - 1 - s) :: stS z D s, r.1 = e.1 ∧ r.2.1 = 0 ∧ (r ∉ stS z D s → z = true) ∧ BitVec.ofNat 64 r.2.2 = BitVec.ofNat 64 n
  | .ptr r o => r = 22 ∧ ∃ r ∈ stS z D s, r.1 = e.1 ∧ r.2.1 = 41 ∧ BitVec.ofNat 64 r.2.2 = BitVec.ofNat 64 (8 * (s * D - s * (s - 1) / 2 + 1)) + BitVec.ofInt 64 o
  | _ => False
instance (z : Bool) (D s : Nat) (e : Nat × Sym) : Decidable (rowOk z D s e) := by unfold rowOk; split <;> infer_instance

/-- The ghosts of a block that its start sets. -/
def pB (i : Nat) : Bool := (Nat.ble 56 i && Nat.ble i 69) || i == 78 || (Nat.ble 80 i && Nat.ble i 85) || i == 92

/-- **The places of the tables' words** for the block `N` of step `s`. -/
structure T3 (A : FillAt) (s N : Nat) (g : Nat → BitVec 64) : Prop where
  g69 : g 69 = BitVec.ofNat 64 N
  g83 : g 83 = A.tb + BitVec.ofNat 64 (6144 * s + 8 * (N % 256))
  g84 : g 84 = A.tb + BitVec.ofNat 64 (6144 * s + 8 * (256 + N / 256 % 256))
  g85 : g 85 = A.tb + BitVec.ofNat 64 (6144 * s + 8 * (512 + N / 65536))

end

public section

theorem plain_cuts : ∀ b z : Bool, ∀ q ∈ bigDs, ((cJ0 z q.2 (pd b)).regs.all fun p ↦ plain p.2) = true ∧ ((cJ0 z q.2 (pd b)).words.all fun p ↦ plain p.v && Nat.blt p.r 22) = true ∧
    (∀ p ∈ (cJ0 z q.2 (pd b)).regs, (cJ0 z q.2 (pd b)).S.reg p.1 = some p.2) ∧ (cJ0 z q.2 (pd b)).regs.map (fun p ↦ (p.1, inst (rowG z q.1 q.2) p.2)) = (cJ z q.1 q.2 (pd b)).regs ∧
    ((cJ0 z q.2 (pd b)).words.map fun w ↦ { w with v := inst (rowG z q.1 q.2) w.v }) = (cJ z q.1 q.2 (pd b)).words := by decide +kernel

theorem row_nums : ∀ z : Bool, ∀ q ∈ bigDs, ∀ e ∈ rowG z q.1 q.2, rowOk z q.1 q.2 e := by decide +kernel

theorem lo8 (x : BitVec 64) : UnOp.apply (.zext .W8) .W32 x = BitVec.ofNat 64 (x.toNat % 256) := by
  apply BitVec.eq_of_toNat_eq
  show (((x.setWidth 8).setWidth 32).setWidth 64).toNat = _
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

section
variable [Host] {env : Env}

theorem plain_eval {e e' : Env} (hv : e'.vars = e.vars) (hb : ∀ r < 22, e'.base r = e.base r) : ∀ x, plain x = true → x.eval e' = x.eval e
  | .var i, _ => congrFun hv i
  | .lit _, _ => rfl
  | .label _, _ => rfl
  | .ptr r o, h => congrArg (· + BitVec.ofInt 64 o) (hb r (Nat.blt_eq.mp h))
  | .bin op w a b, h => by
    have h := (Bool.and_eq_true _ _).mp h
    exact congrArg₂ (op.apply w) (plain_eval hv hb a h.1) (plain_eval hv hb b h.2)

theorem gOf_out {σ : List (Nat × Sym)} (p : Nat → Bool) (h : (σ.all fun q ↦ p q.1) = true) {i : Nat} (hi : p i = false) : gOf σ env i = env.vars i := by
  refine ChunkWalk.gOf_none ?_
  induction σ with
  | nil => rfl
  | cons q σ ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    have : (i == q.1) = false := by
      rw [beq_eq_false_iff_ne]; rintro rfl; rw [hi] at h; cases h.1
    rw [List.lookup_cons, this]; exact ih h.2

/-- Ghosts that an edge sets to what they are. -/
theorem gOf_same {σ : List (Nat × Sym)} {i : Nat} (h : ∀ q ∈ σ, q.1 = i → q.2.eval env = env.vars i) : gOf σ env i = env.vars i := by
  show (sv σ i).eval env = _
  unfold sv
  cases e : σ.lookup i with
  | none => rfl
  | some x =>
    obtain ⟨l1, l2, rfl, -⟩ := List.lookup_eq_some_iff.mp e
    exact h (i, x) (by simp) rfl

/-- **The places of the tables' words.** -/
theorem tab3_eval {A : FillAt} {s N : Nat} (h73 : env.vars 73 = A.tb + BitVec.ofNat 64 (6144 * s)) {i : Sym} (hi : i.eval env = BitVec.ofNat 64 N) (hN : N < 2 ^ 64) :
    (addS (v 73) (mulS (.un (.zext .W8) .W32 i) (.lit 8))).eval env = A.tb + BitVec.ofNat 64 (6144 * s + 8 * (N % 256)) ∧
    (addS (v 73) (addS (.lit 2048) (mulS (.un (.zext .W8) .W32 (.un (.bytes 1 1) .W64 i)) (.lit 8)))).eval env = A.tb + BitVec.ofNat 64 (6144 * s + 8 * (256 + N / 256 % 256)) ∧
    (addS (v 73) (addS (.lit 4096) (mulS (shrS i 16) (.lit 8)))).eval env = A.tb + BitVec.ofNat 64 (6144 * s + 8 * (512 + N / 65536)) := by
  have z0 : (Sym.un (.zext .W8) .W32 i).eval env = BitVec.ofNat 64 (N % 256) := by
    show UnOp.apply _ _ (i.eval env) = _
    rw [lo8, hi, toNat_ofNat_of hN]
  have z1 : (Sym.un (.zext .W8) .W32 (.un (.bytes 1 1) .W64 i)).eval env = BitVec.ofNat 64 (N / 256 % 256) := by
    show UnOp.apply _ _ (BitVec.ofNat 64 ((i.eval env).toNat / 256 % 256)) = _
    rw [lo8, hi, toNat_ofNat_of hN, toNat_ofNat_of (by omega), Nat.mod_mod]
  have a1 : ∀ {x : Sym} {n c : Nat}, x.eval env = BitVec.ofNat 64 n → (addS (.lit c) x).eval env = BitVec.ofNat 64 (c + n) := fun {x n c} h ↦ by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 c) (x.eval env) = _
    rw [add64, h, ← BitVec.ofNat_add]
  refine ⟨(addP h73 (mulS_eval z0)).trans ?_, (addP h73 (a1 (mulS_eval z1))).trans ?_, (addP h73 (a1 (mulS_eval (shrS_eval hi hN (by decide))))).trans ?_⟩ <;> congr 2 <;> omega

end

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b z : Bool} {d : DataMem} {b1 b2 b3 : BitVec 64 × Nat} {w s s0 j n i N : Nat} {g g' : Nat → BitVec 64}
  {a a' : BitVec 64} {f : Nat → BitVec 64} {w0 : Nat → BitVec 64}

theorem bn_lt (hw : w < D.wins) (hs : s < 10) (hj : j < 2 ^ (9 - s)) : bn w s j < 2 ^ (D.dim - 1 - s) := by
  have e1 : w <<< 10 / 2 ^ (s + 1) = w * 2 ^ (9 - s) := by
    have e : 2 ^ 10 = 2 ^ (9 - s) * 2 ^ (s + 1) := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.shiftLeft_eq, e, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have e2 : D.wins * 2 ^ (9 - s) = 2 ^ (D.dim - 1 - s) := by
    show 2 ^ (D.R + D.k) * _ = _
    rw [← Nat.pow_add]; congr 1; show _ = D.R + D.k + 10 - 1 - s; omega
  unfold bn
  rw [e1, ← e2]
  calc w * 2 ^ (9 - s) + j < (w + 1) * 2 ^ (9 - s) := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hw

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {st st' : MachineState} {env : Env}

/-- A word of the byte tables lies in what the claim only reads. -/
theorem tabReg (h : Clm A D c m S) {o : Nat} (ho : o + 8 ≤ 6144 * D.dim) : Reg (Fix2 A D b2) (A.tb + BitVec.ofNat 64 o) 8 := by
  have hk := h.inv.src.ntt.2.2
  have hN := hk.1
  rw [ProverAsm.Contract.Commit.length_nttTables D.dim] at hN
  exact reg_sub hN (by rw [← Nat.mul_assoc]; exact ho) (by decide) fun q hq ↦ .inl (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (by
    have e : ProverAsm.Statement.Commit.tableBytes * D.dim = 8 * (768 * D.dim) := by show 6144 * D.dim = _; omega
    rw [e]; exact hq))))))))))

/-- **A step's numbers.** -/
theorem stp_at (h : Stp D c b1 b2 b3 w z s0 s g) (hc : ∀ j, 18 ≤ j → j < 50 → g j = Gj A D j) : g 73 = A.tb + BitVec.ofNat 64 (6144 * s) :=
  (h.nm (73, 42, 6144 * s) (by cases z <;> simp [stS])).trans (congrArg (· + _) (hc 42 (by decide) (by decide)))

/-- The regions of the three words. -/
theorem T3.reg (h : Hd A D c m S b1 b2 b3 w d) (hs : s < 10) (hN : N < 2 ^ (D.dim - 1 - s)) (hT : T3 A s N g) : ∀ p ∈ [(83, 8), (84, 8), (85, 8)], Reg (Fix2 A D b2) (g p.1) p.2 := by
  have hD : D.dim = D.R + D.k + 10 := rfl
  have h27 := h.clm.inv.fit.dim
  have h3 : 6144 * s + 8 * (512 + N / 65536) + 8 ≤ 6144 * D.dim := by
    by_cases h1 : D.dim - 1 - s ≤ 24
    · have := Nat.pow_le_pow_right (n := 2) (by decide) h1; omega
    · have := Nat.pow_le_pow_right (n := 2) (by decide) (show D.dim - 1 - s ≤ 26 by omega); omega
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · show Reg _ (g 83) 8; rw [hT.g83]; exact tabReg h.clm (by omega)
  · show Reg _ (g 84) 8; rw [hT.g84]; exact tabReg h.clm (by omega)
  · show Reg _ (g 85) 8; rw [hT.g85]; exact tabReg h.clm h3

/-- The places of the three words, as the cut `cI` writes them. -/
theorem T3.al {X : Cut2} {m' : MachineData} (sX : Shape (L (pd b)) [(83, 8), (84, 8), (85, 8)] [] X) (hT : T3 A s N g) (hN : N < 2 ^ 64) (h73 : g 73 = A.tb + BitVec.ofNat 64 (6144 * s)) :
    ∀ q ∈ (cI z s (pd b)).aliases, q.1.eval (X.envAt k g m') = (X.envAt k g m').base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have hr : ∀ {i j n : Nat}, ((17, (L (pd b)).F + 8) :: ((L (pd b)).ro ++ [(83, 8), (84, 8), (85, 8)] ++ []))[i]? = some (j, n) → (X.envAt k g m').base i = g j := fun {i j n} e ↦
    Env.base_eq (n := n) (by show (X.regions g)[i]? = _; rw [Cut.regions_get, sX.rs, e]; rfl)
  have e1 := hr (i := 22) (j := 83) (n := 8) rfl
  have e2 := hr (i := 23) (j := 84) (n := 8) rfl
  have e3 := hr (i := 24) (j := 85) (n := 8) rfl
  have z0 : (mulS (.un (.zext .W8) .W32 (v 69)) (.lit 8)).eval (X.envAt k g m') = BitVec.ofNat 64 (N % 256 * 8) := mulS_eval (by
    show UnOp.apply _ _ (g 69) = _
    rw [lo8, hT.g69, toNat_ofNat_of hN])
  have z1 : (mulS (.un (.zext .W8) .W32 (.un (.bytes 1 1) .W64 (v 69))) (.lit 8)).eval (X.envAt k g m') = BitVec.ofNat 64 (N / 256 % 256 * 8) := mulS_eval (by
    show UnOp.apply _ _ (BitVec.ofNat 64 ((g 69).toNat / 256 % 256)) = _
    rw [lo8, hT.g69, toNat_ofNat_of hN, toNat_ofNat_of (by omega), Nat.mod_mod])
  have z2 : (mulS (shrS (v 69) 16) (.lit 8)).eval (X.envAt k g m') = BitVec.ofNat 64 (N / 65536 * 8) := mulS_eval (shrS_eval hT.g69 hN (by decide))
  have mv : ∀ {x o : Nat} (y : Nat), y = x + o → A.tb + BitVec.ofNat 64 x = A.tb + BitVec.ofNat 64 y + BitVec.ofInt 64 (-(o : Int)) := fun {x o} y e ↦ by
    rw [e, BitVec.ofNat_add, BitVec.ofInt_neg, BitVec.ofInt_natCast, ← BitVec.add_assoc, BitVec.add_assoc _ (BitVec.ofNat 64 o), ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.add_zero]
  intro q hq
  have hq : q ∈ (cI true s (pd b)).aliases := by cases z <;> exact hq
  simp only [cI, Lay.cut, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · refine (addP h73 z0).trans ?_
    show _ = (X.envAt k g m').base 22 + BitVec.ofInt 64 0
    rw [e1, hT.g83]; refine Eq.trans ?_ (BitVec.add_zero _).symm; congr 2; omega
  · refine (addP h73 z1).trans ?_
    show _ = (X.envAt k g m').base 23 + BitVec.ofInt 64 (-2048)
    rw [e2, hT.g84]; exact mv (o := 2048) _ (by omega)
  · refine (addP h73 z2).trans ?_
    show _ = (X.envAt k g m').base 24 + BitVec.ofInt 64 (-4096)
    rw [e3, hT.g85]; exact mv (o := 4096) _ (by omega)

/-- The places that an edge to such a cut sets. -/
theorem T3.new {σ : List (Nat × Sym)} {i : Sym} (h73 : env.vars 73 = A.tb + BitVec.ofNat 64 (6144 * s)) (hi : i.eval env = BitVec.ofNat 64 N) (hN : N < 2 ^ 64)
    (hσ : sv σ 69 = i ∧ sv σ 83 = addS (v 73) (mulS (.un (.zext .W8) .W32 i) (.lit 8)) ∧ sv σ 84 = addS (v 73) (addS (.lit 2048) (mulS (.un (.zext .W8) .W32 (.un (.bytes 1 1) .W64 i)) (.lit 8))) ∧
      sv σ 85 = addS (v 73) (addS (.lit 4096) (mulS (shrS i 16) (.lit 8)))) : T3 A s N (gOf σ env) := by
  obtain ⟨h1, h2, h3⟩ := tab3_eval h73 hi hN
  exact ⟨(congrArg (Sym.eval env) hσ.1).trans hi, (congrArg (Sym.eval env) hσ.2.1).trans h1, (congrArg (Sym.eval env) hσ.2.2.1).trans h2, (congrArg (Sym.eval env) hσ.2.2.2).trans h3⟩

variable {B : Nat} {t : BitVec 64} {Q : (Nat → BitVec 64) → Prop} {R0 : DataMem → Prop}

/-- The words, kept by an edge that writes the frame alone. -/
theorem BC.keepM (hB : BC A D c b1 b3 z s B t Q R0) (h : Hd A D c m S b1 b2 b3 w d) {H u : Nat} {d0 d' : DataMem} (hM : BM R0 b1 w0 t B H u d0) (hk : ∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = d0.get? q) :
    BM R0 b1 w0 t B H u d' :=
  have ks := keep0 h hk
  have := h.z1
  ⟨hB.mem _ _ (fun q hq ↦ ks q (hq.imp id fun hq ↦ ⟨b3, by simp, hq⟩)) hM.1, wa_keep hM.2 (h.sg.blk b1 (by simp)).1 (by omega) fun q hq ↦ ks q (.inr ⟨b1, by simp, hq⟩)⟩

/-- What a block's cuts hold. -/
@[expose] def PW (A : FillAt) (D : FillData) (c : Claim) (b1 b2 b3 : BitVec 64 × Nat) (w : Nat) (z : Bool) (s0 s j : Nat) (a a' : BitVec 64) (f : Nat → BitVec 64) (n : Nat) (w0 : Nat → BitVec 64) (t : BitVec 64)
    (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  Blk D c b1 b2 b3 w z s0 s j a a' g ∧ BM (Rst A D c b3 w f n) b1 w0 t (3 * (2 * j * 2 ^ s)) (3 * 2 ^ s) 0 d

variable (hp : Placed code k) (h : Hd A D c m S b1 b2 b3 w d) (hb : padR m = b)
include hp h hb

omit hp hb in
/-- **The row's cut**, whose words have the ghosts written out. -/
theorem toJ {P : (Nat → BitVec 64) → DataMem → Prop} (hq : (D.dim, s) ∈ bigDs) (hP : ∀ g d, P g d → Stp D c b1 b2 b3 w z s0 s g) (hb : padR m = b)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cJ0 z s (pd b)) P g st) :
    AT2 A D c m S k b b1 b2 b3 d (cJ z D.dim s (pd b)) P g st ∧ g 70 = A.ev + BitVec.ofNat 64 (8 * (evalStart D.dim s + 1)) ∧
      ∀ e ∈ rowG z D.dim s, e.2.eval ((cJ z D.dim s (pd b)).envAt k g st.data) = g e.1 := by
  have hcl := h.cl2 (ids := True) (tb := 0) b
  have hS := hP _ _ hA.p.p
  have sJ : Shape (L (pd b)) [(70, 8 * (D.dim - 1 - s))] [] (cJ z D.dim s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have g41 : g 41 = A.ev := hA.p.con 41 (by decide) (show 41 < 50 by decide)
  have row := row_nums z _ hq
  have hs0 : 0 < D.dim - 1 - s ∧ s < D.dim := by
    simp only [bigDs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq; omega
  have est := ProverAsm.Commit.X64.evalStart_eq D.dim s (Nat.le_of_lt hs0.2)
  have e70 : g 70 = A.ev + BitVec.ofNat 64 (8 * (evalStart D.dim s + 1)) := by
    obtain ⟨-, r, hr, h1, h2, h3⟩ := row (70, .ptr 22 0) (by cases z <;> simp [rowG])
    have := hS.nm r hr
    rw [h1] at this; rw [this]; unfold place; rw [h2, h3, est]; show g 41 + (_ + 0) = _; rw [g41]; exact congrArg (A.ev + ·) (BitVec.add_zero _)
  have bJ : ((cJ z D.dim s (pd b)).envAt k g st.data).base 22 = g 70 := Env.base_eq (n := 8 * (D.dim - 1 - s)) (by show ((cJ z D.dim s (pd b)).regions g)[22]? = _; rw [Cut.regions_get, sJ.rs]; rfl)
  have hv : ∀ e ∈ rowG z D.dim s, e.2.eval ((cJ z D.dim s (pd b)).envAt k g st.data) = g e.1 := fun e he ↦ by
    have hr := row e he
    obtain ⟨i, x⟩ := e
    cases x with
    | lit n =>
      obtain ⟨r, hr, h1, h2, h3, h4⟩ := hr
      have hn : g r.1 = place g (r.2.1, BitVec.ofNat 64 r.2.2) := by
        by_cases h5 : r ∈ stS z D.dim s
        · exact hS.nm r h5
        · obtain rfl : r = (99, 0, D.dim - 1 - s) := (List.mem_cons.mp hr).resolve_right h5
          exact hS.dn (h3 h5) _ (by simp [dnS])
      show BitVec.ofNat 64 n = g i
      have h1 : r.1 = i := h1
      rw [← h1, hn, h2, place0, h4]
    | ptr r o =>
      obtain ⟨rfl, r, hr, h1, h2, h3⟩ := hr
      show ((cJ z D.dim s (pd b)).envAt k g st.data).base 22 + _ = g i
      have := hS.nm r hr
      have h1 : r.1 = i := h1
      rw [← h1, this, bJ, e70]; unfold place; rw [h2, h3, est, ite_eq_right (by decide), g41, BitVec.add_assoc]
    | _ => exact hr.elim
  have base : ∀ r < 22, ((cJ z D.dim s (pd b)).envAt k g st.data).base r = ((cJ0 z s (pd b)).envAt k g st.data).base r := fun r hr ↦ by
    show (((cJ z D.dim s (pd b)).regions g)[r]?.map (·.1)).getD 0 = (((cJ0 z s (pd b)).regions g)[r]?.map (·.1)).getD 0
    have : ((L (pd b)).ro).length = 21 := rfl
    rw [Cut.regions_get, Cut.regions_get, sJ.rs, show (cJ0 z s (pd b)).rs = (17, (L (pd b)).F + 8) :: ((L (pd b)).ro ++ [] ++ []) from rfl]
    congr 3
    cases r with
    | zero => rfl
    | succ r => rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  have ins : ∀ x, plain x = true → (inst (rowG z D.dim s) x).eval ((cJ z D.dim s (pd b)).envAt k g st.data) = x.eval ((cJ0 z s (pd b)).envAt k g st.data) := fun x hx ↦ by
    have pe := plain_eval (e := (cJ0 z s (pd b)).envAt k g st.data) (e' := (cJ z D.dim s (pd b)).envAt k g st.data) rfl base x hx
    cases x with
    | var i =>
      show (((rowG z D.dim s).lookup i).getD (.var i)).eval _ = g i
      cases e : (rowG z D.dim s).lookup i with
      | none => rfl
      | some x =>
        obtain ⟨l1, l2, e, -⟩ := List.lookup_eq_some_iff.mp e
        exact hv (i, x) (by rw [e]; simp)
    | _ => exact pe
  obtain ⟨p1, p2, p3, p4, p5⟩ := plain_cuts b z _ hq
  refine ⟨addRx (hcl.ok h.sg2) hcl.con hA ⟨rfl, rfl, rfl, rfl⟩ sJ rfl (rx1 ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) rfl rfl
    (fBd h hb sJ hA.p.con hA.fixed), e70, hv⟩
  · rw [e70]
    obtain ⟨r1, r2, r3⟩ := evReg h.clm hs0.2 hs0.1
    exact ⟨r1, r2, fun i hi ↦ .inl (r3 i hi)⟩
  · obtain ⟨l1, l2⟩ := (by cases b <;> decide : ∀ p ∈ (L (pd b)).labs, (L (pd b)).labs.lookup p.1 = some p.2 ∧ p.2 < 22) p hp
    exact (base _ l2).trans (hA.m.labels p.1 p.2 l1)
  · have hp := (congrArg (p ∈ ·) p4).mpr hp
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
    exact (hA.m.regs _ _ (p3 p0 hp0)).trans (ins _ (List.all_eq_true.mp p1 p0 hp0)).symm
  · have hw := (congrArg (w ∈ ·) p5).mpr hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    have hpl := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp p2 w' hw')
    show st.data.dmem.get? (((cJ z D.dim s (pd b)).envAt k g st.data).base w'.r + _) = _
    rw [base _ (Nat.blt_eq.mp hpl.2), ins _ hpl.1]
    exact hA.m.known _ hw' i hi

/-- **The twiddle from the row, and the block.** -/
theorem fromJ (hS : 1136 + rt.budget ≤ S) (hs : s < 10) (hj : j < 2 ^ (9 - s)) (hn : n ≤ cnt' D w) {t : BitVec 64} (ht : twd D s (bn w s j) = t) (hq : (D.dim, s) ∈ bigDs)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cJ0 z s (pd b)) (fun g d ↦ g 69 = BitVec.ofNat 64 (bn w s j) ∧ PW A D c b1 b2 b3 w z s0 s j a a' f n w0 t g d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d z s (3 * (2 * j * 2 ^ s)) t
      (fun g ↦ Blk D c b1 b2 b3 w z s0 s j a a' g ∧ g 78 = t) (Rst A D c b3 w f n) w0) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have hB := h.bc (z := z) (s0 := s0) (a := a) (a' := a') (f := f) hs hj hn t
  have hN := bn_lt h.cnt.1 hs hj
  have h27 := h.clm.inv.fit.dim
  have hD : D.dim = D.R + D.k + 10 := rfl
  have hs2 : s < D.dim ∧ 0 < D.dim - 1 - s := by
    simp only [bigDs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hq; omega
  have sW : Shape (L (pd b)) [] [] (cW z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨hJ, e70, hv⟩ := toJ h hq (fun _ _ h ↦ h.2.1.toStp) hb hA
  obtain ⟨e69, hQ', hM'⟩ := hJ.p.p
  have sJ : Shape (L (pd b)) [(70, 8 * (D.dim - 1 - s))] [] (cJ z D.dim s (pd b)) := ⟨rfl, rfl, rfl, rfl⟩
  have bJ : ((cJ z D.dim s (pd b)).envAt k g st.data).base 22 = g 70 := Env.base_eq (n := 8 * (D.dim - 1 - s)) (by show ((cJ z D.dim s (pd b)).regions g)[22]? = _; rw [Cut.regions_get, sJ.rs]; rfl)
  have keepF' : ∀ q, Fixs A D q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ (hJ.p.fix q (.inl hq)).trans (h.sg.fix q hq)
  have kk : Chk (cJ z D.dim s (pd b)) (dJ z s) (eJ z D.dim s (pd b)) := kJ b z (D.dim, s) hq
  refine C0.run sJ hJ (rx1 ?_) noOwn kk ?_ (.of fun e he ↦ ?_)
  · rw [e70]
    obtain ⟨r1, r2, r3⟩ := evReg h.clm (show s < D.dim by omega) (by omega)
    exact ⟨r1, r2, fun i hi ↦ .inl (r3 i hi)⟩
  · cases z
    · refine ⟨?_, trivial⟩
      exact (eq_eval (env := (cJ false D.dim s (pd b)).envAt k g st.data) (s := v 46) (hJ.p.con 46 (by decide) (show 46 < 50 by decide)) (s' := .lit s) rfl (by omega) (by omega)).trans (decide_eq_false (by omega))
    · trivial
  · obtain ⟨cs, -, rfl⟩ := List.mem_map.mp he
    refine ⟨trivial, fun hcs SS st2 hm hck hpc ↦ ?_⟩
    obtain ⟨hck, hx⟩ := (Bool.and_eq_true _ _).mp hck
    have e78 : gOf (rowG z D.dim s ++ grab (cW z s (pd b)) [78] SS) ((cJ z D.dim s (pd b)).envAt k g st.data) 78 = t := by
      have e1 : sv (rowG z D.dim s ++ grab (cW z s (pd b)) [78] SS) 78 = sv (grab (cW z s (pd b)) [78] SS) 78 := by
        unfold sv; rw [List.lookup_append, show (rowG z D.dim s).lookup 78 = none by cases z <;> rfl]; rfl
      refine (congrArg (Sym.eval _) e1).trans ((rowSum_eval hcs.mem (by omega) hx).trans ?_)
      show sumW _ 22 (g 69) _ = _
      rw [e69, ← ht]
      refine row_eval h.clm (by omega) hN fun j hj ↦ ?_
      refine load_word ?_ (evWord h.clm (by omega) hj keepF').2
      rw [bJ, e70, add_ofNat_add]
    have same : ∀ i, i ≠ 78 → gOf (rowG z D.dim s ++ grab (cW z s (pd b)) [78] SS) ((cJ z D.dim s (pd b)).envAt k g st.data) i = g i := fun i hi ↦
      gOf_same (env := (cJ z D.dim s (pd b)).envAt k g st.data) fun q hq e ↦ by
        rcases List.mem_append.mp hq with hq | hq
        · rw [← e]; exact hv q hq
        · simp only [grab, List.map_cons, List.map_nil, List.mem_singleton] at hq
          rw [hq] at e; exact absurd e.symm hi
    refine Exists.elim (C0.to (own := []) (P' := fun g d ↦ (Blk D c b1 b2 b3 w z s0 s j a a' g ∧ g 78 = t) ∧ BM (Rst A D c b3 w f n) b1 w0 t (3 * (2 * j * 2 ^ s)) (3 * 2 ^ s) 0 d) hJ sJ noOwn sW hm hpc
      hck (by simp) (by simp) noOwn (fun _ hq ↦ by rw [show (cW z s (pd b)).aliases = [] from rfl] at hq; cases hq)
      (fBd h hb sW (fun j h1 h2 ↦ (same j (by omega)).trans (hJ.p.con j h1 h2)) (hJ.fixed.of_low fun j hj ↦ same j (by omega)))
      fun hk ↦ ⟨⟨hQ'.of fun i _ _ _ _ _ h7 _ _ ↦ same i h7, e78⟩, hB.keepM h hM' hk⟩) fun g2 h2 ↦ fromW hp h hb hS hB h2

/-- **The block's twiddle, and the block.** -/
theorem fromI (hS : 1136 + rt.budget ≤ S) (hs : s < 10) (hj : j < 2 ^ (9 - s)) (hn : n ≤ cnt' D w)
    (hA : AT2 A D c m S k b b1 b2 b3 d (cI z s (pd b)) (fun g d ↦ T3 A s (bn w s j) g ∧ PW A D c b1 b2 b3 w z s0 s j a a' f n w0 (twd D s (bn w s j)) g d) g st) :
    Eventually (Tr2 rt A D c ids tb m S b1 b2 b3 d) (AtZ A D c m S k b b1 b2 b3 d z s (3 * (2 * j * 2 ^ s)) (twd D s (bn w s j))
      (fun g ↦ Blk D c b1 b2 b3 w z s0 s j a a' g ∧ g 78 = twd D s (bn w s j)) (Rst A D c b3 w f n) w0) st := by
  have C0 := h.ctx (rt := rt) (ids := ids) (tb := tb) hp b
  have hB := h.bc (z := z) (s0 := s0) (a := a) (a' := a') (f := f) hs hj hn (twd D s (bn w s j))
  have hN := bn_lt h.cnt.1 hs hj
  have h27 := h.clm.inv.fit.dim
  have hD : D.dim = D.R + D.k + 10 := rfl
  have hN64 : bn w s j < 2 ^ 27 := Nat.lt_of_lt_of_le hN (Nat.pow_le_pow_right (by decide) (by omega))
  have sI : Shape (L (pd b)) [(83, 8), (84, 8), (85, 8)] [] (cI z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have sW : Shape (L (pd b)) [] [] (cW z s (pd b)) := by cases z <;> exact ⟨rfl, rfl, rfl, rfl⟩
  generalize ht : twd D s (bn w s j) = t at hA hB ⊢
  obtain ⟨hT, hQ, hM⟩ := hA.p.p
  have cf : farS.eval ((cI z s (pd b)).envAt k g st.data) = !decide (bn w s j < 16777216) :=
    congrArg (!·) (lt_eval (env := (cI z s (pd b)).envAt k g st.data) (s := v 69) hT.g69 (s' := .lit 16777216) rfl (by omega) (by omega))
  have keepF : ∀ q, Fixs A D q → st.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ (hA.p.fix q (.inl hq)).trans (h.sg.fix q hq)
  have bd : ∀ {g' : Nat → BitVec 64} {m' : MachineData}, (∀ i < 50, g' i = g i) → ∀ q ∈ (cW z s (pd b)).bounds, (q.1.eval ((cW z s (pd b)).envAt k g' m')).toNat < q.2 := fun hg ↦
    fBd h hb sW (fun j h1 h2 ↦ (hg j h2).trans (hA.p.con j h1 h2)) (hA.fixed.of_low fun j hj ↦ hg j (by omega))
  refine C0.run sI hA (hT.reg h hs hN) noOwn (kI b z s hs) ?_ ⟨⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, ⟨trivial, fun ⟨c1, _⟩ SS st' hm hck hpc ↦ ?_⟩, trivial⟩
  · have g46 : g 46 = BitVec.ofNat 64 D.dim := hA.p.con 46 (by decide) (show 46 < 50 by decide)
    cases z
    · refine ⟨?_, trivial⟩
      exact congrArg (!·) ((lt_eval (env := (cI false s (pd b)).envAt k g st.data) (s := .lit s) rfl (s' := v 46) g46 (by omega) (by omega)).trans (decide_eq_true (by omega)))
    · refine ⟨?_, trivial⟩
      have g98 : g 98 = BitVec.ofNat 64 (D.dim - s) := (hQ.dn rfl (98, 0, D.dim - s) (by simp [dnS])).trans (place0 _ _)
      exact (lt_eval (env := (cI true s (pd b)).envAt k g st.data) (s := v 46) g46 (s' := v 98) g98 (by omega) (by omega)).trans (decide_eq_false (by omega))
  · -- from the row
    have hfar : ¬ bn w s j < 16777216 := by have := cf.symm.trans c1; simpa using this
    have hq : (D.dim, s) ∈ bigDs := by
      have : 24 < D.dim - 1 - s := by
        by_contra h0
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show D.dim - 1 - s ≤ 24 by omega); omega
      simp only [bigDs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]; omega
    refine Exists.elim (C0.to (own := []) (P' := fun g d ↦ g 69 = BitVec.ofNat 64 (bn w s j) ∧ PW A D c b1 b2 b3 w z s0 s j a a' f n w0 t g d) hA sI noOwn (show Shape (L (pd b)) [] [] (cJ0 z s (pd b)) from ⟨rfl, rfl, rfl, rfl⟩) hm hpc
      ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun hk ↦ ⟨hT.g69, hQ.of fun _ _ _ _ _ _ _ _ _ ↦ rfl, hB.keepM h hM hk⟩) fun g' h' ↦ ?_
    exact fromJ hp h hb hS hs hj hn ht hq h'
  · -- from the tables
    have hnear : bn w s j < 2 ^ 24 := by have := cf.symm.trans c1; simpa using this
    have hr : ∀ {i j n : Nat}, ((17, (L (pd b)).F + 8) :: ((L (pd b)).ro ++ [(83, 8), (84, 8), (85, 8)] ++ []))[i]? = some (j, n) → ((cI z s (pd b)).envAt k g st.data).base i = g j := fun {i j n} e ↦
      Env.base_eq (n := n) (by show ((cI z s (pd b)).regions g)[i]? = _; rw [Cut.regions_get, sI.rs, e]; rfl)
    have tw := twS_eval (env := (cI z s (pd b)).envAt k g st.data) h.clm (by omega) hN hnear
      (load_word (by rw [hr (i := 22) (j := 83) (n := 8) rfl, hT.g83]; exact BitVec.add_zero _) (tabWord h.clm (by omega) (by omega) keepF).2)
      (load_word (by rw [hr (i := 23) (j := 84) (n := 8) rfl, hT.g84]; exact BitVec.add_zero _) (tabWord h.clm (by omega) (by omega) keepF).2)
      (load_word (by rw [hr (i := 24) (j := 85) (n := 8) rfl, hT.g85]; exact BitVec.add_zero _) (tabWord h.clm (by omega) (by omega) keepF).2)
    have same : ∀ i, i ≠ 78 → gOf [(78, twS)] ((cI z s (pd b)).envAt k g st.data) i = g i := fun i hi ↦ ChunkWalk.gOf_none (by simp [List.lookup, beq_eq_false_iff_ne.mpr hi])
    refine Exists.elim (C0.to (own := []) (P' := fun g d ↦ (Blk D c b1 b2 b3 w z s0 s j a a' g ∧ g 78 = t) ∧ BM (Rst A D c b3 w f n) b1 w0 t (3 * (2 * j * 2 ^ s)) (3 * 2 ^ s) 0 d) hA sI noOwn sW hm hpc
      ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn (fun _ hq ↦ by rw [show (cW z s (pd b)).aliases = [] from rfl] at hq; cases hq) (bd fun i hi ↦ same i (by omega))
      fun hk ↦ ⟨⟨hQ.of fun i _ _ _ _ _ h7 _ _ ↦ same i h7, tw.trans ht⟩, hB.keepM h hM hk⟩) fun g2 h2 ↦ fromW hp h hb hS hB h2

#guard_axioms fromI

end

end

end ProverX64V3Clmul.Whir.FillStrips
