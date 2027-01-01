module

public import ProverX64V3Clmul.Whir.RoundMsg.Edges
public import ProverX64V3Clmul.Whir.RoundMsg.Contract
public import ProverX64V3Clmul.Whir.Slots.Kit
public import ProverX64V3Clmul.Whir.Slots.Vals
import all ProverX64V3Clmul.Whir.RoundMsg.Edges
import all ProverX64V3Clmul.Whir.RoundMsg.Walks

/-!
# `round_msg_lsb`'s claim closure: what its proof keeps at each cut (x86-64)

- `Hyp`: a claim of the job, entered at `m`; `cl` it as a stretch of code; `gJ` its ghosts, and `chain_words` the words that it finds;
- `sumsAt`: the slot's sums before task `t`; `taskN`: the elements of task `t`;
- `Pc`: what every cut keeps; `P46`, `P80` the first task, `P126` a later one, `P167` the end; `At` the three together, as `Turns` takes them;
- the values of the code's symbolic words (`end_ev`, `over_ev`, `neg_first`).
-/

namespace ProverX64V3Clmul.Whir.RoundMsg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums
  (Sums sumsByte sumsByte_eq F192sAt accW in_of noWrap_sub noH num_eq nv_lit nv_add nv_mul nv_shl nv_ite nv_lt nv_eq nv_not nv_sub byteOf_inj)
open ProverAsm.Statement.Commit.X64 (InRegions)

set_option Elab.async false

@[expose] public section

variable [Host]

/-- **A claim of the job**, entered at `m`, or `m` with the memory after the call of `__tls_get_addr`. -/
structure Hyp (E : MsgEnv) (F G : ℕ → F192) (S : Nat) (B : BitVec 64 → Prop) (e : DataMem) (tb : BitVec 64) (c : Claim) (m : MachineData) : Prop where
  ent : Entry (E.tasksOf F G) S E.T (tasksN E.n) B e E.data tb c m
  msg : MsgIn E F G e
  pl : MsgPlaces E B
  /-- The frame, and `adjacent_dots`' stack with its return address below it. -/
  room : 1320 ≤ S

/-- The claim as a stretch of code. -/
def cl (E : MsgEnv) (F G : ℕ → F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) : Cx := ofClaim (E.tasksOf F G) S 400 tb c m

/-- The claim's objects by their ghosts. -/
def cst (E : MsgEnv) (tb : BitVec 64) (c : Claim) : List (Nat × BitVec 64) :=
  [(20, E.view), (21, E.run), (22, E.clo), (23, E.nAt), (24, tb + addrOf workerIdDtpoffLabel), (26, E.slot c.worker), (27, E.fp), (28, E.bp), (30, E.slots),
    (32, BitVec.ofNat 64 E.T), (33, BitVec.ofNat 64 E.n), (36, tb), (38, BitVec.ofNat 64 c.worker)]

/-- **The claim's ghosts**: the machine's, its objects, and the words of its slot. -/
def gJ (E : MsgEnv) (tb : BitVec 64) (c : Claim) (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m 400 j else if j < 60 then ((cst E tb c).lookup j).getD 0 else
    word m.dmem (E.slot c.worker + BitVec.ofNat 64 (if j = 72 then 0 else 8 + 8 * (j - 60)))

/-- The slot's sums before task `t`. -/
noncomputable def sumsAt (E : MsgEnv) (F G : ℕ → F192) (c : Claim) (m : MachineData) (t : Nat) : Sums :=
  (List.range' c.start (t - c.start)).foldl (fun s t ↦ sxor s (taskU F G E.n t)) (slotVal m.dmem (E.slot c.worker))

/-- The elements of task `t`. -/
def taskN (n t : Nat) : Nat := min 2048 (n - 2048 * t)

/-- What every cut keeps. -/
structure Pc (E : MsgEnv) (F G : ℕ → F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cl E F G S tb c m) d
  low : ∀ j < 50, g j = gJ E tb c m j

/-- The first task, the sums in the vectors. -/
structure P46 (E : MsgEnv) (F G : ℕ → F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pc E F G S tb c m g d where
  acc : Acc g 60 (sumsAt E F G c m c.start)

/-- The first task, no sums. -/
structure P80 (E : MsgEnv) (F G : ℕ → F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pc E F G S tb c m g d where
  acc : sumsAt E F G c m c.start = szero

/-- The offsets of the later task `t`. -/
structure Off (E : MsgEnv) (c : Claim) (t : Nat) (g : Nat → BitVec 64) : Prop where
  t1 : c.start < t
  g51 : g 51 = BitVec.ofNat 64 (2048 * (t + 1))
  g53 : g 53 = -BitVec.ofNat 64 (2048 * t)
  g54 : g 54 = E.bp + BitVec.ofNat 64 (49152 * t)
  g55 : g 55 = E.fp + BitVec.ofNat 64 (49152 * t)
  g56 : g 56 = BitVec.ofNat 64 (c.stop - t)

/-- A later task. -/
structure P126 (E : MsgEnv) (F G : ℕ → F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pc E F G S tb c m g d where
  off : Off E c t g
  g52 : g 52 = BitVec.ofNat 64 (2048 * t)
  acc : Acc g 60 (sumsAt E F G c m t)

/-- The claim's end. -/
structure P167 (E : MsgEnv) (F G : ℕ → F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pc E F G S tb c m g d where
  acc : Acc g 60 (sumsAt E F G c m c.stop)

/-- At a cut of the claim. -/
def AtM (k : Nat) (x : Cx) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k x.m0 400 x.Out noH B P g st

/-- **At the head of task `t`**, at the claim's end for `t = c.stop`. -/
def AtT (k : Nat) (E : MsgEnv) (F G : ℕ → F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (t : Nat) (st : MachineState) : Prop :=
  (t = c.start ∧ (AtM k (cl E F G S tb c m) c46 (P46 E F G S tb c m) st ∨ AtM k (cl E F G S tb c m) c80 (P80 E F G S tb c m) st)) ∨
    (t < c.stop ∧ AtM k (cl E F G S tb c m) c126 (P126 E F G S tb c m t) st) ∨ (t = c.stop ∧ AtM k (cl E F G S tb c m) c167 (P167 E F G S tb c m) st)

/-! ## The code's words -/

/-- The end of the elements from `a` on: at most `2048` of them. -/
def endS (a : Sym) : Sym := .ite (.cmp .ult .W64 (.var 33) (.bin .add .W64 a (.lit 2048))) (.var 33) (.bin .add .W64 a (.lit 2048))
/-- `a` is past `b`. -/
def over (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))
def shl11 : Sym := .bin .shl .W64 (.var 4) (.lit 11)
/-- A slot is left: the slots from the worker's on, at most one. -/
def room1 : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 32) (.var 38)) (.lit 1))) (.lit 1) (.bin .sub .W64 (.var 32) (.var 38))

end

public section

section
variable [Host] {env : Env}

theorem ult_ev {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (SBool.cmp .ult .W64 a b).eval env = decide (x < y) := nv_lt ha hb hx hy

theorem end_ev {a : Sym} {n t : Nat} (ha : a.eval env = BitVec.ofNat 64 (2048 * t)) (hn : env.vars 33 = BitVec.ofNat 64 n) (h : 2048 * t < n) (h64 : n + 4096 < 2 ^ 64) :
    (endS a).eval env = BitVec.ofNat 64 (2048 * t + taskN n t) := by
  have h1 : (Sym.var 33).eval env = BitVec.ofNat 64 n := hn
  have h2 := nv_add ha (nv_lit 2048)
  refine (nv_ite (nv_lt h1 h2 (by omega) (by omega)) h1 h2).trans (num_eq ?_)
  unfold taskN
  split <;> omega

theorem over_ev {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≤ y) :
    (over a b).eval env = false := by
  show ((SBool.not (.cmp .ult .W64 a b)).eval env && (SBool.not (.cmp .eq .W64 a b)).eval env) = false
  rw [nv_not (nv_lt ha hb hx hy), nv_not (nv_eq ha hb hx hy), ← Bool.decide_and, decide_eq_false_iff_not]
  omega

/-- **There is a slot**: the number of slots left is one. -/
theorem room_ev {T w : Nat} (h32 : env.vars 32 = BitVec.ofNat 64 T) (h38 : env.vars 38 = BitVec.ofNat 64 w) (hw : w < T) (hT : T < 2 ^ 64) :
    (isZero room1).eval env = false := by
  have h1 := nv_sub (a := .var 32) (b := .var 38) (E := env) h32 h38 (Nat.le_of_lt hw)
  have h2 := nv_ite (nv_not (nv_lt h1 (nv_lit 1) (by omega) (by decide))) (nv_lit 1) h1
  have h3 : (if ¬ T - w < 1 then 1 else T - w) = 1 := by split <;> omega
  rw [h3] at h2
  exact (isZero_ev h2 (by decide)).trans (by decide)

end

/-- Minus the next task's first element, from the first task's. -/
theorem neg_first (t : Nat) : BitVec.ofNat 64 (2048 * t) ^^^ BitVec.ofNat 64 (2 ^ 64 - 2048) = -BitVec.ofNat 64 (2048 * (t + 1)) := by
  have e1 : BitVec.ofNat 64 (2 ^ 64 - 2048) = ~~~(2047#64) := by decide
  have e2 : BitVec.ofNat 64 (2048 * t) = BitVec.ofNat 64 t <<< 11 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have e3 : BitVec.ofNat 64 (2048 * t) &&& 2047#64 = 0#64 := by
    rw [e2]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have : (2047#64).getLsbD i = decide (i < 11) := by
      revert i
      decide
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, this]
    by_cases h : i < 11 <;> simp [h]
  have e4 : BitVec.ofNat 64 (2048 * t) ^^^ 2047#64 = BitVec.ofNat 64 (2048 * t) + 2047#64 := by
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ e3]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have := congrArg (·.getLsbD i) e3
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_or]
    revert this
    cases (BitVec.ofNat 64 (2048 * t)).getLsbD i <;> cases (2047#64).getLsbD i <;> simp
  have e5 : ∀ a b : BitVec 64, a ^^^ ~~~b = ~~~(a ^^^ b) := fun a b ↦ by ext i; simp
  rw [e1, e5, e4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_not, BitVec.toNat_neg, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

section
variable [Host] {E : MsgEnv} {F G : ℕ → F192} {S : Nat} {B : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {m : MachineData}

theorem Hyp.good (h : Hyp E F G S B e tb c m) : Good (cl E F G S tb c m) := h.ent.good (ok h.msg h.pl) (Nat.le_trans (by decide) h.room)

/-- A claim's tasks have elements. -/
theorem Hyp.nums (h : Hyp E F G S B e tb c m) : 24 * E.n ≤ 2 ^ 64 ∧ c.start < c.stop ∧ (∀ t < c.stop, 2048 * t < E.n) := by
  have h1 := h.msg.noWrap (E.fp, 24 * E.n) (by simp [MsgEnv.objs])
  have hc := h.ent.claim
  have h2 := hc.1
  have h3 := hc.2.1
  unfold NoWrap at h1
  unfold tasksN at h3
  refine ⟨?_, h2, fun t ht ↦ ?_⟩
  · have : E.fp.toNat + 24 * E.n ≤ 2 ^ 64 := h1
    omega
  · omega

/-- What the closure reads. -/
theorem Hyp.obj (h : Hyp E F G S B e tb c m) {a : BitVec 64} {n : Nat} (hr : (a, n) ∈ E.objs) (h0 : 0 < n) : Obj (cl E F G S tb c m) a n :=
  ⟨h.msg.noWrap _ hr, h0, fun _ hi ↦ .inl ⟨_, hr, in_of (h.msg.noWrap _ hr) hi⟩⟩

/-- A word of an object. -/
theorem Hyp.word (h : Hyp E F G S B e tb c m) {a : BitVec 64} {n o v : Nat} (hr : (a, n) ∈ E.objs) (ho : o + 8 ≤ n) (hw : WordAt e (a + BitVec.ofNat 64 o) 8 v) :
    WordAt m.dmem (a + BitVec.ofNat 64 o) 8 v := hw.of_agree fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.ent.reads _ (.inl ⟨_, hr, in_of (h.msg.noWrap _ hr) (by show o + i < n; omega)⟩)

theorem gJ_fixed : Fixed m 400 (gJ E tb c m) := by
  have e : ∀ j < 18, gJ E tb c m j = fixedG m 400 j := fun j hj ↦ ite_eq_left hj
  refine ⟨fun r ↦ (e r.idx (by cases r <;> decide)).trans (fixedG_reg _ _ r), e 16 (by decide), ?_⟩
  rw [e 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

theorem gJ_5 (h : Hyp E F G S B e tb c m) : gJ E tb c m 5 = E.data := (gJ_fixed.regs .rdi).trans h.ent.rdi
theorem gJ_4 (h : Hyp E F G S B e tb c m) : gJ E tb c m 4 = BitVec.ofNat 64 c.start := by
  rw [show gJ E tb c m 4 = reg m .rsi from gJ_fixed.regs .rsi, ← h.ent.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem gJ_3 (h : Hyp E F G S B e tb c m) : gJ E tb c m 3 = BitVec.ofNat 64 c.stop := by
  rw [show gJ E tb c m 3 = reg m .rdx from gJ_fixed.regs .rdx, ← h.ent.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A cut's regions.** -/
theorem Hyp.regs (h : Hyp E F G S B e tb c m) {g : Nat → BitVec 64} (hl : ∀ j < 50, g j = gJ E tb c m j) {C : Cut2}
    (hC : Slots.regsC 400 C [(5, 16), (20, 24), (21, 8), (22, 40), (23, 8), (24, 8)] [(26, 104)] = true) : Regs (cl E F G S tb c m) C g := by
  refine Regs.of (x := cl E F G S tb c m) hC (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp p' hp' hne ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · show Obj _ (g 5) 16
      rw [hl 5 (by decide), gJ_5 h]; exact h.obj (by simp [MsgEnv.objs]) (by decide)
    · show Obj _ (g 20) 24
      rw [hl 20 (by decide)]; exact h.obj (a := E.view) (by simp [MsgEnv.objs]) (by decide)
    · show Obj _ (g 21) 8
      rw [hl 21 (by decide)]; exact h.obj (a := E.run) (by simp [MsgEnv.objs]) (by decide)
    · show Obj _ (g 22) 40
      rw [hl 22 (by decide)]; exact h.obj (a := E.clo) (by simp [MsgEnv.objs]) (by decide)
    · show Obj _ (g 23) 8
      rw [hl 23 (by decide)]; exact h.obj (a := E.nAt) (by simp [MsgEnv.objs]) (by decide)
    · show Obj _ (g 24) 8
      rw [hl 24 (by decide)]
      exact ⟨h.ent.num.noWrap, by decide, fun i hi ↦ .inr (.inl (in_of h.ent.num.noWrap hi))⟩
  · rw [List.mem_singleton.mp hp]
    show WObj _ (g 26) 104
    rw [hl 26 (by decide)]
    have hw := h.ent.claim.2.2
    have hN : NoWrap (E.slot c.worker) 104 := (noWrap_sub h.msg.slotsEnd (show 128 * c.worker + 104 ≤ 128 * E.T by omega) (by decide)).1
    exact ⟨hN, by decide, fun i hi ↦ .inl (in_of hN hi)⟩
  · exact absurd ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hp').symm) hne

/-- The slot's bytes are data memory. -/
theorem Hyp.slotM (h : Hyp E F G S B e tb c m) : ∀ i < 104, (m.dmem.get? (E.slot c.worker + BitVec.ofNat 64 i)).isSome := fun i hi ↦
  h.ent.mapped _ (.inr (.inl (inRange_ofNat hi (by decide))))

/-- **The words that the claim finds.** -/
theorem chain_words (h : Hyp E F G S B e tb c m) {env : Env} (hv : ∀ j, 18 ≤ j → env.vars j = gJ E tb c m j)
    (hb : ∀ r, 1 ≤ r → r < 8 → env.base r = [0, E.data, E.view, E.run, E.clo, E.nAt, tb + addrOf workerIdDtpoffLabel, E.slot c.worker].getD r 0) :
    ∀ w ∈ chainW ++ slotW, ∀ i < w.n, m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i) := by
  have i' := h.msg
  have hn := h.nums
  have hT : E.T < 2 ^ 64 := by have := i'.slotsEnd; unfold NoWrap at this; omega
  have nn : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun hx ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have p : ∀ {r : Nat} {a : BitVec 64}, env.base r = a → Sym.eval env (.ptr r 0) = a := fun {r a} e ↦ by
    show env.base r + BitVec.ofInt 64 0 = _
    rw [e]; exact BitVec.add_zero a
  have w1 : ∀ {r o n v : Nat} {a : BitVec 64} {s : Sym}, (a, n) ∈ E.objs → o + 8 ≤ n → WordAt e (a + BitVec.ofNat 64 o) 8 v → env.base r = a → (s.eval env).toNat = v →
      ∀ i < 8, m.dmem.get? (env.base r + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf (s.eval env) i) := fun hr ho hw hb hv ↦
    KeccakGkr.StepSums.word_bytes (h.word hr ho hw) (by rw [hb]) hv
  have b1 := hb 1 (by decide) (by decide); have b2 := hb 2 (by decide) (by decide); have b3 := hb 3 (by decide) (by decide); have b4 := hb 4 (by decide) (by decide)
  have b5 := hb 5 (by decide) (by decide); have b6 := hb 6 (by decide) (by decide); have b7 := hb 7 (by decide) (by decide)
  have v27 : env.vars 27 = E.fp := hv 27 (by decide)
  have v28 : env.vars 28 = E.bp := hv 28 (by decide)
  have v30 : env.vars 30 = E.slots := hv 30 (by decide)
  have v32 : (env.vars 32).toNat = E.T := by rw [hv 32 (by decide)]; exact nn hT
  have v33 : (env.vars 33).toNat = E.n := by rw [hv 33 (by decide)]; exact nn (by omega)
  have v38 : (env.vars 38).toNat = c.worker := by rw [hv 38 (by decide)]; exact nn (by have := h.ent.claim.2.2; omega)
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · simp only [chainW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1 (o := 0) (n := 16) (by simp [MsgEnv.objs]) (by decide) (by rw [z]; exact i'.data.1) b1 (congrArg _ (p b2))
    · exact w1 (o := 8) (n := 16) (by simp [MsgEnv.objs]) (by decide) i'.data.2 b1 (congrArg _ (p b3))
    · exact w1 (o := 0) (n := 24) (by simp [MsgEnv.objs]) (by decide) (by rw [z]; exact i'.view.1) b2 (congrArg _ v30)
    · exact w1 (o := 8) (n := 24) (by simp [MsgEnv.objs]) (by decide) i'.view.2.1 b2 rfl
    · exact w1 (o := 16) (n := 24) (by simp [MsgEnv.objs]) (by decide) i'.view.2.2 b2 v32
    · exact w1 (o := 0) (n := 8) (by simp [MsgEnv.objs]) (by decide) (by rw [z]; exact i'.run) b3 (congrArg _ (p b4))
    · exact w1 (o := 0) (n := 40) (by simp [MsgEnv.objs]) (by decide) (by rw [z]; exact i'.clo.1) b4 (congrArg _ (p b5))
    · exact w1 (o := 8) (n := 40) (by simp [MsgEnv.objs]) (by decide) i'.clo.2.1 b4 (congrArg _ v27)
    · exact w1 (o := 16) (n := 40) (by simp [MsgEnv.objs]) (by decide) i'.clo.2.2.1 b4 v33
    · exact w1 (o := 24) (n := 40) (by simp [MsgEnv.objs]) (by decide) i'.clo.2.2.2.1 b4 (congrArg _ v28)
    · exact w1 (o := 32) (n := 40) (by simp [MsgEnv.objs]) (by decide) i'.clo.2.2.2.2 b4 v33
    · exact w1 (o := 0) (n := 8) (by simp [MsgEnv.objs]) (by decide) (by rw [z]; exact i'.nAt) b5 v33
    · exact KeccakGkr.StepSums.word_bytes h.ent.num.word (by rw [b6]; exact z _) v38
  · have hs : ∀ o, o + 8 ≤ 104 → ∀ i < 8, m.dmem.get? (env.base 7 + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf (NativeRustcX64.word m.dmem (E.slot c.worker + BitVec.ofNat 64 o)) i) := fun o ho i hi ↦ by
      rw [b7]
      show m.dmem.get? (E.slot c.worker + _) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact get?_of_word (fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.slotM _ (by omega)) hi
    rcases List.mem_cons.1 hw with rfl | hw
    · show ∀ i < 8, _ = some (Sym.byteOf (env.vars 72) i)
      rw [hv 72 (by decide)]
      exact hs 0 (by decide)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      have hj := List.mem_range.1 hj
      show ∀ i < 8, _ = some (Sym.byteOf (env.vars (60 + j)) i)
      have e1 : gJ E tb c m (60 + j) = NativeRustcX64.word m.dmem (E.slot c.worker + BitVec.ofNat 64 (8 + 8 * j)) := by
        unfold gJ
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rw [hv _ (by omega), e1]
      exact hs (8 + 8 * j) (by omega)

/-! ## The sums -/

omit [Host] in
theorem sumsAt_start : sumsAt E F G c m c.start = slotVal m.dmem (E.slot c.worker) := by
  unfold sumsAt
  rw [Nat.sub_self]
  rfl

omit [Host] in
theorem sumsAt_succ {t : Nat} (h : c.start ≤ t) : sumsAt E F G c m (t + 1) = sxor (sumsAt E F G c m t) (taskU F G E.n t) := by
  unfold sumsAt
  rw [show t + 1 - c.start = (t - c.start) + 1 by omega, List.range'_1_concat, List.foldl_append, show c.start + (t - c.start) = t by omega]
  rfl

/-- The word `72` is the slot's first: its low bit tells whether the slot is full. -/
theorem Hyp.tag (h : Hyp E F G S B e tb c m) : (gJ E tb c m 72).toNat = wordOf m.dmem (E.slot c.worker) 8 := by
  have hm : ∀ i < 8, (m.dmem.get? (E.slot c.worker + BitVec.ofNat 64 i)).isSome := fun i hi ↦ h.slotM i (by omega)
  refine ((wordAt_of_digits (v := (gJ E tb c m 72).toNat) (by have := (gJ E tb c m 72).isLt; norm_num at this ⊢; exact this) fun i hi ↦ ?_).2).symm
  have e : gJ E tb c m 72 = NativeRustcX64.word m.dmem (E.slot c.worker) := by
    show NativeRustcX64.word m.dmem (E.slot c.worker + BitVec.ofNat 64 0) = _
    rw [show E.slot c.worker + BitVec.ofNat 64 0 = E.slot c.worker from BitVec.add_zero _]
  rw [e, get?_of_word hm hi]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

/-- **A full slot's words are its sums'.** -/
theorem Hyp.sums (h : Hyp E F G S B e tb c m) (hf : full m.dmem (E.slot c.worker)) : Acc (gJ E tb c m) 60 (slotVal m.dmem (E.slot c.worker)) := fun j hj ↦ byteOf_inj fun i hi ↦ by
  have e1 : gJ E tb c m (60 + j) = NativeRustcX64.word m.dmem (E.slot c.worker + BitVec.ofNat 64 (8 + 8 * j)) := by
    unfold gJ
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have h1 := get?_of_word (d := m.dmem) (a := E.slot c.worker + BitVec.ofNat 64 (8 + 8 * j))
    (fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.slotM _ (by omega)) hi
  have h2 := slotVal_byte hf h.slotM (i := 8 * j + i) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * j + i = 8 + (8 * j + i) by omega, h2, sumsByte_eq _ (by omega), show (8 * j + i) / 8 = j by omega,
    show (8 * j + i) % 8 = i by omega] at h1
  rw [e1]
  exact (Option.some.inj h1).symm

end

end

end ProverX64V3Clmul.Whir.RoundMsg
