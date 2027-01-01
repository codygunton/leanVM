module

public import ProverX64V3Clmul.Whir.FoldMsg.Job.Checks
public import ProverX64V3Clmul.Whir.FoldMsg.Job.Contract
import all ProverX64V3Clmul.Whir.FoldMsg.Job.Walks
import all ProverX64V3Clmul.Whir.FoldMsg.Job.Checks

/-!
# `fold_and_msg_lsb`'s claim closure: what its proof keeps at each cut (x86-64)

- `Hyp`: a claim of the job, entered at `m`; `cl` it as a stretch of code; `gJ` its ghosts, and `chain_words` the words that it finds;
- `sumsAt`: the slot's sums before task `t`;
- `Pb`, `Pc`: what every cut keeps, and what changed since a memory `d0`; `Hd`, `Tk`: the facts at the head of a task, and after the first division; `AtT` the head of a task or the claim's end;
- the values of the code's symbolic words.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Job

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.Whir.RoundMsg (tasksN taskU total full slotVal)
open ProverX64V3Clmul.KeccakGkr.RowsSums
  (Sums sumsByte sumsByte_eq F192sAt accW in_of noWrap_sub noH num_eq nv_lit nv_add nv_mul nv_shl nv_ite nv_lt nv_eq nv_not nv_sub byteOf_inj limb)
open ProverAsm.Statement.Commit.X64 (InRegions)

set_option Elab.async false

@[expose] public section

variable [Host]

/-- **A claim of the job**, entered at `m`, or `m` with the memory after the call of `__tls_get_addr`; `memcpy` has `Sm` bytes of stack. -/
structure Hyp (E : FoldEnv) (F G : ℕ → F192) (r : F192) (S Sm : Nat) (B : BitVec 64 → Prop) (e : DataMem) (tb : BitVec 64) (c : Claim) (m : MachineData) : Prop where
  ent : Entry (E.tasksOf F G r) S E.T (tasksN E.half) B e E.data tb c m
  inp : FoldIn E F G r e
  pl : FoldPlaces E B
  /-- The frame, and the chunks' closure's stack. -/
  room : taskStack + 256 ≤ S
  roomS : E.stream = true → Sm + 12736 + 256 ≤ S

/-- The claim as a stretch of code. -/
def cl (E : FoldEnv) (F G : ℕ → F192) (r : F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) : Cx := ofClaim (E.tasksOf F G r) S 256 tb c m

/-- The claim's objects by their ghosts. -/
def cst (E : FoldEnv) (tb : BitVec 64) (c : Claim) : List (Nat × BitVec 64) :=
  [(20, E.view), (21, E.clo), (22, E.pair), (23, E.ec), (24, tb + addrOf workerIdDtpoffLabel), (25, E.env), (26, E.slot c.worker), (27, E.cks), (30, E.slots),
    (32, BitVec.ofNat 64 E.T), (33, BitVec.ofNat 64 E.half), (34, E.fo), (35, E.bo), (36, tb), (38, BitVec.ofNat 64 c.worker)]

/-- **The claim's ghosts**: the machine's, its objects, and the words of its slot. -/
def gJ (E : FoldEnv) (tb : BitVec 64) (c : Claim) (m : MachineData) (j : Nat) : BitVec 64 :=
  if j < 18 then fixedG m 256 j else if j < 60 then ((cst E tb c).lookup j).getD 0 else
    word m.dmem (E.slot c.worker + BitVec.ofNat 64 (if j = 72 then 0 else 8 + 8 * (j - 60)))

/-- A task's sums. -/
def taskS (E : FoldEnv) (F G : ℕ → F192) (r : F192) (t : Nat) : Sums := taskU (fold F G r false) (fold F G r true) E.half t

/-- The slot's sums before task `t`. -/
noncomputable def sumsAt (E : FoldEnv) (F G : ℕ → F192) (r : F192) (c : Claim) (m : MachineData) (t : Nat) : Sums :=
  (List.range' c.start (t - c.start)).foldl (fun s t ↦ sxor s (taskS E F G r t)) (slotVal m.dmem (E.slot c.worker))

/-- What every cut keeps. -/
structure Pb (E : FoldEnv) (F G : ℕ → F192) (r : F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cl E F G r S tb c m) d
  low : ∀ j < 50, g j = gJ E tb c m j

/-- What task `t` may change. -/
def Chg (E : FoldEnv) (S : Nat) (c : Claim) (m : MachineData) (t : Nat) (q : BitVec 64) : Prop := (E.slotV c.worker q ∨ E.P t q) ∨ scratch m S q

/-- Also, since the memory `d0`, only what task `t` may change. -/
structure Pc (E : FoldEnv) (F G : ℕ → F192) (r : F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (d0 : DataMem) (t : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pb E F G r S tb c m g d where
  chg : SameOutside d0 d.dmem (Chg E S c m t)

/-- **The head of task `t`.** -/
structure Hd (E : FoldEnv) (F G : ℕ → F192) (r : F192) (c : Claim) (m : MachineData) (t : Nat) (g : Nat → BitVec 64) : Prop where
  g50 : g 50 = BitVec.ofNat 64 t
  g73 : g 73 = BitVec.ofNat 64 1
  acc : Acc g 60 (sumsAt E F G r c m t)

/-- **After the first division**: its elements, and its first output. -/
structure Tk (E : FoldEnv) (F G : ℕ → F192) (r : F192) (c : Claim) (m : MachineData) (t : Nat) (g : Nat → BitVec 64) : Prop extends Hd E F G r c m t g where
  g51 : g 51 = BitVec.ofNat 64 (E.part t)
  g52 : g 52 = E.chunk false t

/-- The claim's end. -/
structure Ed (E : FoldEnv) (F G : ℕ → F192) (r : F192) (c : Claim) (m : MachineData) (g : Nat → BitVec 64) : Prop where
  g73 : g 73 = BitVec.ofNat 64 1
  acc : Acc g 60 (sumsAt E F G r c m c.stop)

/-- At a cut of the claim. -/
def AtM (k : Nat) (x : Cx) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k x.m0 256 x.Out noH B P g st

/-- **At the head of task `t`**, at the claim's end for `t = c.stop`. -/
def AtT (k : Nat) (E : FoldEnv) (F G : ℕ → F192) (r : F192) (S : Nat) (tb : BitVec 64) (c : Claim) (m : MachineData) (t : Nat) (st : MachineState) : Prop :=
  (t < c.stop ∧ AtM k (cl E F G r S tb c m) c77 (fun g d ↦ Pb E F G r S tb c m g d ∧ Hd E F G r c m t g) st) ∨
    (t = c.stop ∧ AtM k (cl E F G r S tb c m) c146 (fun g d ↦ Pb E F G r S tb c m g d ∧ Ed E F G r c m g) st)

/-- A slot is left: the slots from the worker's on, at most one. -/
def room1 : Sym := .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 32) (.var 38)) (.lit 1))) (.lit 1) (.bin .sub .W64 (.var 32) (.var 38))

end

public section

section
variable [Host] {env : Env}

/-- **There is a slot**: the number of slots left is one. -/
theorem room_ev {T w : Nat} (h32 : env.vars 32 = BitVec.ofNat 64 T) (h38 : env.vars 38 = BitVec.ofNat 64 w) (hw : w < T) (hT : T < 2 ^ 64) :
    (isZero room1).eval env = false := by
  have h1 := nv_sub (a := .var 32) (b := .var 38) (E := env) h32 h38 (Nat.le_of_lt hw)
  have h2 := nv_ite (nv_not (nv_lt h1 (nv_lit 1) (by omega) (by decide))) (nv_lit 1) h1
  have h3 : (if ¬ T - w < 1 then 1 else T - w) = 1 := by split <;> omega
  rw [h3] at h2
  exact (isZero_ev h2 (by decide)).trans (by decide)

/-- The offsets of a task. -/
theorem ofs_ev {t : Nat} (h : env.vars 50 = BitVec.ofNat 64 t) : ofsS.eval env = BitVec.ofNat 64 (2048 * t) ∧ bytS.eval env = BitVec.ofNat 64 (49152 * t) := by
  have v : (Sym.var 50).eval env = BitVec.ofNat 64 t := h
  have h1 : ofsS.eval env = BitVec.ofNat 64 (2048 * t) := by
    show BinOp.apply .mul .W64 (BitVec.ofNat 64 2048) ((Sym.var 50).eval env) = _
    rw [v]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_mul _ _).symm
  exact ⟨h1, (nv_shl (nv_add h1 (nv_mul h1 2)) (by decide)).trans (num_eq (by omega))⟩

/-- A task's elements. -/
theorem num_ev {n t : Nat} (h : env.vars 50 = BitVec.ofNat 64 t) (hn : env.vars 33 = BitVec.ofNat 64 n) (ht : 2048 * t < n) (h64 : n < 2 ^ 64) :
    numS.eval env = BitVec.ofNat 64 (min 2048 (n - 2048 * t)) := by
  have h1 := nv_sub (a := .var 33) (E := env) hn (ofs_ev h).1 (Nat.le_of_lt ht)
  refine (nv_ite (nv_not (nv_lt h1 (nv_lit 2048) (by omega) (by decide))) (nv_lit 2048) h1).trans (num_eq ?_)
  split <;> omega

/-- The number of chunks. -/
theorem cnt_ev {n : Nat} (h95 : env.vars 95 = BitVec.ofNat 64 (n / 2048)) (h96 : env.vars 96 = BitVec.ofNat 64 (n % 2048)) : cntS.eval env = BitVec.ofNat 64 (tasksN n) := by
  have hr := Nat.mod_lt n (show 0 < 2048 by decide)
  have e0 : ∀ q : BitVec 64, q - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 1 = q := fun q ↦ by bv_omega
  have e1 : ∀ q : BitVec 64, q - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 0 = q + BitVec.ofNat 64 1 := fun q ↦ by bv_omega
  have v96 : (Sym.var 96).eval env = BitVec.ofNat 64 (n % 2048) := h96
  have h1 := nv_ite (nv_lt v96 (nv_lit 1) (by omega) (by decide)) (nv_lit 1) (nv_lit 0)
  have h2 : cntS.eval env = BitVec.ofNat 64 (n / 2048) - BitVec.ofNat 64 18446744073709551615 - BitVec.ofNat 64 (if n % 2048 < 1 then 1 else 0) := by
    rw [← h1, ← h95]
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 95) (BitVec.ofNat 64 18446744073709551615)) _ = _
    simp only [BinOp.apply, low_W64, ext_W64]
  rw [h2]
  unfold tasksN
  split
  · rw [e0]; exact num_eq (by omega)
  · rw [e1, ← BitVec.ofNat_add]; exact num_eq (by omega)

/-- **The task is one of the chunks.** -/
theorem in_ev {n t : Nat} (h95 : env.vars 95 = BitVec.ofNat 64 (n / 2048)) (h96 : env.vars 96 = BitVec.ofNat 64 (n % 2048)) (h50 : env.vars 50 = BitVec.ofNat 64 t) (ht : t < tasksN n)
    (h64 : n + 2048 ≤ 2 ^ 64) : inS.eval env = true := by
  have : tasksN n < 2 ^ 64 := by unfold tasksN; omega
  rw [inS, nv_lt (a := .var 50) h50 (cnt_ev h95 h96) (by omega) this]
  exact decide_eq_true ht

/-- The lengths are on `32` bits. -/
theorem small_ev {n : Nat} (hn : env.vars 33 = BitVec.ofNat 64 n) (h64 : n < 2 ^ 64) (h : smallS.eval env = true) : n < 2 ^ 32 := by
  have v : (Sym.var 33).eval env = BitVec.ofNat 64 n := hn
  have h : decide (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (env.vars 33) (BitVec.ofNat 64 2048)) (BitVec.ofNat 64 32) = BitVec.ofNat 64 0) = true := (ChunkWalk.ev_eq _ _).symm.trans h
  have e := of_decide_eq_true h
  rw [ChunkWalk.or64, ChunkWalk.shr64 _ (by decide), hn] at e
  have e := congrArg BitVec.toNat e
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, Nat.shiftRight_eq_div_pow] at e
  have h1 : n ≤ n ||| (BitVec.ofNat 64 2048).toNat := Nat.left_le_or
  have e : (n ||| (BitVec.ofNat 64 2048).toNat) / 2 ^ 32 = 0 := e
  omega

end

section
variable [Host] {E : FoldEnv} {F G : ℕ → F192} {r : F192} {S Sm : Nat} {B : BitVec 64 → Prop} {e : DataMem} {tb : BitVec 64} {c : Claim} {m : MachineData}

theorem Hyp.good (h : Hyp E F G r S Sm B e tb c m) : Good (cl E F G r S tb c m) := h.ent.good (ok h.inp h.pl) (Nat.le_trans (by decide) h.room)

/-- A claim's tasks have elements. -/
theorem Hyp.nums (h : Hyp E F G r S Sm B e tb c m) : 48 * E.half ≤ 2 ^ 64 ∧ c.start < c.stop ∧ (∀ t < c.stop, t < tasksN E.half) := by
  have h1 := h.inp.noWrap (E.fp, 24 * (2 * E.half)) (by simp [FoldEnv.objs])
  have hc := h.ent.claim
  have h2 := hc.1
  have h3 := hc.2.1
  have h1 : E.fp.toNat + 24 * (2 * E.half) ≤ 2 ^ 64 := h1
  exact ⟨by omega, h2, fun t ht ↦ by omega⟩

/-- What the closure reads. -/
theorem Hyp.obj (h : Hyp E F G r S Sm B e tb c m) {a : BitVec 64} {n : Nat} (hr : (a, n) ∈ E.objs) (h0 : 0 < n) : Obj (cl E F G r S tb c m) a n :=
  ⟨h.inp.noWrap _ hr, h0, fun _ hi ↦ .inl ⟨_, hr, in_of (h.inp.noWrap _ hr) hi⟩⟩

/-- **What the job reads is as at the dispatch's start.** -/
theorem Hyp.rd (h : Hyp E F G r S Sm B e tb c m) {d : MachineData} (hK : Keep (cl E F G r S tb c m) d) {q : BitVec 64} (hq : InRegions E.objs q) : d.dmem.get? q = e.get? q :=
  (hK.read h.good (.inl hq)).trans (h.ent.reads q (.inl hq))

/-- A word of an object. -/
theorem Hyp.word (h : Hyp E F G r S Sm B e tb c m) {d : MachineData} (hK : Keep (cl E F G r S tb c m) d) {a : BitVec 64} {n : Nat} (o : Nat) {v : Nat} (hr : (a, n) ∈ E.objs) (ho : o + 8 ≤ n)
    (hw : WordAt e (a + BitVec.ofNat 64 o) 8 v) : WordAt d.dmem (a + BitVec.ofNat 64 o) 8 v := hw.of_agree fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.rd hK ⟨_, hr, in_of (h.inp.noWrap _ hr) (by show o + i < n; omega)⟩

theorem Hyp.keep0 (h : Hyp E F G r S Sm B e tb c m) : Keep (cl E F G r S tb c m) m := ⟨h.ent.df, .refl _ _⟩

theorem gJ_fixed : Fixed m 256 (gJ E tb c m) := by
  have e : ∀ j < 18, gJ E tb c m j = fixedG m 256 j := fun j hj ↦ ite_eq_left hj
  refine ⟨fun r ↦ (e r.idx (by cases r <;> decide)).trans (fixedG_reg _ _ r), e 16 (by decide), ?_⟩
  rw [e 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

theorem gJ_5 (h : Hyp E F G r S Sm B e tb c m) : gJ E tb c m 5 = E.data := (gJ_fixed.regs .rdi).trans h.ent.rdi
theorem gJ_4 (h : Hyp E F G r S Sm B e tb c m) : gJ E tb c m 4 = BitVec.ofNat 64 c.start := by
  rw [show gJ E tb c m 4 = reg m .rsi from gJ_fixed.regs .rsi, ← h.ent.rsi, BitVec.ofNat_toNat, BitVec.setWidth_eq]
theorem gJ_3 (h : Hyp E F G r S Sm B e tb c m) : gJ E tb c m 3 = BitVec.ofNat 64 c.stop := by
  rw [show gJ E tb c m 3 = reg m .rdx from gJ_fixed.regs .rdx, ← h.ent.rdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A cut's regions.** -/
theorem Hyp.regs (h : Hyp E F G r S Sm B e tb c m) {g : Nat → BitVec 64} (hl : ∀ j < 50, g j = gJ E tb c m j) {C : Cut2} (hC : Slots.regsC 256 C rosJ wosJ = true) :
    Regs (cl E F G r S tb c m) C g := by
  refine Regs.of (x := cl E F G r S tb c m) hC (fun p hp ↦ ?_) (fun p hp ↦ ?_) fun p hp p' hp' hne ↦ ?_
  · simp only [rosJ, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show Obj _ (g 5) 16
      rw [hl 5 (by decide), gJ_5 h]; exact h.obj (by simp [FoldEnv.objs]) (by decide)
    · show Obj _ (g 20) 24
      rw [hl 20 (by decide)]; exact h.obj (a := E.view) (by simp [FoldEnv.objs]) (by decide)
    · show Obj _ (g 21) 24
      rw [hl 21 (by decide)]; exact h.obj (a := E.clo) (by simp [FoldEnv.objs]) (by decide)
    · show Obj _ (g 22) 16
      rw [hl 22 (by decide)]; exact h.obj (a := E.pair) (by simp [FoldEnv.objs]) (by decide)
    · show Obj _ (g 23) 8
      rw [hl 23 (by decide)]; exact h.obj (a := E.ec) (by simp [FoldEnv.objs]) (by decide)
    · show Obj _ (g 27) 48
      rw [hl 27 (by decide)]; exact h.obj (a := E.cks) (by simp [FoldEnv.objs]) (by decide)
    · show Obj _ (g 24) 8
      rw [hl 24 (by decide)]
      exact ⟨h.ent.num.noWrap, by decide, fun i hi ↦ .inr (.inl (in_of h.ent.num.noWrap hi))⟩
  · rw [List.mem_singleton.mp hp]
    show WObj _ (g 26) 104
    rw [hl 26 (by decide)]
    have hw := h.ent.claim.2.2
    have hN : NoWrap (E.slot c.worker) 104 := (noWrap_sub h.inp.slotsEnd (show 128 * c.worker + 104 ≤ 128 * E.T by omega) (by decide)).1
    exact ⟨hN, by decide, fun i hi ↦ .inl (in_of hN hi)⟩
  · exact absurd ((List.mem_singleton.mp hp).trans (List.mem_singleton.mp hp').symm) hne

/-- The slot's bytes are data memory. -/
theorem Hyp.slotM (h : Hyp E F G r S Sm B e tb c m) : ∀ i < 104, (m.dmem.get? (E.slot c.worker + BitVec.ofNat 64 i)).isSome := fun i hi ↦
  h.ent.mapped _ (.inr (.inl (inRange_ofNat hi (by decide))))

theorem gJ_slot {j : Nat} (hj : j < 12) : gJ E tb c m (60 + j) = NativeRustcX64.word m.dmem (E.slot c.worker + BitVec.ofNat 64 (8 + 8 * j)) := by
  unfold gJ
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- **The words that the claim finds.** -/
theorem chain_words (h : Hyp E F G r S Sm B e tb c m) {env : Env} (hv : ∀ j, 18 ≤ j → env.vars j = gJ E tb c m j)
    (hb : ∀ r, 1 ≤ r → r < 9 → env.base r = [0, E.data, E.view, E.clo, E.pair, E.ec, E.cks, tb + addrOf workerIdDtpoffLabel, E.slot c.worker].getD r 0) :
    ∀ w ∈ chainW ++ slotW 72, ∀ i < w.n, m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i) := by
  have i' := h.inp
  have hn := h.nums
  have hT : E.T < 2 ^ 64 := by have := i'.slotsEnd; unfold NoWrap at this; omega
  have nn : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun hx ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have p : ∀ {r : Nat} {a : BitVec 64}, env.base r = a → Sym.eval env (.ptr r 0) = a := fun {r a} e ↦ by
    show env.base r + BitVec.ofInt 64 0 = _
    rw [e]; exact BitVec.add_zero a
  have w1 : ∀ {r o n v : Nat} {a : BitVec 64} {s : Sym}, (a, n) ∈ E.objs → o + 8 ≤ n → WordAt e (a + BitVec.ofNat 64 o) 8 v → env.base r = a → (s.eval env).toNat = v →
      ∀ i < 8, m.dmem.get? (env.base r + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf (s.eval env) i) := fun hr ho hw hb hv ↦
    KeccakGkr.StepSums.word_bytes (h.word h.keep0 _ hr ho hw) (by rw [hb]) hv
  have b1 : env.base 1 = E.data := hb 1 (by decide) (by decide)
  have b2 : env.base 2 = E.view := hb 2 (by decide) (by decide)
  have b3 : env.base 3 = E.clo := hb 3 (by decide) (by decide)
  have b4 : env.base 4 = E.pair := hb 4 (by decide) (by decide)
  have b5 : env.base 5 = E.ec := hb 5 (by decide) (by decide)
  have b6 : env.base 6 = E.cks := hb 6 (by decide) (by decide)
  have b7 : env.base 7 = tb + addrOf workerIdDtpoffLabel := hb 7 (by decide) (by decide)
  have b8 : env.base 8 = E.slot c.worker := hb 8 (by decide) (by decide)
  have v25 : env.vars 25 = E.env := hv 25 (by decide)
  have v30 : env.vars 30 = E.slots := hv 30 (by decide)
  have v32 : (env.vars 32).toNat = E.T := by rw [hv 32 (by decide)]; exact nn hT
  have v33 : (env.vars 33).toNat = E.half := by rw [hv 33 (by decide)]; exact nn (by omega)
  have v34 : env.vars 34 = E.fo := hv 34 (by decide)
  have v35 : env.vars 35 = E.bo := hv 35 (by decide)
  have v38 : (env.vars 38).toNat = c.worker := by rw [hv 38 (by decide)]; exact nn (by have := h.ent.claim.2.2; omega)
  intro w hw
  rcases List.mem_append.1 hw with hw | hw
  · simp only [chainW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w1 (o := 0) (n := 16) (by simp [FoldEnv.objs]) (by decide) (by rw [z]; exact i'.data.1) b1 (congrArg _ (p b2))
    · exact w1 (o := 8) (n := 16) (by simp [FoldEnv.objs]) (by decide) i'.data.2 b1 (congrArg _ (p b3))
    · exact w1 (o := 0) (n := 24) (by simp [FoldEnv.objs]) (by decide) (by rw [z]; exact i'.view.1) b2 (congrArg _ v30)
    · exact w1 (o := 8) (n := 24) (by simp [FoldEnv.objs]) (by decide) i'.view.2.1 b2 rfl
    · exact w1 (o := 16) (n := 24) (by simp [FoldEnv.objs]) (by decide) i'.view.2.2 b2 v32
    · exact w1 (o := 16) (n := 24) (by simp [FoldEnv.objs]) (by decide) i'.clo b3 (congrArg _ (p b4))
    · exact w1 (o := 0) (n := 16) (by simp [FoldEnv.objs]) (by decide) (by rw [z]; exact i'.pair.1) b4 (congrArg _ (p b5))
    · exact w1 (o := 8) (n := 16) (by simp [FoldEnv.objs]) (by decide) i'.pair.2 b4 (congrArg _ (p b6))
    · exact w1 (o := 0) (n := 8) (by simp [FoldEnv.objs]) (by decide) (by rw [z]; exact i'.ec) b5 (congrArg _ v25)
    · exact w1 (o := 0) (n := 48) (by simp [FoldEnv.objs]) (by decide) (by rw [z]; exact i'.cks.1) b6 (congrArg _ v34)
    · exact w1 (o := 8) (n := 48) (by simp [FoldEnv.objs]) (by decide) i'.cks.2.1 b6 rfl
    · exact w1 (o := 16) (n := 48) (by simp [FoldEnv.objs]) (by decide) i'.cks.2.2.1 b6 v33
    · exact w1 (o := 24) (n := 48) (by simp [FoldEnv.objs]) (by decide) i'.cks.2.2.2.1 b6 (congrArg _ v35)
    · exact w1 (o := 32) (n := 48) (by simp [FoldEnv.objs]) (by decide) i'.cks.2.2.2.2.1 b6 rfl
    · exact w1 (o := 40) (n := 48) (by simp [FoldEnv.objs]) (by decide) i'.cks.2.2.2.2.2 b6 v33
    · exact KeccakGkr.StepSums.word_bytes h.ent.num.word (by rw [b7]; exact z _) v38
  · have hs : ∀ o, o + 8 ≤ 104 → ∀ i < 8, m.dmem.get? (env.base 8 + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf (NativeRustcX64.word m.dmem (E.slot c.worker + BitVec.ofNat 64 o)) i) := fun o ho i hi ↦ by
      rw [b8, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact get?_of_word (fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.slotM _ (by omega)) hi
    rcases List.mem_cons.1 hw with rfl | hw
    · show ∀ i < 8, _ = some (Sym.byteOf (env.vars 72) i)
      rw [hv 72 (by decide)]
      exact hs 0 (by decide)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      have hj := List.mem_range.1 hj
      show ∀ i < 8, _ = some (Sym.byteOf (env.vars (60 + j)) i)
      rw [hv _ (by omega), gJ_slot hj]
      exact hs (8 + 8 * j) (by omega)

/-! ## The sums -/

omit [Host] in
theorem sumsAt_start : sumsAt E F G r c m c.start = slotVal m.dmem (E.slot c.worker) := by
  unfold sumsAt
  rw [Nat.sub_self]
  rfl

omit [Host] in
theorem sumsAt_succ {t : Nat} (h : c.start ≤ t) : sumsAt E F G r c m (t + 1) = sxor (sumsAt E F G r c m t) (taskS E F G r t) := by
  unfold sumsAt
  rw [show t + 1 - c.start = (t - c.start) + 1 by omega, List.range'_1_concat, List.foldl_append, show c.start + (t - c.start) = t by omega]
  rfl

omit [Host] in
/-- **The claim's sums.** -/
theorem sumsAt_stop {ks : List Claim} (h : slotVal m.dmem (E.slot c.worker) = total (fold F G r false) (fold F G r true) E.half ks) :
    sumsAt E F G r c m c.stop = total (fold F G r false) (fold F G r true) E.half (ks ++ [c]) := by
  rw [RoundMsg.total_append, ← h]
  rfl

/-- The word `72` is the slot's first. -/
theorem Hyp.tag (h : Hyp E F G r S Sm B e tb c m) : gJ E tb c m 72 = BitVec.ofNat 64 (wordOf m.dmem (E.slot c.worker) 8) := by
  have hm : ∀ i < 8, (m.dmem.get? (E.slot c.worker + BitVec.ofNat 64 i)).isSome := fun i hi ↦ h.slotM i (by omega)
  have : (gJ E tb c m 72).toNat = wordOf m.dmem (E.slot c.worker) 8 := by
    refine ((wordAt_of_digits (v := (gJ E tb c m 72).toNat) (by have := (gJ E tb c m 72).isLt; norm_num at this ⊢; exact this) fun i hi ↦ ?_).2).symm
    have e : gJ E tb c m 72 = NativeRustcX64.word m.dmem (E.slot c.worker) := by
      show NativeRustcX64.word m.dmem (E.slot c.worker + BitVec.ofNat 64 0) = _
      rw [show E.slot c.worker + BitVec.ofNat 64 0 = E.slot c.worker from BitVec.add_zero _]
    rw [e, get?_of_word hm hi]
    unfold Sym.byteOf
    rw [Nat.pow_mul]
  rw [← this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A full slot's words are its sums'.** -/
theorem Hyp.sums (h : Hyp E F G r S Sm B e tb c m) (hf : full m.dmem (E.slot c.worker)) : Acc (gJ E tb c m) 60 (slotVal m.dmem (E.slot c.worker)) := fun j hj ↦ byteOf_inj fun i hi ↦ by
  have h1 := get?_of_word (d := m.dmem) (a := E.slot c.worker + BitVec.ofNat 64 (8 + 8 * j))
    (fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.slotM _ (by omega)) hi
  have h2 := RoundMsg.slotVal_byte hf h.slotM (i := 8 * j + i) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * j + i = 8 + (8 * j + i) by omega, h2, sumsByte_eq _ (by omega), show (8 * j + i) / 8 = j by omega,
    show (8 * j + i) % 8 = i by omega] at h1
  rw [gJ_slot hj]
  exact (Option.some.inj h1).symm

end

end

end ProverX64V3Clmul.Whir.FoldMsg.Job
