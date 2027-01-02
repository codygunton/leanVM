module

public import ProverX64V3Clmul.KeccakGkr.Layer.Pass.Copy
import ProverAsm.Heavy

/-!
# `Round::pass`'s claim closures: the claim's segments and its end (x86-64)

`MidC`, `EndC`: what holds at the ends of a claim's segments, and at its end. `end_of`: a return with the sums of the claim's tasks in the slot is that end. `buf_held`: the claim's hands on
the buffer of a slot that was full. `Mem.withBuf`: the claim's memory once it has a buffer.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Pass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)

@[expose] public section

/-- **The claim's return**, the slot with the sums `v`. -/
structure RetSt [Kraken.Labels] (x : Cx) (a : BitVec 64) (v : Fin 8 → ℕ → ℕ) (s : MachineState) : Prop where
  pc : s.pc = retOf x.m0
  rsp : rspOf s.data = rspOf x.m0 + 8#64
  regs : ∀ g, calleeSaved g = true → s.data.regs.get64 g = x.m0.regs.get64 g
  df : s.data.df = false
  body : Body x a [] v x.c.stop s.data.dmem

/-- The worker's slots, as the claims' walk takes them. -/
def Ks [Kraken.Labels] (x : Cx) : Slots := (passSlot x.L x.M).slots

/-- What holds at the ends of the segments. -/
def MidC [Kraken.Labels] (x : Cx) : List (BitVec 64 × Nat) → DataMem → Prop := SlotMid (Ks x) x.c.worker ((Ks x).H x.c.worker x.m0.dmem)

/-- The claim's end. -/
def EndC [Kraken.Labels] (x : Cx) : List (BitVec 64 × Nat) → MachineState → Prop := SlotEnd (Ks x) (fun c _ ↦ rowsQ x.L x.M c) x.c x.m0

end

public section

/-! ## The sums depend only on their words -/

theorem foldl_rel {α β : Type} {R : α → α → Prop} {f g : α → β → α} (h : ∀ a b y, R a b → R (f a y) (g b y)) : ∀ (l : List β) {a b : α}, R a b → R (l.foldl f a) (l.foldl g b)
  | [], _, _, r => r
  | y :: l, _, _, r => foldl_rel h l (h _ _ y r)

theorem addMul_congr {a b acc acc' : ℕ → ℕ} {A B : ℕ} (h : ∀ k < 9, acc k = acc' k) :
    ∀ k < 9, ProverAsm.Model.KeccakGkr.Power.addMul A B a b acc k = ProverAsm.Model.KeccakGkr.Power.addMul A B a b acc' k := by
  have up : ∀ {f f' : ℕ → ℕ} (i y : ℕ), (∀ k < 9, f k = f' k) → ∀ k < 9, ProverAsm.Model.KeccakGkr.Power.xorAt f i y k = ProverAsm.Model.KeccakGkr.Power.xorAt f' i y k := fun {f f'} i y h k hk ↦ by
    unfold ProverAsm.Model.KeccakGkr.Power.xorAt
    by_cases e : k = i
    · subst e; rw [Function.update_self, Function.update_self, h k hk]
    · rw [Function.update_of_ne e, Function.update_of_ne e, h k hk]
  unfold ProverAsm.Model.KeccakGkr.Power.addMul
  refine foldl_rel (R := fun f f' : ℕ → ℕ ↦ ∀ k < 9, f k = f' k) (fun f f' i hf ↦ ?_) _ h
  refine foldl_rel (R := fun f f' : ℕ → ℕ ↦ ∀ k < 9, f k = f' k) (fun g g' j hg ↦ ?_) _ hf
  exact up _ _ (up _ _ hg)

/-- The tasks' sums from two states with the same nine words in each sum. -/
theorem sums_congr (M : PassModel) (l : List ℕ) {v v' : Fin 8 → ℕ → ℕ} (h : ∀ i, ∀ k < 9, v i k = v' i k) :
    ∀ i, ∀ k < 9, l.foldl (taskSums M) v i k = l.foldl (taskSums M) v' i k :=
  foldl_rel (R := fun w w' : Fin 8 → ℕ → ℕ ↦ ∀ i, ∀ k < 9, w i k = w' i k) (fun w w' t hw i ↦ by
    unfold taskSums RoundAdd.addQuadWords
    exact addMul_congr (hw i)) l h

theorem foldl_one {α : Type} (f : α → ℕ → α) (v : α) (t : ℕ) : (List.range' t (0 + 1)).foldl f v = f v t := rfl

theorem foldl_more {α : Type} (f : α → ℕ → α) (v : α) (t n : ℕ) : (List.range' t (n + 1 + 1)).foldl f v = (List.range' (t + 1) (n + 1)).foldl f (f v t) := rfl

section
variable [Kraken.Labels] {x : Cx} {WInv : DataMem → Prop} {bs : List (BitVec 64 × Nat)} {a : BitVec 64} {v : Fin 8 → ℕ → ℕ}

/-- The bytes of each kind are data memory at the entry. -/
theorem map0 (hx : x.Ok WInv) {κ : Kd} {q : BitVec 64} (h : x.In none κ q) : (x.m0.dmem.get? q).isSome := by
  cases κ with
  | fix =>
    rcases h with (h | h) | ⟨l, hl, -, h⟩
    · exact hx.map q (.inl h)
    · obtain ⟨h1, h2⟩ := (Sym.inRange_iff hx.num.noWrap).1 h.2
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      exact hx.num.word.1 i hi
    · obtain ⟨h1, h2⟩ := (Sym.inRange_iff (hx.got.1 l hl).2).1 h
      obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
      exact (hx.got.1 l hl).1.1 i hi
  | loc => exact hx.stk0 (hx.loc_stk h)
  | sav => exact hx.stk0 (hx.sav_stk h)
  | slot => exact hx.map q (.inr (.inl (hx.slot_in h)))
  | buf => obtain ⟨a, h, -⟩ := h; cases h
  | tab => exact hx.map q (.inr (.inr (hx.tab_in h)))

/-- **`Mem` with the buffer.** -/
theorem Mem.withBuf {l : List (Nat × BitVec 64)} {d : DataMem} (h : Mem x none l d) {a : BitVec 64} (hm : ∀ q, InRange a (bufBytes x.M) q → (d.get? q).isSome) : Mem x (some a) l d where
  map κ q hq := by
    cases κ with
    | buf => obtain ⟨b, e, hq⟩ := hq; cases e; exact hm q hq
    | fix => exact h.map .fix q hq
    | loc => exact h.map .loc q hq
    | sav => exact h.map .sav q hq
    | slot => exact h.map .slot q hq
    | tab => exact h.map .tab q hq
  low := h.low
  fix := h.fix
  sav := h.sav
  words := h.words

theorem bufNone {bs : List (BitVec 64 × Nat)} : BufO x bs none := fun _ h ↦ by cases h

theorem tn_shl7 {E : Env} {y : Sym} : ((Sym.bin .shl .W64 y (.lit 7)).eval E).toNat = (y.eval E).toNat * 128 % 2 ^ 64 := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
  show ((y.eval E) <<< 7).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem held_same (hx : x.Ok WInv) {d : DataMem} {p : Option (BitVec 64)} (h : ∀ q, x.In p .slot q → d.get? q = x.m0.dmem.get? q) :
    (Ks x).H x.c.worker d = (Ks x).H x.c.worker x.m0.dmem := (hx.inp.ok hx.rows).use.blocks _ _ _ h

theorem held_full {d : DataMem} (h : wordOf d x.sl 8 ≠ emptyWord) : (Ks x).H x.c.worker d = [(slotBuf d x.L x.c.worker, bufBytes x.M)] := ite_eq_right h

theorem held_empty {d : DataMem} (h : wordOf d x.sl 8 = emptyWord) : (Ks x).H x.c.worker d = [] := ite_eq_left h

theorem mid_same (hx : x.Ok WInv) {d : DataMem} (h : ∀ q, x.In none .slot q → d.get? q = x.m0.dmem.get? q) : MidC x bs d := by
  unfold MidC SlotMid
  rw [held_same hx h]
  exact ⟨fun _ h ↦ h, fun _ h ↦ .inl h⟩

/-- **The claim's return is the walk's end.** `v` are the sums that the slot had at the entry, or the zeros that the claim put in. -/
theorem end_of (hbs : (a, bufBytes x.M) ∈ (Ks x).H x.c.worker x.m0.dmem ∨ (a, bufBytes x.M) ∈ bs)
    (hH : ∀ b ∈ (Ks x).H x.c.worker x.m0.dmem, b = (a, bufBytes x.M))
    (hv : ∀ ks, (Ks x).I x.c.worker ks x.m0.dmem → ∀ i, ∀ k < 9, (passSlot x.L x.M).val ks i k = v i k) {s : MachineState}
    (h : RetSt x a ((List.range' x.c.start (x.c.stop - x.c.start)).foldl (taskSums x.M) v) s) : EndC x bs s := by
  have S := h.body.slot
  have e := held_full S.full
  rw [S.ptr] at e
  refine ⟨h.pc, h.rsp, h.regs, h.df, ⟨fun t h1 h2 ↦ h.body.tab t h1 h2, fun b hb ↦ ?_, fun ks hks ↦ ?_⟩, fun b hb ↦ ?_⟩
  · rw [e, List.mem_singleton] at hb
    exact hb ▸ hbs
  · show (passSlot x.L x.M).After x.c.worker (ks ++ [x.c]) s.data.dmem
    unfold WSlot.After
    rw [ite_eq_right (by simp), WSlot.val_append]
    obtain ⟨h1, h2, h3, h4⟩ := S.holds
    refine ⟨S.full, h1, h2, h3, fun n hn ↦ ?_⟩
    have := h4 n hn
    rwa [← sums_congr x.M _ (hv ks hks) _ _ (Nat.mod_lt _ (by decide))] at this
  · rw [e, hH b hb]
    exact List.mem_singleton_self _

/-- **The claim's hands on its slot's buffer.** -/
theorem buf_held (hH : HeldOk x.S (RdNum True x.tb (PassRd x.E x.R x.WRd)) ((passSlot x.L x.M).Wr (RowsOut x.L x.M) x.c) x.m0 ((Ks x).H x.c.worker x.m0.dmem))
    (hm : (a, bufBytes x.M) ∈ (Ks x).H x.c.worker x.m0.dmem) : Buf x [] a ∧ ∀ q, InRange a (bufBytes x.M) q → x.rd [] q ∧ (x.m0.dmem.get? q).isSome := by
  obtain ⟨-, -, h1, h2, -, h3⟩ := hH.each _ hm
  have w : ∀ q, InRange a (bufBytes x.M) q → x.WN q := fun q hq ↦ .inr ⟨_, hm, hq⟩
  refine ⟨⟨h2, fun q hq ↦ .inl (w q hq), fun q hq ↦ ?_⟩, fun q hq ↦ ⟨.inr (.inl (w q hq)), ?_⟩⟩
  · have h := h3 q hq
    exact ⟨fun h' ↦ h (h'.elim .inl fun h ↦ .inr (.inr (.inr (.inl h)))), fun h' ↦ h (.inr (.inr (.inl h'))), fun h' ↦ h (.inr (.inl (.inl h'))), fun h' ↦ h (.inr (.inl (.inr h')))⟩
  · obtain ⟨g1, g2⟩ := (Sym.inRange_iff h2).1 hq
    obtain ⟨i, hi, rfl⟩ := addr_of_range g1 g2
    exact h1 i hi

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Pass
