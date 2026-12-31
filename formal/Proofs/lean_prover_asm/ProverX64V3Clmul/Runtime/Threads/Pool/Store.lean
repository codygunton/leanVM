import ProverX64V3Clmul.Runtime.Threads.Pool.Run
import ProverX64V3Clmul.Runtime.Threads.Pool.Openings

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host]

/-- **One directive of the program, run from its address, with the spans it reads and writes**
(`Host.eventually_of_interp` for `stepS`). -/
theorem stepS_of_interp {k : Nat} {d : Directive} (hd : Host.prog[k]? = some d) (hz : 0 < Host.layout.size k)
    {post : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop}
    {s : MachineData}
    (h : AllS post (d.interp s ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)) [] []) :
    stepS Host.exe ⟨s, Host.addrOf k⟩ post := by
  have hsucc := Host.addrOf_succ hd
  unfold stepS Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd hz)]
  obtain ⟨n, hn⟩ : ∃ n, Host.layout.size k = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hz).symm⟩
  simp only [Directives.interp, hsucc, hn] at h ⊢
  exact h

end

/-! ## The opening's stores of `0` keep the invariant -/

section
variable [Host] {lib : Int64 → Prop} {Call : LibCalls}
  {Spawn : BitVec 64 → MachineState → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m : Nat} {e : Ent}

/-- **A plain store by thread 0 at `m`**, as the relation takes it (`plain_step`, `Store0` of `stepS`'s entries):
memory and the other buffers as they were, one more group `[e]` in thread 0's buffer. -/
structure Store0 (r : Run (arch lib Call Spawn)) (m : Nat) (e : Ent) : Prop where
  who : r.who m = 0
  mem : (r.s (m + 1)).mem = (r.s m).mem
  oth : ∀ j, j ≠ 0 → (r.s (m + 1)).buf j = (r.s m).buf j
  buf : (r.s (m + 1)).buf 0 = (r.s m).buf 0 ++ [[e]]

omit [Host] in
open Classical in
theorem wordEnts_snoc (b : List (List Ent)) (e : Ent) :
    wordEnts p (b ++ [[e]]) = wordEnts p b ++ (if OnWords p e then [e] else []) := by
  by_cases h : OnWords p e <;> simp [wordEnts, List.filter_append, h]

omit [Host] in
theorem onWords_of_isZ {a : BitVec 64} (ha : a = entryAt p ∨ a = exitedAt p) (h : IsZ a e) : OnWords p e := by
  obtain ⟨x, hx, -⟩ := h.all 0 (by decide)
  refine ⟨x, hx, ?_⟩
  rcases ha with rfl | rfl
  · exact .inl (h.bytes x hx).1
  · exact .inr (h.bytes x hx).1

/-- **A store of thread 0 keeps the invariant** when thread 0's entries on the words after it have the clause's
shape, and, if there are any, the entry word is closed and no worker joined. -/
theorem poolInv_store0 (h : Store0 r m e)
    (hshape : wordEnts p ((r.s (m + 1)).buf 0) = [] ∨
      (∃ e, wordEnts p ((r.s (m + 1)).buf 0) = [e] ∧ IsZ (entryAt p) e ∧ (wordsAt (r.s m).mem p).exited = 0) ∨
      (∃ e₁ e₂, wordEnts p ((r.s (m + 1)).buf 0) = [e₁, e₂] ∧ IsZ (exitedAt p) e₁ ∧ IsZ (entryAt p) e₂) ∨
      ∃ e, wordEnts p ((r.s (m + 1)).buf 0) = [e] ∧ IsZ (exitedAt p) e)
    (hquiet : wordEnts p ((r.s (m + 1)).buf 0) ≠ [] →
      Closed (wordsAt (r.s m).mem p).entry ∧ joinedAny (fun j ↦ JoinedH r p j m) T = 0)
    (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  have he : (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry := by simp only [wordsAt, h.mem]
  have hx : (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited := by simp only [wordsAt, h.mem]
  have hj : ∀ j, 1 ≤ j → (JoinedH r p j (m + 1) ↔ JoinedH r p j m) := fun _ _ ↦ joinedH_same he hx
  have hja := joinedAny_same (J' := fun j ↦ JoinedH r p j (m + 1)) (J := fun j ↦ JoinedH r p j m) (T := T) hj
  obtain ⟨hc, hset⟩ := hinv
  refine ⟨⟨fun j hj0 g hg ↦ hc.workers j hj0 g (h.oth j hj0 ▸ hg), fun g hg ↦ ?_, by rw [hx]; exact hshape,
    fun hne ↦ by rw [he, hja]; exact hquiet hne⟩, settled_same hset hj he hx⟩
  rw [h.buf] at hg
  rcases List.mem_append.1 hg with hg | hg
  · exact hc.one g hg
  · rw [List.mem_singleton.1 hg]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- **The opening's store of `0` to the counter** (or any store of thread 0 off the words) keeps the invariant. -/
theorem opening_off (h : Store0 r m e) (hoff : ¬ OnWords p e) (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  have hw : wordEnts p ((r.s (m + 1)).buf 0) = wordEnts p ((r.s m).buf 0) := by
    rw [h.buf, wordEnts_snoc]; simp [hoff]
  refine poolInv_store0 h (hw ▸ hinv.1.shape) (fun hne ↦ hinv.1.quiet (hw ▸ hne)) hinv

/-- **The opening's store of `0` to `exited`**, buffered while thread 0 has no entry on the words, the entry word
closed and no worker joined (after the previous site's wait, `site_quiet`, and its close), keeps the invariant. -/
theorem opening_exited (h : Store0 r m e) (hz : IsZ (exitedAt p) e) (h0 : wordEnts p ((r.s m).buf 0) = [])
    (hcl : Closed (wordsAt (r.s m).mem p).entry) (hq : joinedAny (fun j ↦ JoinedH r p j m) T = 0)
    (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  have hw : wordEnts p ((r.s (m + 1)).buf 0) = [e] := by
    rw [h.buf, wordEnts_snoc, h0]; simp [onWords_of_isZ (.inr rfl) hz]
  exact poolInv_store0 h (.inr (.inr (.inr ⟨e, hw, hz⟩))) (fun _ ↦ ⟨hcl, hq⟩) hinv

/-- **The opening's store of `0` to the entry word**, buffered after the store to `exited` (still buffered, or
landed: `exited` is `0`, the entry word closed and no worker joined), keeps the invariant. -/
theorem opening_entry (h : Store0 r m e) (hz : IsZ (entryAt p) e)
    (hpre : (∃ e₁, wordEnts p ((r.s m).buf 0) = [e₁] ∧ IsZ (exitedAt p) e₁) ∨
      (wordEnts p ((r.s m).buf 0) = [] ∧ (wordsAt (r.s m).mem p).exited = 0 ∧
        Closed (wordsAt (r.s m).mem p).entry ∧ joinedAny (fun j ↦ JoinedH r p j m) T = 0))
    (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  have hon := onWords_of_isZ (.inl rfl) hz
  rcases hpre with ⟨e₁, h1, hz₁⟩ | ⟨h0, hx0, hcl, hq⟩
  · have hw : wordEnts p ((r.s (m + 1)).buf 0) = [e₁, e] := by rw [h.buf, wordEnts_snoc, h1]; simp [hon]
    exact poolInv_store0 h (.inr (.inr (.inl ⟨e₁, e, hw, hz₁, hz⟩)))
      (fun _ ↦ hinv.1.quiet (by rw [h1]; simp)) hinv
  · have hw : wordEnts p ((r.s (m + 1)).buf 0) = [e] := by rw [h.buf, wordEnts_snoc, h0]; simp [hon]
    exact poolInv_store0 h (.inr (.inl ⟨e, hw, hz, hx0⟩)) (fun _ ↦ ⟨hcl, hq⟩) hinv

end

section
variable [Host]

/-- The 8 bytes at `a`, as an access span. -/
def span8 (a : BitVec 64) (h : a.toNat + 8 ≤ 2 ^ 64) : Std.Rco Kraken.AddressBound :=
  ⟨a.toFin.castSucc, ⟨a.toNat + 8, Nat.lt_succ_of_le h⟩⟩

/-- **`movq $0, d(%r)` in the relation's terms**: from its address, at the address `a` it computes, its one write
span the 8 bytes at `a`, its end the next directive with `0` stored there. -/
theorem store_stepS {j : Nat} {r : Reg64} {d : Int64} (hj : Host.prog[j]? = some (storeZero r d)) {s : MachineData}
    {a : BitVec 64}
    (ha : operandAddr .W64 { base := some (.reg r), idx := none, disp := .int64 d } s.regs
      ⟨Host.addrOf j, Host.addrOf (j + 1)⟩ = a)
    (hnw : a.toNat + 8 ≤ 2 ^ 64) {v : Int} (hld : Mem.loadInt s.dmem a 8 = some v) :
    stepS Host.exe ⟨s, Host.addrOf j⟩ fun st _ ws ↦ st.pc = Host.addrOf (j + 1) ∧
      st.data = { s with dmem := Mem.storeInt s.dmem a 8 0 } ∧ ws = [span8 a hnw] := by
  refine stepS_of_interp hj (Sym.instr_size_pos hj) ?_
  simp only [storeZero, Directive.interp, Instr.interp, AllS, Kraken.X64.Operation.interp, Operand.interp,
    MachineData.set, MachineData.store, Kraken.require_access]
  unfold operandAddr at ha
  rw [ha]
  have h8 : (a.toFin.castSucc : Nat) + (UInt64.ofNat Width.W64.bytes).toNat ≤ UInt64.size := by
    simpa [Width.bytes, UInt64.size] using hnw
  rw [dite_eq_left_of_eq_true (eq_true h8)]
  simp only [AllS, show Width.W64.bytes = 8 from rfl, hld, List.nil_append]
  refine ⟨?_, ?_, ?_⟩ <;> trivial

end

end ProverAsm.Threads.Pool
