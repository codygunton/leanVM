import ProverX64V3Clmul.Runtime.Threads.Pool.Run
import ProverX64V3Clmul.Runtime.Threads.Pool.Openings

/-!
# An opening's stores of `0` (threads, step 2)

Thread 0 opens the pool by `movq $0` to the counter, to `exited` and to the entry word (`Pool/Openings.lean`), each
a plain store into its buffer. Here is what such a store is in the relation, and that the three keep the invariant:

- `stepS_of_interp`, `store_stepS`: the store writes one span, the 8 bytes at its address, and stores `0` there;
- `store_group`: from any view, its entries are one plain entry, the whole word with `0` (`IsZ`), when the word is
  8-aligned (one access, `Whole`), and no byte outside it changes;
- `store_sys`, `store_step0`: thread 0's step there is a `Store0`: memory and the other buffers as they were, one
  group `[e]` more in its own buffer, `IsZ a e`;
- `opening_off`, `opening_exited`, `opening_entry`: the store to the counter, to `exited` (the entry word closed, no
  worker joined, no entry on the words buffered) and to the entry word (after the store to `exited`, buffered or
  landed) keep `PoolAt`. The `lock incq` of the generation that ends the opening drains the buffer and leaves both
  words (`poolInv_same`).
-/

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
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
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
    (ha : operandAddr .W64 { base := some (.reg r), idx := none, disp := .int64 d } s.regs s.fsBase
      ⟨Host.addrOf j, Host.addrOf (j + 1)⟩ = a)
    (hnw : a.toNat + 8 ≤ 2 ^ 64) {v : Int} (hld : Mem.loadInt s.dmem a 8 = some v) :
    stepS Host.exe ⟨s, Host.addrOf j⟩ fun st _ ws ↦ st.pc = Host.addrOf (j + 1) ∧
      st.data = { s with dmem := Mem.storeInt s.dmem a 8 0 } ∧ ws = [span8 a hnw] := by
  refine stepS_of_interp hj (Sym.instr_size_pos hj) ?_
  simp only [storeZero, Directive.interp, Instr.interp, AllS, Kraken.X64.Operation.interp, Operand.interp,
    MachineData.set, MachineData.store, Kraken.require_access]
  have ha : @MachineData.linear _ ⟨.W64⟩ s { base := some (.reg r), idx := none, disp := .int64 d } ⟨Host.addrOf j, Host.addrOf (j + 1)⟩ = a := ha
  rw [ha]
  have h8 : (a.toFin.castSucc : Nat) + (UInt64.ofNat Width.W64.bytes).toNat ≤ UInt64.size := by
    simpa [Width.bytes, UInt64.size] using hnw
  rw [dite_eq_left_of_eq_true (eq_true h8)]
  simp only [AllS, show Width.W64.bytes = 8 from rfl, hld, List.nil_append]
  refine ⟨?_, ?_, ?_⟩ <;> trivial

/-! ## The entries of the store -/

omit [Host] in
theorem mem_span8 {a : BitVec 64} (hnw : a.toNat + 8 ≤ 2 ^ 64) (q : BitVec 64) :
    q ∈ addrs (span8 a hnw) ↔ InRange a 8 q := by
  simp only [addrs, span8, Fin.val_castSucc, BitVec.val_toFin, List.mem_map, List.mem_range]
  unfold InRange
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi' : i < 8 := by omega
    bv_omega
  · intro h
    exact ⟨(q - a).toNat, by omega, by bv_omega⟩

omit [Host] in
theorem toBytes_zero : ∀ k < 8, (Int.toBytes 8 0)[k]? = some 0 := by decide

omit [Host] in
/-- **The one entry of `movq $0` to an 8-aligned word**: from any view `d`, the store's entries are a single plain
entry, the whole word with `0` (`IsZ`): an aligned 8-byte span is one access (`Whole`), and the store changes no byte
outside it (no `Changed` bytes). -/
theorem store_group {d : DataMem} {a : BitVec 64} (hnw : a.toNat + 8 ≤ 2 ^ 64) (hal : a.toNat % 8 = 0)
    {cs : List Ent} (hc : Changed false d (Mem.storeInt d a 8 0) [span8 a hnw] cs) :
    ∃ e, entriesOf false [span8 a hnw] (Mem.storeInt d a 8 0) ++ cs = [e] ∧ IsZ a e := by
  have hwh : Whole (span8 a hnw) = true := by
    simp only [Whole, span8, Fin.val_castSucc, BitVec.val_toFin]
    simp [hal]
  have hget : ∀ q, (Mem.storeInt d a 8 0).get? q = if (q - a).toNat < 8 then some 0 else d.get? q := fun q ↦ by
    rw [Sym.get?_storeInt _ _ _ _ _ (Nat.le_refl _)]
    split
    · rename_i h; exact toBytes_zero _ h
    · rfl
  have hcs : cs = [] := List.eq_nil_iff_forall_not_mem.2 fun e he ↦ by
    obtain ⟨q, -, hq, hne⟩ := hc.2 e he
    have hn : ¬ InRange a 8 q := fun h ↦ hq _ List.mem_cons_self ((mem_span8 hnw q).2 h)
    rw [hget] at hne
    split at hne
    · exact hn ‹_›
    · exact hne rfl
  subst hcs
  refine ⟨⟨(addrs (span8 a hnw)).map fun q ↦ (q, (Mem.storeInt d a 8 0).get? q), false, false⟩,
    by simp [entriesOf, hwh], ⟨rfl, rfl, fun x hx ↦ ?_, fun i hi ↦ ?_⟩⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    have hin := (mem_span8 hnw q).1 hq
    have hin' : (q - a).toNat < 8 := hin
    refine ⟨hin, ?_⟩
    show (Mem.storeInt d a 8 0).get? q = some 0
    rw [hget]; simp only [hin', ↓reduceIte]
  · exact ⟨(a + BitVec.ofNat 64 i, _), List.mem_map.2 ⟨_, (mem_span8 hnw _).2 (DrainWalk.in_lt hi (by decide)), rfl⟩, rfl⟩

end

/-! ## Thread 0's store, in the relation -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- At the store's address the only instruction is the store. -/
theorem at_store {j : Nat} {rr : Reg64} {d : Int64} (hj : Host.prog[j]? = some (storeZero rr d)) {k : Nat}
    {i : Instr} {sz : Nat} (hk : Host.exe.program[k]? = some { directive := .instr i, size := sz })
    (hka : Host.exe.addrOf k = Host.addrOf j) : (.instr i : Directive) = storeZero rr d := by
  have hk' : Host.prog[k]? = some (.instr i) := by
    rw [Host.exe_getElem?] at hk
    obtain ⟨d', hd', he⟩ := Option.map_eq_some_iff.1 hk
    cases he
    exact hd'
  have hj' : Host.prog[j]? = some (.instr _) := hj
  rcases Nat.lt_trichotomy k j with h | rfl | h
  · exact absurd hka (addr_lt hk' h)
  · rw [hk'] at hj; exact Option.some.inj hj
  · exact absurd hka.symm (addr_lt hj' h)

/-- **A step of thread 0 at an opening's `movq $0, d(%r)`** to the 8-aligned word at `a`, data on its view: a plain
store (`Store0`) of one entry, the whole word with `0`. -/
theorem store_sys (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {S S' : Sys MachineState DataMem Ent G} {j : Nat} {rr : Reg64} {d : Int64}
    (hj : Host.prog[j]? = some (storeZero rr d)) (hs : Step (arch lib Call Spawn) 0 S S') {t : Thr MachineState}
    (ht : S.thr 0 = some t) (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf j) (hl : ¬ lib (Host.addrOf j))
    {a : BitVec 64}
    (ha : operandAddr .W64 { base := some (.reg rr), idx := none, disp := .int64 d } t.st.data.regs t.st.data.fsBase
      ⟨Host.addrOf j, Host.addrOf (j + 1)⟩ = a)
    (hnw : a.toNat + 8 ≤ 2 ^ 64) (hal : a.toNat % 8 = 0) {v : Int}
    (hld : Mem.loadInt (S.view (arch lib Call Spawn) 0) a 8 = some v) :
    ∃ e, S'.mem = S.mem ∧ (∀ j, j ≠ 0 → S'.buf j = S.buf j) ∧ S'.buf 0 = S.buf 0 ++ [[e]] ∧ IsZ a e := by
  have hns : t.st.pc ≠ Kraken.label! "syscall" := by rw [hpc]; exact fun e ↦ hl (e ▸ hsys)
  have hnd : ¬ FlushAt Host.exe t.st := by
    rintro ⟨k, i, sz, hk, -, hka, hP⟩
    have e := at_store hj hk (hka.trans hpc)
    unfold storeZero at e
    cases e
    rcases hP with ⟨_, _, h⟩ | h <;> exact h
  have hnt : ntAt (Host.addrOf j) = false := by
    unfold ntAt
    rw [decide_eq_false_iff_not]
    rintro ⟨k, i, sz, hk, hka, hn⟩
    have e := at_store hj hk hka
    unfold storeZero at e
    cases e
    exact hn
  have hsf : sfAt (Host.addrOf j) = false := by
    unfold sfAt
    rw [decide_eq_false_iff_not]
    rintro ⟨k, i, sz, hk, hka, hn⟩
    have e := at_store hj hk hka
    unfold storeZero at e
    cases e
    exact hn
  cases hs with
  | @exec _ _ l es ht' _ _ _ _ _ hm _ =>
    rw [ht] at ht'; cases ht'
    have hstep : stepS Host.exe (view t.st (S.view (arch lib Call Spawn) 0)) fun st _ ws ↦
        ∀ cs, Changed (ntAt t.st.pc) (S.view (arch lib Call Spawn) 0) st.data.dmem ws cs →
          ∃ e, (if sfAt t.st.pc then [fenceEnt] else []) ++ entriesOf (ntAt t.st.pc) ws st.data.dmem ++ cs = [e] ∧
            IsZ a e := by
      have h0 := store_stepS (s := { t.st.data with dmem := S.view (arch lib Call Spawn) 0 }) hj ha hnw hld
      show stepS Host.exe ⟨_, t.st.pc⟩ _
      rw [hpc, hnt, hsf]
      refine stepS.mono ?_ h0
      rintro st _ ws ⟨-, hst, rfl⟩ cs hc
      have hd : st.data.dmem = Mem.storeInt (S.view (arch lib Call Spawn) 0) a 8 0 := by rw [hst]
      rw [hd] at hc ⊢
      obtain ⟨e, he, hz⟩ := store_group hnw hal hc
      exact ⟨e, by simpa using he, hz⟩
    obtain ⟨e, he, hz⟩ : ∃ e, es = [e] ∧ IsZ a e :=
      hm.2 (fun _ x ↦ ∃ e, x.2 = [e] ∧ IsZ a e) (.inr ⟨by rw [hpc]; exact hl, hstep⟩)
    subst he
    have hl' : ¬ lib t.st.pc := by rw [hpc]; exact hl
    rw [Lift.landed_nolib hl', Lift.held_nolib hl']
    exact ⟨e, rfl, fun j hj ↦ by simp [Sys.set, hj], by simp [Sys.set], hz⟩
  | execD ht' _ _ _ _ hd => rw [ht] at ht'; cases ht'; exact absurd (hd.resolve_right fun h ↦ hns h.1) hnd
  | sleep ht' _ _ hw' => rw [ht] at ht'; cases ht'; simp [arch, hns] at hw'
  | wake _ _ ht' _ _ hk => rw [ht] at ht'; cases ht'; simp [arch, hns] at hk
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hs' => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ _ _ hs'.1) (hpc ▸ hl)

/-- **Thread 0's step at an opening's `movq $0, d(%r)`** in a run: a plain store (`Store0`) of one entry, the
whole word at `a` with `0`. -/
theorem store_step0 (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {r : Run (arch lib Call Spawn)} {m j : Nat} {rr : Reg64} {d : Int64} (hj : Host.prog[j]? = some (storeZero rr d))
    (hw : r.who m = 0) (hs : Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1))) {t : Thr MachineState}
    (ht : (r.s m).thr 0 = some t) (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf j) (hl : ¬ lib (Host.addrOf j))
    {a : BitVec 64}
    (ha : operandAddr .W64 { base := some (.reg rr), idx := none, disp := .int64 d } t.st.data.regs t.st.data.fsBase
      ⟨Host.addrOf j, Host.addrOf (j + 1)⟩ = a)
    (hnw : a.toNat + 8 ≤ 2 ^ 64) (hal : a.toNat % 8 = 0) {v : Int}
    (hld : Mem.loadInt ((r.s m).view (arch lib Call Spawn) 0) a 8 = some v) : ∃ e, Store0 r m e ∧ IsZ a e :=
  let ⟨e, h1, h2, h3, hz⟩ := store_sys hsys hsp hj hs ht hr hpc hl ha hnw hal hld
  ⟨e, ⟨hw, h1, h2, h3⟩, hz⟩

end

end ProverAsm.Threads.Pool
