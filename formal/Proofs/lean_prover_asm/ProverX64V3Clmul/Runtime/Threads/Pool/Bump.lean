import ProverX64V3Clmul.Runtime.Threads.Pool.Window

/-!
# Thread 0's locked steps on the pool: the generation's bump and the close (threads, step 2)

An opening ends with `lock incq (%r)`, the generation bumped (`Pool/Openings.lean`); a site closes the pool, after
its own `drain`, by a loop of `lock cmpxchgq %rcx, 256(%r)` with RCX the entry word read, its closed bit set (`orq`
of `2^63`). Both are locked: the step is taken on an empty buffer (`direct_step`) and writes memory at once, from
whatever memory it finds, as the workers' join and exit (`Pool/Keeps.lean`). Each is stated from Kraken's semantics
for any place in the program and any base register, so it covers every site:

- `bump_acc`: `lock incq (%r)` changes no byte outside the 8 at `r`; `bump_step0`: thread 0's step there keeps
  `PoolAt` (the generation is apart from both words); `opening_bump`: at each generated opening;
- `close_acc`: `lock cmpxchgq %rcx, 256(%r)` stores RCX where the entry word held RAX and changes nothing else, or
  changes nothing; `close_step0`: thread 0's step there, RCX counting the joins RAX counts and closed, keeps
  `PoolAt` (a success leaves the joins and closes the word; thread 0 buffers nothing).
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk (envC envC_load step1Acc_of_interp wordOf_tr)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

/-! ## The two instructions, symbolically -/

/-- At an opening's `lock incq (%r)`: the generation alone, `r` at it. -/
def tGen (rr : Reg64) : SState := init [8] [(rr, .ptr 0 0)]

/-- The state after the bump. -/
def bumpS (rr : Reg64) : SState := ((stepD (lockIncq rr) (tGen rr)).map (·.1)).getD (init [])

theorem bump_eq (rr : Reg64) : stepD (lockIncq rr) (tGen rr) = some (bumpS rr, .fall) := by
  cases rr <;> decide +kernel

theorem bump_mem (rr : Reg64) : (bumpS rr).mem = [⟨0, 0, 8, .bin .add .W64 (.load 0 0 8) (.lit 1)⟩] := by
  cases rr <;> decide +kernel

/-- `lock cmpxchgq %rcx, 256(%r)`, a site's close. -/
def closeD (rr : Reg64) : Directive :=
  .instr (.regular .W64 .W64 (.lock (.cmpxchg (.low .rcx .W64))
    { base := some (.reg rr), idx := none, disp := .int64 256 }))

/-- At the close: the entry word alone, `r` 256 bytes below it. -/
def tClose (rr : Reg64) : SState := init [8] [(rr, .ptr 0 (-256))]

/-- The states after the close, if it succeeds and if not, and the condition. -/
def closeR (rr : Reg64) : SState × SState × SBool :=
  (stepCmpxchg (closeD rr) (tClose rr)).getD (init [], init [], .lit false)

theorem closeR_eq (rr : Reg64) :
    stepCmpxchg (closeD rr) (tClose rr) = some ((closeR rr).1, (closeR rr).2.1, (closeR rr).2.2) := by
  cases rr <;> decide +kernel

/-- The close's two states and its condition, the base register neither RAX nor RCX. -/
theorem closeR_ok {rr : Reg64} (hrr : rr ≠ .rax ∧ rr ≠ .rcx) :
    (closeR rr).1.mem = [⟨0, 0, 8, .reg .rcx⟩] ∧ (closeR rr).2.1.mem = [] ∧
      (closeR rr).2.2 = .cmp .eq .W64 (.reg .rax) (.load 0 0 8) := by
  cases rr <;> first | exact absurd rfl hrr.1 | exact absurd rfl hrr.2 | decide +kernel

/-! ## One step from any memory -/

section
variable [Host]

/-- A directive of the program is an infix of it. -/
theorem infix_of_get {j : Nat} {d : Directive} (hj : Host.prog[j]? = some d) : [d].IsInfixAt Host.prog j :=
  List.isInfixAt_iff_getElem?.mpr fun i hi ↦ by
    obtain rfl : i = 0 := by simpa using hi
    simpa using hj

/-- The word's environment is well formed and describes `m` from `init [8] [(r, .ptr 0 (-o))]`. -/
theorem envR_ok {m : MachineData} {rr : Reg64} {a : BitVec 64} {o : Int} (hb : reg m rr = a + BitVec.ofInt 64 (-o))
    (hnw : a.toNat + 8 ≤ 2 ^ 64) (hmap : Mapped m.dmem a 8) :
    (envC m a).WF ∧ Match (envC m a) (init [8] [(rr, .ptr 0 (-o))]) m :=
  ⟨Env.wf_of ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨hb, trivial⟩ trivial trivial trivial⟩

/-- **`lock incq (%r)`**, from any memory in which the 8 bytes at `r` are data: no byte outside them changes. -/
theorem bump_acc {j : Nat} {rr : Reg64} (hj : Host.prog[j]? = some (lockIncq rr)) {m : MachineData}
    {a : BitVec 64} (hb : reg m rr = a) (hnw : a.toNat + 8 ≤ 2 ^ 64) (hmap : Mapped m.dmem a 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf j⟩ fun st ↦
      SameOutside m.dmem st.data.dmem (InRange a 8) := by
  obtain ⟨hwf, hm⟩ := envR_ok (o := 0) (by rw [hb]; simp) hnw hmap
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    ((step1Acc_of_interp (infix_of_get hj) (Sym.instr_size_pos hj)
      (stepOp_ok _ (tGen rr) (bumpS rr) .fall m ⟨Host.addrOf j, Host.addrOf (j + 1)⟩ hwf.toWFRo hm (bump_eq rr)
        fun _ h ↦ by cases h)).post ?_)
  rintro st ⟨hs, -⟩ q hq
  refine hs.sameOutside_ro hwf.toWFRo q fun ⟨w, hw, b, sz, hb', hlo, hhi⟩ ↦ hq ?_
  rw [bump_mem, List.mem_singleton] at hw
  subst hw
  cases hb'
  rw [inRange_iff hnw]
  exact ⟨by simpa using hlo, by simpa using hhi⟩

/-- **`lock cmpxchgq %rcx, 256(%r)`**, from any memory in which the entry word is data: where it held RAX it now
holds RCX and nothing else changed; where not, memory is as it was. -/
theorem close_acc {j : Nat} {rr : Reg64} (hrr : rr ≠ .rax ∧ rr ≠ .rcx) (hj : Host.prog[j]? = some (closeD rr))
    {m : MachineData} {p : BitVec 64} (hb : reg m rr = p) (hnw : (entryAt p).toNat + 8 ≤ 2 ^ 64)
    (hmap : Mapped m.dmem (entryAt p) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf j⟩ fun st ↦
      (wordOf m.dmem (entryAt p) 8 = (reg m .rax).toNat ∧
          SameOutside m.dmem st.data.dmem (InRange (entryAt p) 8) ∧
          WordAt st.data.dmem (entryAt p) 8 (reg m .rcx).toNat) ∨
        st.data.dmem = m.dmem := by
  obtain ⟨hwf, hm⟩ := envR_ok (o := 256)
    (by rw [hb, BitVec.add_assoc, show (256#64 : BitVec 64) + BitVec.ofInt 64 (-256) = 0#64 by decide,
      BitVec.add_zero]) hnw hmap
  have hlt := wordOf_lt_pow m.dmem (entryAt p) 8
  have hc : (closeR rr).2.2.eval (envC m (entryAt p)) =
      (reg m .rax == BitVec.ofNat 64 (wordOf m.dmem (entryAt p) 8)) := by
    rw [(closeR_ok hrr).2.2]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, envC_load hmap]
    rfl
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    ((step1Acc_of_interp (infix_of_get hj) (Sym.instr_size_pos hj)
      (ok_lockCmpxchgFork ⟨Host.addrOf j, Host.addrOf (j + 1)⟩ hwf.toWFRo hm (closeR_eq rr))).post ?_)
  rintro st ⟨⟨hs, hq⟩ | ⟨hs, -⟩, -⟩
  · rw [hc, beq_iff_eq] at hq
    refine .inl ⟨by rw [hq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt], fun q hq ↦ ?_, ?_⟩
    · refine hs.sameOutside_ro hwf.toWFRo q fun ⟨w, hw', b, sz, hb', hlo, hhi⟩ ↦ hq ?_
      rw [(closeR_ok hrr).1, List.mem_singleton] at hw'
      subst hw'
      cases hb'
      rw [inRange_iff hnw]
      exact ⟨by simpa using hlo, by simpa using hhi⟩
    · have h := wordAt_of_write hs (r := 0) (b := entryAt p) (sz := 8) rfl (o := 0) (n := 8)
        (by decide) (v := .reg .rcx) (by rw [(closeR_ok hrr).1]; decide) (x := (reg m .rcx).toNat)
        (Nat.mod_eq_of_lt ((BitVec.isLt _).trans_eq (by norm_num)))
      rwa [BitVec.add_zero] at h
  · exact .inr (hs.dmem_eq hwf (closeR_ok hrr).2.1)

end

/-! ## In the relation: both keep the invariant -/

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {p : BitVec 64} {T m j : Nat} {rr : Reg64} {t : Thr MachineState}

omit [Host] in
/-- The generation's 8 bytes are apart from both words. -/
theorem gen_apart {n : Nat} (hn : n < 8) :
    ¬ InRange p 8 (entryAt p + BitVec.ofNat 64 n) ∧ ¬ InRange p 8 (exitedAt p + BitVec.ofNat 64 n) := by
  unfold InRange entryAt exitedAt
  constructor <;> bv_omega

/-- **Thread 0's bump of the generation keeps the invariant**: a locked step at `lock incq (%r)`, `r` the pool,
changes only the generation, apart from both words, and leaves every buffer. -/
theorem bump_step0 (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hj : Host.prog[j]? = some (lockIncq rr)) (hs : Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)))
    (ht : (r.s m).thr 0 = some t) (hr : t.mode = .run) (hpc : t.st.pc = Host.addrOf j)
    (hl : ¬ lib (Host.addrOf j)) (hb : reg t.st.data rr = p) (hnw : p.toNat + 8 ≤ 2 ^ 64)
    (hmap : Mapped (r.s m).mem p 8) (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  have hl' : ¬ lib t.st.pc := hpc ▸ hl
  have hfl : FlushAt Host.exe t.st := flushAt_lock hj hpc
  have h0 := bump_acc (m := { t.st.data with dmem := (r.s m).mem }) hj hb hnw hmap
  rw [← hpc] at h0
  obtain ⟨l, -, hm, -, hso⟩ := step_of_acc (a := p) hsys hsp ht hr hl' hfl h0 (fun _ h ↦ h) hs
  have hbuf := direct_bufs hsp ht hr hl' (fun e ↦ hl' (e ▸ hsys)) hfl hs
  have hws : WordsSame r p m := by
    refine ⟨?_, ?_⟩
    · show wordOf _ (p + 256#64) 8 = wordOf _ (p + 256#64) 8
      rw [hm]; exact wordOf_tr fun n hn ↦ hso _ (gen_apart hn).1
    · show wordOf _ (p + 384#64) 8 = wordOf _ (p + 384#64) 8
      rw [hm]; exact wordOf_tr fun n hn ↦ hso _ (gen_apart hn).2
  exact poolInv_same hws (.inl (hbuf 0)) (fun j _ e he ↦ .inl (by rwa [hbuf j] at he)) hinv

/-- **The bump that ends a generated opening keeps the invariant** (`bump_step0` at its `lock incq`). -/
theorem opening_bump (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {o : List Directive × Nat × Reg64} (ho : o ∈ openings) {kF : Nat} (hpF : Placed o.1 kF)
    (hs : Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1))) (ht : (r.s m).thr 0 = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (kF + (o.2.1 + 3))) (hl : ¬ lib (Host.addrOf (kF + (o.2.1 + 3))))
    (hb : reg t.st.data o.2.2 = p) (hnw : p.toNat + 8 ≤ 2 ^ 64) (hmap : Mapped (r.s m).mem p 8)
    (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) :=
  bump_step0 hsys hsp (opening_prog ho hpF).2.2.2 hs ht hr hpc hl hb hnw hmap hinv

omit [Host] in
/-- A change within the entry word leaves `exited`. -/
theorem exited_of_entry {d d' : DataMem} (hso : SameOutside d d' (InRange (entryAt p) 8)) :
    wordOf d' (exitedAt p) 8 = wordOf d (exitedAt p) 8 :=
  wordOf_tr fun _ hn ↦ hso _ (entry_not_exited hn).1

/-- **A draining step of thread 0 that closes the entry word or leaves it keeps the invariant**: every buffer as it
was (thread 0's empty), `exited` as it was, and the entry word as it was or closed with the joins it counted. -/
theorem poolInv_close0 (hw : r.who m = 0) (hbuf : ∀ j, (r.s (m + 1)).buf j = (r.s m).buf j)
    (hb0 : (r.s m).buf 0 = [])
    (hx' : (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited)
    (he' : (wordsAt (r.s (m + 1)).mem p).entry = (wordsAt (r.s m).mem p).entry ∨
      joins (wordsAt (r.s (m + 1)).mem p).entry = joins (wordsAt (r.s m).mem p).entry ∧
        Closed (wordsAt (r.s (m + 1)).mem p).entry)
    (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  rcases he' with he | ⟨hjn, hcl⟩
  · exact poolInv_same ⟨he, hx'⟩ (.inl (hbuf 0)) (fun j _ e he ↦ .inl (by rwa [hbuf j] at he)) hinv
  have hj' : ∀ j, 1 ≤ j → (JoinedH r p j (m + 1) ↔ JoinedH r p j m) :=
    fun j hj ↦ joinedH_others hw j (by omega)
  have hja := joinedAny_same (J' := fun j ↦ JoinedH r p j (m + 1)) (J := fun j ↦ JoinedH r p j m) (T := T) hj'
  have h0w : wordEnts p ((r.s m).buf 0) = [] := by rw [hb0]; rfl
  obtain ⟨hc, hset⟩ := hinv
  refine ⟨bufC_nil (i := 0) hc h0w (fun j _ ↦ hbuf j) (hbuf 0), ?_⟩
  rcases hset with hbal | ⟨-, hz⟩
  · refine .inl ?_
    unfold Balance at hbal ⊢
    rw [hjn, hx', hja, ← hbal]
  · exact .inr ⟨hcl, hja.trans hz⟩

/-- **Thread 0's close keeps the invariant**: a locked step at `lock cmpxchgq %rcx, 256(%r)`, `r` the pool, RCX
counting the joins RAX counts and closed. A failure changes nothing; a success leaves `exited` and the joins and
closes the entry word; thread 0's buffer is empty, the others as they were, no worker's status changes. -/
theorem close_step0 (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hrr : rr ≠ .rax ∧ rr ≠ .rcx) (hj : Host.prog[j]? = some (closeD rr)) (hw : r.who m = 0)
    (hs : Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1))) (ht : (r.s m).thr 0 = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf j) (hl : ¬ lib (Host.addrOf j)) (hb : reg t.st.data rr = p)
    (hnw : (entryAt p).toNat + 8 ≤ 2 ^ 64) (hmap : Mapped (r.s m).mem (entryAt p) 8)
    (hcx : joins (reg t.st.data .rcx).toNat = joins (reg t.st.data .rax).toNat ∧
      Closed (reg t.st.data .rcx).toNat)
    (hinv : PoolAt r p T m) : PoolAt r p T (m + 1) := by
  have hl' : ¬ lib t.st.pc := hpc ▸ hl
  have hns : t.st.pc ≠ Kraken.label! "syscall" := fun e ↦ hl' (e ▸ hsys)
  have hfl : FlushAt Host.exe t.st := flushAt_lock hj hpc
  have h0 := close_acc (m := { t.st.data with dmem := (r.s m).mem }) hrr hj hb hnw hmap
  rw [← hpc] at h0
  obtain ⟨l, -, hm, -, hP⟩ := step_of_acc (a := entryAt p) hsys hsp ht hr hl' hfl h0
    (fun st h ↦ h.elim (·.2.1) fun hd q _ ↦ by rw [hd]) hs
  have hbuf := direct_bufs hsp ht hr hl' hns hfl hs
  have hb0 : (r.s m).buf 0 = [] := (direct_step hsp ht hr hl' hns hfl hs).1
  rcases hP with ⟨hent, hso, hwa⟩ | hd
  swap
  · have hmem : (r.s (m + 1)).mem = (r.s m).mem := hm.trans hd
    exact poolInv_close0 hw hbuf hb0 (by simp only [wordsAt, hmem]) (.inl (by simp only [wordsAt, hmem])) hinv
  have he' : (wordsAt (r.s (m + 1)).mem p).entry = (reg t.st.data .rcx).toNat := by
    show wordOf (r.s (m + 1)).mem (entryAt p) 8 = _
    rw [hm]; exact hwa.2
  have hx' : (wordsAt (r.s (m + 1)).mem p).exited = (wordsAt (r.s m).mem p).exited := by
    show wordOf (r.s (m + 1)).mem (exitedAt p) 8 = wordOf (r.s m).mem (exitedAt p) 8
    rw [hm]; exact exited_of_entry hso
  refine poolInv_close0 hw hbuf hb0 hx' (.inr ⟨?_, by rw [he']; exact hcx.2⟩) hinv
  rw [he', hcx.1]
  exact congrArg joins hent.symm

end

end ProverAsm.Threads.Pool
