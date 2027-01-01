import ProverX64V3Clmul.Runtime.Threads.Pool.SiteRepl
import ProverX64V3Clmul.Runtime.Threads.Pool.Site0Run
import ProverX64V3Clmul.Runtime.Threads.Start.Count
import ProverX64V3Clmul.Ntt.Replicate.FnOpen
import ProverAsm.Runtime.AtomicLoad

/-!
# The site's and the setup's obligations at `replicate`'s site (threads, step 2)

What the pool line's lemmas ask of a site, discharged at `replicate`'s from its code and its layout:

- `libModel_mem`, `libModel_tls`, `libModel_errno`, `libModel_futex`, `libModel_apart`: the library's clauses that the
  pool's lemmas take (`FutexCalls`, `ErrnoCalls` at a free offset, `MemCalls`, `LibApart`), from the one bundle
  `DrainEnds` assumes, `LibModel rt Call L.errnoOff`: a caller takes them at the layout's offset;
- `repl_wait_notLib`: `site0_q`'s `hIl`, no state of the wait (`Quiet.Inv` of `waitTable`, directives 109 to 127) at
  a place of the library: each directive the table names is an instruction of the placed code, or a directive of no
  bytes before one (`not_lib_chain`);
- `repl_noSlot`: the site has no slot, so `site0_rely`'s `hKw` and `hLw` hold trivially;
- `first_pc`: the first arrival of a thread at a place from a moment on, which gives `site0_q`'s `hnd` (thread 0's
  first arrival at `drain`'s entry from `s`, as `n 0`) and `hnout` (its first arrival at `out` from `e₀`, as `b`);
- `fword_apart`, `fword_not_pool`: the loop frame's two words (`FWordByte`) are off `drain`'s frame and the stack it
  gives its claims (`Own`, below RSP `sp - 8`) and off the pool's words, so `repl_worker_drain_disp`'s `hKf`, `hKc`
  for `K := FWordByte sp`, the layout's part of `WorkerHyp.drainW`.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk ProverAsm.Threads.Site

section
variable [Host] {G : Type} {rt : Runtime} {C : LibCalls G} {off : BitVec 64}

theorem libModel_mem (h : LibModel rt C off) : MemCalls rt.loose C := let ⟨_, _, h⟩ := h; h.mem

theorem libModel_tls (h : LibModel rt C off) : TlsCalls rt C off := let ⟨_, _, h⟩ := h; h.tls

theorem libModel_errno (h : LibModel rt C off) : ErrnoCalls rt C off := let ⟨_, _, h⟩ := h; h.errno

theorem libModel_futex (h : LibModel rt C off) : FutexCalls rt C off := let ⟨_, _, h⟩ := h; h.futex

theorem libModel_apart (h : LibModel rt C off) : LibApart := let ⟨_, _, h⟩ := h; h.libApart

omit [Host] in
theorem isInstr_some {d : Option Directive} (h : Quiet.isInstr d = true) : ∃ i, d = some (.instr i) := by
  unfold Quiet.isInstr at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

/-- **A directive of positive size holds its address**, so that address is no place of the library. -/
theorem not_lib_pos {lib : Int64 → Prop} (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    {n : Nat} {d : Directive} (hd : Host.prog[n]? = some d) (hz : 0 < Host.layout.size n) :
    ¬ lib (Host.addrOf n) := fun hl ↦ by
  obtain ⟨pre, h1, -⟩ := Host.directivesAtAddress_addrOf hd hz
  have h2 := h1.symm.trans (hlib _ hl)
  simp at h2

/-- **A place of placed code followed, within `t` directives, by an instruction is no place of the library**: each
directive before the instruction either takes bytes there, or none, and the next one is at the same address. -/
theorem not_lib_chain {lib : Int64 → Prop} (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    {code : List Directive} {k : Nat} (hp : Placed code k) :
    ∀ t j, Quiet.isInstr code[j + t]? = true → (∀ u < t, code[j + u]?.isSome) → ¬ lib (Host.addrOf (k + j))
  | 0, j, h, _ => let ⟨_, hc⟩ := isInstr_some h; Start.not_lib_at hlib hp hc
  | t + 1, j, h, hs => by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hs 0 (Nat.succ_pos t))
    have hd' : Host.prog[k + j]? = some d := hp.1.getElem?_of hd rfl
    by_cases hz : Host.layout.size (k + j) = 0
    · have e : Host.addrOf (k + j + 1) = Host.addrOf (k + j) := by
        rw [Host.addrOf_succ hd', hz]; exact Int64.add_zero _
      rw [← e]
      exact not_lib_chain hlib hp t (j + 1) (by rw [show j + 1 + t = j + (t + 1) by omega]; exact h)
        fun u hu ↦ by rw [show j + 1 + u = j + (u + 1) by omega]; exact hs (u + 1) (by omega)
    · exact not_lib_pos hlib hd' (Nat.pos_of_ne_zero hz)

/-- Within two directives from `j`, an instruction (the check of `not_lib_chain` for `t ≤ 2`). -/
def instrNear (code : List Directive) (j : Nat) : Bool :=
  Quiet.isInstr code[j]? || code[j]?.isSome && Quiet.isInstr code[j + 1]? ||
    code[j]?.isSome && code[j + 1]?.isSome && Quiet.isInstr code[j + 2]?

theorem not_lib_near {lib : Int64 → Prop} (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    {code : List Directive} {k j : Nat} (hp : Placed code k) (h : instrNear code j = true) :
    ¬ lib (Host.addrOf (k + j)) := by
  simp only [instrNear, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (h | ⟨h0, h⟩) | ⟨⟨h0, h1⟩, h⟩
  · exact not_lib_chain hlib hp 0 j h fun u hu ↦ absurd hu (Nat.not_lt_zero u)
  · exact not_lib_chain hlib hp 1 j h fun u hu ↦ by
      obtain rfl : u = 0 := by omega
      exact h0
  · exact not_lib_chain hlib hp 2 j h fun u hu ↦ by
      rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl
      · exact h0
      · exact h1

omit [Host] in
/-- **`replicate`'s site has no slot of its own** (`waitCtx`'s offsets are none): `site0_rely`'s `hKw` and `hLw`
hold there for any mover and any library state. -/
theorem repl_noSlot (p : BitVec 64) (m : MachineData) (q : BitVec 64) :
    ¬ (ProverX64V3Clmul.Ntt.ReplicateFn.waitCtx p m).Slot q :=
  fun ⟨_, h, _⟩ ↦ nomatch h

/-- **`replicate`'s wait is at no place of the library** (`site0_q`'s `hIl`): a state of its invariant stands at a
directive of `waitTable`, each followed within two directives by an instruction of the placed code. -/
theorem repl_wait_notLib {lib : Int64 → Prop} (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    {k : Nat} (hp : Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k) (p : BitVec 64) (m : MachineData) :
    ∀ st, Quiet.Inv (ProverX64V3Clmul.Ntt.ReplicateFn.waitCtx p m) (k + 109)
      ProverX64V3Clmul.Ntt.ReplicateFn.waitTable st → ¬ lib st.pc := by
  rintro st ⟨x, hx, hpc, -⟩
  have hall : ProverX64V3Clmul.Ntt.ReplicateFn.waitTable.all (fun x ↦
      instrNear ProverX64V3Clmul.Ntt.SourceReplicate.code (109 + x.1)) = true := by
    decide +kernel
  rw [hpc, Nat.add_assoc]
  exact not_lib_near hlib hp (List.all_eq_true.1 hall x hx)

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The first arrival of thread `i` at `pc` from `s`**, given one: there, and at no moment from `s` before it.
With `pc` `drain`'s entry and `s` the moment after the opening's store it is `site0_q`'s `n 0` with `hnd`; with `pc`
the site's `out` and `s` the moment `e₀` at which thread 0's `drain` has ended it is the window's end `b` with
`hnout`. -/
theorem first_pc {r : Run (arch lib Call Spawn)} {i s : Nat} {pc : Int64}
    (h : ∃ m, s ≤ m ∧ ∃ t, (r.s m).thr i = some t ∧ t.st.pc = pc) :
    ∃ n, s ≤ n ∧ (∃ t, (r.s n).thr i = some t ∧ t.st.pc = pc) ∧
      ∀ m, s ≤ m → m < n → ∀ t, (r.s m).thr i = some t → t.st.pc ≠ pc := by
  obtain ⟨n, h1, h2, h3⟩ := first_after h
  exact ⟨n, h1, h2, fun m g1 g2 t ht hpc ↦ h3 m g1 g2 ⟨t, ht, hpc⟩⟩

end

/-- **The loop frame's two words are off `drain`'s frame and its claims' stack**, below RSP `sp - 8` at `drain`'s
entry (`Own`, `S + 88` bytes up to the return address), for any stack size that leaves the ring room. -/
theorem fword_apart {sp q : BitVec 64} {x : MachineData} {S : Nat} (hx : rspOf x = sp - 8#64)
    (hS : S + 200 < 2 ^ 64) (hq : FWordByte sp q) : ¬ Own x S q ∧ ¬ InRange (frame x) 88 q := by
  simp only [FWordByte, Own, InRange, frame, hx] at *
  constructor <;> bv_omega

/-- **The loop frame's two words are off the pool's words**: the frame apart from the pool (`WorkerHyp.apart`), not
wrapping (`WorkerHyp.nwF`), and the pool not wrapping. -/
theorem fword_not_pool {sp p q : BitVec 64} (ha : Apart (wframe sp) 80 p poolBytes) (hnw : NoWrap p poolBytes)
    (hw : (wframe sp).toNat + 80 ≤ 2 ^ 64) {o : Nat} (ho : o + 8 ≤ poolBytes) (hq : FWordByte sp q) :
    ¬ InRange (p + BitVec.ofNat 64 o) 8 q := by
  simp only [FWordByte, InRange, Apart, NoWrap, wframe, poolBytes] at *
  bv_omega

/-- **The loop frame's two words are in the worker's stack**: its start's stack (`StartStackIn`, `startDepth` bytes
below the start's RSP `sp0`) holds the loop frame at `sp0 − 376`. -/
theorem fword_stack [Kraken.Labels] {L : PoolLayout} {i : Nat} {rt : Runtime} {sp0 sp q : BitVec 64}
    (hS : Start.StartStackIn L i rt sp0) (hsp : sp0 - 376#64 = sp) (hd : 376 ≤ Start.startDepth rt)
    (hd' : Start.startDepth rt + 8 < 2 ^ 64) (hq : FWordByte sp q) : InRange (L.stack i).1 (L.stack i).2 q := by
  refine hS q ?_
  have hD : (BitVec.ofNat 64 (Start.startDepth rt)).toNat = Start.startDepth rt := by
    rw [BitVec.toNat_ofNat]; omega
  subst hsp
  generalize BitVec.ofNat 64 (Start.startDepth rt) = c at *
  generalize Start.startDepth rt = D at *
  simp only [FWordByte, InRange] at *
  bv_omega

/-- **`repl_worker_drain_disp`'s `hKl` at the loop frame's words** (`OwnApart`): they are the worker's stack's. -/
theorem fword_hKl {G : Type} {Call : LibCalls G} {L : PoolLayout} {i : Nat} {sp : BitVec 64}
    (hown : OwnApart Call (ThreadsOwn L)) (hi : i < L.T)
    (hfr : ∀ q, FWordByte sp q → InRange (L.stack i).1 (L.stack i).2 q) :
    ∀ (g : G) q, FWordByte sp q → ¬ Call.own g q :=
  fun g q hq ↦ hown g q ⟨i, hi, .inl (hfr q hq)⟩

/-- **`repl_worker_drain_disp`'s `hKw` at the loop frame's words**: the claims write no byte of the threads' own
(`hWT`, the job's layout), and the words are the worker's stack's. -/
theorem fword_hKw {L : PoolLayout} {i : Nat} {sp : BitVec 64} {W : Claim → BitVec 64 → Prop}
    (hWT : ∀ cl q, W cl q → ¬ ThreadsOwn L q) (hi : i < L.T)
    (hfr : ∀ q, FWordByte sp q → InRange (L.stack i).1 (L.stack i).2 q) :
    ∀ cl q, FWordByte sp q → ¬ W cl q :=
  fun cl q hq hw ↦ hWT cl q hw ⟨i, hi, .inl (hfr q hq)⟩

end ProverAsm.Threads.Pool
