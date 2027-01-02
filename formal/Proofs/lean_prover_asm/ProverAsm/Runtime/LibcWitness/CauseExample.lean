module

public import ProverAsm.Runtime.X64.Cause.Library
public import ProverAsm.Runtime.LibcWitness.Together
public import ProverAsm.Runtime.LibcWitness.States
public import ProverAsm.Runtime.LibcWitness.TwoSite
public import Elf.X64.LibStep
import all Bridge.Elf.X64.BinaryBridge
import all ProverAsm.Runtime.LibcWitness.Host
import ProverAsm.Heavy

/-!
# A run with one granted request

`grantHost`: the witness's program beside a library that answers `malloc`, `calloc`, `realloc` and `posix_memalign` as the witness's own code does, each in one step. It has one answer to each call (a bump allocator), and refuses where its heap is full.

- `grant_answers`: each answer is as the allocator's contracts say (`AllocAnswers`). Nothing is said of a cause.
- `grant_two`: so it is at a state of a pool with two threads, where the precondition of `malloc` holds and the runtime's state names the other worker.
- `grant_refuses`: `Host.refuses` is true there. So it says nothing of a run.
- **`granted_run`**: an execution there asks for 64 bytes and returns. By `ends_with_cause` it returns with a block: the null answer, which the contract at this host allows, is excluded, as no request of the run was refused.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.Cause
open ProverX64V3Clmul.DispKit (BackFrom Trace StepTo)

attribute [local instance] host

@[expose] public section

/-- The entries of the allocator's functions. -/
def AllocEntry (a : Int64) : Prop := ∃ l ∈ (["malloc", "calloc", "realloc", "posix_memalign"] : List Label), a = Kraken.label! l

/-- The library that answers as the witness's code does. -/
noncomputable def grantLib : @Lib (host.mask (AtBad AllocEntry)) where
  entry := AllocEntry
  ans s t := s.data.fsBase = Host.tp ∧ Ends host s t
  off k d hd hz he := by
    rw [show (host.mask (AtBad AllocEntry)).prog[k]? = _ from maskProg_getElem? (M := AtBad AllocEntry) k] at hd
    obtain ⟨d', hd', rfl⟩ := Option.map_eq_some_iff.1 hd
    rw [show (host.mask (AtBad AllocEntry)).layout.size k = _ from mask_size (M := AtBad AllocEntry) k] at hz
    have he : AllocEntry (Host.addrOf k) := by
      rw [show Host.addrOf k = _ from (mask_addr (M := AtBad AllocEntry) k).symm]
      exact he
    unfold maskAt
    rw [ite_eq_left ⟨he, hz⟩]
    trivial
  fs _ _ h := h.2.1

/-- **The witness's program beside this library.** -/
@[instance_reducible] noncomputable def grantHost : Host := (host.mask (AtBad AllocEntry)).withLib grantLib

end

public section

/-- The place of a label. -/
private theorem label_at {l : Label} {a : Int64} (h : (Host.prog.findIdx? (·.isLabel l)).map Host.addrOf = some a) : Kraken.label! l = a := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (p := Host.prog) hk)

/-- The four entries are four addresses, and none is 0. -/
private theorem entry_places : ∃ a b c d : Int64, Kraken.label! "malloc" = a ∧ Kraken.label! "calloc" = b ∧ Kraken.label! "realloc" = c ∧ Kraken.label! "posix_memalign" = d ∧ a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by
  let f : Label → Option Int64 := fun l ↦ (Host.prog.findIdx? (·.isLabel l)).map Host.addrOf
  have h : (f "malloc").isSome ∧ (f "calloc").isSome ∧ (f "realloc").isSome ∧ (f "posix_memalign").isSome ∧ f "malloc" ≠ f "posix_memalign" ∧ f "calloc" ≠ f "posix_memalign" ∧ f "realloc" ≠ f "posix_memalign" ∧
      f "malloc" ≠ some 0 ∧ f "calloc" ≠ some 0 ∧ f "realloc" ≠ some 0 ∧ f "posix_memalign" ≠ some 0 := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h⟩ := h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h2
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h3
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h4
  rw [ha, hb, hc, hd] at h
  simp only [ne_eq, Option.some.injEq] at h
  exact ⟨a, b, c, d, label_at ha, label_at hb, label_at hc, label_at hd, h⟩

theorem grant_labels : @instLabelsOfHost grantHost = @instLabelsOfHost host := mask_inst

/-- Nothing is known from `Host.refuses` at this host. -/
theorem grant_refuses : @Host.refuses grantHost := host_refuses

/-- A contract that the witness's code meets is one on this library's answers. -/
private theorem answers_of {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : @Spec host (Kraken.label! l) P Q) : @Answers grantHost (Kraken.label! l) P Q := fun m hm _ _ ht ↦
  ht.2.2 (fun u ↦ u.pc = retOf m ∧ rspOf u.data = rspOf m + 8#64 ∧ Q m u.data)
    (eventually_weaken _ _ _ _ (fun _ h ↦ ⟨⟨h.1, h.2.1⟩, h⟩) (Eventually.ofNone host_noLib (h m hm) ht.1))

theorem grant_answers (B S : Nat) : @AllocAnswers grantHost (wrt B) S := by
  obtain ⟨k, hp⟩ := host_libc
  obtain ⟨_, hmc⟩ := host_memcpy
  obtain ⟨_, hms⟩ := host_memset
  have hmemcpy : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost := Mem.Memcpy.memcpy_spec hmc
  have hmemset : Spec (Kraken.label! "memset") MemsetPre MemsetPost := Mem.Memset.memset_spec hms
  refine @AllocAnswers.mk grantHost _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [grant_labels]
  · exact fun l hl ↦ ⟨l, hl, rfl⟩
  · obtain ⟨a, b, c, d, e1, e2, e3, e4, n1, n2, n3, _⟩ := entry_places
    intro l hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · rwa [e1, e4]
    · rwa [e2, e4]
    · rwa [e3, e4]
  · exact fun σ m hm hb t ht ↦ have ⟨a, b, ⟨σ', g1, g2, g3⟩, d⟩ := answers_of (malloc_spec (B := B) (S := S) hp host_dfKept (hR := host_refuses) σ) m hm hb t ht
      ⟨a, b, ⟨σ', g1, g2.imp_left fun g ↦ ⟨g.1, g.2.1, trivial⟩, g3⟩, d⟩
  · exact fun σ m hm hb t ht ↦ have ⟨a, b, ⟨σ', ⟨g1, g2, g3⟩, g5⟩, d⟩ := answers_of (calloc_spec (B := B) (S := S) hp host_dfKept hmemset (hR := host_refuses) σ) m hm hb t ht
      ⟨a, b, ⟨σ', ⟨g1, g2.imp_left fun g ↦ ⟨g.1, g.2.1, trivial⟩, g3⟩, g5⟩, d⟩
  · exact fun σ n m hm hb t ht ↦ have ⟨a, b, ⟨σ', g1, g3⟩, d⟩ := answers_of (realloc_spec (B := B) (S := S) hp host_dfKept hmemcpy (hR := host_refuses) σ n) m hm hb t ht
      ⟨a, b, ⟨σ', g1.imp_left fun g ↦ ⟨g.1, g.2.1, g.2.2.1⟩, g3⟩, d⟩
  · exact fun σ m hm hb t ht ↦ have ⟨a, b, ⟨σ', g1, g3⟩, d⟩ := answers_of (posixMemalign_spec (B := B) (S := S) hp host_dfKept (hR := host_refuses) σ) m hm hb t ht
      ⟨a, b, ⟨σ', g1.imp_right fun g ↦ ⟨g.1, g.2.1, g.2.2.1, trivial⟩, g3⟩, d⟩

/-- **The answers' contract beside a pool of two threads.** There is a state, the dispatcher's at a call of `drain` after the pool's setup, in which the runtime names the pool's other worker, and there a request meets `malloc`'s precondition, and the contract speaks of its answers. -/
theorem grant_two : @AllocAnswers grantHost (wrt 64) 64 ∧ ∃ σ m, σ.tls 1 ≠ 0 ∧ RtPre (wrt 64) 64 σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m := by
  obtain ⟨_, _⟩ := Two.two_overlap_own
  have st : ∀ q, scratchRet Two.m 64 q → 0x3FFFFFC8 ≤ q.toNat ∧ q.toNat < 0x40000010 := fun q h ↦ by
    change (q - (rspOf Two.m - BitVec.ofNat 64 64)).toNat < 64 + 8 at h
    rw [Two.m_rsp] at h
    bv_omega
  refine ⟨grant_answers 64 64, Two.σ2, Two.m, by decide, ⟨⟨by rw [Two.m_rsp]; decide, by rw [Two.m_rsp]; decide, fun i hi ↦ Two.m_some ?_⟩, Two.rtM.1, Two.rtM.2.1, fun q h ho ↦ ?_, Two.rtM.2.2, fun l hl i hi h ↦ ?_⟩,
    by rw [Two.m_rdi]; decide, ⟨by rw [Two.m_rsp]; decide, Two.m_df⟩⟩
  · rw [Two.m_rsp]
    bv_omega
  · have h1 := st q h
    have h2 := (Two.own2 ho).1
    omega
  · have h1 := st _ h
    have h2 := gotAddr_bounds hl hi
    omega

/-! ## The run -/

/-- The data at the call of `malloc(64)`, with the whole heap free. -/
@[expose] def askData : MachineData := { m0 with regs := { rsp := 0x3ffffff8, rdi := 64 } }

private theorem ask_rsp : rspOf askData = 0x3ffffff8#64 := rfl

private theorem ask_pre : RtPre (wrt 0) 8 σ0 askData := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := rtPre_inhabited
  have up : ∀ q, scratchRet askData 8 q → scratchRet m0 16 q := fun q h ↦ by
    change (q - (rspOf askData - BitVec.ofNat 64 8)).toNat < 8 + 8 at h
    change (q - (rspOf m0 - BitVec.ofNat 64 16)).toNat < 16 + 8
    rw [ask_rsp] at h
    rw [rsp_machOf]
    bv_omega
  refine ⟨⟨by rw [ask_rsp]; decide, by rw [ask_rsp]; decide, fun i hi ↦ ?_⟩, h2, h3, fun q h ↦ h4 q (up q h), h5, fun l hl i hi h ↦ h6 l hl i hi (up _ h)⟩
  have e : (rspOf askData - BitVec.ofNat 64 8 + BitVec.ofNat 64 i).toNat = 0x3ffffff0 + i := by rw [ask_rsp]; bv_omega
  show ((memOf rsvByte heapByte).get? _).isSome
  rw [memOf_stk _ _ (by rw [e]; omega) (by rw [e]; omega)]
  rfl

private theorem ask_rule : CallRule askData := ⟨by rw [ask_rsp]; decide, rfl⟩

private theorem ask_ret : retOf askData = 0 := by
  refine retOf_word (x := 0#64) (wordAt_of_digits (by decide) fun i hi ↦ ?_)
  have e : (rspOf askData + BitVec.ofNat 64 i).toNat = 0x3ffffff8 + i := by rw [ask_rsp]; bv_omega
  show (memOf rsvByte heapByte).get? _ = _
  rw [memOf_stk _ _ (by rw [e]; omega) (by rw [e]; omega)]
  simp

/-- **At the address 0 the machine cannot go on**: the bytes there fill the gap before the first section. -/
private theorem no_step {u : MachineState} (h : u.pc = 0) (Q : MachineState → Prop) : ¬ _root_.step1 Host.exe u Q := fun hs ↦ by
  have hd : ∃ k < 8, Host.addrOf k = 0 ∧ 0 < Host.layout.size k ∧ (match Host.prog[k]? with | some (.word _ _) => true | _ => false) = true := by decide +kernel
  obtain ⟨k, -, hk, hz, hw⟩ := hd
  obtain ⟨m, p⟩ := u
  obtain rfl : p = Host.addrOf k := h.trans hk.symm
  cases he : Host.prog[k]? with
  | none => rw [he] at hw; exact absurd hw Bool.false_ne_true
  | some d =>
    rw [he] at hw
    have hs := (step_at he hz).1 hs
    have hz' := hz
    unfold Kraken.Layout.size at hz'
    rw [he] at hz'
    cases d with
    | word n c =>
      have hb : (n == 0) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact Nat.ne_of_gt hz'
      simp only [Directives.interp, Directive.interp, hb, Bool.false_eq_true, ↓reduceIte] at hs
      exact hs
    | _ => exact absurd hw Bool.false_ne_true

/-- **The library has an answer to this call, and it is a block.** -/
private theorem ask_answer : ∃ t, (@Host.library grantHost).ans ⟨askData, Kraken.label! "malloc"⟩ t ∧ t.pc = 0 ∧ reg t.data .rax ≠ 0 := by
  have dead : ∀ u, Back ⟨askData, Kraken.label! "malloc"⟩ u → Dead host u := fun u hu Q h ↦ absurd h (no_step (hu.1.trans ask_ret) Q)
  obtain ⟨t, ht⟩ := one_answer dead
  have hi : HeapInv σ0 askData.dmem heapStart := by
    obtain ⟨h, hi⟩ := ask_pre.2.1
    have hw : WordAt (memOf rsvByte heapByte) bumpW 8 heapStart := by
      simpa using memOf_heapWord rsvByte heapByte (o := 0) (n := 8) (v := heapStart) (by decide) (by decide) fun i _ ↦ by rw [Nat.zero_add]; rfl
    exact WordAt.inj hi.bump hw ▸ hi
  obtain ⟨k, hp⟩ := host_libc
  have h := Eventually.ofNone host_noLib (malloc_fits (B := 0) (S := 8) hp host_dfKept σ0 askData ⟨ask_pre, by decide, rfl⟩) host_tp.symm
  have h' := ht.2 (fun u ↦ u.pc = 0 ∧ reg u.data .rax ≠ 0) (eventually_weaken _ _ _ _ (fun u ⟨g1, g2, ⟨⟨σ', _, g3⟩, _⟩, _⟩ ↦ ⟨⟨g1, g2⟩, g1.trans ask_ret, (g3 heapStart hi (by decide)).1⟩) h)
  exact ⟨t, ⟨host_tp.symm, ht⟩, h'⟩

/-- **The execution**: the call, and then the return, to the address 0, where the machine cannot go on. -/
@[expose] def askRun (t : MachineState) (n : Nat) : MachineState := if n = 0 then ⟨askData, Kraken.label! "malloc"⟩ else t

/-- **A granted request, seen by the theorem on causes.** `granted_run`: at this host, where `Host.refuses` is true, there is an execution from the call of `malloc(64)`, its library answers as the contracts say, and no request of the
execution was refused. The theorem gives the place of its return, with a block: the failure is excluded. It uses the contract of `malloc` at the host of the execution, which allows a null answer, and not what the answer is. -/
theorem granted_run : @AllocAnswers grantHost (wrt 0) 8 ∧ @Host.refuses grantHost ∧ ∃ r, @Trace grantHost r ∧ r 0 = ⟨askData, Kraken.label! "malloc"⟩ ∧
    (∀ j, ¬ @Gave grantHost (@Refused (@instLabelsOfHost host)) r 0 j) ∧ ∃ j, BackFrom askData (r j) ∧ reg (r j).data .rax ≠ 0 := by
  obtain ⟨t, ht, hpc, hax⟩ := ask_answer
  obtain ⟨a, b, c, d, e1, e2, e3, e4, n1, n2, n3, n4, n5, n6, n7⟩ := entry_places
  have h0 : ¬ AllocEntry 0 := by
    rintro ⟨l, hl, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact n4 (e1 ▸ h.symm)
    · exact n5 (e2 ▸ h.symm)
    · exact n6 (e3 ▸ h.symm)
    · exact n7 (e4 ▸ h.symm)
  have hL := grant_answers 0 8
  have hr : @Trace grantHost (askRun t) := fun n ↦ by
    cases n with
    | zero =>
      have he : (@Host.library grantHost).entry (Kraken.label! "malloc") := ⟨"malloc", by simp, rfl⟩
      exact .inl ⟨⟨fun _ ↦ True, .inl ⟨he, fun _ _ ↦ trivial⟩⟩, fun Q hQ ↦ (hQ.resolve_right fun h ↦ h.1 he).2 t ht⟩
    | succ n =>
      have hx : ¬ (@Host.library grantHost).entry t.pc := by
        show ¬ AllocEntry t.pc
        rwa [hpc]
      have hs : ∀ Q : MachineState → Prop, @Host.step grantHost t Q → Q t := fun Q hQ ↦ by
        rcases @step_mask_raw host (AtBad AllocEntry) _ t Q (hQ.resolve_left fun h ↦ hx h.1).2 with h | h
        · exact h.2.1
        · exact absurd h.2 (no_step hpc Q)
      by_cases h : ∃ Q, @Host.step grantHost t Q
      · exact .inl ⟨h, hs⟩
      · exact .inr ⟨h, rfl⟩
  have hgave : ∀ j, ¬ @Gave grantHost (@Refused (@instLabelsOfHost host)) (askRun t) 0 j := by
    rintro j ⟨n, -, -, he, -, -, hn⟩
    cases n with
    | zero => exact hn.elim (fun h ↦ hax h.2) fun h ↦ n1 (by rw [← e1, ← e4]; exact h.1)
    | succ n =>
      have he : AllocEntry t.pc := he
      rw [hpc] at he
      exact h0 he
  refine ⟨hL, grant_refuses, askRun t, hr, rfl, hgave, ?_⟩
  obtain ⟨j, -, -, h⟩ := ends_with_cause (K := grantHost) (B := (· = retOf askData)) (no := @Refused (@instLabelsOfHost host)) (i := 0) hr (show askData.fsBase = host.tp from host_tp.symm)
    (fun a h ↦ by rw [h, ask_ret]; exact h0) (Ok := fun st ↦ BackFrom askData st ∧ reg st.data .rax ≠ 0) (Fail := fun st ↦ BackFrom askData st ∧ reg st.data .rax = 0) (fun _ h ↦ h.1.1) (fun _ h ↦ h.1.1) fun why ↦ by
      have h1 := (hL.second (B := (· = retOf askData)) (no := fun a b ↦ @Refused (@instLabelsOfHost host) a b ∧ ¬ why) (why := why) fun a b h1 h2 ↦ Classical.byContradiction fun h ↦ h2 ⟨grant_labels ▸ h1, h⟩).1
      unfold MallocSpec at h1
      rw [second_labels, grant_labels] at h1
      exact eventually_weaken _ _ _ _ (fun st ⟨g1, g2, ⟨σ', _, g3, _⟩, _⟩ ↦ g3.elim (fun g ↦ .inr ⟨⟨⟨g1, g2⟩, g.1⟩, g.2.2⟩) fun g ↦ .inl ⟨⟨g1, g2⟩, g.1⟩) (h1 σ0 askData ⟨ask_pre, by decide, ask_rule⟩)
  exact ⟨j, h.resolve_right fun h ↦ hgave j h.2⟩

end

end ProverAsm.Runtime.LibcWitness

#guard_axioms ProverAsm.Runtime.LibcWitness.grant_answers
#guard_axioms ProverAsm.Runtime.LibcWitness.grant_two
#guard_axioms ProverAsm.Runtime.LibcWitness.granted_run
