module

public import ProverAsm.Runtime.X64.PoolInit.TurnImage
public import ProverAsm.Runtime.X64.PoolInit.TurnCreate

/-!
# The image's tables that a worker's start reads (x86-64)

`worker_facts`: `WorkerFacts` from the setup's precondition (`SpawnImage`) and the runtime's GOT slots.
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn

public section

variable [Kraken.Labels] {rt : Runtime} {Sc : Nat} {σ : RtState} {c P tb : BitVec 64} {T : Nat} {m : MachineData}

theorem worker_facts (h : ClosurePre rt Sc σ c P T m) (hs : SpawnReady Sc σ c P tb m) : WorkerFacts Sc σ c P tb m := by
  have hi := hs.image
  have hrs := h.rtp.2.2.2.2.1
  -- the slots: the runtime's, and the others
  have hrt : ∀ l ∈ ["memcpy", "free", "__cxa_thread_atexit_impl", "syscall"], l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
    decide
  have hlc : ∀ l ∈ ["pthread_key_create", "pthread_key_delete", "pthread_setspecific", "pthread_self", "pthread_setname_np"],
      l ∈ workerLibcSyms := by decide
  have cases : ∀ r ∈ startTables.tail, r ∈ (addrOf spawnHooksTlsIndexLabel, 16) :: workerConsts ∨
      (∃ l ∈ workerLibcSyms, r = (gotAddr l, 8)) ∨ ∃ l, (l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr") ∧ r = (gotAddr l, 8) := by
    intro r hr
    simp only [startTables, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.tail_cons, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl (by simp [workerConsts])
    · exact .inl (by simp)
    · exact .inl (by simp [workerConsts])
    · exact .inl (by simp [workerConsts])
    · exact .inl (by simp [workerConsts])
    · exact .inr (.inl ⟨_, hlc _ (by simp), rfl⟩)
    · exact .inr (.inl ⟨_, hlc _ (by simp), rfl⟩)
    · exact .inr (.inl ⟨_, hlc _ (by simp), rfl⟩)
    · exact .inr (.inl ⟨_, hlc _ (by simp), rfl⟩)
    · exact .inr (.inl ⟨_, hlc _ (by simp), rfl⟩)
    · exact .inr (.inr ⟨_, hrt _ (by simp), rfl⟩)
    · exact .inr (.inr ⟨_, hrt _ (by simp), rfl⟩)
    · exact .inr (.inr ⟨_, hrt _ (by simp), rfl⟩)
    · exact .inr (.inr ⟨_, hrt _ (by simp), rfl⟩)
    · exact .inl (by simp [workerConsts])
  have hwl : ∀ l ∈ workerLibcSyms, l ∈ "__errno_location" :: (poolLibcSyms ++ workerLibcSyms) := fun l hl ↦
    List.mem_cons_of_mem _ (List.mem_append_right _ hl)
  have htl : "__tls_get_addr" ∈ runtimeSyms := by simp [runtimeSyms]
  have htn : NoWrap (gotAddr "__tls_get_addr") 8 := (hrs.1 _ htl).2.1
  refine ⟨fun r hr ↦ ?_, fun q ⟨r, hr, hq⟩ ht ↦ ?_, hi.start, hi.handle, fun l hl ↦ ?_, fun l hl ↦ ?_, hi.alKey⟩
  · rcases cases r hr with h1 | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · exact hi.tables r h1
    · exact (hi.slots l (hwl l hl)).1
    · exact readOnly_got h hs hl.1
  · -- `__tls_get_addr`'s slot
    obtain ⟨j, hj, rfl⟩ := exists_of_inRange ht
    rcases cases r hr with h1 | ⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩
    · refine hi.got r ?_ _ htl j hj hq
      rcases List.mem_cons.1 h1 with rfl | h1
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ h1
    · exact hi.got _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hl))) _ htl j hj hq
    · have hap : ∀ {L : List Label}, L.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) → ∀ {a b : Label},
          a ∈ L → b ∈ L → a ≠ b → Apart (gotAddr a) 8 (gotAddr b) 8 := by
        intro L hL a b ha hb hne
        induction L with
        | nil => cases ha
        | cons x L ih =>
          rw [List.pairwise_cons] at hL
          rcases List.mem_cons.1 ha with rfl | ha1 <;> rcases List.mem_cons.1 hb with rfl | hb1
          · exact absurd rfl hne
          · exact hL.1 _ hb1
          · exact Or.symm (hL.1 _ ha1)
          · exact ih hL.2 ha1 hb1
      exact off_of_apart (hap hrs.2.2 hl.1 htl hl.2) (hrs.1 _ hl.1).2.1 htn ht hq
  · simp only [Worker.Start.slots, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hi.slots _ (hwl _ (hlc _ (by simp)))).2
    · exact (hi.slots _ (hwl _ (hlc _ (by simp)))).2
    · exact (hi.slots _ (hwl _ (hlc _ (by simp)))).2
    · exact (hrs.1 _ (hrt _ (by simp)).1).1
    · exact (hrs.1 _ (hrt _ (by simp)).1).1
    · exact (hi.slots _ (hwl _ (hlc _ (by simp)))).2
    · exact (hi.slots _ (hwl _ (hlc _ (by simp)))).2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hi.current
    · exact hs.idxWord
    · exact hi.workerId

end

#guard_axioms worker_facts

end ProverAsm.Runtime.X64.PoolInit
