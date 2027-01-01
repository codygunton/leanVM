import ProverX64V3Clmul.Runtime.Threads.Example.Run

/-!
# `between_jobs` on a concrete fair run (the positive example)

The run of `Run.lean`, its dispatch taken as ended at the moment `0` with thread 0 holding no block: each premise of
`Between` holds at every moment, thread 0's stretch is `runs0`, and `between_jobs` applies (`between_example`).
`between_jobs` ends at the next opening or at a stop; the run has no stop (`nostop_run`), so its conclusion is the
first. This is the check that the premises are not vacuous together: on a run in which a worker writes its record while
thread 0 allocates, writes into and frees a block, with the library that meets the allocator's contract.

- `held_run`: the blocks thread 0 holds along the run: the block from moment 2 to moment 8, none before or after;
- `keep_run`: the worker keeps off thread 0's bytes (`KeepMine`), whatever blocks thread 0 holds;
- `closed_run`: the pool never opens; `own_run`: the library is in `LibIn` for the held blocks at every moment;
- `nostop_run`: no thread stands at a stop of `DrainEnds` at any moment (so `between_jobs`' stop case does not arise);
- `between_run`: `Between`; `between_example`: `between_jobs` on this run.
-/

namespace ProverAsm.Threads.Example

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverAsm.Threads.Start
open ProverAsm.Threads.Lift (Keeps IS Quiet At)

attribute [local instance] exHost

/-! ## The threads along the run -/

theorem thr_run0 : ∀ k, (k = 0 ∧ (run.s k).thr 0 = some t0) ∨ (k = 1 ∧ (run.s k).thr 0 = some { t0 with st := l1 }) ∨
    ((k = 2 ∨ k = 3) ∧ (run.s k).thr 0 = some T2) ∨ ((4 ≤ k ∧ k ≤ 7) ∧ (run.s k).thr 0 = some T3) ∨
    (k = 8 ∧ (run.s k).thr 0 = some { T3 with st := l4 }) ∨
    (9 ≤ k ∧ (run.s k).thr 0 = some { ({ T3 with st := l4 } : Thr MachineState) with st := l5 })
  | 0 => .inl ⟨rfl, rfl⟩
  | 1 => .inr (.inl ⟨rfl, rfl⟩)
  | 2 => .inr (.inr (.inl ⟨.inl rfl, rfl⟩))
  | 3 => .inr (.inr (.inl ⟨.inr rfl, thr3_0⟩))
  | 4 => .inr (.inr (.inr (.inl ⟨by omega, by simp [run_s, sts, S4, Sys.set, T3]⟩)))
  | 5 => .inr (.inr (.inr (.inl ⟨by omega, by simp [run_s, sts, S5, S4, Sys.set, T3]⟩)))
  | 6 => .inr (.inr (.inr (.inl ⟨by omega, by rw [run_s, sts, S6_eq]; simp [S5, S4, Sys.set, T3]⟩)))
  | 7 => .inr (.inr (.inr (.inl ⟨by omega, thr7_0⟩)))
  | 8 => .inr (.inr (.inr (.inr (.inl ⟨rfl, thr8_0⟩))))
  | 9 => .inr (.inr (.inr (.inr (.inr ⟨le_rfl, by simp [run_s, sts, S9, Sys.set]⟩))))
  | n + 10 => .inr (.inr (.inr (.inr (.inr ⟨by omega, by rw [run_s, sts_ge, thr10]; rfl⟩))))

/-- From the moment 9 on thread 0 stands at its stop place and never steps. -/
theorem no_IS (e : Nat) (he : 9 ≤ e) : ¬ IS run 0 e := by
  rintro ⟨-, hs⟩
  rcases thr_run0 e with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ht⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact no_step_stop ht rfl (.inl rfl) pc_l5 hs

theorem held_step_malloc : heldStep glibcAlloc l1.pc l1.data l2.data [] = [(mallocAt, N)] := by
  have hf : l1.pc ≠ Kraken.label! glibcAlloc.free := fun e ↦ A_false ((l_malloc.symm.trans e).trans l_free)
  have hz : reg l2.data .rax ≠ 0 := by rw [rax_l2, mallocAt_eq]; decide
  rw [heldStep, ifn hf, ifp (show l1.pc = Kraken.label! glibcAlloc.malloc from rfl), ifn hz, rax_l2, rdi_l1]
  rfl

theorem held_step_free : heldStep glibcAlloc l4.pc l4.data l5.data [(mallocAt, N)] = [] := by
  simp only [heldStep, show l4.pc = Kraken.label! glibcAlloc.free from rfl, ite_true, rdi_l4]
  simp

/-- **The blocks thread 0 holds along the run**: the block from moment 2 to moment 8, none before or after. -/
theorem held_run (e : Nat) :
    Held exLib C Sp run [] 0 e = if 2 ≤ e ∧ e ≤ 8 then [(mallocAt, N)] else [] := by
  have nolib : ∀ e t, (run.s (0 + e)).thr 0 = some t → ¬ exLib t.st.pc →
      Held exLib C Sp run [] 0 (e + 1) = Held exLib C Sp run [] 0 e := fun e t ht hl ↦ held_succ_nolib ht hl
  have h1 : Held exLib C Sp run [] 0 1 = [] := (nolib 0 t0 rfl nolib36).trans rfl
  have h2 : Held exLib C Sp run [] 0 2 = [(mallocAt, N)] := by
    rw [held_succ_lib (t := { t0 with st := l1 }) (t' := T2) rfl rfl ⟨rfl, step1⟩
      (by show exLib (Kraken.label! "malloc"); rw [l_malloc, exLib_A (by decide)]; decide), h1]
    exact held_step_malloc
  have hT2 : ¬ exLib T2.st.pc := fun h ↦ nolib37 (pc_l2 ▸ h)
  have hT3 : ¬ exLib T3.st.pc := nolib38
  have h3 : Held exLib C Sp run [] 0 3 = [(mallocAt, N)] := (nolib 2 T2 rfl hT2).trans h2
  have h4 : Held exLib C Sp run [] 0 4 = [(mallocAt, N)] := (nolib 3 T2 thr3_0 hT2).trans h3
  have ht : ∀ k, 4 ≤ k → k ≤ 7 → (run.s (0 + k)).thr 0 = some T3 := fun k hk1 hk2 ↦ by
    rw [Nat.zero_add]
    rcases thr_run0 k with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ht⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · omega
    · omega
    · omega
    · exact ht
    · omega
    · omega
  have h5 : Held exLib C Sp run [] 0 5 = [(mallocAt, N)] := (nolib 4 T3 (ht 4 le_rfl (by omega)) hT3).trans h4
  have h6 : Held exLib C Sp run [] 0 6 = [(mallocAt, N)] := (nolib 5 T3 (ht 5 (by omega) (by omega)) hT3).trans h5
  have h7 : Held exLib C Sp run [] 0 7 = [(mallocAt, N)] := (nolib 6 T3 (ht 6 (by omega) (by omega)) hT3).trans h6
  have h8 : Held exLib C Sp run [] 0 8 = [(mallocAt, N)] := (nolib 7 T3 (ht 7 (by omega) le_rfl) hT3).trans h7
  have h9 : Held exLib C Sp run [] 0 9 = [] := by
    rw [held_succ_lib (t := { T3 with st := l4 }) (t' := { ({ T3 with st := l4 } : Thr MachineState) with st := l5 })
      thr8_0 (by simp [run_s, sts, S9, Sys.set]) ⟨rfl, step8⟩
      (by show exLib (Kraken.label! "free"); rw [l_free, exLib_A (by decide)]; decide), h8]
    exact held_step_free
  have hge : ∀ e, 9 ≤ e → Held exLib C Sp run [] 0 e = [] := by
    intro e he
    induction e with
    | zero => omega
    | succ e ih =>
      rcases Nat.lt_or_ge e 9 with h | h
      · obtain rfl : e = 8 := by omega
        exact h9
      · rw [held_succ_not (by rw [Nat.zero_add]; exact no_IS e h), ih h]
  match e with
  | 0 => rfl
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | e + 9 => rw [hge (e + 9) (by omega)]; rw [ifn (by omega)]

/-! ## The premises of `Between` -/

theorem bufs_run : Pool.BufsOk (run.s 0) := fun _ _ h ↦ by cases h

/-- The other threads' buffers along the run: worker 1's store at moment 5, nothing else. -/
theorem buf_other (k j : Nat) (hj : j ≠ 0) : (run.s k).buf j = [] ∨ (k = 5 ∧ j = 1) := by
  match k with
  | 0 => exact .inl rfl
  | 1 => exact .inl (by simp [run_s, sts, S1, S0, Sys.set, hj])
  | 2 => exact .inl (by simp [run_s, sts, S2, S1, S0, Sys.set, hj])
  | 3 => exact .inl (buf3 j)
  | 4 => exact .inl (by simp [run_s, sts, S4, Sys.set, hj, buf3])
  | 5 => by_cases h1 : j = 1
         · exact .inr ⟨rfl, h1⟩
         · exact .inl (by simp [run_s, sts, S5, S4, Sys.set, hj, h1, buf3])
  | 6 => exact .inl (by
      rw [run_s, sts, S6_eq]; by_cases h1 : j = 1 <;> simp [h1, hj, S5, S4, Sys.set, buf3])
  | 7 => exact .inl (buf7 j)
  | 8 => exact .inl (buf8 j hj)
  | 9 => exact .inl (by show S9.buf j = []; simp [S9, Sys.set, hj, buf8 j hj])
  | n + 10 => exact .inl (buf10 j)

theorem eW_rec {x : BitVec 64 × Option UInt8} (hx : x ∈ eW.bytes) : InRange rec1 8 x.1 := (E_bytes hx).1

theorem view5_1 : S5.view M 1 = Ent.apply S4.mem eW := by
  simp [Sys.view, Arch.view, buf5_1]; rfl

/-- **The worker keeps off thread 0's bytes** at every moment, whatever blocks thread 0 holds. -/
theorem keep_any (k : Nat) (H : List (BitVec 64 × Nat)) :
    (∀ j, j ≠ 0 → ∀ e ∈ ((run.s k).buf j).flatten, ∀ x ∈ e.bytes, ¬ Mine L H x.1) ∧
      (run.who k ≠ 0 → Step M (run.who k) (run.s k) (run.s (k + 1)) →
        (∀ q, Mine L H q → ¬ C.own (run.s (k + 1)).lib q →
          ((run.s (k + 1)).view M (run.who k)).get? q = ((run.s k).view M (run.who k)).get? q) ∧
        ∀ e ∈ ((run.s (k + 1)).buf (run.who k)).flatten, e ∈ ((run.s k).buf (run.who k)).flatten ∨
          ∀ y ∈ e.bytes, ¬ Mine L H y.1) := by
  refine ⟨fun j hj e he x hx ↦ ?_, fun hw _ ↦ ?_⟩
  · rcases buf_other k j hj with h | ⟨rfl, rfl⟩
    · rw [h] at he; cases he
    · rw [run_s, sts, buf5_1] at he
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_singleton] at he
      subst he
      exact rec_not_mine (eW_rec hx)
  · match k, hw with
    | 4, _ =>
      refine ⟨fun q hq _ ↦ ?_, fun e he ↦ .inr fun y hy ↦ ?_⟩
      · show (S5.view M 1).get? q = (S4.view M 1).get? q
        rw [view5_1, view_empty S4 1 buf4_1]
        exact get_apply_out fun x hx e ↦ rec_not_mine (e ▸ eW_rec hx) hq
      · change e ∈ (S5.buf 1).flatten at he
        rw [buf5_1] at he
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_singleton] at he
        subst he
        exact rec_not_mine (eW_rec hy)
    | 5, _ =>
      refine ⟨fun q _ _ ↦ ?_, fun e he ↦ ?_⟩
      · show (S6.view M 1).get? q = (S5.view M 1).get? q
        rw [view5_1, view_empty S6 1 (by rw [S6_eq]; simp), S6_eq]
        rfl
      · change e ∈ (S6.buf 1).flatten at he
        rw [S6_eq] at he
        simp at he
    | 0, h | 1, h | 2, h | 3, h | 6, h | 7, h | 8, h | 9, h | _ + 10, h => exact absurd rfl h

theorem keep_run (k : Nat) : KeepMine exLib C Sp L [] run 0 k := keep_any k _

theorem p_entry : L.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 0 = 0x700100#64 := by
  simp only [L, poolEntry]; decide

theorem memOk_run (k : Nat) : MemOk (run.s k).mem := by
  match k with
  | 0 | 1 | 2 => exact memOk_mem0
  | 3 => rw [run_s, sts, mem3]; exact memOk_v1
  | 4 => rw [run_s, sts, mem4]; exact memOk_v1
  | 5 => show MemOk S4.mem; rw [mem4]; exact memOk_v1
  | 6 => exact memOk6
  | 7 | 8 | 9 => exact memOk7
  | n + 10 =>
    rw [run_s, sts_ge, S10_eq]
    have h := E_ok (h := hnwF) (v := (Host.addrOf 39).toBitVec.toInt) (d := S7.view M 0)
      (fun i hi ↦ by rw [view7]; exact stackM_get memOk7.1 (slot_in (slot_inF (inRange_of hi (by decide)))))
      (fun h ↦ by have := slot_inF h; unfold InRange R0 at this; bv_omega)
    exact memOk_apply memOk7 h.1 h.2

/-- **The pool never opens**: its entry word is not data memory at any moment. -/
theorem closed_run (k : Nat) : ¬ Opens L (run.s k) := by
  rintro ⟨v, -, hw, -⟩
  have h := hw 0 (by decide)
  rw [p_entry, (memOk_run k).2.2.2] at h
  cases h

theorem libIn2 : LibIn C blk L [] g2 := by
  have hblk : ∀ q, g2.O q → InRange mallocAt N q := fun q hq ↦ by
    rw [g2_eq] at hq
    rcases hq with h | ⟨n, hB, i, hi, rfl⟩
    · exact absurd h (g1_O q)
    · rw [g1.uniq _ _ _ hB g1_B] at hi
      exact inRange_of hi (by decide)
  refine ⟨fun q hq ho ↦ libIn0.1 q hq (hblk q ho), fun q hq ho ↦ libIn0.2.1 q hq (hblk q ho), trivial,
    fun _ _ h ↦ by cases h⟩

theorem lib_run : ∀ k, (k ≤ 1 ∧ (run.s k).lib = g0) ∨ ((2 ≤ k ∧ k ≤ 8) ∧ (run.s k).lib = g1) ∨
    (9 ≤ k ∧ (run.s k).lib = g2)
  | 0 => .inl ⟨by omega, rfl⟩
  | 1 => .inl ⟨by omega, rfl⟩
  | 2 => .inr (.inl ⟨by omega, rfl⟩)
  | 3 => .inr (.inl ⟨by omega, by rw [run_s, sts, S3_eq]⟩)
  | 4 => .inr (.inl ⟨by omega, by show S3.lib = _; rw [S3_eq]⟩)
  | 5 => .inr (.inl ⟨by omega, by show S3.lib = _; rw [S3_eq]⟩)
  | 6 => .inr (.inl ⟨by omega, by rw [run_s, sts, S6_eq]; show S3.lib = _; rw [S3_eq]⟩)
  | 7 => .inr (.inl ⟨by omega, by rw [run_s, sts, S7_eq, S6_eq]; show S3.lib = _; rw [S3_eq]⟩)
  | 8 => .inr (.inl ⟨by omega, by show S7.lib = _; rw [S7_eq, S6_eq]; show S3.lib = _; rw [S3_eq]⟩)
  | 9 => .inr (.inr ⟨le_rfl, rfl⟩)
  | n + 10 => .inr (.inr ⟨by omega, by rw [run_s, sts_ge, S10_eq]; rfl⟩)

/-- **The library is in `LibIn` for the held blocks at every moment.** -/
theorem own_run (k : Nat) : LibIn C blk L (Held exLib C Sp run [] 0 (k - 0)) (run.s k).lib := by
  rw [Nat.sub_zero, held_run]
  rcases lib_run k with ⟨hk, h⟩ | ⟨hk, h⟩ | ⟨hk, h⟩ <;> rw [h]
  · rw [ifn (by omega)]; exact libIn0
  · rw [ifp hk]; exact libIn1
  · rw [ifn (by omega)]; exact libIn2

/-- **`Between` holds on the run**, the dispatch taken as ended at `0` with no block held. -/
theorem between_run : Between exLib C Sp blk run L [] 0 :=
  ⟨run_fair, bufs_run, fun k _ _ _ ↦ keep_run k, fun k _ _ ↦ closed_run k, fun k _ ↦ own_run k⟩

/-! ## No thread stands at a stop -/

theorem thr_run1 : ∀ k, (k ≤ 4 ∧ (run.s k).thr 1 = some tw) ∨ (5 ≤ k ∧ (run.s k).thr 1 = some { tw with st := lW })
  | 0 => .inl ⟨by omega, rfl⟩
  | 1 => .inl ⟨by omega, by simp [run_s, sts, S1, S0, Sys.set]⟩
  | 2 => .inl ⟨by omega, by simp [run_s, sts, S2, S1, S0, Sys.set]⟩
  | 3 => .inl ⟨by omega, by rw [run_s, sts, S3_eq]; simp [S2, S1, S0, Sys.set]⟩
  | 4 => .inl ⟨by omega, thr4_1⟩
  | 5 => .inr ⟨le_rfl, by simp [run_s, sts, S5, Sys.set]⟩
  | 6 => .inr ⟨by omega, by rw [run_s, sts, S6_eq]; simp [S5, Sys.set]⟩
  | 7 => .inr ⟨by omega, by rw [run_s, sts, S7_eq, S6_eq]; simp [S5, Sys.set]⟩
  | 8 => .inr ⟨by omega, by
      show (S7.set 0 _ _ _ _).thr 1 = _
      simp only [Sys.set]; rw [ifn (by decide), S7_eq, S6_eq]; simp [S5, Sys.set]⟩
  | 9 => .inr ⟨by omega, by
      show (S8.set 0 _ _ _ _).thr 1 = _
      simp only [Sys.set]; rw [ifn (by decide)]
      show (S7.set 0 _ _ _ _).thr 1 = _
      simp only [Sys.set]; rw [ifn (by decide), S7_eq, S6_eq]; simp [S5, Sys.set]⟩
  | n + 10 => .inr ⟨by omega, by rw [run_s, sts_ge, thr10]; rfl⟩

theorem thr_run_none (k j : Nat) (h0 : j ≠ 0) (h1 : j ≠ 1) : (run.s k).thr j = none := by
  match k with
  | 0 => simp [run_s, sts, S0, h0, h1]
  | 1 => simp [run_s, sts, S1, S0, Sys.set, h0, h1]
  | 2 => simp [run_s, sts, S2, S1, S0, Sys.set, h0, h1]
  | 3 => rw [run_s, sts, S3_eq]; simp [S2, S1, S0, Sys.set, h0, h1]
  | 4 => simp [run_s, sts, S4, S3_eq, S2, S1, S0, Sys.set, h0, h1]
  | 5 => simp [run_s, sts, S5, S4, S3_eq, S2, S1, S0, Sys.set, h0, h1]
  | 6 => rw [run_s, sts, S6_eq]; simp [S5, S4, S3_eq, S2, S1, S0, Sys.set, h0, h1]
  | 7 => rw [run_s, sts, S7_eq, S6_eq]; simp [S5, S4, S3_eq, S2, S1, S0, Sys.set, h0, h1]
  | 8 => simp [run_s, sts, S8, S7_eq, S6_eq, S5, S4, S3_eq, S2, S1, S0, Sys.set, h0, h1]
  | 9 => simp [run_s, sts, S9, S8, S7_eq, S6_eq, S5, S4, S3_eq, S2, S1, S0, Sys.set, h0, h1]
  | n + 10 => rw [run_s, sts_ge, thr10]; simp [h0, h1]

/-- **No thread stands at a stop at any moment of the run.** -/
theorem nostop_run (k : Nat) : NoStop (fun st ↦ EndStop exLib st ∨ PanicStop exLib st) (run.s k) := by
  intro i t ht hs
  have hp := stops_pc hs
  by_cases h0 : i = 0
  · subst h0
    rcases thr_run0 k with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at ht <;> cases ht
    · exact A_false ((a36.symm.trans hp))
    · exact A_false ((l_malloc.symm.trans hp))
    · exact A_false ((a37.symm.trans (pc_l2.symm.trans hp)))
    · exact A_false ((a38.symm.trans hp))
    · exact A_false ((l_free.symm.trans hp))
    · exact A_false ((pc_l5.symm.trans hp))
  · by_cases h1 : i = 1
    · subst h1
      rcases thr_run1 k with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at ht <;> cases ht
      · exact A_false ((a41.symm.trans hp))
      · exact A_false ((pc_lW.symm.trans hp))
    · rw [thr_run_none k i h0 h1] at ht
      cases ht

/-- **`between_jobs` on the concrete run**: thread 0 reaches the end of its stretch (`Q0`: after `free`, or at a
`malloc` whose block the code could not use) before any opening, having written no idle byte, holding the blocks the
run says, its real view agreeing with the sequential end on its bytes. -/
theorem between_example : ∃ k, (∀ j, j ≤ k → ¬ Opens L (run.s j)) ∧ Quiet run 0 (IdleW L) 0 k ∧
    ∃ t' s', (run.s k).thr 0 = some t' ∧ t'.tb = tb0 ∧ t'.mode = .run ∧ Q0 s' (Held exLib C Sp run [] 0 k) ∧
      At (Keeps (Mine L (Held exLib C Sp run [] 0 k))) t' ((run.s k).view M 0) s' := by
  obtain ⟨k, -, hno, hq, rest⟩ :=
    between_jobs lib_syscall (fun _ _ _ _ _ _ h ↦ h.elim) between_run (t := t0) rfl rfl (s := s0)
      ⟨rfl, fun _ _ ↦ rfl⟩ runs0
  rcases rest with ⟨j, -, -, hj⟩ | ⟨t', s', ht, htb, hr, hQ, hat⟩
  · exact absurd (nostop_run j) hj
  rw [Nat.sub_zero] at hQ hat
  exact ⟨k, fun j hj ↦ hno j (Nat.zero_le _) hj, hq, t', s', ht, htb, hr, hQ, hat⟩

end ProverAsm.Threads.Example
