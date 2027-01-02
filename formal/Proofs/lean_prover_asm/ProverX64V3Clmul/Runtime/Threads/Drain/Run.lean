import ProverX64V3Clmul.Runtime.Threads.Lift
import ProverX64V3Clmul.Runtime.Threads.Drain.Steps
import ProverX64V3Clmul.Runtime.Threads.Drain.Counter
import ProverX64V3Clmul.Runtime.Common
import ProverX64V3Clmul.Runtime.Threads.Atom
import ProverX64V3Clmul.Runtime.Threads.Drain.Piece

/-!
# `parallel::drain` in the relation with store buffers (threads, step 1c)

The segments of `Drain/Steps.lean` and the counter's accesses of `Drain/Counter.lean`, as steps within a rely `R`
that read atomically (`StepA`) on thread 0's view:

- `Rely`: what `R` must give: agreement on `Kd` (the frame, the job's words, `TOPOLOGY`, the trampoline's slot); that
  equal writes to the frame keep it; that the counter's word is data and does not fall; that a change of the counter
  alone leaves a view related to itself;
- `seg`: a segment is a run within `R` (`eventually_stepA`, the frame's 88 bytes listed), reading only `Kd`;
- `ctr_at`: an access of the counter is a step within `R` (`stepA_any`), from whatever view, in one piece
  (`Drain/Piece.lean`), reading only the counter;
- `DRd`: what `drain`'s own steps read, `Kd` and the counter.
-/

namespace ProverAsm.Threads.DrainWalk

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads
open ProverAsm.Threads.X64
open ProverAsm.Threads.Lift (StepAt StepA stepAt_any stepA_any eventually_stepA run_lift)
open ProverAsm.Runtime.DrainWalk (Geo Saves Out)

/-- The `n` bytes from `a`, listed. -/
def bytesOf (a : BitVec 64) (n : Nat) : List (BitVec 64) := (List.range n).map (a + BitVec.ofNat 64 ·)

theorem mem_bytesOf {a q : BitVec 64} {n : Nat} (h : InRange a n q) : q ∈ bytesOf a n :=
  List.mem_map.mpr ⟨(q - a).toNat, List.mem_range.mpr h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-- **What `drain`'s rely gives.** -/
structure Rely [Kraken.Labels] (x : MachineData) (job : Job) (R : DataMem → DataMem → Prop) : Prop where
  ag : ∀ d₁ d₂, R d₁ d₂ → Ag (Kd x job) (Kd x job) d₁ d₂
  wr : ∀ d₁ d₂ e₁ e₂, R d₁ d₂ → SameOutside d₁ e₁ (InRange (frame x) 88) →
    SameOutside d₂ e₂ (InRange (frame x) 88) → Ag (Kd x job) (InRange (frame x) 88) e₁ e₂ → R e₁ e₂
  ctr : ∀ d₁ d₂, R d₁ d₂ → Mapped d₂ (ctrAt x) 8 ∧ wordOf d₁ (ctrAt x) 8 ≤ wordOf d₂ (ctrAt x) 8
  refl : ∀ d₁ d₂ e, R d₁ d₂ → SameOutside d₂ e (InRange (ctrAt x) 8) → Mapped e (ctrAt x) 8 → R e e
  trans : ∀ a b c, R a b → R b c → R a c

/-- **What `drain`'s own steps read**: `Kd` (its segments) and the counter (its loads and `lock xadd`s). -/
def DRd [Kraken.Labels] (x : MachineData) (job : Job) (q : BitVec 64) : Prop :=
  Kd x job q ∨ InRange (ctrAt x) 8 q

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {k : Nat} {x : MachineData} {job : Job} {R : DataMem → DataMem → Prop} {Lg : G → Prop}

/-- **A segment is a run within `R`**, reading only `Kd`. -/
theorem seg (hlib : LibOffProg lib) (hR : Rely x job R)
    (hF : ∀ q, F q → ¬ InRange (frame x) 88 q) {Q : MachineState → Prop} {s : MachineState} (h : Eventually (Acc x job) Q s) :
    Eventually (StepA lib Call Spawn tb F (fun _ ↦ False) (DRd x job) R Lg) Q s :=
  Lift.eventually_rel (fun _ _ h ↦ ⟨h.1, h.2.mono (fun _ h ↦ h) fun _ h ↦ .inl h⟩)
    (eventually_stepA (Rd := Kd x job) (Wr := InRange (frame x) 88)
      (fun _ _ h q hq ↦ hR.ag _ _ h q (.inl (hq.elim id fun h ↦ .inl h))) hR.wr
      (fun _ h ↦ mem_bytesOf h) hF (Eventually.offLib hlib h))

/-- **A step that reads one whole span of bytes of `A` reads in one piece, only bytes of `A`.** -/
theorem one_reads {A : BitVec 64 → Prop} {s : MachineState} {d : DataMem} (hl : ¬ lib s.pc)
    (h : stepS Host.exe (view s d) fun _ rs _ ↦ rs.length ≤ 1 ∧ ∀ sp ∈ rs, Whole sp = true ∧ ∀ q ∈ addrs sp, A q) :
    OnePiece lib s d ∧ ∀ g q, Reads lib Call tb g s d q → A q :=
  ⟨⟨hl, stepS.mono (fun _ _ _ h ↦ ⟨h.1, fun sp hs ↦ (h.2 sp hs).1⟩) h⟩, fun g q hq ↦ by
    rcases hq with ⟨hl', -⟩ | ⟨-, hq⟩
    · exact absurd hl' hl
    · exact Classical.byContradiction fun hn ↦
        hq (stepS.mono (fun _ _ _ h sp hs ha ↦ hn ((h.2 sp hs).2 _ ha)) h)⟩

/-- No place of the library holds an instruction that `oneStep` checks. -/
theorem not_lib (hlib : LibOffProg lib)
    (hp : NativeRustcX64.Placed ParallelDrain.code k) {j : Nat} {S S' : SState}
    (h : oneStep ParallelDrain.code j S S' = true) : ¬ lib (Host.addrOf (k + j)) :=
  hlib _ k j hp (oneStep_lt h)

/-- **An access of the counter is a step within `R`**, from whatever view, when the step writes only the counter
and leaves its word data, and reads in one piece. -/
theorem ctr_at (hR : Rely x job R) (hF : ∀ q, F q → ¬ InRange (ctrAt x) 8 q) {s : MachineState} {P : MachineState → Prop} (hl : ¬ lib s.pc)
    (h : ∀ d, R s.data.dmem d → Sym.step1Acc (fun _ ↦ True) (InRange (ctrAt x) 8) Host.exe (view s d) fun st ↦
      P st ∧ SameOutside d st.data.dmem (InRange (ctrAt x) 8) ∧ Mapped st.data.dmem (ctrAt x) 8)
    (hone : ∀ d, R s.data.dmem d → OnePiece lib s d ∧ ∀ g q, Reads lib Call tb g s d q → InRange (ctrAt x) 8 q) :
    StepA lib Call Spawn tb F (fun _ ↦ False) (DRd x job) R Lg s P :=
  stepA_any hl (fun d hd ↦ stepS.mono (fun _ _ _ ⟨⟨hP, hso, hm⟩, hsp⟩ ↦
    ⟨⟨hP, hR.refl _ _ _ hd hso hm, fun q hq ↦ hso q (hF q hq),
      fun sp hs a ha hFa ↦ hF a hFa (hsp sp hs a (mem_addrs ha).1 (mem_addrs ha).2)⟩,
      changed_of _ fun a _ hne ↦ mem_bytesOf (Classical.byContradiction fun hc ↦ hne (hso a hc).symm)⟩)
    (stepS_of_step1Acc (h d hd))) (fun d hd ↦ (hone d hd).1) fun g d _ hd q hq ↦ .inr ((hone d hd).2 g q hq)

/-- **A load of the counter is a step within `R` that writes nothing**, from whatever view, for any `F`. -/
theorem ctr_at_ro (hR : Rely x job R) {s : MachineState} {P : MachineState → Prop} (hl : ¬ lib s.pc)
    (h : ∀ d, R s.data.dmem d → Sym.step1Acc (fun _ ↦ True) (fun _ ↦ False) Host.exe (view s d) fun st ↦
      P st ∧ st.data.dmem = d ∧ Mapped d (ctrAt x) 8)
    (hone : ∀ d, R s.data.dmem d → OnePiece lib s d ∧ ∀ g q, Reads lib Call tb g s d q → InRange (ctrAt x) 8 q) :
    StepA lib Call Spawn tb F (fun _ ↦ False) (DRd x job) R Lg s P :=
  stepA_any hl (fun d hd ↦ stepS.mono (fun st _ _ ⟨⟨hP, he, hm⟩, hsp⟩ ↦
    ⟨⟨hP, hR.refl _ _ _ hd (fun q _ ↦ by rw [he]) (he ▸ hm), fun q _ ↦ by rw [he],
      fun sp hs a ha _ ↦ hsp sp hs a (mem_addrs ha).1 (mem_addrs ha).2⟩,
      changed_of (wl := []) _ fun a _ hne ↦ (hne (by rw [he])).elim⟩)
    (stepS_of_step1Acc (h d hd))) (fun d hd ↦ (hone d hd).1) fun g d _ hd q hq ↦ .inr ((hone d hd).2 g q hq)

omit [Host] in
/-- Two checks of one effect tree, together. -/
theorem allAcc_and {A B A' B' : BitVec 64 → Prop} {P Q : MachineState → Prop} {e : Effects}
    (h : e.AllAcc A B P) (h' : e.AllAcc A' B' Q) :
    e.AllAcc (fun q ↦ A q ∧ A' q) (fun q ↦ B q ∧ B' q) (fun s ↦ P s ∧ Q s) := by
  induction e with
  | done a => exact ⟨h, h'⟩
  | @undefined _ _ cont ih => exact fun v ↦ ih v (h v) (h' v)
  | require_read_access sp cont ih => exact ⟨fun a h1 h2 ↦ ⟨h.1 a h1 h2, h'.1 a h1 h2⟩, ih () h.2 h'.2⟩
  | require_write_access sp cont ih => exact ⟨fun a h1 h2 ↦ ⟨h.1 a h1 h2, h'.1 a h1 h2⟩, ih () h.2 h'.2⟩
  | require_exec_access p cont ih => exact ih () h h'
  | _ => exact h.elim

end


/-! ## Bytes -/

theorem wordOf_tr {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : wordOf d' a n = wordOf d a n := by
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

theorem wordAt_tr {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a n v :=
  ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, (wordOf_tr he).trans h.2⟩

theorem wordOf_lt (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt d a n
    have hb : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat ≤ 255 :=
      Nat.lt_succ_iff.mp (((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt : _ < 256)
    have e : wordOf d a (n + 1) = wordOf d a n + ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n := by
      simp only [wordOf, List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [e, Nat.pow_succ]
    have := Nat.mul_le_mul_right (256 ^ n) hb
    omega

theorem wordOf8_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := wordOf_lt d a 8

theorem in8 {a q : BitVec 64} (h : InRange a 8 q) : InRange a 88 q := by unfold InRange at *; omega

theorem in80 {a q : BitVec 64} (h : InRange a 80 q) : InRange a 88 q := by unfold InRange at *; omega

theorem fr_mid {a : BitVec 64} {o i : Nat} (h8 : 8 ≤ o + i) (h : o + i < 88) :
    InRange a 88 (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∧
      ¬ InRange a 8 (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  unfold InRange; constructor <;> bv_omega

theorem fr_one {a : BitVec 64} {i : Nat} (h8 : 8 ≤ i) (h : i < 88) :
    InRange a 88 (a + BitVec.ofNat 64 i) ∧ ¬ InRange a 8 (a + BitVec.ofNat 64 i) := by
  unfold InRange; constructor <;> bv_omega

theorem fr_ret {r : BitVec 64} {i : Nat} (h : i < 8) :
    InRange (r - 80#64) 88 (r + BitVec.ofNat 64 i) ∧ ¬ InRange (r - 80#64) 8 (r + BitVec.ofNat 64 i) := by
  unfold InRange; constructor <;> bv_omega

theorem in_lt {a : BitVec 64} {i n : Nat} (h : i < n) (hn : n < 2 ^ 64) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange; bv_omega

theorem not_in_of_apart {a b q : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n) (hb : NoWrap b m)
    (hq : InRange a n q) : ¬ InRange b m q := by
  unfold Apart NoWrap InRange at *; bv_omega

section
variable {x : MachineData} {job : Job}

theorem frame_nw (g : Geo x) : NoWrap (frame x) 88 := by
  have := g.low; have := g.top; unfold NoWrap; bv_omega

theorem ctr_nw (g : Geo x) : NoWrap (ctrAt x) 8 := by
  have := g.pool; simp only [NoWrap, ctrAt, poolBytes, poolCounter] at *; bv_omega

theorem frame_not_ctr (g : Geo x) {q : BitVec 64} (hq : InRange (frame x) 88 q) : ¬ InRange (ctrAt x) 8 q := by
  refine not_in_of_apart ?_ (frame_nw g) (ctr_nw g) hq
  have := g.apart; have := g.pool; have := g.low; have := g.top
  simp only [Apart, NoWrap, frame, ctrAt, poolBytes, poolCounter] at *; bv_omega

theorem slot_nw (h : NoWrap job.vtable (vtableCall + 8)) : NoWrap (slotAt job) 8 := by
  simp only [NoWrap, slotAt, vtableCall] at *; bv_omega

/-! ## What `drain`'s memory keeps between its steps -/

/-- The frame holds the entry's callee-saved registers and the return address, the frame is data memory, and the
trampoline's slot holds the trampoline. -/
structure Inv (x : MachineData) (job : Job) (d : DataMem) : Prop where
  saves : Saves x d
  fr : Mapped d (frame x) 88
  slot : VtableSlotAt d job.vtable vtableCall job.entry

theorem inv_tr {d d' : DataMem} (h : Inv x job d)
    (he : ∀ q, InRange (frame x) 88 q → ¬ InRange (frame x) 8 q → d'.get? q = d.get? q)
    (hs : ∀ q, InRange (slotAt job) 8 q → d'.get? q = d.get? q) (hm : Mapped d' (frame x) 8) : Inv x job d' := by
  have w : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 88 → WordAt d (rspOf x - 80#64 + BitVec.ofNat 64 o) 8 v →
      WordAt d' (rspOf x - 80#64 + BitVec.ofNat 64 o) 8 v := fun h8 h88 hw ↦
    wordAt_tr hw fun i hi ↦ he _ (fr_mid (by omega) (by omega)).1 (fr_mid (by omega) (by omega)).2
  refine ⟨⟨w (by omega) (by omega) h.saves.rbx, w (by omega) (by omega) h.saves.r12,
    w (by omega) (by omega) h.saves.r13, w (by omega) (by omega) h.saves.r14, w (by omega) (by omega) h.saves.r15,
    w (by omega) (by omega) h.saves.rbp, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, ?_⟩
  · rw [he _ (fr_ret hi).1 (fr_ret hi).2]; exact h.saves.ret i hi
  · by_cases h8 : i < 8
    · exact hm i h8
    · rw [he _ (fr_one (by omega) hi).1 (fr_one (by omega) hi).2]; exact h.fr i hi
  · exact ⟨wordAt_tr h.slot.1 fun i hi ↦ hs _ (in_lt hi (by decide)), h.slot.2⟩

theorem inv_ag [Kraken.Labels] {d d' : DataMem} (h : Inv x job d) (hag : Ag (Kd x job) (Kd x job) d d') : Inv x job d' :=
  inv_tr h (fun q hq _ ↦ (hag q (.inl (.inl hq))).symm) (fun q hq ↦ (hag q (.inl (.inr (.inr (.inr hq))))).symm)
    fun i hi ↦ by rw [← hag _ (.inl (.inl (in_lt (n := 88) (by omega) (by decide))))]; exact h.fr i (by omega)

theorem slot_not_frame (g : Geo x) (ha : Apart (frame x) 88 (slotAt job) 8) {d : DataMem} (h : Inv x job d) {q : BitVec 64}
    (hq : InRange (slotAt job) 8 q) : ¬ InRange (frame x) 88 q :=
  fun hf ↦ not_in_of_apart ha (frame_nw g) (slot_nw h.slot.2) hf hq

theorem inv_frame8 (g : Geo x) (ha : Apart (frame x) 88 (slotAt job) 8) {d d' : DataMem} (h : Inv x job d)
    (hso : SameOutside d d' (InRange (frame x) 8)) (hk : Kept d d') : Inv x job d' :=
  inv_tr h (fun q _ h8 ↦ hso q h8) (fun q hq ↦ hso q fun h8 ↦ slot_not_frame g ha h hq (in8 h8))
    fun i hi ↦ hk _ (h.fr i (by omega))

theorem inv_ctr (g : Geo x) (hsc : Apart (slotAt job) 8 (ctrAt x) 8) {d d' : DataMem} (h : Inv x job d)
    (hso : SameOutside d d' (InRange (ctrAt x) 8)) (hk : Kept d d') : Inv x job d' :=
  inv_tr h (fun q hq _ ↦ hso q (frame_not_ctr g hq))
    (fun q hq ↦ hso q (not_in_of_apart hsc (slot_nw h.slot.2) (ctr_nw g) hq)) fun i hi ↦ hk _ (h.fr i (by omega))

theorem wordOf_same (g : Geo x) {d d' : DataMem} (hso : SameOutside d d' (InRange (frame x) 8)) :
    wordOf d' (ctrAt x) 8 = wordOf d (ctrAt x) 8 :=
  wordOf_tr fun i hi ↦ hso _ fun h ↦ frame_not_ctr g (in8 h) (in_lt hi (by decide))

/-- **What a claim gives back** from `st` to `st'`: the return, the callee-saved registers, `Kd` as it was, and the
counter no lower. -/
structure Back [Kraken.Labels] (x : MachineData) (job : Job) (st st' : MachineState) : Prop where
  pc : st'.pc = retOf st.data
  rsp : rspOf st'.data = rspOf st.data + 8#64
  saved : ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r
  df : st'.data.df = false
  ag : Ag (Kd x job) (Kd x job) st.data.dmem st'.data.dmem
  ctr : wordOf st.data.dmem (ctrAt x) 8 ≤ wordOf st'.data.dmem (ctrAt x) 8

end

/-- **`drain`'s end**: at the return, RSP 8 above, the callee-saved registers and the direction flag as at the entry,
and `J`. -/
def Done (x : MachineData) (J : DataMem → Prop) (st : MachineState) : Prop :=
  st.pc = retOf x ∧ rspOf st.data = rspOf x + 8#64 ∧ (∀ r, calleeSaved r = true → reg st.data r = reg x r) ∧
    st.data.df = false ∧ J st.data.dmem

/-- **How `drain`'s run ends**: it returns (`Done`), or a claim stops at `stop`. -/
def Ends (x : MachineData) (J : DataMem → Prop) (stop : MachineState → Prop) (st : MachineState) : Prop :=
  Done x J st ∨ stop st

/-- **What `drain`'s proof assumes**: its code placed, the library's places holding none of the program's code, the
geometry, the rely `R` of `drain`'s own steps, and of the claims, from each call on the range from `v` to `w`, a run
within the range's rely `Rc v w` back with `Back` and `J`. `Rc v w` is at least `R`, holds of each memory that `R`
reaches, and is what the other threads keep once the thread has claimed the range (the counter's tiling). `J`
is what the claims need of memory: `R` keeps it, and so do writes to `drain`'s frame and the counter. `F` is what the
thread writes only after `drain` returns (a worker's completion signal): apart from the frame and the counter, and the
claims, by `StepAt`, keep it. A claim may call the C library (`StepAt`'s library steps) at the thread's block `tb`.
A claim may also stop at `stop` (a panic's or an abort's entry), where `drain`'s run ends. The claims' steps read
atomically (`StepA`): in one piece, or only bytes that `Rc v w` keeps; their library calls write only bytes of
`Wc v w`, which the other threads must not read meanwhile (`Atomic`). The counter is aligned (`ctrAl`), so its
accesses read in one piece. -/
structure Hyp [Host] (lib : Int64 → Prop) {G : Type} (Call : LibCalls G)
    (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop) (tb : BitVec 64)
    (F : BitVec 64 → Prop) (k : Nat) (x : MachineData) (job : Job) (T : Nat)
    (R : DataMem → DataMem → Prop) (Rc : Nat → Nat → DataMem → DataMem → Prop) (Wc : Nat → Nat → BitVec 64 → Prop)
    (Rdc : Nat → Nat → BitVec 64 → Prop) (J : DataMem → Prop)
    (stop : MachineState → Prop) (Lg : G → Prop) : Prop where
  hp : NativeRustcX64.Placed ParallelDrain.code k
  hlib : LibOffProg lib
  g : Geo x
  hT : 0 < T
  hT4 : 4 * T < 2 ^ 64
  hroom : job.tasks + 4096 ≤ 2 ^ 64
  ha : Apart (frame x) 88 (slotAt job) 8
  hsc : Apart (slotAt job) 8 (ctrAt x) 8
  hx : Mapped x.dmem (rspOf x) 8
  ctrAl : (ctrAt x).toNat % 8 = 0
  rely : Rely x job R
  fFr : ∀ q, F q → ¬ InRange (frame x) 88 q
  fCtr : ∀ q, F q → ¬ InRange (ctrAt x) 8 q
  jR : ∀ d₁ d₂, R d₁ d₂ → J d₁ → J d₂
  jW : ∀ d e, J d → SameOutside d e (fun q ↦ InRange (frame x) 88 q ∨ InRange (ctrAt x) 8 q) → J e
  rcR : ∀ v w d₁ d₂, Rc v w d₁ d₂ → R d₁ d₂
  rcOf : ∀ v w d₁ d₂, R d₁ d₂ → Rc v w d₂ d₂
  rcTrans : ∀ v w a b c, Rc v w a b → Rc v w b c → Rc v w a c
  claim : ∀ v w r st, Calls k x job T v w r st → Inv x job st.data.dmem → J st.data.dmem →
    Eventually (StepA lib Call Spawn tb (fun q ↦ F q ∨ ¬ Wc v w q) (Wc v w) (Rdc v w) (Rc v w) Lg)
      (fun st' ↦ (Back x job st st' ∧ J st'.data.dmem) ∨ stop st') st
  /-- A claim writes no byte of the counter. -/
  wcCtr : ∀ v w r st, Calls k x job T v w r st → Inv x job st.data.dmem → J st.data.dmem →
    ∀ q, Wc v w q → ¬ InRange (ctrAt x) 8 q
  /-- The library's states in `Lg` own no byte of the counter. -/
  lgCtr : ∀ g, Lg g → ∀ q, InRange (ctrAt x) 8 q → ¬ Call.own g q

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {k : Nat} {x : MachineData} {job : Job} {T : Nat}
  {R : DataMem → DataMem → Prop} {Rc : Nat → Nat → DataMem → DataMem → Prop} {Wc : Nat → Nat → BitVec 64 → Prop}
  {Rdc : Nat → Nat → BitVec 64 → Prop}
  {J : DataMem → Prop} {Lg : G → Prop}
  {stop : MachineState → Prop}

omit [Host] in
theorem acc_post [Host] {Rd Wr : BitVec 64 → Prop} {s : MachineState} {P Q : MachineState → Prop}
    (hP : ∀ st, P st → Q st) (h : Sym.step1Acc Rd Wr Host.exe s P) : Sym.step1Acc Rd Wr Host.exe s Q :=
  Kraken.Effects.AllAcc.post hP h

/-- The counter's accesses, at `j`, read in one piece, the counter's 8 bytes (`one_ctr`). -/
abbrev OneAt (pc0 : Int64) (x : MachineData) : Prop :=
  ∀ m : MachineData, reg m .rbx = reg x .rdi → Mapped m.dmem (ctrAt x) 8 →
    stepS Host.exe ⟨m, pc0⟩ (OneSpan (ctrAt x))

theorem one_at (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {j : Nat}
    (hj : j = 20 ∨ j = 48 ∨ j = 57 ∨ j = 84 ∨ j = 93) : OneAt (Host.addrOf (k + j)) x := fun m hb hmap ↦ by
  have hn : (ctrAt x).toNat + 8 ≤ 2 ^ 64 := ctr_nw hy.g
  have h := one_ctr hy.hp hj (by rw [hb]; exact hn) (by rw [hb]; exact hy.ctrAl) (by rw [hb]; exact hmap)
  rw [hb] at h
  exact h

/-- **A load of the counter** is a step within `R` that writes nothing (`ctr_nowr`), for any `F'`. -/
theorem load_at (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {F' : BitVec 64 → Prop} {g' : Reg64}
    {pc0 pc' : Int64} {lo : Nat} {s : MachineState}
    (hpc : s.pc = pc0) (hl : ¬ lib pc0) (hone : OneAt pc0 x) (hb : reg s.data .rbx = reg x .rdi) (hI : Inv x job s.data.dmem)
    (hJ : J s.data.dmem) (hlo : lo ≤ wordOf s.data.dmem (ctrAt x) 8)
    (hload : ∀ m : MachineData, reg m .rbx = reg x .rdi → Mapped m.dmem (ctrAt x) 8 →
      Sym.step1Acc (fun _ ↦ True) (InRange (ctrAt x) 8) Host.exe ⟨m, pc0⟩ fun st ↦ st.pc = pc' ∧
        st.data.dmem = m.dmem ∧ st.data.df = m.df ∧ ∀ r, r ≠ g' → reg st.data r = reg m r)
    (hro : ∀ m : MachineData, reg m .rbx = reg x .rdi → Mapped m.dmem (ctrAt x) 8 →
      Sym.step1Acc (fun _ ↦ True) (fun _ ↦ False) Host.exe ⟨m, pc0⟩ fun _ ↦ True) :
    StepA lib Call Spawn tb F' (fun _ ↦ False) (DRd x job) R Lg s fun st ↦ st.pc = pc' ∧ st.data.df = s.data.df ∧ (∀ r, r ≠ g' → reg st.data r = reg s.data r) ∧
      Inv x job st.data.dmem ∧ J st.data.dmem ∧ lo ≤ wordOf st.data.dmem (ctrAt x) 8 := by
  obtain ⟨sd, spc⟩ := s
  simp only at hpc
  subst hpc
  refine ctr_at_ro hy.rely hl (fun d hd ↦ Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun _ h ↦ h.2)
    (acc_post (fun st ⟨⟨h1, h2, h3, h4⟩, _⟩ ↦ ?_)
      (allAcc_and (hload _ hb (hy.rely.ctr _ _ hd).1) (hro _ hb (hy.rely.ctr _ _ hd).1))))
    fun d hd ↦ one_reads hl (hone _ hb (hy.rely.ctr _ _ hd).1)
  have h2' : st.data.dmem = d := h2
  refine ⟨?_, h2', (hy.rely.ctr _ _ hd).1⟩
  rw [h2']
  exact ⟨h1, h3, h4, inv_ag hI (hy.rely.ag _ _ hd), hy.jR _ _ hd hJ, Nat.le_trans hlo (hy.rely.ctr _ _ hd).2⟩

/-- **A `lock xadd` of the counter** is a step within `R`: RSI gets the counter's word, which is at least `lo`. It
writes only the counter, so any `F'` apart from it. -/
theorem xadd_at (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {F' : BitVec 64 → Prop}
    (hF' : ∀ q, F' q → ¬ InRange (ctrAt x) 8 q) {pc0 pc' : Int64} {lo : Nat} {s : MachineState}
    (hpc : s.pc = pc0) (hl : ¬ lib pc0) (hone : OneAt pc0 x) (hb : reg s.data .rbx = reg x .rdi) (hI : Inv x job s.data.dmem)
    (hJ : J s.data.dmem) (hlo : lo ≤ wordOf s.data.dmem (ctrAt x) 8)
    (hx : ∀ m : MachineData, reg m .rbx = reg x .rdi → Mapped m.dmem (ctrAt x) 8 →
      Sym.step1Acc (fun _ ↦ True) (InRange (ctrAt x) 8) Host.exe ⟨m, pc0⟩ fun st ↦ st.pc = pc' ∧ st.data.df = m.df ∧
        reg st.data .rsi = BitVec.ofNat 64 (wordOf m.dmem (ctrAt x) 8) ∧
        (∀ r, r ≠ .rsi → reg st.data r = reg m r) ∧
        SameOutside m.dmem st.data.dmem (InRange (ctrAt x) 8) ∧ Kept m.dmem st.data.dmem ∧
        WordAt st.data.dmem (ctrAt x) 8 ((wordOf m.dmem (ctrAt x) 8 + (reg m .rsi).toNat) % 2 ^ 64)) :
    StepA lib Call Spawn tb F' (fun _ ↦ False) (DRd x job) R Lg s fun st ↦ st.pc = pc' ∧ st.data.df = s.data.df ∧ lo ≤ (reg st.data .rsi).toNat ∧
      (∀ r, r ≠ .rsi → reg st.data r = reg s.data r) ∧
      WordAt st.data.dmem (ctrAt x) 8 (((reg st.data .rsi).toNat + (reg s.data .rsi).toNat) % 2 ^ 64) ∧
      Inv x job st.data.dmem ∧ J st.data.dmem := by
  obtain ⟨sd, spc⟩ := s
  simp only at hpc
  subst hpc
  refine ctr_at hy.rely hF' hl (fun d hd ↦ acc_post (fun st ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ?_)
    (hx _ hb (hy.rely.ctr _ _ hd).1)) fun d hd ↦ one_reads hl (hone _ hb (hy.rely.ctr _ _ hd).1)
  have h3' : (reg st.data .rsi).toNat = wordOf d (ctrAt x) 8 := by
    rw [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf8_lt _ _)]
  refine ⟨⟨h1, h2, ?_, h4, ?_, inv_ctr hy.g hy.hsc (inv_ag hI (hy.rely.ag _ _ hd)) h5 h6,
    hy.jW _ _ (hy.jR _ _ hd hJ) fun q hq ↦ h5 q fun h ↦ hq (.inr h)⟩, h5, h7.1⟩
  · rw [h3']; exact Nat.le_trans hlo (hy.rely.ctr _ _ hd).2
  · rw [h3']; exact h7

/-- The epilogue. -/
theorem leave (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {F' : BitVec 64 → Prop}
    (hF' : ∀ q, F' q → ¬ InRange (frame x) 88 q) {u : MachineState} (hpc : u.pc = Host.addrOf (k + 96))
    (hO : Out x u.data) (hI : Inv x job u.data.dmem) (hJ : J u.data.dmem) :
    Eventually (StepA lib Call Spawn tb F' (fun _ ↦ False) (DRd x job) R Lg) (Ends x J stop) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h4, h5⟩ ↦ .inl ⟨h1, h2, h3, h4, by rw [h5]; exact hJ⟩)
    (seg hy.hlib hy.rely hF' (leave_run hy.hp hy.g hy.hx hI.fr hO hpc))

/-- After a claim and the counter's load: `drain`'s registers. -/
theorem at_back {st s1 s2 : MachineState} {v w r : Nat} {g' : Reg64} (hg : calleeSaved g' = false) (hgs : g' ≠ .rsp)
    (hC : Calls k x job T v w r st) (hB : Back x job st s1)
    (hr2 : ∀ q, q ≠ g' → reg s2.data q = reg s1.data q) (hdf2 : s2.data.df = s1.data.df) (hI2 : Inv x job s2.data.dmem) :
    At x job T s2.data ∧ reg s2.data .r13 = job.entry.toBitVec ∧ reg s2.data .rbp = reg st.data .rbp := by
  have sv : ∀ q, calleeSaved q = true → reg s2.data q = reg st.data q := fun q hq ↦
    (hr2 q fun e ↦ by rw [e, hg] at hq; cases hq).trans (hB.saved q hq)
  refine ⟨⟨?_, (sv .rbx rfl).trans hC.rbx, by rw [sv .r12 rfl]; exact hC.r12, (sv .r14 rfl).trans hC.r14,
    by rw [sv .r15 rfl]; exact hC.r15, hdf2.trans hB.df, hI2.saves⟩, (sv .r13 rfl).trans hC.r13, sv .rbp rfl⟩
  have h1 : rspOf s2.data = rspOf s1.data := hr2 .rsp fun e ↦ hgs e.symm
  rw [h1, hB.rsp, hC.rsp]
  bv_omega

/-- **An access of the counter writes only its word** (`ctr_wr`). -/
theorem wctr (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {j : Nat} {S' : SState}
    (hj : oneStep ParallelDrain.code j tCtr S' = true) {m : MachineData} (hb : reg m .rbx = reg x .rdi)
    (hmap : Mapped m.dmem (ctrAt x) 8) {P : MachineState → Prop}
    (h : Sym.step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + j)⟩ P) :
    Sym.step1Acc (fun _ ↦ True) (InRange (ctrAt x) 8) Host.exe ⟨m, Host.addrOf (k + j)⟩ P :=
  Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun _ h ↦ h.2) (Kraken.Effects.AllAcc.post (fun _ h ↦ h.1)
    (allAcc_and h (ctr_wr hy.hp hj hb hy.g.pool hmap)))

/-- A step within `R` reaches any weaker post. -/
theorem stepAt_mono {s : MachineState} {P Q : MachineState → Prop} (hPQ : ∀ st, P st → Q st)
    (h : StepAt lib Call Spawn tb F R Lg s P) : StepAt lib Call Spawn tb F R Lg s Q := by
  have hE : ∀ st, Lift.EndIn R P st → Lift.EndIn R Q st := fun _ ⟨m₁, hP, h2, h3⟩ ↦ ⟨m₁, hPQ _ hP, h2, h3⟩
  rcases h with ⟨hl, h⟩ | ⟨hl, hs, h⟩
  · exact .inl ⟨hl, fun d hd ↦ stepS.mono (fun _ _ _ ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨hE _ h1, h2⟩, h3⟩) (h d hd)⟩
  · exact .inr ⟨hl, hs, fun g d hg hd ↦ ⟨(h g d hg hd).1, (h g d hg hd).2.1, (h g d hg hd).2.2.1,
      (h g d hg hd).2.2.2.1, (h g d hg hd).2.2.2.2.1, (h g d hg hd).2.2.2.2.2.1, fun Q' hQ' ↦
        (h g d hg hd).2.2.2.2.2.2 Q' fun g' st h0 h1 h2 ↦ hQ' g' st h0 (hE st h1) h2⟩⟩

/-- A step within `R` that reads atomically reaches any weaker post. -/
theorem stepA_mono {W : BitVec 64 → Prop} {s : MachineState} {P Q : MachineState → Prop} (hPQ : ∀ st, P st → Q st)
    {Rd : BitVec 64 → Prop} (h : StepA lib Call Spawn tb F W Rd R Lg s P) : StepA lib Call Spawn tb F W Rd R Lg s Q :=
  ⟨stepAt_mono hPQ h.1, h.2⟩

/-- A step that keeps a larger set keeps a smaller one. -/
theorem stepAt_anti {F₁ F₂ : BitVec 64 → Prop} (hF : ∀ q, F₁ q → F₂ q) {s : MachineState}
    {P : MachineState → Prop} (h : StepAt lib Call Spawn tb F₂ R Lg s P) : StepAt lib Call Spawn tb F₁ R Lg s P := by
  rcases h with ⟨hl, h⟩ | ⟨hl, hs, h⟩
  · exact .inl ⟨hl, fun d hd ↦ stepS.mono (fun _ _ _ ⟨⟨h1, h2, h3⟩, h4⟩ ↦
      ⟨⟨h1, fun q hq ↦ h2 q (hF q hq), fun sp hsp a ha hq ↦ h3 sp hsp a ha (hF a hq)⟩, h4⟩) (h d hd)⟩
  · exact .inr ⟨hl, hs, fun g d hg hd ↦ ⟨(h g d hg hd).1, fun q hq hq' ↦ (h g d hg hd).2.1 q hq (hF q hq'),
      (h g d hg hd).2.2.1, (h g d hg hd).2.2.2.1, (h g d hg hd).2.2.2.2.1, (h g d hg hd).2.2.2.2.2.1,
        fun Q hQ ↦ (h g d hg hd).2.2.2.2.2.2 Q fun g' st h0 h1 h2 ↦
          hQ g' st (fun q hq ↦ h0 q (hF q hq)) h1 fun q hq ↦ h2 q ⟨hF q hq.1, hq.2⟩⟩⟩

/-- A step that keeps a larger set keeps a smaller one, reading as it did. -/
theorem stepA_anti {F₁ F₂ W : BitVec 64 → Prop} (hF : ∀ q, F₁ q → F₂ q) {s : MachineState}
    {P : MachineState → Prop} {Rd : BitVec 64 → Prop} (h : StepA lib Call Spawn tb F₂ W Rd R Lg s P) :
    StepA lib Call Spawn tb F₁ W Rd R Lg s P :=
  ⟨stepAt_anti hF h.1, h.2⟩

/-! ## `drain` cut at its `lock xadd`s and its calls -/

/-- **Before a `lock xadd` of the counter**: at 48, the first, with the vtable in R13 and the batch in RDX too, or at
84, a later one, with the trampoline in R13, RBP `1` and the batch in RAX too; `drain`'s registers, the batch in RSI,
`Inv` and `J` of memory, and the counter at least `lo`. -/
def PreX (k : Nat) (x : MachineData) (job : Job) (T : Nat) (J : DataMem → Prop) (lo : Nat) (u : MachineState) : Prop :=
  At x job T u.data ∧ Batch (reg u.data .rsi) ∧ Inv x job u.data.dmem ∧ J u.data.dmem ∧
    lo ≤ wordOf u.data.dmem (ctrAt x) 8 ∧
    ((u.pc = Host.addrOf (k + 48) ∧ reg u.data .r13 = job.vtable ∧ reg u.data .rdx = reg u.data .rsi) ∨
      (u.pc = Host.addrOf (k + 84) ∧ reg u.data .r13 = job.entry.toBitVec ∧ reg u.data .rbp = 1 ∧
        reg u.data .rax = reg u.data .rsi))

/-- **At a call of the trampoline** on the tasks from `v`, at least `lo`, to `w`, at most `v + b`: returning to 57, or
to 93 with RBP `1`, `Inv` and `J` of memory, the counter at least `w`. -/
def Mid (k : Nat) (x : MachineData) (job : Job) (T : Nat) (J : DataMem → Prop) (lo v b : Nat) (st : MachineState) :
    Prop :=
  lo ≤ v ∧ ∃ w r, Calls k x job T v w r st ∧ (r = 57 ∨ r = 93 ∧ reg st.data .rbp = 1) ∧ Inv x job st.data.dmem ∧
    J st.data.dmem ∧ w ≤ wordOf st.data.dmem (ctrAt x) 8 ∧ w ≤ v + b

/-- **From its entry, `drain` reaches its first `lock xadd`** within `R`, or its end, writing only its frame. -/
theorem to_first (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {F' : BitVec 64 → Prop}
    (hF' : ∀ q, F' q → ¬ InRange (frame x) 88 q) (hf : Mapped x.dmem (frame x) 88)
    (htop : TopologyAt T x.dmem) (hjob : JobAt (reg x .rdi) job x.dmem) (hdf : x.df = false)
    (htn : NoWrap (addrOf topologyLabel) topoBytes) (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem job.vtable vtableCall job.entry) (hJ : J x.dmem) :
    Eventually (StepA lib Call Spawn tb F' (fun _ ↦ False) (DRd x job) R Lg) (fun s ↦ Ends x J stop s ∨ PreX k x job T J 0 s)
      ⟨x, Kraken.label! drainLabel⟩ := by
  refine eventually_trans _ _ _ _ (seg hy.hlib hy.rely hF' (head_run hy.hp hy.g hf htop hjob hdf hy.hT4 htn hta)) ?_
  rintro s0 ⟨hpc0, hH, hso0, hk0⟩
  have hslnw := slot_nw hsl.2
  have hI0 : Inv x job s0.data.dmem := ⟨hH.saves, fun i hi ↦ hk0 _ (hf i hi),
    wordAt_tr hsl.1 fun i hi ↦ hso0 _ fun h ↦ not_in_of_apart hy.ha (frame_nw hy.g) hslnw (in80 h) (in_lt hi (by decide)),
    hsl.2⟩
  have hJ0 : J s0.data.dmem := hy.jW _ _ hJ fun q hq ↦ hso0 q fun h ↦ hq (.inl (in80 h))
  refine .step _ _ (load_at (lo := 0) hy hpc0 (not_lib hy.hlib hy.hp ok20) (one_at hy (by decide)) hH.rbx hI0 hJ0 (Nat.zero_le _)
    (fun m hb hmap ↦ wctr hy ok20 hb hmap
      (acc_post (fun _ ⟨a, b, c, _, e⟩ ↦ ⟨a, b, c, e⟩) (load20 hy.hp hb hy.g.pool hmap)))
    fun m hb hmap ↦ ctr_nowr hy.hp ok20R hb hy.g.pool hmap) ?_
  rintro s1 ⟨hpc1, hdf1, hr1, hI1, hJ1, -⟩
  have hH1 : Hd x job T s1.data := by
    have h1 : rspOf s1.data = rspOf s0.data := hr1 .rsp (by decide)
    exact ⟨h1.trans hH.rsp, (hr1 .rbx (by decide)).trans hH.rbx,
      by rw [hr1 .rax (by decide), hr1 .r12 (by decide)]; exact hH.t4, (hr1 .r13 (by decide)).trans hH.r13,
      (hr1 .r14 (by decide)).trans hH.r14, by rw [hr1 .r15 (by decide)]; exact hH.r15, hdf1.trans hH.df, hI1.saves⟩
  refine eventually_trans _ _ _ _ (seg hy.hlib hy.rely hF' (load_run hy.hp hy.g hy.hT hy.hT4 hI1.fr hH1 (by rw [hpc1]))) ?_
  rintro s2 ⟨hm2, ⟨hpc2, hO⟩ | ⟨hpc2, hA2, h132, hq2⟩⟩
  · exact (leave hy hF' hpc2 hO (by rw [hm2]; exact hI1) (by rw [hm2]; exact hJ1)).monoR fun _ h ↦ .inl h
  have hI2 : Inv x job s2.data.dmem := by rw [hm2]; exact hI1
  refine eventually_trans _ _ _ _ (seg hy.hlib hy.rely hF' (first_run hy.hp hy.g hI2.fr hA2 hq2 hpc2)) ?_
  rintro s3 ⟨hpc3, hm3, hA3, h133, hdx3, hb3⟩
  have hI3 : Inv x job s3.data.dmem := by rw [hm3]; exact hI2
  have hJ3 : J s3.data.dmem := by rw [hm3, hm2]; exact hJ1
  exact .done _ (.inr ⟨hA3, hb3, hI3, hJ3, Nat.zero_le _, .inl ⟨hpc3, h133.trans h132, hdx3⟩⟩)

/-- **A `lock xadd`, and `drain` up to its next call**: the step within `R` (writing only the counter, so keeping
any `Fx` apart from it), RSI getting the counter's word `v`, at least `lo`; from there `drain` reaches its end, or a
call on the tasks from `v` to at most `v + b`, `b` the batch, writing only its frame (keeping any `Fs` apart from
it). -/
theorem xstep (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {Fx Fs : BitVec 64 → Prop}
    (hFx : ∀ q, Fx q → ¬ InRange (ctrAt x) 8 q) (hFs : ∀ q, Fs q → ¬ InRange (frame x) 88 q) {lo : Nat}
    {u : MachineState} (h : PreX k x job T J lo u) :
    StepA lib Call Spawn tb Fx (fun _ ↦ False) (DRd x job) R Lg u fun st ↦ lo ≤ (reg st.data .rsi).toNat ∧
      Eventually (StepA lib Call Spawn tb Fs (fun _ ↦ False) (DRd x job) R Lg)
        (fun s ↦ Ends x J stop s ∨ Mid k x job T J lo (reg st.data .rsi).toNat (reg u.data .rsi).toNat s) st := by
  obtain ⟨hA, hb, hI, hJ, hlo, ⟨hpc, h13, hdx⟩ | ⟨hpc, h13, hbp, hax⟩⟩ := h
  · refine stepA_mono (fun st ⟨hpc4, hdf4, hlo4, hr4, hw4, hI4, hJ4⟩ ↦ ⟨hlo4, ?_⟩) (xadd_at (lo := lo) hy hFx hpc
      (not_lib hy.hlib hy.hp ok48) (one_at hy (by decide)) hA.rbx hI hJ hlo fun m hb hmap ↦
        wctr hy ok48 hb hmap (xadd48 hy.hp hb hy.g.pool hmap))
    have hA4 : At x job T st.data := by
      have h1 : rspOf st.data = rspOf u.data := hr4 .rsp (by decide)
      exact ⟨h1.trans hA.rsp, (hr4 .rbx (by decide)).trans hA.rbx, by rw [hr4 .r12 (by decide)]; exact hA.r12,
        (hr4 .r14 (by decide)).trans hA.r14, by rw [hr4 .r15 (by decide)]; exact hA.r15, hdf4.trans hA.df,
        hI4.saves⟩
    have hdx4 : reg st.data .rdx = reg u.data .rsi := (hr4 .rdx (by decide)).trans hdx
    refine eventually_trans _ _ _ _ (seg hy.hlib hy.rely hFs (claim_run hy.hp hy.g hy.hroom hI4.fr hA4
      (by rw [hr4 .r13 (by decide), h13]) (by rw [hdx4]; exact hb) hI4.slot hy.ha (by rw [hpc4]))) ?_
    rintro s5 (⟨hpc5, -, hm5, hO⟩ | ⟨hC, hle5, hso5, hk5⟩)
    · exact (leave hy hFs hpc5 hO (by rw [hm5]; exact hI4) (by rw [hm5]; exact hJ4)).monoR fun _ h ↦ .inl h
    rw [hdx4] at hle5
    refine .done _ (.inr ⟨hlo4, _, 57, hC, .inl rfl, inv_frame8 hy.g hy.ha hI4 hso5 hk5,
      hy.jW _ _ hJ4 fun q hq ↦ hso5 q fun h ↦ hq (.inl (in8 h)), ?_, hle5⟩)
    rw [wordOf_same hy.g hso5, hw4.2]
    have := hC.lt; have := hC.le; have := hy.hroom; have := hb.2
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · refine stepA_mono (fun st ⟨hpc3, hdf3, hlo3, hr3, hw3, hI3, hJ3⟩ ↦ ⟨hlo3, ?_⟩) (xadd_at (lo := lo) hy hFx hpc
      (not_lib hy.hlib hy.hp ok84) (one_at hy (by decide)) hA.rbx hI hJ hlo fun m hb hmap ↦
        wctr hy ok84 hb hmap (xadd84 hy.hp hb hy.g.pool hmap))
    have hA3 : At x job T st.data := by
      have h1 : rspOf st.data = rspOf u.data := hr3 .rsp (by decide)
      exact ⟨h1.trans hA.rsp, (hr3 .rbx (by decide)).trans hA.rbx, by rw [hr3 .r12 (by decide)]; exact hA.r12,
        (hr3 .r14 (by decide)).trans hA.r14, by rw [hr3 .r15 (by decide)]; exact hA.r15, hdf3.trans hA.df,
        hI3.saves⟩
    have hax3 : reg st.data .rax = reg u.data .rsi := (hr3 .rax (by decide)).trans hax
    refine eventually_trans _ _ _ _ (seg hy.hlib hy.rely hFs (claim2_run hy.hp hy.g hy.hroom hI3.fr hA3
      (by rw [hr3 .r13 (by decide), h13]) (by rw [hr3 .rbp (by decide)]; exact hbp)
      (by rw [hax3]; exact hb) (by rw [hpc3]))) ?_
    rintro s4 (⟨hpc4, -, hm4, hO⟩ | ⟨hC, hbp4, hle4, hso4, hk4⟩)
    · exact (leave hy hFs hpc4 hO (by rw [hm4]; exact hI3) (by rw [hm4]; exact hJ3)).monoR fun _ h ↦ .inl h
    rw [hax3] at hle4
    refine .done _ (.inr ⟨hlo3, _, 93, hC, .inr ⟨rfl, hbp4⟩, inv_frame8 hy.g hy.ha hI3 hso4 hk4,
      hy.jW _ _ hJ3 fun q hq ↦ hso4 q fun h ↦ hq (.inl (in8 h)), ?_, hle4⟩)
    rw [wordOf_same hy.g hso4, hw3.2]
    have := hC.lt; have := hC.le; have := hy.hroom; have := hb.2
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- **From the load after a call** (58, or 94 with RBP `1`): the epilogue, or the next `lock xadd`, with the
counter at least `lo`. -/
theorem after (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {F' : BitVec 64 → Prop}
    (hF' : ∀ q, F' q → ¬ InRange (frame x) 88 q) {lo : Nat} {u : MachineState}
    (hpc : u.pc = Host.addrOf (k + 58) ∨ u.pc = Host.addrOf (k + 94) ∧ reg u.data .rbp = 1)
    (hA : At x job T u.data) (h13 : reg u.data .r13 = job.entry.toBitVec) (hI : Inv x job u.data.dmem)
    (hJ : J u.data.dmem) (hlo : lo ≤ wordOf u.data.dmem (ctrAt x) 8) :
    Eventually (StepA lib Call Spawn tb F' (fun _ ↦ False) (DRd x job) R Lg) (fun s ↦ Ends x J stop s ∨ PreX k x job T J lo s) u := by
  refine eventually_trans _ _ _ _ (seg hy.hlib hy.rely hF' (back_run hy.hp hy.g hy.hT hI.fr hA hpc)) ?_
  rintro u1 ⟨hm1, ⟨hpc1, hO⟩ | ⟨hpc1, hA1, h131, hbp1, hq1⟩⟩
  · exact (leave hy hF' hpc1 hO (by rw [hm1]; exact hI) (by rw [hm1]; exact hJ)).monoR fun _ h ↦ .inl h
  have hI1 : Inv x job u1.data.dmem := by rw [hm1]; exact hI
  refine eventually_trans _ _ _ _ (seg hy.hlib hy.rely hF' (next_run hy.hp hy.g hI1.fr hA1 hq1 hbp1 hpc1)) ?_
  rintro u2 ⟨hpc2, hm2, hA2, h132, hbp2, hax2, hb2⟩
  have hm : u2.data.dmem = u.data.dmem := hm2.trans hm1
  exact .done _ (.inr ⟨hA2, hb2, by rw [hm]; exact hI, by rw [hm]; exact hJ, by rw [hm]; exact hlo,
    .inr ⟨hpc2, by rw [h132, h131, h13], hbp2, hax2⟩⟩)

/-- **After a claim on the tasks from `v` to `w`**: the epilogue, or the next `lock xadd`, with the counter at least
`w`. -/
theorem to_next (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {F' : BitVec 64 → Prop}
    (hF' : ∀ q, F' q → ¬ InRange (frame x) 88 q) {v w r : Nat} {st s1 : MachineState}
    (hC : Calls k x job T v w r st) (hr : r = 57 ∨ r = 93 ∧ reg st.data .rbp = 1) (hI : Inv x job st.data.dmem)
    (hw : w ≤ wordOf st.data.dmem (ctrAt x) 8) (hB : Back x job st s1) (hJ1 : J s1.data.dmem) :
    Eventually (StepA lib Call Spawn tb F' (fun _ ↦ False) (DRd x job) R Lg) (fun s ↦ Ends x J stop s ∨ PreX k x job T J w s) s1 := by
  have hpc1 : s1.pc = Host.addrOf (k + r) := hB.pc.trans hC.ret
  have hI1 : Inv x job s1.data.dmem := inv_ag hI hB.ag
  have hlo1 : w ≤ wordOf s1.data.dmem (ctrAt x) 8 := Nat.le_trans hw hB.ctr
  have hrbx1 : reg s1.data .rbx = reg x .rdi := (hB.saved .rbx rfl).trans hC.rbx
  rcases hr with rfl | ⟨rfl, hbp⟩
  · refine .step _ _ (load_at hy hpc1 (not_lib hy.hlib hy.hp ok57) (one_at hy (by decide)) hrbx1 hI1 hJ1 hlo1
      (fun m hb hmap ↦ wctr hy ok57 hb
        hmap (acc_post (fun _ ⟨a, b, c, _, e⟩ ↦ ⟨a, b, c, e⟩) (load57 hy.hp hb hy.g.pool hmap)))
      fun m hb hmap ↦ ctr_nowr hy.hp ok57R hb hy.g.pool hmap) ?_
    rintro s2 ⟨hpc2, hdf2, hr2, hI2, hJ2, hlo2⟩
    obtain ⟨hA2, h132, -⟩ := at_back rfl (by decide) hC hB hr2 hdf2 hI2
    exact after hy hF' (.inl hpc2) hA2 h132 hI2 hJ2 hlo2
  · refine .step _ _ (load_at hy hpc1 (not_lib hy.hlib hy.hp ok93) (one_at hy (by decide)) hrbx1 hI1 hJ1 hlo1
      (fun m hb hmap ↦ wctr hy ok93 hb
        hmap (acc_post (fun _ ⟨a, b, c, _, e⟩ ↦ ⟨a, b, c, e⟩) (load93 hy.hp hb hy.g.pool hmap)))
      fun m hb hmap ↦ ctr_nowr hy.hp ok93R hb hy.g.pool hmap) ?_
    rintro s2 ⟨hpc2, hdf2, hr2, hI2, hJ2, hlo2⟩
    obtain ⟨hA2, h132, hbp2⟩ := at_back rfl (by decide) hC hB hr2 hdf2 hI2
    exact after hy hF' (.inr ⟨hpc2, hbp2.trans hbp⟩) hA2 h132 hI2 hJ2 hlo2

end

/-! ## The counter's `lock xadd`s in the run, and the tiling -/

/-- A `lock`-prefixed instruction of `drain` drains the store buffer. -/
theorem flush_lock [Host] {k j : Nat} (hp : NativeRustcX64.Placed ParallelDrain.code k) {as ow op e}
    (hj : ParallelDrain.code[j]? = some (.instr (.regular as ow (.lock op e)))) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + j)) : FlushAt Host.exe st := by
  have hk := Cfg.placed_infix hp hj
  refine ⟨k + j, .regular as ow (.lock op e), Host.layout.size (k + j), by rw [Host.exe_getElem?, hk.cons.1]; rfl,
    ?_, hpc.symm, .inl ⟨_, _, rfl, rfl⟩⟩
  unfold Kraken.Layout.size
  rw [hk.cons.1]
  exact Host.layout.instrSize_pos _

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop} {tb : BitVec 64}
  {F : BitVec 64 → Prop} {k : Nat} {x : MachineData} {job : Job} {T : Nat}
  {R : DataMem → DataMem → Prop} {Rc : Nat → Nat → DataMem → DataMem → Prop} {Wc : Nat → Nat → BitVec 64 → Prop}
  {Rdc : Nat → Nat → BitVec 64 → Prop}
  {J : DataMem → Prop} {Lg : G → Prop}
  {stop Stp : MachineState → Prop}

/-- **A draining step finds its thread's buffer empty and leaves it so.** -/
theorem step_drains (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {i : Nat} {S S' : Sys MachineState DataMem Ent G} {t : Thr MachineState} (h : Step (arch lib Call Spawn) i S S')
    (ht : S.thr i = some t) (hr : t.mode = .run) (hl : ¬ lib t.st.pc) (hfl : FlushAt Host.exe t.st) :
    S.buf i = [] ∧ S'.buf i = [] := by
  have hns : t.st.pc ≠ Kraken.label! "syscall" := fun e ↦ hl (e ▸ hsys)
  have hwk : (arch lib Call Spawn).wake t.st = none := by simp [arch, hns]
  have hwt : (arch lib Call Spawn).wait t.st = none := by simp [arch, hns]
  cases h with
  | exec ht' _ _ _ _ hnd _ _ => rw [ht] at ht'; cases ht'; exact absurd (.inl hfl) hnd
  | execD _ _ _ _ hb _ _ _ => exact ⟨hb, by simp [Sys.set]⟩
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; rw [hwt] at hw; cases hw
  | wake _ _ ht' _ _ hk => rw [ht] at ht'; cases ht'; rw [hwk] at hk; cases hk
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hsp' => rw [ht] at ht'; cases ht'; exact absurd (hsp _ _ _ _ _ _ hsp'.1) hl

/-- **A `lock xadd` of the counter in the run** (48 or 84): it reads the counter's word in memory, which RSI gets,
and leaves it RSI's old value more. -/
theorem xadd_mem (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {i : Nat} {S S' : Sys MachineState DataMem Ent G}
    {t : Thr MachineState} (h : Step (arch lib Call Spawn) i S S') (ht : S.thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + 48) ∨ t.st.pc = Host.addrOf (k + 84)) (hb : reg t.st.data .rbx = reg x .rdi)
    (hmap : Mapped (S.view (arch lib Call Spawn) i) (ctrAt x) 8) :
    ∃ t', S'.thr i = some t' ∧ (reg t'.st.data .rsi).toNat = wordOf S.mem (ctrAt x) 8 ∧
      WordAt S'.mem (ctrAt x) 8 ((wordOf S.mem (ctrAt x) 8 + (reg t.st.data .rsi).toNat) % 2 ^ 64) ∧
      S.buf i = [] ∧ S'.buf i = [] := by
  have hl : ¬ lib t.st.pc := by
    rcases hpc with e | e <;> rw [e]
    · exact not_lib hy.hlib hy.hp ok48
    · exact not_lib hy.hlib hy.hp ok84
  have hfl : FlushAt Host.exe t.st := hpc.elim (flush_lock (j := 48) hy.hp rfl) (flush_lock (j := 84) hy.hp rfl)
  obtain ⟨hb0, hb1⟩ := step_drains hsys hsp h ht hr hl hfl
  have hv0 : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, Arch.view, hb0]
  have hv1 : S'.view (arch lib Call Spawn) i = S'.mem := by simp [Sys.view, Arch.view, hb1]
  rw [hv0] at hmap
  let P : MachineState → Prop := fun st ↦ reg st.data .rsi = BitVec.ofNat 64 (wordOf S.mem (ctrAt x) 8) ∧
    WordAt st.data.dmem (ctrAt x) 8 ((wordOf S.mem (ctrAt x) 8 + (reg t.st.data .rsi).toNat) % 2 ^ 64)
  have hs : StepAt lib Call Spawn t.tb (fun _ ↦ False) (· = ·) (fun _ ↦ True) (X64.view t.st S.mem) P := by
    refine stepAt_any hl fun d hd ↦ ?_
    subst hd
    have hacc : Sym.step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe (X64.view (X64.view t.st S.mem) S.mem)
        fun st ↦ P st ∧ SameOutside S.mem st.data.dmem (InRange (ctrAt x) 8) := by
      show Sym.step1Acc _ _ _ ⟨{ t.st.data with dmem := S.mem }, t.st.pc⟩ _
      rcases hpc with e | e <;> rw [e]
      · exact acc_post (fun _ ⟨_, _, a, _, b, _, c⟩ ↦ ⟨⟨a, c⟩, b⟩) (xadd48 hy.hp hb hy.g.pool hmap)
      · exact acc_post (fun _ ⟨_, _, a, _, b, _, c⟩ ↦ ⟨⟨a, c⟩, b⟩) (xadd84 hy.hp hb hy.g.pool hmap)
    exact stepS.mono (fun _ _ _ ⟨⟨hP, hso⟩, _⟩ ↦ ⟨⟨hP, rfl, fun _ h ↦ h.elim, fun _ _ _ _ h ↦ h⟩,
      changed_of _ fun a _ hne ↦ mem_bytesOf (Classical.byContradiction fun hc ↦ hne (hso a hc).symm)⟩)
      (stepS_of_step1Acc hacc)
  have hat : Lift.At (· = ·) t (S.view (arch lib Call Spawn) i) (X64.view t.st S.mem) := by
    rw [hv0]; exact ⟨rfl, rfl⟩
  obtain ⟨-, hmv⟩ := Lift.can_step hsys hsp ht rfl hr hat trivial hs
  obtain ⟨l, hl', -, ⟨m₁, ⟨hrsi, hw⟩, hm₁, heq⟩, -⟩ := hmv S' h trivial
  have hreg : reg l.data .rsi = reg m₁ .rsi := by
    have := congrArg (fun m : MachineData ↦ reg m .rsi) heq
    exact this
  have hrsi' : reg m₁ .rsi = BitVec.ofNat 64 (wordOf S.mem (ctrAt x) 8) := hrsi
  refine ⟨_, hl', ?_, ?_, hb0, hb1⟩
  · show (reg l.data .rsi).toNat = _
    rw [hreg, hrsi', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf8_lt _ _)]
  · have hm₁' : m₁.dmem = S'.view (arch lib Call Spawn) i := hm₁
    rw [← hv1, ← hm₁']
    exact hw

/-- **Thread `i` claims the tasks from `v` to `v + b` at `m`**: it steps at `m`, and the step is a `lock xadd` of the
counter's word at `c` (`xadd_mem`), which holds `v` in memory before and `v + b` after. The step drains: the
thread's buffer is empty before it and after it, so it buffers no entry on the counter. `b` is the batch, from 1 to
4096. -/
structure XaddAt (r : Run (arch lib Call Spawn)) (i m : Nat) (c : BitVec 64) (v b : Nat) : Prop where
  is : Lift.IS r i m
  before : wordOf (r.s m).mem c 8 = v
  after : WordAt (r.s (m + 1)).mem c 8 ((v + b) % 2 ^ 64)
  pre : (r.s m).buf i = []
  post : (r.s (m + 1)).buf i = []
  batch : 1 ≤ b ∧ b ≤ 4096

/-- **A `lock xadd` changes the counter**: no step of thread `i` that keeps the counter's bytes on its view is one. -/
theorem XaddAt.not_quiet {r : Run (arch lib Call Spawn)} {i m : Nat} {c : BitVec 64} {v b : Nat}
    {F : BitVec 64 → Prop} (hx : XaddAt r i m c v b) (hq : Lift.QuietAt r i F m) (hF : ∀ q, InRange c 8 q → F q)
    (hlc : ∀ q, InRange c 8 q → ¬ Call.own (r.s (m + 1)).lib q) : False := by
  have h0 : (r.s m).view (arch lib Call Spawn) i = (r.s m).mem := by simp [Sys.view, Arch.view, hx.pre]
  have h1 : (r.s (m + 1)).view (arch lib Call Spawn) i = (r.s (m + 1)).mem := by
    simp [Sys.view, Arch.view, hx.post]
  have he : wordOf (r.s (m + 1)).mem c 8 = wordOf (r.s m).mem c 8 := wordOf_tr fun j hj ↦ by
    have hin : InRange c 8 (c + BitVec.ofNat 64 j) := by
      unfold InRange
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := c.isLt
      omega
    have := hq.1 _ ⟨hF _ hin, hlc _ hin⟩
    rwa [h0, h1] at this
  have hv := wordOf8_lt (r.s m).mem c
  rw [hx.after.2, hx.before] at he
  have := hx.batch
  omega

/-- **The tiling**: of two claims of the counter, the later starts where the earlier ended or after, while the
counter does not fall between them. -/
theorem XaddAt.tiles {r : Run (arch lib Call Spawn)} {i j m₁ m₂ v₁ b₁ v₂ b₂ : Nat} {c : BitVec 64}
    (h₁ : XaddAt r i m₁ c v₁ b₁) (h₂ : XaddAt r j m₂ c v₂ b₂) (hlt : m₁ < m₂) (hroom : v₁ + b₁ < 2 ^ 64)
    (hmono : ∀ m, m₁ < m → m < m₂ → wordOf (r.s m).mem c 8 ≤ wordOf (r.s (m + 1)).mem c 8) : v₁ + b₁ ≤ v₂ := by
  have key : ∀ e, m₁ + 1 + e ≤ m₂ → v₁ + b₁ ≤ wordOf (r.s (m₁ + 1 + e)).mem c 8 := by
    intro e
    induction e with
    | zero => intro _; rw [Nat.add_zero, h₁.after.2, Nat.mod_eq_of_lt hroom]
    | succ e ih => intro he; exact Nat.le_trans (ih (by omega)) (hmono _ (by omega) (by omega))
  have h := key (m₂ - (m₁ + 1)) (by omega)
  rwa [show m₁ + 1 + (m₂ - (m₁ + 1)) = m₂ by omega, h₂.before] at h

/-- **Two claims of the counter take no task twice.** -/
theorem XaddAt.apart {r : Run (arch lib Call Spawn)} {i j m₁ m₂ v₁ b₁ v₂ b₂ : Nat} {c : BitVec 64}
    (h₁ : XaddAt r i m₁ c v₁ b₁) (h₂ : XaddAt r j m₂ c v₂ b₂) (hlt : m₁ < m₂) (hroom : v₁ + b₁ < 2 ^ 64)
    (hmono : ∀ m, m₁ < m → m < m₂ → wordOf (r.s m).mem c 8 ≤ wordOf (r.s (m + 1)).mem c 8) {t : Nat}
    (ht : v₁ ≤ t ∧ t < v₁ + b₁) : ¬ (v₂ ≤ t ∧ t < v₂ + b₂) := fun h ↦ by
  have := h₁.tiles h₂ hlt hroom hmono
  omega

/-! ## `drain` in a fair run -/

/-- Thread `i` stands at `s` at `m`, within `R`, its steps from `n` having kept `F`. -/
def Pos (r : Run (arch lib Call Spawn)) (i n : Nat) (tb : BitVec 64) (F : BitVec 64 → Prop)
    (R : DataMem → DataMem → Prop) (s : MachineState) (m : Nat) : Prop :=
  n ≤ m ∧ Lift.Quiet r i F n m ∧ ∃ t, (r.s m).thr i = some t ∧ t.tb = tb ∧ t.mode = .run ∧
    Lift.At R t ((r.s m).view (arch lib Call Spawn) i) s

omit [Host] in
theorem quiet_trans [Host] {r : Run (arch lib Call Spawn)} {i a b c : Nat} (h₁ : Lift.Quiet r i F a b)
    (h₂ : Lift.Quiet r i F b c) : Lift.Quiet r i F a c := fun j h1 h2 hj ↦ by
  rcases Nat.lt_or_ge j b with h | h
  · exact h₁ j h1 h hj
  · exact h₂ j h h2 hj

omit [Host] in
theorem quiet_nil [Host] {r : Run (arch lib Call Spawn)} {i a : Nat} : Lift.Quiet r i F a a :=
  fun _ h1 h2 _ ↦ absurd h2 (by omega)

section
variable (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (r : Run (arch lib Call Spawn)) (hfair : r.Fair) (i n : Nat) (hg : ∀ k, Lg (r.s k).lib)

include hsys hsp hg hfair in
/-- A run within `R` is taken in the run. -/
theorem pos_lift (htr : ∀ a b c, R a b → R b c → R a c)
    (hkeep : ∀ m, n ≤ m → ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      R ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    {Q : MachineState → Prop} {s : MachineState} {m : Nat} {Rd : BitVec 64 → Prop}
    (h : Eventually (StepA lib Call Spawn tb F (fun _ ↦ False) Rd R Lg) Q s)
    (hp : Pos r i n tb F R s m) : ∃ m' s', m ≤ m' ∧ Q s' ∧ Pos r i n tb F R s' m' := by
  obtain ⟨hn, hq, t, ht, htb, hr, hat⟩ := hp
  obtain ⟨k, hk, hqk, t', s', ht', htb', hr', hQ, hat'⟩ :=
    run_lift hsys hsp r hfair i htr n hkeep (fun k _ ↦ hg k) (Lift.eventually_rel (fun _ _ h ↦ h.1) h) m t hn hq ht htb hr hat
  exact ⟨k, s', hk, hQ, by omega, hqk, t', ht', htb', hr', hat'⟩

include hsys hsp in
/-- **A `lock xadd`, taken at `m'`**: thread `i` claims the tasks from `v`, at least `lo`, to `v + b` (`XaddAt`), `b`
the batch, and from there `drain` reaches its end or a call on them. -/
theorem xlift_of (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {lo m' : Nat} {u : MachineState}
    (hpre : PreX k x job T J lo u) {t : Thr MachineState} (htb : t.tb = tb) (hr : t.mode = .run) (hnm : n ≤ m')
    (hIS : Lift.IS r i m') (hq' : Lift.Quiet r i F n (m' + 1)) (htm : (r.s m').thr i = some t)
    (hatm : Lift.At R t ((r.s m').view (arch lib Call Spawn) i) u) {l : MachineState} {m₁ : MachineData}
    (hl : (r.s (m' + 1)).thr i = some { t with st := l })
    {Fs : BitVec 64 → Prop} (hev : Eventually (StepA lib Call Spawn tb Fs (fun _ ↦ False) (DRd x job) R Lg)
      (fun s ↦ Ends x J stop s ∨ Mid k x job T J lo (reg m₁ .rsi).toNat (reg u.data .rsi).toNat s) ⟨m₁, l.pc⟩)
    (hR₁ : R m₁.dmem ((r.s (m' + 1)).view (arch lib Call Spawn) i))
    (heq₁ : { l.data with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i } =
      { m₁ with dmem := (r.s (m' + 1)).view (arch lib Call Spawn) i }) :
    ∃ v s', XaddAt r i m' (ctrAt x) v (reg u.data .rsi).toNat ∧ Pos r i n tb F R s' (m' + 1) ∧
      Eventually (StepA lib Call Spawn tb Fs (fun _ ↦ False) (DRd x job) R Lg)
        (fun s ↦ Ends x J stop s ∨ Mid k x job T J lo v (reg u.data .rsi).toNat s) s' := by
  have hpc : t.st.pc = u.pc := congrArg (·.pc) hatm.1
  have hregs : t.st.data.regs = u.data.regs := by
    have := congrArg (fun s : MachineState ↦ s.data.regs) hatm.1
    exact this
  have hreg : ∀ g, reg t.st.data g = reg u.data g := fun g ↦ by
    show t.st.data.regs.get64 g = u.data.regs.get64 g
    rw [hregs]
  have hpcx : t.st.pc = Host.addrOf (k + 48) ∨ t.st.pc = Host.addrOf (k + 84) := by
    rw [hpc]
    rcases hpre.2.2.2.2.2 with ⟨e, -⟩ | ⟨e, -⟩
    · exact .inl e
    · exact .inr e
  obtain ⟨t', ht', hv', hw', hb0, hb1⟩ := xadd_mem hy hsys hsp hIS.2 htm hr hpcx ((hreg .rbx).trans hpre.1.rbx)
    (hy.rely.ctr _ _ hatm.2).1
  obtain rfl : t' = { t with st := l } := Option.some.inj (ht'.symm.trans hl)
  have hrsi : reg l.data .rsi = reg m₁ .rsi := by
    have := congrArg (fun m : MachineData ↦ reg m .rsi) heq₁
    exact this
  rw [hreg .rsi] at hw'
  have hv : (reg m₁ .rsi).toNat = wordOf (r.s m').mem (ctrAt x) 8 := (congrArg BitVec.toNat hrsi).symm.trans hv'
  exact ⟨_, _, ⟨hIS, hv.symm, by rw [hv]; exact hw', hb0, hb1, hpre.2.1⟩,
    ⟨by omega, hq', _, hl, htb, hr, Lift.at_end hR₁ heq₁⟩, hev⟩

include hsys hsp hg hfair in
/-- **A `lock xadd` in the run**: thread `i` claims the tasks from `v`, at least `lo`, to `v + b` (`XaddAt`), `b` the
batch, and from there `drain` reaches its end or a call on them. -/
theorem xlift (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg)
    (hkeep : ∀ m, n ≤ m → ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      R ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    {lo m : Nat} {u : MachineState} (hpre : PreX k x job T J lo u) (hp : Pos r i n tb F R u m) :
    ∃ m' v s', m ≤ m' ∧ XaddAt r i m' (ctrAt x) v (reg u.data .rsi).toNat ∧ Pos r i n tb F R s' (m' + 1) ∧
      Eventually (StepA lib Call Spawn tb F (fun _ ↦ False) (DRd x job) R Lg)
        (fun s ↦ Ends x J stop s ∨ Mid k x job T J lo v (reg u.data .rsi).toNat s) s' := by
  obtain ⟨hn, hq, t, ht, htb, hr, hat⟩ := hp
  obtain ⟨m', hm', hIS, hq', htm, hatm, l, m₁, hl, -, ⟨-, hev⟩, hR₁, heq₁⟩ :=
    Lift.run_step hsys hsp r hfair i hy.rely.trans n hkeep (fun k _ ↦ hg k) (xstep hy hy.fCtr hy.fFr hpre).1 m t hn hq ht htb hr hat
  obtain ⟨v, s', h1, h2, h3⟩ := xlift_of hsys hsp r i n hy hpre htb hr (by omega) hIS hq' htm hatm hl hev hR₁ heq₁
  exact ⟨m', v, s', hm', h1, h2, h3⟩

include hsys hsp hg hfair in
/-- **A claim in the run**: from thread `i`'s call on the tasks from `v` to `w`, after it has claimed them, while the
others keep `Rc v w`, the claim runs, from the call on the thread's view, back or to a stop. -/
theorem claim_lift (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg) {v w r' m₀ : Nat}
    (hkc : ∀ m, m₀ < m → ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      Rc v w ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    {st : MachineState} {m : Nat} (hp : Pos r i n tb F R st m) (hm : m₀ < m) (hC : Calls k x job T v w r' st)
    (hI : Inv x job st.data.dmem) (hJ : J st.data.dmem) (hw : w ≤ wordOf st.data.dmem (ctrAt x) 8) :
    ∃ m' s₀ s1, Calls k x job T v w r' s₀ ∧ reg s₀.data .rbp = reg st.data .rbp ∧ Inv x job s₀.data.dmem ∧
      w ≤ wordOf s₀.data.dmem (ctrAt x) 8 ∧ ((Back x job s₀ s1 ∧ J s1.data.dmem) ∨ stop s1) ∧
      Pos r i n tb F R s1 m' := by
  obtain ⟨hn, hq, t, ht, htb, hr, hv, hR⟩ := hp
  have hag := hy.rely.ag _ _ hR
  have hI0 := inv_ag hI hag
  have hret : retOf (X64.view st ((r.s m).view (arch lib Call Spawn) i)).data = retOf st.data :=
    ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ by
      have hq : InRange (frame x) 88 (rspOf st.data + BitVec.ofNat 64 j) := by
        rw [hC.rsp]; exact in_lt (by omega) (by decide)
      exact (hag _ (.inl (.inl hq))).symm
  have hC0 : Calls k x job T v w r' (X64.view st ((r.s m).view (arch lib Call Spawn) i)) :=
    ⟨hC.pc, hret.trans hC.ret, hC.rsp, hC.rdi, hC.rsi, hC.rdx, hC.rbx, hC.r12, hC.r13, hC.r14, hC.r15, hC.df,
      hI0.saves, hC.lt, hC.le⟩
  have hat0 : Lift.At (Rc v w) t ((r.s m).view (arch lib Call Spawn) i)
      (X64.view st ((r.s m).view (arch lib Call Spawn) i)) := ⟨hv, hy.rcOf _ _ _ _ hR⟩
  obtain ⟨m', hmm', hq', t', s1, ht', htb', hr', hQ, hat'⟩ :=
    run_lift hsys hsp r hfair i (hy.rcTrans v w) m (fun k h1 h2 h3 ↦ hkc k (by omega) h2 (quiet_trans hq h3)) (fun k _ ↦ hg k)
      (Lift.eventually_rel (fun _ _ h ↦ stepAt_anti (fun _ h ↦ .inl h) h.1) (hy.claim v w r' _ hC0 hI0 (hy.jR _ _ hR hJ)))
      m t (Nat.le_refl _)
      quiet_nil ht htb hr hat0
  exact ⟨m', _, s1, hC0, rfl, hI0, Nat.le_trans hw (hy.rely.ctr _ _ hR).2, hQ,
    by omega, quiet_trans hq hq', t', ht', htb', hr', hat'.1, hy.rcR _ _ _ _ hat'.2⟩

/-- **A stop set that reads no memory**: it holds of a state with any memory once it holds of the state, so it
speaks of the place, the registers and the flags only (`view` changes the memory alone). Such a set can be said of a
thread's own state in a run, whose memory field means nothing; a claim's sequential stop set, which may read memory
(as the failed call in the run before it), is weakened to one before the lift (`ends_at_m`'s `hst`). -/
def NoMem (Stp : MachineState → Prop) : Prop := ∀ s m, Stp s → Stp (view s m)

theorem noMem_atStop : NoMem AtStop := fun _ _ h ↦ h

/-- The named aborts read the place and RDI only. -/
theorem noMem_abortStop : NoMem AbortStop := fun _ _ h ↦ h

/-- **The weakening's target lies within the stop entries**: a named abort (`AbortStop`) is a stop entry, so a site
whose claims' stops are weakened to `AbortStop` before the lift (`hst`) gives the pool's invariant, which runs to
the first stop entry (`AtStop`), what it needs. -/
theorem abortStop_atStop {st : MachineState} (h : AbortStop st) : AtStop st := by
  rcases h with ⟨l, hl, h⟩ | ⟨h, -⟩
  · exact ⟨l, (by decide +kernel : ∀ l ∈ abortEntries, l ∈ stopEntries) l hl, h⟩
  · exact ⟨_, by simp [rawVecHandleErrorLabel, stopEntries], h⟩

/-- **Where `drain`'s run ends in the run**: thread `i` at `drain`'s return, with `J` of its view, or in the stop set
`Stp` (one that reads no memory, `NoMem`: the claims' stop set weakened before the lift). -/
def EndsAt (x : MachineData) (J : DataMem → Prop) (Stp : MachineState → Prop) (t : Thr MachineState) (d : DataMem) :
    Prop :=
  (t.st.pc = retOf x ∧ rspOf t.st.data = rspOf x + 8#64 ∧ (∀ g, calleeSaved g = true → reg t.st.data g = reg x g) ∧
    t.st.data.df = false ∧ J d) ∨ Stp t.st

omit [Host] in
/-- **A claim's stop, weakened, is the thread's**: thread `i` standing, within `R`, where the sequential state `s`
stands, in a stop set `stop` that lies within `Stp`, which reads no memory: then `Stp` holds of its own state. -/
theorem stp_of_at {R' : DataMem → DataMem → Prop} {t : Thr MachineState} {d : DataMem} {s : MachineState}
    (hst : ∀ s, stop s → Stp s) (hNM : NoMem Stp) (hat : Lift.At R' t d s) (hs : stop s) : Stp t.st := by
  have h : Stp (view t.st d) := by rw [hat.1]; exact hNM s d (hst s hs)
  exact hNM (view t.st d) t.st.data.dmem h

theorem ends_at_m (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg)
    (hst : ∀ s, stop s → Stp s) (hNM : NoMem Stp)
    {s : MachineState} {m : Nat} (he : Ends x J stop s) (hp : Pos r i n tb F R s m) :
    ∃ t', (r.s m).thr i = some t' ∧ t'.mode = .run ∧ EndsAt x J Stp t' ((r.s m).view (arch lib Call Spawn) i) := by
  obtain ⟨-, -, t', ht', -, hr', hv, hR⟩ := hp
  have hpc : t'.st.pc = s.pc := congrArg (·.pc) hv
  refine ⟨t', ht', hr', ?_⟩
  rcases he with ⟨h1, h2, h3, h4, h5⟩ | hs
  swap
  · exact .inr (stp_of_at hst hNM ⟨hv, hR⟩ hs)
  have hregs : t'.st.data.regs = s.data.regs := by
    have := congrArg (fun x : MachineState ↦ x.data.regs) hv
    exact this
  have hdf' : t'.st.data.df = s.data.df := by
    have := congrArg (fun x : MachineState ↦ x.data.df) hv
    exact this
  refine .inl ⟨hpc.trans h1, ?_, fun g hg ↦ ?_, hdf'.trans h4, hy.jR _ _ hR h5⟩
  · show t'.st.data.regs.get64 .rsp = _
    rw [hregs]; exact h2
  · show t'.st.data.regs.get64 g = _
    rw [hregs]; exact h3 g hg

theorem ends_at (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg)
    (hst : ∀ s, stop s → Stp s) (hNM : NoMem Stp)
    {s : MachineState} {m : Nat} (he : Ends x J stop s) (hp : Pos r i n tb F R s m) :
    ∃ n', n ≤ n' ∧ Lift.Quiet r i F n n' ∧ ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧
      EndsAt x J Stp t' ((r.s n').view (arch lib Call Spawn) i) :=
  ⟨m, hp.1, hp.2.1, ends_at_m r i n hy hst hNM he hp⟩

include hsys hsp hg hfair in
/-- **`drain` in a fair run**: a thread that stands at `drain`'s entry at `n` reaches `drain`'s return, with RSP 8
above, the callee-saved registers and the direction flag as at the entry, and `J` of its view, or, where a claim stops
(`stop`), in `Stp` on its own state (`stop` weakened, before the lift, to a set that reads no memory: `hst`, `hNM`),
in every fair run in which, from `n` on, while its own steps have kept the bytes of `F` (`Quiet`: `F` is what the
thread writes after `drain` returns, as a worker's completion signal), every
move but its own steps keeps `R` on its view, and, once the thread has claimed the tasks from `v` to `v + b` by a
`lock xadd` (`XaddAt`), keeps `Rc v w` for each `w` up to `v + b` (no other thread writes what the claim's code
reads or writes: the counter's tiling, `XaddAt.apart`). -/
theorem drain_ends (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg)
    (hst : ∀ s, stop s → Stp s) (hNM : NoMem Stp)
    (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) job x.dmem) (hdf : x.df = false) (htn : NoWrap (addrOf topologyLabel) topoBytes)
    (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem job.vtable vtableCall job.entry) (hJ : J x.dmem)
    (hkeep : ∀ m, n ≤ m → ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      R ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → ¬ Lift.IS r i m →
      Lift.Quiet r i F n m → Rc v w ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At R t ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    ∃ n', n ≤ n' ∧ Lift.Quiet r i F n n' ∧ ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧
      EndsAt x J Stp t' ((r.s n').view (arch lib Call Spawn) i) := by
  have loop : ∀ N lo (u : MachineState) m, job.tasks - lo < N → PreX k x job T J lo u →
      Pos r i n tb F R u m → ∃ n', n ≤ n' ∧ Lift.Quiet r i F n n' ∧ ∃ t', (r.s n').thr i = some t' ∧
        t'.mode = .run ∧ EndsAt x J Stp t' ((r.s n').view (arch lib Call Spawn) i) := by
    intro N
    induction N with
    | zero => intro _ _ _ h; omega
    | succ N ih =>
      intro lo u m hN hpre hp
      obtain ⟨m1, v, s1, hmm1, hxa, hp1, hev⟩ := xlift hsys hsp r hfair i n hg hy hkeep hpre hp
      obtain ⟨m2, s2, hm2, hQ2, hp2⟩ := pos_lift hsys hsp r hfair i n hg hy.rely.trans hkeep hev hp1
      rcases hQ2 with he | ⟨hlov, w, r', hC, hr', hI, hJ2, hw, hwb⟩
      · exact ends_at r i n hy hst hNM he hp2
      obtain ⟨m3, s₀, s3, hC0, hbp0, hI0, hw0, hres, hp3⟩ := claim_lift hsys hsp r hfair i n hg hy
        (hkeepC m1 v _ w (Nat.le_trans hp.1 hmm1) hxa hwb) hp2 (by omega) hC hI hJ2 hw
      rcases hres with ⟨hB, hJ3⟩ | hs3
      · obtain ⟨m4, s4, -, hQ4, hp4⟩ := pos_lift hsys hsp r hfair i n hg hy.rely.trans hkeep
          (to_next hy hy.fFr hC0 (by rw [hbp0]; exact hr') hI0 hw0 hB hJ3) hp3
        rcases hQ4 with he | hpre'
        · exact ends_at r i n hy hst hNM he hp4
        · exact ih w s4 m4 (by have := hC.lt; have := hC.le; omega) hpre' hp4
      · exact ends_at r i n hy hst hNM (.inr hs3) hp3
  obtain ⟨m1, s1, -, hQ1, hp1⟩ := pos_lift hsys hsp r hfair i n hg hy.rely.trans hkeep
    (to_first hy hy.fFr hf htop hjob hdf htn hta hsl hJ) ⟨Nat.le_refl _, quiet_nil, t, ht, htb, hr, hat⟩
  rcases hQ1 with he | hpre
  · exact ends_at r i n hy hst hNM he hp1
  · exact loop _ 0 s1 m1 (Nat.lt_succ_self _) hpre hp1

/-! ## `drain` up to a moment: the safety form, with `Atomic` -/

/-- **Thread `i` runs `drain` at `M`**: its steps from `n` kept `F` and met `Atomic`'s clauses (windows from `n`),
and it can step once its buffer is empty (the safety clause of `Ends`). -/
def RunsAt (M : Nat) : Prop :=
  Lift.Quiet r i F n M ∧ Lift.AtomOn r i n n M ∧ ∃ t', (r.s M).thr i = some t' ∧ t'.mode = .run ∧
    ((r.s M).buf i = [] → Enabled (arch lib Call Spawn) i (r.s M))

/-- **Thread `i` at `drain` up to `M`**: it runs at `M` (`RunsAt`), or it reached `drain`'s end at some `n'` up to
`M`, its steps up to there having kept `F` and met `Atomic`'s clauses. -/
def SafeAt (x : MachineData) (J : DataMem → Prop) (Stp : MachineState → Prop) (M : Nat) : Prop :=
  RunsAt r i n (F := F) M ∨ ∃ n', n ≤ n' ∧ n' ≤ M ∧ Lift.Quiet r i F n n' ∧ Lift.AtomOn r i n n n' ∧
    ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧ EndsAt x J Stp t' ((r.s n').view (arch lib Call Spawn) i)

/-- Thread `i` stands at `s` at the fresh moment `m` (`Pos`), its steps from `n` having met `Atomic`'s clauses. -/
def PosA (tb : BitVec 64) (F : BitVec 64 → Prop) (R : DataMem → DataMem → Prop) (s : MachineState) (m : Nat) :
    Prop :=
  Pos r i n tb F R s m ∧ Lift.Fresh r i n m ∧ Lift.AtomOn r i n n m

include hsys hsp in
/-- Standing at a step within a rely, the thread can step once its buffer is empty (the library's state at `M` in
`Lg`). -/
theorem runs_of {W Rd' : BitVec 64 → Prop} {R' : DataMem → DataMem → Prop} {s : MachineState}
    {mid : MachineState → Prop} {M : Nat} {t : Thr MachineState} (hq : Lift.Quiet r i F n M)
    (ha : Lift.AtomOn r i n n M) (ht : (r.s M).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At R' t ((r.s M).view (arch lib Call Spawn) i) s) (hs : StepA lib Call Spawn tb F W Rd' R' Lg s mid)
    (hgM : Lg (r.s M).lib) : RunsAt r i n (F := F) M :=
  ⟨hq, ha, t, ht, hr, fun hb ↦ (Lift.can_step hsys hsp ht htb hr hat hgM hs.1).1 (.inl hb)⟩

include hsys hsp in
/-- **A run of `drain`'s own within `R`, up to `M`**: it runs at `M`, or reached the run's end at a fresh moment up
to `M`. The library's states in `Lg` up to `M` only (`hg`). -/
theorem pos_upto (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} (hg : ∀ k, k ≤ M → Lg (r.s k).lib)
    (hkeep : Lift.KeepOn r i F R n n M)
    {Q : MachineState → Prop} {s : MachineState} {m : Nat} {Rd : BitVec 64 → Prop}
    (h : Eventually (StepA lib Call Spawn tb F (fun _ ↦ False) Rd R Lg) Q s) (hp : PosA r i n tb F R s m) (hmM : m ≤ M) :
    RunsAt r i n (F := F) M ∨ ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ PosA r i n tb F R s' m' := by
  obtain ⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩ := hp
  obtain ⟨k, hk, hkM, hqk, hak, -, t', s', ht', htb', hr', hat', ⟨hQ, hfk⟩ | ⟨rfl, mid, hs⟩⟩ :=
    Lift.run_upto_le hsys hsp r i htr n n h M m t (fun k _ hk ↦ hg k hk) hn hmM hfr hq ht htb hr hat
      (hkeep.mono hn (Nat.le_refl _)) Lift.noReadOn_none
  · exact .inr ⟨k, s', hk, hkM, hQ, ⟨by omega, hqk, t', ht', htb', hr', hat'⟩, hfk, ha.trans hak⟩
  · exact .inl (runs_of hsys hsp r i n hqk (ha.trans hak) ht' htb' hr' hat' hs (hg _ (Nat.le_refl _)))

/-! ## What `drain`'s steps write -/

/-- **What thread `i`'s `drain`, entered at `n`, may write at its step at `j`**: its frame; the counter, at a
`lock xadd` (`XaddAt` at `j`); the bytes `Wc v w` of a claim it made before (`XaddAt` at some `m₀` in `[n, j)`,
`w ≤ v + b`). -/
def WrAt (x : MachineData) (Wc : Nat → Nat → BitVec 64 → Prop) (j : Nat) (q : BitVec 64) : Prop :=
  InRange (frame x) 88 q ∨ (InRange (ctrAt x) 8 q ∧ ∃ v b, XaddAt r i j (ctrAt x) v b) ∨
    ∃ m₀ v b w, n ≤ m₀ ∧ m₀ < j ∧ XaddAt r i m₀ (ctrAt x) v b ∧ w ≤ v + b ∧ Wc v w q

/-- **Thread `i`'s steps from `a` up to `b` write only what its `drain` may** (`WrAt`): on its view, and in the
entries it adds to its buffer. So the counter changes only by its `lock xadd`s, and of the job's bytes only those of
its own claims. -/
def FootOn (x : MachineData) (Wc : Nat → Nat → BitVec 64 → Prop) (a b : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → Lift.IS r i j → Lift.QuietAt r i (fun q ↦ ¬ WrAt r i n x Wc j q) j

/-- **`SafeAt` with what the steps wrote**: thread `i` runs `drain` at `M`, or ended it at some `n'` up to `M`, its
steps up to there writing only what `drain` may (`FootOn`). -/
def SafeFoot (x : MachineData) (J : DataMem → Prop) (Stp : MachineState → Prop) (Wc : Nat → Nat → BitVec 64 → Prop)
    (M : Nat) : Prop :=
  (RunsAt r i n (F := F) M ∧ FootOn r i n x Wc n M) ∨ ∃ n', n ≤ n' ∧ n' ≤ M ∧ Lift.Quiet r i F n n' ∧
    Lift.AtomOn r i n n n' ∧ FootOn r i n x Wc n n' ∧
    ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧ EndsAt x J Stp t' ((r.s n').view (arch lib Call Spawn) i)

theorem safe_of_foot {x : MachineData} {J : DataMem → Prop} {Wc : Nat → Nat → BitVec 64 → Prop} {M : Nat}
    (h : SafeFoot r i n (F := F) x J Stp Wc M) : SafeAt r i n (F := F) x J Stp M :=
  h.imp (·.1) fun ⟨n', h1, h2, h3, h4, _, h5⟩ ↦ ⟨n', h1, h2, h3, h4, h5⟩

/-! ## What `drain`'s steps read -/

/-- **What thread `i`'s `drain`, entered at `n`, may read at its step at `j`**: `DRd` (its segments and the
counter's accesses), or the bytes `Rdc v w` that a claim it made before reads (`XaddAt` at some `m₀` in `[n, j)`,
`w ≤ v + b`). -/
def RdAt (x : MachineData) (job : Job) (Rdc : Nat → Nat → BitVec 64 → Prop) (j : Nat) (q : BitVec 64) : Prop :=
  DRd x job q ∨ ∃ m₀ v b w, n ≤ m₀ ∧ m₀ < j ∧ XaddAt r i m₀ (ctrAt x) v b ∧ w ≤ v + b ∧ Rdc v w q

/-- **Thread `i`'s steps from `a` up to `b` read only what its `drain` may** (`RdAt`, `Reads` on its view). -/
def RdOn (x : MachineData) (job : Job) (Rdc : Nat → Nat → BitVec 64 → Prop) (a b : Nat) : Prop :=
  ∀ j, a ≤ j → j < b → Lift.IS r i j → ∀ t, (r.s j).thr i = some t →
    ∀ q, Reads lib Call t.tb (r.s j).lib t.st ((r.s j).view (arch lib Call Spawn) i) q → RdAt r i n x job Rdc j q

/-! ## Which of `drain`'s `lock xadd`s may start past the tasks -/

/-- No `lock xadd` of the counter by thread `i` from `a` up to `b`. -/
def NoX (x : MachineData) (a b : Nat) : Prop :=
  ∀ j v b', a ≤ j → j < b → ¬ XaddAt r i j (ctrAt x) v b'

/-- Every `lock xadd` of the counter by thread `i` from `a` up to `b` starts below the tasks. -/
def XU (x : MachineData) (job : Job) (a b : Nat) : Prop :=
  ∀ j v b', a ≤ j → j < b → XaddAt r i j (ctrAt x) v b' → v < job.tasks

/-- **Only the last `lock xadd` may start at or past the tasks**: of two by thread `i` from `a` up to `b`, the
earlier starts below `job.tasks` (after a `lock xadd` that finds no task left, `drain` ends). So each thread runs the
counter past the tasks at most once in its `drain`. -/
def XOn (x : MachineData) (job : Job) (a b : Nat) : Prop :=
  ∀ j j' v b₁ v' b₂, a ≤ j → j < j' → j' < b → XaddAt r i j (ctrAt x) v b₁ → XaddAt r i j' (ctrAt x) v' b₂ →
    v < job.tasks

section
variable {x : MachineData} {job : Job}

theorem noX_none {a b : Nat} (h : ∀ j, a ≤ j → j < b → ¬ Lift.IS r i j) : NoX r i x a b :=
  fun j _ _ h1 h2 hx ↦ h j h1 h2 hx.is

/-- Steps that keep the counter's bytes take no `lock xadd` (`XaddAt.not_quiet`). -/
theorem noX_quiet {F₂ : BitVec 64 → Prop} {a b : Nat} (h : Lift.Quiet r i F₂ a b)
    (hF : ∀ q, InRange (ctrAt x) 8 q → F₂ q)
    (hlc : ∀ j q, j < b → InRange (ctrAt x) 8 q → ¬ Call.own (r.s (j + 1)).lib q) : NoX r i x a b :=
  fun j _ _ h1 h2 hx ↦ hx.not_quiet (h j h1 h2 hx.is) hF (hlc j · h2)

theorem NoX.trans {a b c : Nat} (h₁ : NoX r i x a b) (h₂ : NoX r i x b c) : NoX r i x a c :=
  fun j v b' h1 h2 ↦ (Nat.lt_or_ge j b).elim (h₁ j v b' h1) fun h ↦ h₂ j v b' h h2

theorem XU.noX {a b c : Nat} (h₁ : XU r i x job a b) (h₂ : NoX r i x b c) : XU r i x job a c :=
  fun j v b' h1 h2 hx ↦ (Nat.lt_or_ge j b).elim (fun h ↦ h₁ j v b' h1 h hx) fun h ↦ absurd hx (h₂ j v b' h h2)

/-- A `lock xadd` at `m` that starts below the tasks extends `XU`. -/
theorem XU.step {a m v b' : Nat} (h : XU r i x job a m) (hx : XaddAt r i m (ctrAt x) v b') (hv : v < job.tasks) :
    XU r i x job a (m + 1) := fun j v' b'' h1 h2 hx' ↦ by
  rcases Nat.lt_or_ge j m with h' | h'
  · exact h j v' b'' h1 h' hx'
  · obtain rfl : j = m := by omega
    rw [← hx'.before, hx.before]
    exact hv

theorem XU.xOn {a b : Nat} (h : XU r i x job a b) : XOn r i x job a b :=
  fun j _ v b₁ _ _ h1 h2 h3 hx _ ↦ h j v b₁ h1 (by omega) hx

/-- `XOn` up to `b`: every `lock xadd` before `m` started below the tasks, none after `m`. -/
theorem XU.xOn_last {a m b : Nat} (h : XU r i x job a m) (h₂ : NoX r i x (m + 1) b) : XOn r i x job a b :=
  fun j j' v b₁ v' b₂ h1 h2 h3 hx hx' ↦ by
    rcases Nat.lt_or_ge m j' with h' | h'
    · exact absurd hx' (h₂ j' v' b₂ (by omega) h3)
    · exact h j v b₁ h1 (by omega) hx

end

/-- **`SafeFoot` with what the steps read**: thread `i` runs `drain` at `M`, or ended it at some `n'` up to `M`, its
steps up to there writing only what `drain` may (`FootOn`) and reading only what it may (`RdOn`), and only its last
`lock xadd` starting at or past the tasks (`XOn`). -/
def SafeRd (x : MachineData) (job : Job) (J : DataMem → Prop) (Stp : MachineState → Prop)
    (Wc Rdc : Nat → Nat → BitVec 64 → Prop) (M : Nat) : Prop :=
  (RunsAt r i n (F := F) M ∧ FootOn r i n x Wc n M ∧ RdOn r i n x job Rdc n M ∧ XOn r i x job n M) ∨
    ∃ n', n ≤ n' ∧ n' ≤ M ∧ Lift.Quiet r i F n n' ∧ Lift.AtomOn r i n n n' ∧ FootOn r i n x Wc n n' ∧
      RdOn r i n x job Rdc n n' ∧ XOn r i x job n n' ∧
      ∃ t', (r.s n').thr i = some t' ∧ t'.mode = .run ∧ EndsAt x J Stp t' ((r.s n').view (arch lib Call Spawn) i)

theorem foot_of_rd {x : MachineData} {job : Job} {J : DataMem → Prop} {Wc Rdc : Nat → Nat → BitVec 64 → Prop}
    {M : Nat} (h : SafeRd r i n (F := F) x job J Stp Wc Rdc M) : SafeFoot r i n (F := F) x J Stp Wc M :=
  h.imp (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩) fun ⟨n', h1, h2, h3, h4, h5, _, _, h6⟩ ↦ ⟨n', h1, h2, h3, h4, h5, h6⟩

section
variable {x : MachineData} {job : Job} {Rdc : Nat → Nat → BitVec 64 → Prop}

theorem rd_trans {a b c : Nat} (h₁ : RdOn r i n x job Rdc a b) (h₂ : RdOn r i n x job Rdc b c) :
    RdOn r i n x job Rdc a c := fun j h1 h2 hj ↦ by
  rcases Nat.lt_or_ge j b with h | h
  · exact h₁ j h1 h hj
  · exact h₂ j h h2 hj

theorem rd_nil {a : Nat} : RdOn r i n x job Rdc a a := fun _ h1 h2 _ ↦ absurd h2 (by omega)

/-- `drain`'s own steps read only `RdAt`. -/
theorem rd_own {a b : Nat} (h : Lift.ReadOn r i (DRd x job) a b) : RdOn r i n x job Rdc a b :=
  fun j h1 h2 hj t ht q hq ↦ .inl (h j h1 h2 hj t ht q hq)

/-- A claim's steps, after the `lock xadd` that claimed its tasks, read only `RdAt`. -/
theorem rd_claim {m₀ v b w a c : Nat} (hn : n ≤ m₀) (hx : XaddAt r i m₀ (ctrAt x) v b) (hw : w ≤ v + b)
    (ha : m₀ < a) (h : Lift.ReadOn r i (Rdc v w) a c) : RdOn r i n x job Rdc a c :=
  fun j h1 h2 hj t ht q hq ↦ .inr ⟨m₀, v, b, w, hn, by omega, hx, hw, h j h1 h2 hj t ht q hq⟩

end

theorem quietAt_anti {G G' : BitVec 64 → Prop} (hG : ∀ q, G' q → G q) {j : Nat}
    (h : Lift.QuietAt r i G j) : Lift.QuietAt r i G' j :=
  ⟨fun q hq ↦ h.1 q ⟨hG q hq.1, hq.2⟩, fun e he ↦ (h.2 e he).imp id fun h' y hy hy' ↦ h' y hy (hG _ hy')⟩

/-- Steps from `n` that kept `F`, then steps from `m` that kept a larger `F₂`, kept `F` from `n`. -/
theorem quiet_restart {F₂ : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q) {m k : Nat}
    (h₁ : Lift.Quiet r i F n m) (h₂ : Lift.Quiet r i F₂ m k) : Lift.Quiet r i F n k :=
  quiet_trans h₁ fun j h1 h2 hj ↦ quietAt_anti r i hF (h₂ j h1 h2 hj)

theorem keepOn_restart {R' : DataMem → DataMem → Prop} {F₂ : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q)
    {m M : Nat} (hk : Lift.KeepOn r i F R' n m M) (hq : Lift.Quiet r i F n m) : Lift.KeepOn r i F₂ R' m m M :=
  fun j h1 h2 hIS hq' ↦ hk j h1 h2 hIS (quiet_restart r i n hF hq hq')

theorem noReadOn_restart {W : BitVec 64 → Prop} {F₂ : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q)
    {m a M : Nat} (hk : Lift.NoReadOn r i F W n a M) (hq : Lift.Quiet r i F n m) : Lift.NoReadOn r i F₂ W m a M :=
  fun j h1 h2 hIS hq' ↦ hk j h1 h2 hIS (quiet_restart r i n hF hq hq')

section
variable {x : MachineData} {Wc : Nat → Nat → BitVec 64 → Prop}

theorem foot_trans {a b c : Nat} (h₁ : FootOn r i n x Wc a b) (h₂ : FootOn r i n x Wc b c) :
    FootOn r i n x Wc a c := fun j h1 h2 hj ↦ by
  rcases Nat.lt_or_ge j b with h | h
  · exact h₁ j h1 h hj
  · exact h₂ j h h2 hj

/-- Steps that kept `F₂`, which holds of every byte `drain` may not write, write only what it may. -/
theorem foot_of_quiet {F₂ : BitVec 64 → Prop} {a b : Nat} (h : Lift.Quiet r i F₂ a b)
    (hW : ∀ j, a ≤ j → ∀ q, ¬ WrAt r i n x Wc j q → F₂ q) : FootOn r i n x Wc a b :=
  fun j h1 h2 hj ↦ quietAt_anti r i (hW j h1) (h j h1 h2 hj)

include hsys hsp in
/-- **A run of `drain`'s own up to `M`, with what it writes** (`pos_upto`): a run that keeps `F₂`, larger than `F`
and true of every byte `drain` may not write (its frame's complement), runs at `M` or reaches its end; its steps
kept `F` from `n` and wrote only what `drain` may. -/
theorem pos_foot (htr : ∀ a b c, R a b → R b c → R a c) {M : Nat} (hg : ∀ k, k ≤ M → Lg (r.s k).lib)
    (hkeep : Lift.KeepOn r i F R n n M)
    {F₂ : BitVec 64 → Prop} (hF : ∀ q, F q → F₂ q) (hW : ∀ j q, ¬ WrAt r i n x Wc j q → F₂ q)
    (hFc : ∀ q, InRange (ctrAt x) 8 q → F₂ q)
    (hlc : ∀ j q, j < M → InRange (ctrAt x) 8 q → ¬ Call.own (r.s (j + 1)).lib q)
    {Q : MachineState → Prop} {s : MachineState} {m : Nat} {Rd : BitVec 64 → Prop}
    (h : Eventually (StepA lib Call Spawn tb F₂ (fun _ ↦ False) Rd R Lg) Q s) (hp : PosA r i n tb F R s m)
    (hmM : m ≤ M) :
    (RunsAt r i n (F := F) M ∧ FootOn r i n x Wc m M ∧ Lift.ReadOn r i Rd m M ∧ NoX r i x m M) ∨
      ∃ m' s', m ≤ m' ∧ m' ≤ M ∧ Q s' ∧ PosA r i n tb F R s' m' ∧ FootOn r i n x Wc m m' ∧
        Lift.ReadOn r i Rd m m' ∧ NoX r i x m m' := by
  obtain ⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩ := hp
  obtain ⟨k, hk, hkM, hqk, hak, hrk, t', s', ht', htb', hr', hat', ⟨hQ, hfk⟩ | ⟨rfl, mid, hs⟩⟩ :=
    Lift.run_upto_le hsys hsp r i htr m n h M m t (fun k _ hk ↦ hg k hk) (Nat.le_refl _) hmM hfr quiet_nil ht htb hr
      hat (keepOn_restart r i n hF (hkeep.mono hn (Nat.le_refl _)) hq) Lift.noReadOn_none
  · exact .inr ⟨k, s', hk, hkM, hQ,
      ⟨⟨by omega, quiet_restart r i n hF hq hqk, t', ht', htb', hr', hat'⟩, hfk, ha.trans hak⟩,
      foot_of_quiet r i n hqk (fun j _ q hq ↦ hW j q hq), hrk, noX_quiet r i hqk hFc fun j q hj ↦ hlc j q (by omega)⟩
  · exact .inl ⟨runs_of hsys hsp r i n (quiet_restart r i n hF hq hqk) (ha.trans hak) ht' htb' hr' hat'
      (stepA_anti hF hs) (hg _ (Nat.le_refl _)), foot_of_quiet r i n hqk (fun j _ q hq ↦ hW j q hq), hrk,
      noX_quiet r i hqk hFc fun j q hj ↦ hlc j q (by omega)⟩

end

include hsys hsp in
/-- **`drain` up to a moment, with what it writes and reads**: as `drain_safe`, and thread `i`'s steps up to `M`, or
up to `drain`'s end, write only what `drain` may (`FootOn`): its frame (the segments, `seg`; the counter's loads
write nothing, `ctr_nowr`), the counter at its `lock xadd`s, and the bytes `Wc v w` of the claims it made
(`Hyp.claim` keeps every byte outside them); and read only what it may (`RdOn`): `Kd` and the counter (`DRd`), and
the bytes `Rdc v w` of the claims it made. The library's states in `Lg` up to `M` only (`hg`). -/
theorem drain_safe_rd (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg)
    (hst : ∀ s, stop s → Stp s) (hNM : NoMem Stp)
    (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) job x.dmem) (hdf : x.df = false) (htn : NoWrap (addrOf topologyLabel) topoBytes)
    (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem job.vtable vtableCall job.entry) (hJ : J x.dmem) {M : Nat} (hnM : n ≤ M)
    (hg : ∀ k, k ≤ M → Lg (r.s k).lib)
    (hkeep : Lift.KeepOn r i F R n n M)
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → m < M →
      ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      Rc v w ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hnr : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b →
      Lift.NoReadOn r i F (Wc v w) n (m₀ + 1) M)
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At R t ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    SafeRd r i n (F := F) x job J Stp Wc Rdc M := by
  have hWr : ∀ j q, ¬ WrAt r i n x Wc j q → ¬ InRange (frame x) 88 q := fun _ _ h h' ↦ h (.inl h')
  have hCf : ∀ q, InRange (ctrAt x) 8 q → ¬ InRange (frame x) 88 q := fun _ hc hf ↦ frame_not_ctr hy.g hf hc
  have hlc : ∀ j q, j < M → InRange (ctrAt x) 8 q → ¬ Call.own (r.s (j + 1)).lib q := fun j q hj hq ↦
    hy.lgCtr _ (hg (j + 1) hj) q hq
  have fin : ∀ {s : MachineState} {m : Nat}, m ≤ M → Ends x J stop s → PosA r i n tb F R s m →
      FootOn r i n x Wc n m → RdOn r i n x job Rdc n m → XOn r i x job n m →
      SafeRd r i n (F := F) x job J Stp Wc Rdc M :=
    fun hmM he hp hft hrd hxo ↦
      .inr ⟨_, hp.1.1, hmM, hp.1.2.1, hp.2.2, hft, hrd, hxo, ends_at_m r i n hy hst hNM he hp.1⟩
  have loop : ∀ N lo (u : MachineState) m, job.tasks - lo < N → PreX k x job T J lo u →
      PosA r i n tb F R u m → FootOn r i n x Wc n m → RdOn r i n x job Rdc n m → XU r i x job n m → m ≤ M →
      SafeRd r i n (F := F) x job J Stp Wc Rdc M := by
    intro N
    induction N with
    | zero => intro _ _ _ h; omega
    | succ N ih =>
      intro lo u m hN hpre hp hft hrd hxu hmM
      obtain ⟨⟨hn, hq, t, ht, htb, hr, hat⟩, hfr, ha⟩ := hp
      -- the `lock xadd`, which writes only the counter
      have hxs := xstep hy (Fx := fun q ↦ ¬ InRange (ctrAt x) 8 q) (Fs := fun q ↦ ¬ InRange (frame x) 88 q)
        (fun _ h ↦ h) (fun _ h ↦ h) hpre
      rcases Lift.step_upto_le hsys hsp r i hy.rely.trans m n hxs (M - m) m t (fun k _ hk ↦ hg k (by omega))
          (Nat.le_refl _) hfr quiet_nil ht htb hr hat
          (by rw [show m + (M - m) = M by omega]
              exact keepOn_restart r i n hy.fCtr (hkeep.mono hn (Nat.le_refl _)) hq) Lift.noReadOn_none with
        ⟨hte, hate, hqM, haM, hrM, hnoM⟩ |
          ⟨m1, hm1, hm1M, hIS, hno1, hq1, ha1, hr1, htm, hatm, l, m₁, hl, -, ⟨-, hev⟩, hR₁, heq₁⟩
      · rw [show m + (M - m) = M by omega] at hte hate hqM haM hrM hnoM
        exact .inl ⟨runs_of hsys hsp r i n (quiet_restart r i n hy.fCtr hq hqM) (ha.trans haM) hte htb hr hate
          (stepA_anti hy.fCtr hxs) (hg M (Nat.le_refl _)),
          foot_trans r i n hft fun j h1 h2 hj ↦ absurd hj (hnoM j h1 h2),
          rd_trans r i n hrd (rd_own r i n hrM), (hxu.noX r i (noX_none r i hnoM)).xOn r i⟩
      obtain ⟨v, s1, hxa, hp1, hev⟩ := xlift_of hsys hsp r i n hy hpre htb hr (by omega) hIS
        (quiet_restart r i n hy.fCtr hq hq1) htm hatm hl hev hR₁ heq₁
      -- every `lock xadd` before the one at `m1` started below the tasks
      have hxu1 : XU r i x job n m1 := hxu.noX r i (noX_none r i hno1)
      have hft1 : FootOn r i n x Wc n (m1 + 1) := foot_trans r i n hft fun j h1 h2 hj ↦ by
        rcases Nat.lt_or_ge j m1 with h | h
        · exact absurd hj (hno1 j h1 h)
        · obtain rfl : j = m1 := by omega
          exact quietAt_anti r i (fun q hq hc ↦ hq (.inr (.inl ⟨hc, v, _, hxa⟩))) (hq1 j h1 h2 hj)
      have hrd1 : RdOn r i n x job Rdc n (m1 + 1) := rd_trans r i n hrd (rd_own r i n hr1)
      have hp1' : PosA r i n tb F R s1 (m1 + 1) := ⟨hp1, Lift.Fresh.step (by omega) hIS, ha.trans ha1⟩
      rcases pos_foot hsys hsp r i n hy.rely.trans hg hkeep hy.fFr hWr hCf hlc hev hp1' (by omega) with
        ⟨hrun, hf2, hr2', hx2⟩ | ⟨m2, s2, hm2, hm2M, hQ2, hp2, hf2, hr2', hx2⟩
      · exact .inl ⟨hrun, foot_trans r i n hft1 hf2, rd_trans r i n hrd1 (rd_own r i n hr2'), hxu1.xOn_last r i hx2⟩
      have hft2 := foot_trans r i n hft1 hf2
      have hrd2 := rd_trans r i n hrd1 (rd_own r i n hr2')
      rcases hQ2 with he | ⟨hlov, w, r', hC, hr', hI, hJ2, hw, hwb⟩
      · exact fin hm2M he hp2 hft2 hrd2 (hxu1.xOn_last r i hx2)
      -- a call on tasks from `v`: the `lock xadd` at `m1` started below the tasks
      have hxu2 : XU r i x job n m2 :=
        (hxu1.step r i hxa (Nat.lt_of_lt_of_le hC.lt hC.le)).noX r i hx2
      -- the claim, within `Rc v w` from `m2` up to `M`, keeping every byte outside `Wc v w`
      obtain ⟨⟨-, hq2, t2, ht2, htb2, hr2, hv2, hR2⟩, hfr2, ha2⟩ := hp2
      have hag := hy.rely.ag _ _ hR2
      have hI0 := inv_ag hI hag
      have hret : retOf (X64.view s2 ((r.s m2).view (arch lib Call Spawn) i)).data = retOf s2.data :=
        ProverX64V3Clmul.Runtime.retOf_congr rfl fun j hj ↦ by
          have hq : InRange (frame x) 88 (rspOf s2.data + BitVec.ofNat 64 j) := by
            rw [hC.rsp]; exact in_lt (by omega) (by decide)
          exact (hag _ (.inl (.inl hq))).symm
      have hC0 : Calls k x job T v w r' (X64.view s2 ((r.s m2).view (arch lib Call Spawn) i)) :=
        ⟨hC.pc, hret.trans hC.ret, hC.rsp, hC.rdi, hC.rsi, hC.rdx, hC.rbx, hC.r12, hC.r13, hC.r14, hC.r15, hC.df,
          hI0.saves, hC.lt, hC.le⟩
      have hat0 : Lift.At (Rc v w) t2 ((r.s m2).view (arch lib Call Spawn) i)
          (X64.view s2 ((r.s m2).view (arch lib Call Spawn) i)) := ⟨hv2, hy.rcOf _ _ _ _ hR2⟩
      have hFc : ∀ q, F q → F q ∨ ¬ Wc v w q := fun _ h ↦ .inl h
      have hkc : Lift.KeepOn r i (fun q ↦ F q ∨ ¬ Wc v w q) (Rc v w) m2 m2 M := fun j h1 h2 h3 h4 ↦
        hkeepC m1 v _ w (by omega) hxa hwb j (by omega) h2 h3 (quiet_restart r i n hFc hq2 h4)
      obtain ⟨m3, hm3, hm3M, hq3, ha3, hrc, t3, s3, ht3, htb3, hr3, hat3, hend⟩ :=
        Lift.run_upto_le hsys hsp r i (hy.rcTrans v w) m2 n (hy.claim v w r' _ hC0 hI0 (hy.jR _ _ hR2 hJ2)) M m2 t2
          (fun k _ hk ↦ hg k hk) (Nat.le_refl _) hm2M hfr2 quiet_nil ht2 htb2 hr2 hat0 hkc
          (noReadOn_restart r i n hFc ((hnr m1 v _ w (by omega) hxa hwb).mono (by omega) (Nat.le_refl _)) hq2)
      have hq3' := quiet_restart r i n hFc hq2 hq3
      have hft3 : FootOn r i n x Wc n m3 := foot_trans r i n hft2 (foot_of_quiet r i n hq3 fun j h1 q hq ↦
        .inr fun hw' ↦ hq (.inr (.inr ⟨m1, v, _, w, by omega, by omega, hxa, hwb, hw'⟩)))
      have hrd3 : RdOn r i n x job Rdc n m3 :=
        rd_trans r i n hrd2 (rd_claim r i n (by omega) hxa hwb (by omega) hrc)
      -- the claim writes no byte of the counter, so it takes no `lock xadd`
      have hxu3 : XU r i x job n m3 := hxu2.noX r i (noX_quiet r i hq3 (fun q hc ↦
        .inr (hy.wcCtr v w r' _ hC0 hI0 (hy.jR _ _ hR2 hJ2) q · hc)) fun j q hj ↦ hlc j q (by omega))
      rcases hend with ⟨hres, hfr3⟩ | ⟨rfl, mid, hs3⟩
      swap
      · exact .inl ⟨runs_of hsys hsp r i n hq3' (ha2.trans ha3) ht3 htb3 hr3 hat3 (stepA_anti hFc hs3)
          (hg _ (Nat.le_refl _)), hft3, hrd3, hxu3.xOn r i⟩
      have hp3 : PosA r i n tb F R s3 m3 :=
        ⟨⟨by omega, hq3', t3, ht3, htb3, hr3, hat3.1, hy.rcR _ _ _ _ hat3.2⟩, hfr3, ha2.trans ha3⟩
      rcases hres with ⟨hB, hJ3⟩ | hs3
      · rcases pos_foot hsys hsp r i n hy.rely.trans hg hkeep hy.fFr hWr hCf hlc
            (to_next hy (fun _ h ↦ h) hC0 hr' hI0 (Nat.le_trans hw (hy.rely.ctr _ _ hR2).2) hB hJ3) hp3 hm3M with
          ⟨hrun, hf4, hr4, hx4⟩ | ⟨m4, s4, -, hm4M, hQ4, hp4, hf4, hr4, hx4⟩
        · exact .inl ⟨hrun, foot_trans r i n hft3 hf4, rd_trans r i n hrd3 (rd_own r i n hr4),
            (hxu3.noX r i hx4).xOn r i⟩
        rcases hQ4 with he | hpre'
        · exact fin hm4M he hp4 (foot_trans r i n hft3 hf4) (rd_trans r i n hrd3 (rd_own r i n hr4))
            ((hxu3.noX r i hx4).xOn r i)
        · exact ih w s4 m4 (by have := hC.lt; have := hC.le; omega) hpre' hp4 (foot_trans r i n hft3 hf4)
            (rd_trans r i n hrd3 (rd_own r i n hr4)) (hxu3.noX r i hx4) hm4M
      · exact fin hm3M (.inr hs3) hp3 hft3 hrd3 (hxu3.xOn r i)
  rcases pos_foot hsys hsp r i n hy.rely.trans hg hkeep hy.fFr hWr hCf hlc
      (to_first hy (fun _ h ↦ h) hf htop hjob hdf htn hta hsl hJ)
      ⟨⟨Nat.le_refl _, quiet_nil, t, ht, htb, hr, hat⟩, ⟨Nat.le_refl _, .inl rfl⟩, Lift.AtomOn.nil⟩ hnM with
    ⟨hrun, hf1, hr1, hx1⟩ | ⟨m1, s1, -, hm1M, hQ1, hp1, hf1, hr1, hx1⟩
  · exact .inl ⟨hrun, hf1, rd_own r i n hr1, (XU.noX r i (fun _ _ _ h1 h2 ↦ absurd h2 (by omega)) hx1).xOn r i⟩
  have hxu1 : XU r i x job n m1 := XU.noX r i (fun _ _ _ h1 h2 ↦ absurd h2 (by omega)) hx1
  rcases hQ1 with he | hpre
  · exact fin hm1M he hp1 hf1 (rd_own r i n hr1) (hxu1.xOn r i)
  · exact loop _ 0 s1 m1 (Nat.lt_succ_self _) hpre hp1 hf1 (rd_own r i n hr1) hxu1 hm1M

include hsys hsp in
/-- **`drain` up to a moment, with what it writes** (`drain_safe_rd` without the reads). -/
theorem drain_safe_foot (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg)
    (hst : ∀ s, stop s → Stp s) (hNM : NoMem Stp)
    (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) job x.dmem) (hdf : x.df = false) (htn : NoWrap (addrOf topologyLabel) topoBytes)
    (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem job.vtable vtableCall job.entry) (hJ : J x.dmem) {M : Nat} (hnM : n ≤ M)
    (hg : ∀ k, k ≤ M → Lg (r.s k).lib)
    (hkeep : Lift.KeepOn r i F R n n M)
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → m < M →
      ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      Rc v w ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hnr : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b →
      Lift.NoReadOn r i F (Wc v w) n (m₀ + 1) M)
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At R t ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    SafeFoot r i n (F := F) x J Stp Wc M :=
  foot_of_rd r i n (drain_safe_rd hsys hsp r i n hy hst hNM hf htop hjob hdf htn hta hsl hJ hnM hg hkeep hkeepC hnr
    t ht htb hr hat)

include hsys hsp in
/-- **`drain` up to a moment**: as `drain_ends`, with the rely asked for only from `n` up to `M` and no fairness:
thread `i` runs `drain` at `M` (`RunsAt`: able to step once its buffer is empty), or reached `drain`'s end at some
moment up to `M`; either way its steps from `n` kept `F` and met `Atomic`'s clauses for the windows from `n`
(`AtomOn`). Clause (b) of `Atomic`, for a claim's library calls, takes `hnr`: once thread `i` has claimed the tasks
from `v` to `v + b`, no other thread reads a byte of `Wc v w` (`w ≤ v + b`). A window that starts before `n` is the
caller's: none does when thread `i` stepped at `n - 1` (the call of `drain`). `drain_safe_foot` also gives what the
steps write. -/
theorem drain_safe (hy : Hyp lib Call Spawn tb F k x job T R Rc Wc Rdc J stop Lg)
    (hst : ∀ s, stop s → Stp s) (hNM : NoMem Stp)
    (hf : Mapped x.dmem (frame x) 88) (htop : TopologyAt T x.dmem)
    (hjob : JobAt (reg x .rdi) job x.dmem) (hdf : x.df = false) (htn : NoWrap (addrOf topologyLabel) topoBytes)
    (hta : Apart (frame x) 88 (addrOf topologyLabel) topoBytes)
    (hsl : VtableSlotAt x.dmem job.vtable vtableCall job.entry) (hJ : J x.dmem) {M : Nat} (hnM : n ≤ M)
    (hg : ∀ k, k ≤ M → Lg (r.s k).lib)
    (hkeep : Lift.KeepOn r i F R n n M)
    (hkeepC : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b → ∀ m, m₀ < m → m < M →
      ¬ Lift.IS r i m → Lift.Quiet r i F n m →
      Rc v w ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i))
    (hnr : ∀ m₀ v b w, n ≤ m₀ → XaddAt r i m₀ (ctrAt x) v b → w ≤ v + b →
      Lift.NoReadOn r i F (Wc v w) n (m₀ + 1) M)
    (t : Thr MachineState) (ht : (r.s n).thr i = some t) (htb : t.tb = tb) (hr : t.mode = .run)
    (hat : Lift.At R t ((r.s n).view (arch lib Call Spawn) i) ⟨x, Kraken.label! drainLabel⟩) :
    SafeAt r i n (F := F) x J Stp M :=
  safe_of_foot r i n (drain_safe_foot hsys hsp r i n hy hst hNM hf htop hjob hdf htn hta hsl hJ hnM hg hkeep hkeepC
    hnr t ht htb hr hat)

end

end

end ProverAsm.Threads.DrainWalk
