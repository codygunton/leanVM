import ProverX64V3Clmul.Runtime.Threads.Pool.Rely
import ProverX64V3Clmul.Runtime.Threads.Pool.Loads

/-!
# Where a worker stands along a run (threads, step 2)

`poolInv_run_workers` (`Pool/Run.lean`) asks, of every step of a worker, a `WStep`: quiet on the two words, or its
join at 201 while not joined, or its exit at 205 while joined. Here that comes from an induction over time that
tracks where the worker stands (`WPos`), each place ready for the worker's next step:

- `free`: in a segment of its loop between the pool's words (`Pool/Segs.lean`), not joined, on the way to a cut;
- `load`: at a load of the generation (63, 191, 207) or of the entry word (195), not joined;
- `join`: at the join (201), RCX one more than RAX, not joined;
- `into`: after a successful join, joined, on the way into `drain`, writing only its loop frame, which is all its
  buffer names (the join drained it);
- `drain`: in `drain` since its entry at `n`, joined there, its buffer there naming only its loop frame, quiet
  since, not ended;
- `ret`: back from `drain` at the exit (205), joined;
- `stop`: at or after a stop entry (a panic's or an abort's);
- `off`: on a path not walked, from the worker's start or from its parking (69), not back yet at 55, 66 or 195.

The worker's premises (`WorkerHyp`): its loop frame is its own (no other move changes it on its view) and mapped,
the pool's two words it loads are mapped on its view, `drain` is safe from each entry up to every moment up to which
the pool's invariant holds (the site's: `drain_safe`), and an OPEN premise about code not walked: the paths from
the worker's start and from its parking avoid the two words until they come back to the loop (`off`).

`poolInv_run_loop`: the pool's invariant along a run from thread 0's steps (the sites), the workers' premises, and
`JoinsBounded`, at every moment before which no worker has stood at a stop entry (`NoStopBefore`). After a stop
entry (a panic's or an abort's) a worker runs std's panic and unwind code, which is not walked: the invariant is
proved up to the first stop.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool
open ProverAsm.Threads.DrainWalk (mem_bytesOf in_lt allAcc_and oneStep_placed oneStep)
open ProverAsm.Threads.Lift (StepAt At IS)

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-! ## Places by the registers -/

/-- **Worker at place `j` of the loop at `k`, by its registers**: the pc, RSP its loop's `sp`, R14 the pool. -/
def WReg (k : Nat) (sp p : BitVec 64) (j : Nat) (st : MachineState) : Prop :=
  st.pc = Host.addrOf (k + j) ∧ rspOf st.data = sp ∧ reg st.data .r14 = p

/-- The cuts of a worker that is not joined: the loads, the parking, the join. -/
def CutF (k : Nat) (sp p : BitVec 64) (st : MachineState) : Prop :=
  WAt k sp p 63 st ∨ WAt k sp p 191 st ∨ WAt k sp p 195 st ∨ WAt k sp p 207 st ∨ WAt k sp p 69 st ∨ AtJoin k sp p st

omit [Host] in
/-- Standing where `s` stands, the thread's own state has `s`'s pc and registers. -/
theorem at_regs {R : DataMem → DataMem → Prop} {t : Thr MachineState} {d : DataMem} {s : MachineState}
    (h : At R t d s) : t.st.pc = s.pc ∧ t.st.data.regs = s.data.regs ∧ t.st.data.status = s.data.status :=
  ⟨congrArg (·.pc) h.1, congrArg (·.data.regs) h.1, congrArg (·.data.status) h.1⟩

theorem wreg_of_wat {k j : Nat} {sp p : BitVec 64} {R : DataMem → DataMem → Prop} {t : Thr MachineState}
    {d : DataMem} {s : MachineState} (hat : At R t d s) (h : WAt k sp p j s) : WReg k sp p j t.st := by
  obtain ⟨hpc, hr, -⟩ := at_regs hat
  refine ⟨hpc.trans h.pc, ?_, ?_⟩
  · show t.st.data.regs.get64 .rsp = sp; rw [hr]; exact h.rsp
  · show t.st.data.regs.get64 .r14 = p; rw [hr]; exact h.r14

theorem wat_of_wreg {k j : Nat} {sp p : BitVec 64} {st : MachineState} {d : DataMem} (h : WReg k sp p j st)
    (hm : Mapped d (wframe sp) 80) : WAt k sp p j (view st d) :=
  ⟨h.1, h.2.1, h.2.2, hm⟩

/-! ## The segments to the cuts -/

section
variable {k : Nat} {sp p : BitVec 64} (hp : Placed Closure0Closure1Closure12.code k)
  (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

theorem cut55 {u : MachineState} (hu : WAt k sp p 55 u) : Eventually (WAcc sp) (CutF k sp p) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ .inl h) (spin55_run hp hnw hu)

theorem cut64 {u : MachineState} (hu : WAt k sp p 64 u) : Eventually (WAcc sp) (CutF k sp p) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun h ↦ .inr (.inr (.inl h)))
    fun h ↦ h.elim .inl fun h ↦ .inr (.inr (.inr (.inr (.inl h))))) (spin64_run hp hnw hu)

theorem cut66 {u : MachineState} (hu : WAt k sp p 66 u) : Eventually (WAcc sp) (CutF k sp p) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim .inl fun h ↦ .inr (.inr (.inr (.inr (.inl h)))))
    (spin66_run hp hnw hu)

theorem cut192 {u : MachineState} (hu : WAt k sp p 192 u) : Eventually (WAcc sp) (CutF k sp p) u :=
  eventually_trans _ _ _ _ (seen192_run hp hnw hu) fun _ h ↦
    h.elim (cut55 hp hnw) fun h ↦ .done _ (.inr (.inr (.inl h)))

theorem cut196 {u : MachineState} (hu : WAt k sp p 196 u) : Eventually (WAcc sp) (CutF k sp p) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inr (.inr (.inr h)))))
    (try196_run hp hnw hu)

theorem cut206 {u : MachineState} (hu : WAt k sp p 206 u) : Eventually (WAcc sp) (CutF k sp p) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ .inr (.inr (.inr (.inl h)))) (back206_run hp hnw hu)

theorem cut208 {u : MachineState} (hu : WAt k sp p 208 u) : Eventually (WAcc sp) (CutF k sp p) u :=
  eventually_trans _ _ _ _ (seen208_run hp hnw hu) fun _ h ↦
    h.elim (cut55 hp hnw) fun h ↦ .done _ (.inr (.inr (.inl h)))

/-- After a failed join (ZF clear): to a cut. -/
theorem cut202 {u : MachineState} (hu : WAt k sp p 202 u) (hz : u.data.status.zf = false) :
    Eventually (WAcc sp) (CutF k sp p) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ by
      rcases h with ⟨-, h | h⟩ | ⟨h, -⟩
      · exact .inr (.inl h)
      · exact .inr (.inr (.inr (.inr (.inr h))))
      · rw [hz] at h; cases h)
    (after202_zf hp hnw hu)

/-- After a successful join (ZF set): into `drain`. -/
theorem into202 {u : MachineState} (hu : WAt k sp p 202 u) (hz : u.data.status.zf = true) :
    Eventually (WAcc sp) (AtDrain k sp p) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ by
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · rw [hz] at h; cases h
      · exact h)
    (after202_zf hp hnw hu)

end

/-! ## A load in the relation -/

/-- **A load that writes nothing is a step within equality on the view**, whose writes avoid any `F`. -/
theorem load_stepAt {tb : BitVec 64} {F : BitVec 64 → Prop} {s : MachineState} {P : MachineState → Prop}
    (hl : ¬ lib s.pc) (h1 : Sym.step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe s P)
    (h2 : Sym.step1Acc (fun _ ↦ True) (fun _ ↦ False) Host.exe s fun _ ↦ True)
    (hmem : ∀ st, P st → st.data.dmem = s.data.dmem) :
    StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) (fun _ ↦ True) s P :=
  Lift.stepAt_any hl fun d hd ↦ by
    subst hd
    refine stepS.mono ?_ (stepS_of_step1Acc (allAcc_and h1 h2))
    rintro st _ ws ⟨⟨hP, -⟩, hsp⟩
    have hm := hmem st hP
    exact ⟨⟨hP, rfl, fun q _ ↦ by rw [hm], fun sp hs a ha _ ↦ (hsp sp hs a (mem_addrs ha).1 (mem_addrs ha).2).2⟩,
      changed_of _ (wl := []) fun a _ hne ↦ absurd (by rw [hm]) hne⟩

/-- **The loads of the loop, from the worker's state on its view**: a step within equality on the view to the next
place, memory as it was. -/
theorem load_at {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) {sp p : BitVec 64} (hnw : NoWrap p poolBytes)
    {tb : BitVec 64} {F : BitVec 64 → Prop} {j : Nat} (hj : j ∈ [63, 191, 195, 207]) {st : MachineState}
    {d : DataMem} (hw : WReg k sp p j st) (hmG : Mapped d (p + BitVec.ofNat 64 0) 8)
    (hmE : Mapped d (p + BitVec.ofNat 64 256) 8) :
    StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) (fun _ ↦ True) (view st d)
      (fun st' ↦ WReg k sp p (j + 1) st' ∧ st'.data.dmem = d) := by
  have hpc : view st d = ⟨(view st d).data, Host.addrOf (k + j)⟩ := by
    show (⟨_, st.pc⟩ : MachineState) = _; rw [hw.1]; rfl
  have hb : reg (view st d).data .r14 = p := hw.2.2
  have post : ∀ {g : Reg64}, g ≠ .r14 → g ≠ .rsp → ∀ st' : MachineState,
      (st'.pc = Host.addrOf (k + j + 1) ∧ st'.data.dmem = (view st d).data.dmem ∧ st'.data.df = (view st d).data.df ∧
        reg st'.data g = BitVec.ofNat 64 (wordOf (view st d).data.dmem (p + BitVec.ofNat 64 0) 8) ∧
        ∀ r, r ≠ g → reg st'.data r = reg (view st d).data r) ∨
      (st'.pc = Host.addrOf (k + j + 1) ∧ st'.data.dmem = (view st d).data.dmem ∧ st'.data.df = (view st d).data.df ∧
        reg st'.data g = BitVec.ofNat 64 (wordOf (view st d).data.dmem (p + BitVec.ofNat 64 256) 8) ∧
        ∀ r, r ≠ g → reg st'.data r = reg (view st d).data r) →
      WReg k sp p (j + 1) st' ∧ st'.data.dmem = d := fun h14 hsp st' h ↦ by
    rcases h with ⟨h1, h2, -, -, h5⟩ | ⟨h1, h2, -, -, h5⟩ <;>
      exact ⟨⟨h1, (h5 .rsp (Ne.symm hsp)).trans hw.2.1, (h5 .r14 (Ne.symm h14)).trans hw.2.2⟩, h2⟩
  have hl : ∀ {S' : Sym.SState}, oneStep Closure0Closure1Closure12.code j (tWordRo 0) S' = true ∨
      oneStep Closure0Closure1Closure12.code j (tWordRo 256) S' = true → ¬ lib (view st d).pc := fun h hl ↦ by
    rw [hpc] at hl
    obtain ⟨dd, hd, hz⟩ := h.elim (oneStep_placed hp) (oneStep_placed hp)
    obtain ⟨pre, h1, -⟩ := Host.directivesAtAddress_addrOf hd.cons.1 hz
    have h2 := h1.symm.trans (hlib _ hl)
    simp at h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · refine load_stepAt (hl (.inl ok63R)) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok63R hb hnw hmG)
      fun _ h ↦ h.2
    rw [hpc]
    exact Kraken.Effects.AllAcc.post (fun st' h ↦ post (g := .r12) (by decide) (by decide) st' (.inl h))
      (gen63 hp hb hnw hmG)
  · refine load_stepAt (hl (.inl ok191R)) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok191R hb hnw hmG)
      fun _ h ↦ h.2
    rw [hpc]
    exact Kraken.Effects.AllAcc.post (fun st' h ↦ post (g := .r12) (by decide) (by decide) st' (.inl h))
      (gen191 hp hb hnw hmG)
  · refine load_stepAt (hl (.inr ok195R)) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok195R hb hnw hmE)
      fun _ h ↦ h.2
    rw [hpc]
    exact Kraken.Effects.AllAcc.post (fun st' h ↦ post (g := .rax) (by decide) (by decide) st' (.inr h))
      (entry195 hp hb hnw hmE)
  · refine load_stepAt (hl (.inl ok207R)) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok207R hb hnw hmG)
      fun _ h ↦ h.2
    rw [hpc]
    exact Kraken.Effects.AllAcc.post (fun st' h ↦ post (g := .r12) (by decide) (by decide) st' (.inl h))
      (gen207 hp hb hnw hmG)

/-! ## The worker's places in a run -/

/-- **`drain`, entered with `x`, has ended for `t`**: at its return, RSP and the callee-saved registers as `drain`
leaves them, or at a stop entry. -/
def EndedT (x : MachineData) (t : Thr MachineState) : Prop :=
  (t.st.pc = retOf x ∧ rspOf t.st.data = rspOf x + 8#64 ∧
    ∀ g, calleeSaved g = true → reg t.st.data g = reg x g) ∨ AtStop t.st

/-- Thread `i` stands at `m` where `drain`, entered with `x`, has ended. -/
def Ended (r : Run (arch lib Call Spawn)) (i : Nat) (x : MachineData) (m : Nat) : Prop :=
  ∃ t, (r.s m).thr i = some t ∧ t.mode = .run ∧ EndedT x t

theorem ended_of {r : Run (arch lib Call Spawn)} {i : Nat} {x : MachineData} {J : DataMem → Prop} {m : Nat}
    {t : Thr MachineState} (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (h : DrainWalk.EndsAt x J t ((r.s m).view (arch lib Call Spawn) i)) : Ended r i x m :=
  ⟨t, ht, hr, h.imp (fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩) id⟩

/-- Thread `i` stands at a stop entry at `n`. -/
def StopAt (r : Run (arch lib Call Spawn)) (i n : Nat) : Prop :=
  ∃ t, (r.s n).thr i = some t ∧ AtStop t.st

/-- **Where a path not walked starts**: the run's start, or the parking (69). -/
def OffFrom (k : Nat) (r : Run (arch lib Call Spawn)) (i n : Nat) : Prop :=
  n = 0 ∨ ∃ t, (r.s n).thr i = some t ∧ t.st.pc = Host.addrOf (k + 69)

/-- **Where a path not walked comes back to the loop**: the spin's head (55), its count check (66), the entry
word's load (195). -/
def Back (k : Nat) (r : Run (arch lib Call Spawn)) (i m : Nat) : Prop :=
  ∃ t, (r.s m).thr i = some t ∧
    (t.st.pc = Host.addrOf (k + 55) ∨ t.st.pc = Host.addrOf (k + 66) ∨ t.st.pc = Host.addrOf (k + 195))

/-- **What a worker's places need**, worker `i` of the loop at `k` with the loop's RSP `sp`, the pool `p`, `T`
threads:
- `nwF`, `apart`: its loop frame does not wrap and is apart from the pool;
- `frame`: no move but its own steps changes its loop frame on its view (its stack is its own);
- `mapF`, `mapG`, `mapE`: its loop frame, the generation and the entry word are mapped on its view;
- `drain`: from each entry of `drain`, joined there, its buffer naming only its loop frame, `drain` is safe
  (`drain_safe`) up to every moment up to which the pool's invariant holds and before which `drain` has not ended
  (the site's obligation: `drain_of_window`);
- `off` (OPEN, the paths not walked: from the worker's start through `__tls_get_addr`, the thread handle and the
  `OnceLock` to the spin, 0-54; the parking, 69-188, with `Thread::new`, `pthread_setspecific` and the futex): from
  the start and from each parking, until the worker first stands again at 55, 66 or 195 and while it has not stood
  at a stop entry (after one, the pool's invariant is not claimed: `NoStopBefore`), its steps avoid the two
  words, and there it runs with the loop's RSP and the pool in R14. Its code accesses the pool only at the
  generation (offset 0) and at the parked flag (`576(%r14)`'s array), never the entry word (256) or `exited` (384);
  the functions it calls take no pointer to the pool. -/
structure WorkerHyp (k : Nat) (r : Run (arch lib Call Spawn)) (p sp : BitVec 64) (T i : Nat) : Prop where
  nwF : (wframe sp).toNat + 80 ≤ 2 ^ 64
  apart : Apart (wframe sp) 80 p poolBytes
  frame : ∀ m, ¬ IS r i m →
    RW sp ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)
  mapF : ∀ m, Mapped ((r.s m).view (arch lib Call Spawn) i) (wframe sp) 80
  mapG : ∀ m, Mapped ((r.s m).view (arch lib Call Spawn) i) (p + BitVec.ofNat 64 0) 8
  mapE : ∀ m, Mapped ((r.s m).view (arch lib Call Spawn) i) (p + BitVec.ofNat 64 256) 8
  drain : ∀ n t, (r.s n).thr i = some t → t.mode = .run →
    AtDrain k sp p (view t.st ((r.s n).view (arch lib Call Spawn) i)) → JoinedH r p i n →
    BufIn r i n (InRange (wframe sp) 80) → ∀ M, n ≤ M → (∀ m, m < M → PoolAt r p T m) →
    (∀ n', n ≤ n' → n' < M → ¬ Ended r i (view t.st ((r.s n).view (arch lib Call Spawn) i)).data n') →
    ∃ J, DrainWalk.SafeAt r i n (F := WordByte p) (view t.st ((r.s n).view (arch lib Call Spawn) i)).data J M
  off : ∀ n₀, OffFrom k r i n₀ → ∀ m, n₀ ≤ m → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
    (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') →
    (IS r i m → Lift.QuietAt r i (WordByte p) m) ∧
    (Back k r i (m + 1) → ∃ t, (r.s (m + 1)).thr i = some t ∧ t.mode = .run ∧ rspOf t.st.data = sp ∧
      reg t.st.data .r14 = p)
  /-- The pool's two words are no library bytes on its view. -/
  lw : WordsOff r p i

/-- **What the paths not walked leave buffered** (`Bo`, beside the loop frame): from the worker's start and from each
parking, up to the moment it stands again at 55, 66 or 195, while it has not stood at a stop entry (PoolOff's
`off_foot` is to give it). With `Bo` every byte it is trivial (`offBuf_all`). -/
def OffBuf (k : Nat) (r : Run (arch lib Call Spawn)) (i : Nat) (sp : BitVec 64) (Bo : BitVec 64 → Prop) : Prop :=
  ∀ n₀, OffFrom k r i n₀ → ∀ m, n₀ ≤ m → (∀ m', n₀ < m' → m' < m → ¬ Back k r i m') →
    (∀ m', n₀ ≤ m' → m' < m → ¬ StopAt r i m') → BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)

theorem offBuf_all {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {sp : BitVec 64} :
    OffBuf k r i sp fun _ ↦ True :=
  fun _ _ _ _ _ _ _ _ _ _ ↦ .inr trivial

/-- **A step of the worker's loop**: within `RW`, writing only its loop frame and reading only it, no library call
(`W` empty). -/
abbrev WA (lib : Int64 → Prop) (Call : LibCalls G)
    (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop) (tb sp : BitVec 64) :
    MachineState → (MachineState → Prop) → Prop :=
  Lift.StepA lib Call Spawn tb (fun q ↦ ¬ InRange (wframe sp) 80 q) (fun _ ↦ False) (InRange (wframe sp) 80) (RW sp)
    (fun _ ↦ True)

/-- **Where worker `i` stands at `m`**, ready for its next step. Out of `drain` and the paths not walked, its buffer
names only its loop frame and `Bo` (what the paths not walked may leave buffered). -/
inductive WPos (k : Nat) (r : Run (arch lib Call Spawn)) (p sp : BitVec 64) (Bo : BitVec 64 → Prop) (i m : Nat) :
    Prop
  /-- In a segment of its loop, not joined, on the way to a cut. -/
  | free (t : Thr MachineState) (s : MachineState) (mid : MachineState → Prop) :
      (r.s m).thr i = some t → t.mode = .run → At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s →
      WA lib Call Spawn t.tb sp s mid →
      (∀ s', mid s' → Eventually (WA lib Call Spawn t.tb sp) (CutF k sp p) s') →
      BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) → ¬ JoinedH r p i m → WPos k r p sp Bo i m
  /-- At a load of a pool word, not joined. -/
  | load (t : Thr MachineState) (j : Nat) :
      (r.s m).thr i = some t → t.mode = .run → j ∈ [63, 191, 195, 207] → WReg k sp p j t.st →
      BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) → ¬ JoinedH r p i m → WPos k r p sp Bo i m
  /-- At the join, not joined. -/
  | join (t : Thr MachineState) :
      (r.s m).thr i = some t → t.mode = .run → WReg k sp p 201 t.st →
      (reg t.st.data .rcx).toNat = (reg t.st.data .rax).toNat + 1 → (reg t.st.data .rax).toNat < 2 ^ 63 →
      BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) → ¬ JoinedH r p i m → WPos k r p sp Bo i m
  /-- After a successful join, joined, on the way into `drain`, writing and reading only its loop frame, its buffer
  naming only that. -/
  | into (t : Thr MachineState) (s : MachineState) (mid : MachineState → Prop) :
      (r.s m).thr i = some t → t.mode = .run → At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s →
      WA lib Call Spawn t.tb sp s mid →
      (∀ s', mid s' → Eventually (WA lib Call Spawn t.tb sp) (AtDrain k sp p) s') →
      BufIn r i m (InRange (wframe sp) 80) → JoinedH r p i m → WPos k r p sp Bo i m
  /-- In `drain` since its entry at `n`, joined there, its buffer there naming only its loop frame, quiet since, not
  ended. -/
  | drain (n : Nat) (t₀ : Thr MachineState) :
      n ≤ m → (r.s n).thr i = some t₀ → t₀.mode = .run →
      AtDrain k sp p (view t₀.st ((r.s n).view (arch lib Call Spawn) i)) → JoinedH r p i n →
      BufIn r i n (InRange (wframe sp) 80) →
      Lift.Quiet r i (WordByte p) n m →
      (∀ n', n ≤ n' → n' ≤ m → ¬ Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data n') →
      WPos k r p sp Bo i m
  /-- Back from `drain` at the exit, joined. -/
  | ret (t : Thr MachineState) :
      (r.s m).thr i = some t → t.mode = .run → WReg k sp p 205 t.st → JoinedH r p i m → WPos k r p sp Bo i m
  /-- At or after a stop entry. -/
  | stop (n₀ : Nat) : n₀ ≤ m → StopAt r i n₀ → WPos k r p sp Bo i m
  /-- On a path not walked, since `n₀`, not back yet, not joined. -/
  | off (n₀ : Nat) : n₀ ≤ m → OffFrom k r i n₀ → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
      ¬ JoinedH r p i m → WPos k r p sp Bo i m

section
variable {k : Nat} {r : Run (arch lib Call Spawn)} {p sp : BitVec 64} {T i : Nat} {Bo : BitVec 64 → Prop}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (hp : Placed Closure0Closure1Closure12.code k) (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
  (hnw : NoWrap p poolBytes) (W : WorkerHyp k r p sp T i)

omit [Host] in
theorem rw_refl (d : DataMem) : RW sp d d := fun _ _ ↦ rfl

omit [Host] in
theorem rw_trans {a b c : DataMem} (h₁ : RW sp a b) (h₂ : RW sp b c) : RW sp a c := Ag.trans h₁ h₂

include hlib in
/-- A run of the loop's frame is a run within `RW` writing and reading only the frame. -/
theorem wsegA {tb : BitVec 64} {Q : MachineState → Prop} {s : MachineState} (h : Eventually (WAcc sp) Q s) :
    Eventually (WA lib Call Spawn tb sp) Q s :=
  Lift.eventually_stepA hlib (fun _ _ h ↦ h) (fun _ _ _ _ h h₁ h₂ hag ↦ Lift.ag_resp h h₁ h₂ hag)
    (fun _ h ↦ mem_bytesOf h) (fun _ hq ↦ hq) h

/-- **Ready from a segment to a cut**, not joined. -/
theorem ready_seg {m : Nat} {t : Thr MachineState} {s : MachineState} (ht : (r.s m).thr i = some t)
    (hr : t.mode = .run) (hat : At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s)
    (he : Eventually (WA lib Call Spawn t.tb sp) (CutF k sp p) s)
    (hb : BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)) (hn : ¬ JoinedH r p i m) :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp Bo i m := by
  cases he with
  | step _ mid hs hrest => exact .free t s mid ht hr hat hs hrest hb hn
  | done _ hQ =>
    rcases hQ with h | h | h | h | h | h
    · exact .load t 63 ht hr (by decide) (wreg_of_wat hat h) hb hn
    · exact .load t 191 ht hr (by decide) (wreg_of_wat hat h) hb hn
    · exact .load t 195 ht hr (by decide) (wreg_of_wat hat h) hb hn
    · exact .load t 207 ht hr (by decide) (wreg_of_wat hat h) hb hn
    · exact .off m (Nat.le_refl _) (.inr ⟨t, ht, (wreg_of_wat hat h).1⟩) (fun _ h1 h2 ↦ absurd h2 (by omega)) hn
    · obtain ⟨-, hrg, -⟩ := at_regs hat
      refine .join t ht hr (wreg_of_wat hat h.1) ?_ ?_ hb hn
      · show (t.st.data.regs.get64 .rcx).toNat = (t.st.data.regs.get64 .rax).toNat + 1
        rw [hrg]; exact h.2.1
      · show (t.st.data.regs.get64 .rax).toNat < 2 ^ 63
        rw [hrg]; exact h.2.2

include hp hlib W in
/-- **Ready from the loop's place `j`** on the worker's own state, not joined: at 55, 64, 66, 192, 196, 206, 208
by the walks, or at a load. -/
theorem ready_at {m : Nat} {t : Thr MachineState} (ht : (r.s m).thr i = some t) (hr : t.mode = .run) {j : Nat}
    (hj : j ∈ [55, 64, 66, 192, 196, 206, 208]) (hw : WReg k sp p j t.st)
    (hb : BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)) (hn : ¬ JoinedH r p i m) :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp Bo i m := by
  have hat : At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) (view t.st ((r.s m).view (arch lib Call Spawn) i)) :=
    ⟨rfl, rw_refl _⟩
  have hu := wat_of_wreg hw (W.mapF m)
  refine ready_seg ht hr hat (wsegA hlib ?_) hb hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut55 hp W.nwF hu
  · exact cut64 hp W.nwF hu
  · exact cut66 hp W.nwF hu
  · exact cut192 hp W.nwF hu
  · exact cut196 hp W.nwF hu
  · exact cut206 hp W.nwF hu
  · exact cut208 hp W.nwF hu

/-- `drain`'s entry from the loop, transported to the worker's own state on its view. -/
theorem atDrain_of {t : Thr MachineState} {s : MachineState} {d : DataMem} (hat : At (RW sp) t d s)
    (h : AtDrain k sp p s) (hm : Mapped d (wframe sp) 80) : AtDrain k sp p (view t.st d) := by
  obtain ⟨hpc, hrg, -⟩ := at_regs hat
  have hrsp : rspOf t.st.data = sp - 8#64 := by
    show t.st.data.regs.get64 .rsp = _; rw [hrg]; exact h.2.2.1
  refine ⟨hpc.trans h.1, ?_, hrsp, ?_, ?_, hm⟩
  · refine (ProverX64V3Clmul.Runtime.retOf_congr (m := s.data) ?_ fun j hj ↦ ?_).trans h.2.1
    · show t.st.data.regs.get64 .rsp = s.data.regs.get64 .rsp; rw [hrg]
    · have hq : InRange (wframe sp) 80 (rspOf s.data + BitVec.ofNat 64 j) := by
        rw [h.2.2.1]; exact in_lt (by omega) (by decide)
      exact (hat.2 _ (.inl hq)).symm
  · show t.st.data.regs.get64 .rdi = p; rw [hrg]; exact h.2.2.2.1
  · show t.st.data.regs.get64 .r14 = p; rw [hrg]; exact h.2.2.2.2.1

/-- **Ready in `drain`**: ended at `m` (back at the exit, or at a stop entry), or still in it. -/
theorem ready_drain (hlw : WordsOff r p i) {m n : Nat} {t₀ : Thr MachineState} (hnm : n ≤ m)
    (ht₀ : (r.s n).thr i = some t₀)
    (hr₀ : t₀.mode = .run) (hd : AtDrain k sp p (view t₀.st ((r.s n).view (arch lib Call Spawn) i)))
    (hjn : JoinedH r p i n) (hbn : BufIn r i n (InRange (wframe sp) 80)) (hq : Lift.Quiet r i (WordByte p) n m)
    (hne : ∀ n', n ≤ n' → n' < m → ¬ Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data n') :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp Bo i m := by
  by_cases hE : Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data m
  · obtain ⟨t, ht, hr, ⟨hpc, hrsp, hcs⟩ | hst⟩ := hE
    · have hJ := joinedH_stays hlw hjn (m - n) (by rwa [Nat.add_sub_cancel' hnm])
      rw [Nat.add_sub_cancel' hnm] at hJ
      refine .ret t ht hr ⟨hpc.trans hd.2.1, ?_, (hcs .r14 rfl).trans hd.2.2.2.2.1⟩ hJ
      rw [hrsp, hd.2.2.1, BitVec.sub_add_cancel]
    · exact .stop m (Nat.le_refl _) ⟨t, ht, hst⟩
  · exact .drain n t₀ hnm ht₀ hr₀ hd hjn hbn hq fun n' h1 h2 ↦ by
      rcases Nat.lt_or_ge n' m with h | h
      · exact hne n' h1 h
      · rw [show n' = m by omega]; exact hE

include W in
/-- **Ready on the way into `drain`**, joined. -/
theorem ready_into {m : Nat} {t : Thr MachineState} {s : MachineState} (ht : (r.s m).thr i = some t)
    (hr : t.mode = .run) (hat : At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s)
    (he : Eventually (WA lib Call Spawn t.tb sp) (AtDrain k sp p) s) (hb : BufIn r i m (InRange (wframe sp) 80))
    (hj : JoinedH r p i m) :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp Bo i m := by
  cases he with
  | step _ mid hs hrest => exact .into t s mid ht hr hat hs hrest hb hj
  | done _ hQ =>
    exact ready_drain W.lw (Nat.le_refl _) ht hr (atDrain_of hat hQ (W.mapF m)) hj hb DrainWalk.quiet_nil
      fun _ h1 h2 ↦ absurd h2 (by omega)

include hp hlib W in
/-- **Ready on a path not walked**: back at 55, 66 or 195 at `m`, or still on it. -/
theorem ready_off {m n₀ : Nat} (hle : n₀ ≤ m) (hfrom : OffFrom k r i n₀)
    (hnb : ∀ m', n₀ < m' → m' < m → ¬ Back k r i m') (hns : ∀ m', n₀ ≤ m' → m' < m → ¬ StopAt r i m')
    (hb : BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)) (hn : ¬ JoinedH r p i m) :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp Bo i m := by
  by_cases hB : n₀ < m ∧ Back k r i m
  · obtain ⟨hlt, t', ht', hpc⟩ := hB
    obtain ⟨t, ht, hr, hrsp, h14⟩ := (W.off n₀ hfrom (m - 1) (by omega) (fun m' h1 h2 ↦ hnb m' h1 (by omega))
      fun m' h1 h2 ↦ hns m' h1 (by omega)).2
      (by rw [show m - 1 + 1 = m by omega]; exact ⟨t', ht', hpc⟩)
    rw [show m - 1 + 1 = m by omega] at ht
    rw [Option.some.inj (ht'.symm.trans ht)] at hpc
    rcases hpc with hpc | hpc | hpc
    · exact ready_at hp hlib W ht hr (by decide) ⟨hpc, hrsp, h14⟩ hb hn
    · exact ready_at hp hlib W ht hr (by decide) ⟨hpc, hrsp, h14⟩ hb hn
    · exact .load t 195 ht hr (by decide) ⟨hpc, hrsp, h14⟩ hb hn
  · exact .off n₀ hle hfrom (fun m' h1 h2 ↦ by
      rcases Nat.lt_or_ge m' m with h | h
      · exact hnb m' h1 h
      · rw [show m' = m by omega]; exact fun hb ↦ hB ⟨by omega, hb⟩) hn

/-- A quiet step leaves every status. -/
theorem joinedH_quiet (hlw : WordsOff r p i) {m : Nat} (hIS : IS r i m) (hq : Lift.QuietAt r i (WordByte p) m) :
    JoinedH r p i (m + 1) ↔ JoinedH r p i m :=
  let ⟨he, hx⟩ := wordsSame_of_quietAt hIS.2 hq (hlw (m + 1))
  joinedH_same he hx

/-- The status after a move that is quiet if it is the worker's step. -/
theorem joinedH_next (hlw : WordsOff r p i) {m : Nat} (hq : IS r i m → Lift.QuietAt r i (WordByte p) m) :
    JoinedH r p i (m + 1) ↔ JoinedH r p i m := by
  by_cases hIS : IS r i m
  · exact joinedH_quiet hlw hIS (hq hIS)
  · exact joinedH_other hIS

include hsys hsp in
/-- **A worker's step within a rely, in the run**: quiet on the words, its state after it an end of the step. -/
theorem stepAt_run {R : DataMem → DataMem → Prop} {F : BitVec 64 → Prop} {m : Nat} {t : Thr MachineState}
    {s : MachineState} {mid : MachineState → Prop} (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hat : At R t ((r.s m).view (arch lib Call Spawn) i) s) (hs : StepAt lib Call Spawn t.tb F R (fun _ ↦ True) s mid)
    (hIS : IS r i m) :
    Lift.QuietAt r i F m ∧ ∃ l m₁, (r.s (m + 1)).thr i = some { t with st := l } ∧
      mid ⟨m₁, l.pc⟩ ∧ At R { t with st := l } ((r.s (m + 1)).view (arch lib Call Spawn) i) ⟨m₁, l.pc⟩ ∧
      l.data.regs = m₁.regs := by
  obtain ⟨l, hl, -, ⟨m₁, hm₁, hR₁, heq₁⟩, hk, hbuf⟩ :=
    (Lift.can_step_buf hsys hsp ht rfl hr hat trivial hs).2 _ hIS.2 trivial
  have hrg := congrArg MachineData.regs heq₁
  exact ⟨⟨hk, hbuf⟩, l, m₁, hl, hm₁, Lift.at_end hR₁ heq₁, hrg⟩

include hsys hsp hp hlib hnw W in
/-- **A worker's step from where it stands**: it is a `WStep` unless the worker has stood at a stop entry, and the
worker stands somewhere after it. -/
theorem wpos_step (hob : OffBuf k r i sp Bo) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8) (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8)
    (hi : 1 ≤ i) (hT : i < T) {m : Nat} (hpool : ∀ m' ≤ m, PoolAt r p T m')
    (h : WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp Bo i m) :
    (IS r i m → (∀ n₀ ≤ m, ¬ StopAt r i n₀) → WStep k r p i m) ∧
      WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp Bo i (m + 1) := by
  cases h with
  | free t s mid ht hr hat hs hrest hb hn =>
    by_cases hIS : IS r i m
    · obtain ⟨hqf, l, m₁, hl, hm₁, hat', -⟩ := stepAt_run hsys hsp ht hr hat hs.1 hIS
      have hq : Lift.QuietAt r i (WordByte p) m :=
        DrainWalk.quietAt_anti r i (fun q hq ↦ words_not_wframe W.apart hnw W.nwF hq) hqf
      have hb' : BufIn r i (m + 1) (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) := bufIn_next hb fun _ e he ↦
        (hqf.2 e he).imp id fun h y hy ↦ .inl (Classical.byContradiction (h y hy))
      exact ⟨fun _ _ ↦ .inl hq, ready_seg hl hr hat' (hrest _ hm₁) hb'
        (by rw [joinedH_quiet W.lw hIS hq]; exact hn)⟩
    · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
      exact ⟨fun h _ ↦ absurd h hIS, .free t s mid ht' hr
        (Lift.At.move (R := RW sp) (fun _ _ _ h₁ h₂ ↦ rw_trans h₁ h₂) hat (W.frame m hIS)) hs hrest
        (bufIn_next hb fun h ↦ absurd h hIS) (by rw [joinedH_other hIS]; exact hn)⟩
  | load t j ht hr hj hw hb hn =>
    by_cases hIS : IS r i m
    · have hs := load_at (lib := lib) (Call := Call) (Spawn := Spawn) (tb := t.tb)
        (F := fun q ↦ WordByte p q ∨ ¬ (InRange (wframe sp) 80 q ∨ Bo q)) hp hlib hnw hj hw (W.mapG m) (W.mapE m)
      have hat : At (fun d₁ d₂ ↦ d₂ = d₁) t ((r.s m).view (arch lib Call Spawn) i)
          (view t.st ((r.s m).view (arch lib Call Spawn) i)) := ⟨rfl, rfl⟩
      obtain ⟨hqf, l, m₁, hl, ⟨hw', -⟩, -, hrg⟩ := stepAt_run hsys hsp ht hr hat hs hIS
      have hq : Lift.QuietAt r i (WordByte p) m := DrainWalk.quietAt_anti r i (fun _ hq ↦ .inl hq) hqf
      have hb' : BufIn r i (m + 1) (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) := bufIn_next hb fun _ e he ↦
        (hqf.2 e he).imp id fun h y hy ↦ Classical.byContradiction fun hn ↦ h y hy (.inr hn)
      have hn' : ¬ JoinedH r p i (m + 1) := by rw [joinedH_quiet W.lw hIS hq]; exact hn
      have hwl : WReg k sp p (j + 1) l := ⟨hw'.1, by
        show l.data.regs.get64 .rsp = sp; rw [hrg]; exact hw'.2.1, by
        show l.data.regs.get64 .r14 = p; rw [hrg]; exact hw'.2.2⟩
      refine ⟨fun _ _ ↦ .inl hq, ready_at hp hlib W hl hr ?_ hwl hb' hn'⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> decide
    · exact ⟨fun h _ ↦ absurd h hIS, .load t j ((Lift.not_step_keeps r hIS).2 t ht hr) hr hj hw
        (bufIn_next hb fun h ↦ absurd h hIS) (by rw [joinedH_other hIS]; exact hn)⟩
  | join t ht hr hw hcx hax hb0 hn =>
    by_cases hIS : IS r i m
    · refine ⟨fun _ _ ↦ .inr (.inl ⟨t, ht, hr, hw.1, hw.2.2, hcx, hax, hn⟩), ?_⟩
      obtain ⟨-, l, hl, hpc', hrg, hcase⟩ :=
        join_step hsys hsp hp ht hr hw.1 hl201 hw.2.2 hnw (hmapE m) hcx hIS.2
      have hwl : WReg k sp p 202 l := ⟨hpc', (hrg .rsp (by decide)).trans hw.2.1, (hrg .r14 (by decide)).trans hw.2.2⟩
      have hu := wat_of_wreg hwl (W.mapF (m + 1))
      have hat : At (RW sp) { t with st := l } ((r.s (m + 1)).view (arch lib Call Spawn) i)
          (view l ((r.s (m + 1)).view (arch lib Call Spawn) i)) := ⟨rfl, rw_refl _⟩
      -- the join drains the buffer
      have hb : ∀ B, BufIn r i (m + 1) B := by
        have h0 := direct_empty hsp ht hr (by rw [hw.1]; exact hl201)
          (fun e ↦ hl201 (by rw [← hw.1, e]; exact hsys)) (flushAt_lock (hp.1.getElem?_of joinD_at rfl) hw.1)
          (show Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)) from hIS.2)
        intro B e he; rw [h0] at he; cases he
      rcases hcase with ⟨hz, -, he, -⟩ | ⟨hz, hmem⟩
      · exact ready_into W hl hr hat (wsegA hlib (into202 hp W.nwF hu hz)) (hb _)
          (joinedH_join hIS he)
      · have hj : JoinedH r p i (m + 1) ↔ JoinedH r p i m :=
          joinedH_same (by simp only [wordsAt, hmem]) (by simp only [wordsAt, hmem])
        exact ready_seg hl hr hat (wsegA hlib (cut202 hp W.nwF hu hz)) (hb _) (by rw [hj]; exact hn)
    · exact ⟨fun h _ ↦ absurd h hIS, .join t ((Lift.not_step_keeps r hIS).2 t ht hr) hr hw hcx hax
        (bufIn_next hb0 fun h ↦ absurd h hIS) (by rw [joinedH_other hIS]; exact hn)⟩
  | into t s mid ht hr hat hs hrest hb hj =>
    by_cases hIS : IS r i m
    · obtain ⟨hqf, l, m₁, hl, hm₁, hat', -⟩ := stepAt_run hsys hsp ht hr hat hs.1 hIS
      have hq : Lift.QuietAt r i (WordByte p) m :=
        DrainWalk.quietAt_anti r i (fun q hq ↦ words_not_wframe W.apart hnw W.nwF hq) hqf
      have hb' : BufIn r i (m + 1) (InRange (wframe sp) 80) := bufIn_next hb fun _ e he ↦
        (hqf.2 e he).imp id fun h y hy ↦ Classical.byContradiction (h y hy)
      exact ⟨fun _ _ ↦ .inl hq, ready_into W hl hr hat' (hrest _ hm₁) hb'
        (by rw [joinedH_quiet W.lw hIS hq]; exact hj)⟩
    · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
      exact ⟨fun h _ ↦ absurd h hIS, .into t s mid ht' hr
        (Lift.At.move (R := RW sp) (fun _ _ _ h₁ h₂ ↦ rw_trans h₁ h₂) hat (W.frame m hIS)) hs hrest
        (bufIn_next hb fun h ↦ absurd h hIS) (by rw [joinedH_other hIS]; exact hj)⟩
  | drain n t₀ hnm ht₀ hr₀ hd hjn hbn hq hne =>
    obtain ⟨J, hsafe⟩ := W.drain n t₀ ht₀ hr₀ hd hjn hbn (m + 1) (by omega) (fun m' h ↦ hpool m' (by omega))
      fun n' h1 h2 ↦ hne n' h1 (by omega)
    have hq' : Lift.Quiet r i (WordByte p) n (m + 1) := by
      rcases hsafe with ⟨hq', -⟩ | ⟨n', h1, h2, hq', -, t', ht', hr', hend⟩
      · exact hq'
      · rcases Nat.lt_or_ge m n' with h | h
        · rwa [show n' = m + 1 by omega] at hq'
        · exact absurd (ended_of ht' hr' hend) (hne n' h1 h)
    exact ⟨fun hIS _ ↦ .inl (hq' m hnm (Nat.lt_succ_self m) hIS),
      ready_drain W.lw (by omega) ht₀ hr₀ hd hjn hbn hq' fun n' h1 h2 ↦ hne n' h1 (by omega)⟩
  | ret t ht hr hw hj =>
    by_cases hIS : IS r i m
    · refine ⟨fun _ _ ↦ .inr (.inr ⟨t, ht, hr, hw.1, hw.2.2, hj⟩), ?_⟩
      obtain ⟨-, ⟨l, hl, hpc', hrg⟩, he, hx⟩ := exit_step hsys hsp hp ht hr hw.1 hl205 hw.2.2 hnw (hmapX m)
        (exited_lt hi hT hj (hpool m (Nat.le_refl _))) hIS.2
      -- the exit drains the buffer
      have hb : BufIn r i (m + 1) (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) := by
        have h0 := direct_empty hsp ht hr (by rw [hw.1]; exact hl205)
          (fun e ↦ hl205 (by rw [← hw.1, e]; exact hsys)) (flushAt_lock (hp.1.getElem?_of exitD_at rfl) hw.1)
          (show Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)) from hIS.2)
        intro e he; rw [h0] at he; cases he
      exact ready_at hp hlib W hl hr (by decide) ⟨hpc', (hrg .rsp).trans hw.2.1, (hrg .r14).trans hw.2.2⟩ hb
        (joinedH_exit hIS he hx)
    · exact ⟨fun h _ ↦ absurd h hIS, .ret t ((Lift.not_step_keeps r hIS).2 t ht hr) hr hw
        (by rw [joinedH_other hIS]; exact hj)⟩
  | stop n₀ hle hst =>
    exact ⟨fun _ hns ↦ absurd hst (hns n₀ hle), .stop n₀ (by omega) hst⟩
  | off n₀ hle hfrom hnb hn =>
    by_cases hS : ∃ m', n₀ ≤ m' ∧ m' ≤ m ∧ StopAt r i m'
    · obtain ⟨m', -, h2, hst⟩ := hS
      exact ⟨fun _ hns ↦ absurd hst (hns m' h2), .stop m' (by omega) hst⟩
    have hns : ∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m' := fun m' h1 h2 h ↦ hS ⟨m', h1, h2, h⟩
    have hq := (W.off n₀ hfrom m hle hnb hns).1
    exact ⟨fun hIS _ ↦ .inl (hq hIS), ready_off hp hlib W (by omega) hfrom
      (fun m' h1 h2 ↦ hnb m' h1 (by omega)) (fun m' h1 h2 ↦ hns m' h1 (by omega))
      (hob n₀ hfrom (m + 1) (by omega) (fun m' h1 h2 ↦ hnb m' h1 (by omega)) fun m' h1 h2 ↦ hns m' h1 (by omega))
      (by rw [joinedH_next W.lw hq]; exact hn)⟩

include hsys hsp hp hlib hnw W in
/-- **Where the worker stands, at every moment up to `M`** up to which the pool's invariant holds. -/
theorem wpos_upto (hob : OffBuf k r i sp Bo) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8) (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8)
    (hi : 1 ≤ i) (hT : i < T) {M : Nat} (hpool : ∀ m' ≤ M, PoolAt r p T m') :
    ∀ m ≤ M, WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp Bo i m := by
  intro m
  induction m with
  | zero => exact fun _ ↦ .off 0 (Nat.le_refl _) (.inl rfl) (fun _ h1 h2 ↦ absurd h2 (by omega)) id
  | succ m ih =>
    intro hm
    exact (wpos_step hsys hsp hp hlib hnw W hob hl201 hl205 hmapE hmapX hi hT (fun m' h ↦ hpool m' (by omega))
      (ih (by omega))).2

end

/-- **Every worker's step is a `WStep`** once the pool's invariant has held up to it and the worker has not stood at
a stop entry: the premise of `poolInv_run_workers`, and of the opening windows' moves (`Pool/Window.lean`). -/
theorem worker_wstep (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205))) {r : Run (arch lib Call Spawn)}
    {p : BitVec 64} (hnw : NoWrap p poolBytes) (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8)
    (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8) {T : Nat}
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
    (sp : Nat → BitVec 64) (hW : ∀ i, 1 ≤ i → i < T → WorkerHyp k r p (sp i) T i) :
    ∀ m, (∀ m' ≤ m, PoolAt r p T m') → (∀ n₀ ≤ m, ¬ StopAt r (r.who m) n₀) → 1 ≤ r.who m →
      Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → WStep k r p (r.who m) m :=
  fun m hpool hns hi hs ↦
  (wpos_step hsys hsp hp hlib hnw (hW _ hi (hT m hs)) offBuf_all hl201 hl205 hmapE hmapX hi (hT m hs) hpool
    (wpos_upto hsys hsp hp hlib hnw (hW _ hi (hT m hs)) offBuf_all hl201 hl205 hmapE hmapX hi (hT m hs) hpool m
      (Nat.le_refl _))).1 ⟨rfl, hs⟩ hns

/-- **No worker has stood at a stop entry before `M`**: the pool's invariant is proved up to the first stop. -/
def NoStopBefore (r : Run (arch lib Call Spawn)) (T M : Nat) : Prop :=
  ∀ m < M, ∀ i, 1 ≤ i → i < T → ¬ StopAt r i m

/-- **The pool's invariant along a run, the workers' places tracked, up to the first stop**: it holds at every
moment `M` before which no worker has stood at a stop entry (`NoStopBefore`), when it holds at the start, every step
is by a thread below `T`, thread 0's steps keep it (the sites' obligation), every worker `i` has its premises
(`WorkerHyp`, its loop RSP `sp i`), and the entry word stays below `2^63 - 1` (`JoinsBounded`, OPEN, internal). -/
theorem poolInv_run_loop (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = [])
    (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205))) (r : Run (arch lib Call Spawn))
    {p : BitVec 64} (hnw : NoWrap p poolBytes) (hmapE : ∀ m, Mapped (r.s m).mem (entryAt p) 8)
    (hmapX : ∀ m, Mapped (r.s m).mem (exitedAt p) 8) {T : Nat} (hjb : JoinsBounded r p T) (h0 : PoolAt r p T 0)
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
    (hsite : ∀ m, (∀ m' ≤ m, PoolAt r p T m') → r.who m = 0 →
      Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → PoolAt r p T (m + 1))
    (sp : Nat → BitVec 64) (hW : ∀ i, 1 ≤ i → i < T → WorkerHyp k r p (sp i) T i) :
    ∀ M, NoStopBefore r T M → PoolAt r p T M := fun M hM ↦
  poolInv_run_workers hsys hsp hp hl201 hl205 r hnw hmapE hmapX hjb h0 hT (fun i h1 h2 ↦ (hW i h1 h2).lw)
    (fun m _ ↦ hsite m)
    (fun m hm hpool hi hs ↦ worker_wstep hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT sp hW m hpool
      (fun n₀ hn ↦ hM n₀ (by omega) _ hi (hT m hs)) hi hs) (fun m hm j h1 h2 ↦ hM m hm j h1 h2) M (Nat.le_refl _)

end

end ProverAsm.Threads.Pool
