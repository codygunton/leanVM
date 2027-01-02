import ProverX64V3Clmul.Runtime.Threads.Pool.Rely
import ProverX64V3Clmul.Runtime.Threads.Pool.Loads
import ProverX64V3Clmul.Runtime.Threads.Pool.SegsR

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

At every place of the loop the worker also keeps the loop's fixed registers and frame words (`WRegs`, the loop's
`cura` and `q56`), and in the spin the word at `64(%rsp)` is R13 (`W64`): the walks' leaves show them
(`Pool/SegsR.lean`), `drain` keeps RBX and RBP (callee-saved) and clears DF (`EndedT`), its steps keep the two frame
words (`WorkerHyp.drainW`), and the paths not walked give them back (`WorkerHyp.off`). So at each parking (69) the
worker stands where PoolOff's `ParkAt` holds (`OffFrom`, `Pool/WRegs.lean`'s `parkAt_of`).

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

/-- The cuts of a worker that is not joined: the loads, the parking, the join; the loop's fixed registers and frame
words kept, and in the spin (63, 69) the word at `sp + 64` R13. -/
def CutF (k : Nat) (sp p cura q56 : BitVec 64) (st : MachineState) : Prop :=
  WRegs sp cura q56 st st.data.dmem ∧ ((WAt k sp p 63 st ∧ W64 sp st st.data.dmem) ∨ WAt k sp p 191 st ∨
    WAt k sp p 195 st ∨ WAt k sp p 207 st ∨ (WAt k sp p 69 st ∧ W64 sp st st.data.dmem) ∨ AtJoin k sp p st)

/-- The loop's frame words of `WRegs` on `d`. -/
def FWords (sp cura q56 : BitVec 64) (d : DataMem) : Prop :=
  WordAt d (sp + 16#64) 8 cura.toNat ∧ WordAt d (sp + 56#64) 8 q56.toNat

/-- The bytes of the loop's frame words of `WRegs`. -/
def FWordByte (sp q : BitVec 64) : Prop := InRange (sp + 16#64) 8 q ∨ InRange (sp + 56#64) 8 q

/-- `drain`'s entry from the loop, the fixed registers and frame words kept, R12 `g` if `d`. -/
def DrainR (k : Nat) (sp p cura q56 g : BitVec 64) (d : Bool) (st : MachineState) : Prop :=
  AtDrain k sp p st ∧ WRegs sp cura q56 st st.data.dmem ∧ (d = true → reg st.data .r12 = g)

open NativeRustcX64.Sym in
/-- The walk's ZF condition, read off the start state. -/
theorem zf_eval {sp : BitVec 64} {u : MachineData} {ret : BitVec 64} {v : Bool}
    (h : SBool.flagZF.not.eval (envW sp u ret) = v) : u.status.zf = !v := by
  cases v <;> simpa [SBool.eval, envW, Env.ofMachine] using h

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

/-! ## The fixed registers and frame words, moved -/

omit [Host] in
theorem rw_word {sp : BitVec 64} {d d' : DataMem} (hd : RW sp d d') {o : Nat} (ho : o + 8 ≤ 80) {a : BitVec 64}
    (ha : ∀ i, a + BitVec.ofNat 64 i = wframe sp + BitVec.ofNat 64 (o + i)) {v : Nat} (h : WordAt d a 8 v) :
    WordAt d' a 8 v :=
  wordAt_congr (fun i hi ↦ by rw [ha]; exact (hd _ (.inl (in_lt (by omega) (by decide)))).symm) h

/-- **`WRegs` moves** to a state with the same RBX, RBP and DF, on a view that agrees on the loop's frame. -/
theorem wregs_move {sp cura q56 : BitVec 64} {st st' : MachineState} {d d' : DataMem} (hd : RW sp d d')
    (hbx : reg st'.data .rbx = reg st.data .rbx) (hbp : reg st'.data .rbp = reg st.data .rbp)
    (hdf : st'.data.df = st.data.df) (h : WRegs sp cura q56 st d) : WRegs sp cura q56 st' d' :=
  ⟨hbx.trans h.1, hbp.trans h.2.1, hdf.trans h.2.2.1, rw_word hd (by decide) sp16 h.2.2.2.1,
    rw_word hd (by decide) sp56 h.2.2.2.2⟩

omit [Host] in
/-- **`W64` moves** to a state with the same R13, on a view that agrees on the loop's frame. -/
theorem w64_move {sp : BitVec 64} {st st' : MachineState} {d d' : DataMem} (hd : RW sp d d')
    (h13 : reg st'.data .r13 = reg st.data .r13) (h : W64 sp st d) : W64 sp st' d' := by
  unfold W64; rw [h13]; exact rw_word hd (by decide) sp64 h

omit [Host] in
/-- **The frame words move** to a view that agrees on their bytes. -/
theorem fwords_move {sp cura q56 : BitVec 64} {d d' : DataMem}
    (hd : ∀ q, FWordByte sp q → d'.get? q = d.get? q) (h : FWords sp cura q56 d) : FWords sp cura q56 d' :=
  ⟨wordAt_congr (fun _ hi ↦ hd _ (.inl (in_lt hi (by decide)))) h.1,
    wordAt_congr (fun _ hi ↦ hd _ (.inr (in_lt hi (by decide)))) h.2⟩

/-- `WRegs` of the abstract state `s` of a thread standing at `s`, on its view. -/
theorem wregs_of_at {sp cura q56 : BitVec 64} {t : Thr MachineState} {d : DataMem} {s : MachineState}
    (hat : At (RW sp) t d s) (h : WRegs sp cura q56 s s.data.dmem) : WRegs sp cura q56 t.st d :=
  wregs_move hat.2 (congrArg (·.data.regs.get64 .rbx) hat.1) (congrArg (·.data.regs.get64 .rbp) hat.1)
    (congrArg (·.data.df) hat.1) h

omit [Host] in
/-- `W64` of the abstract state `s` of a thread standing at `s`, on its view. -/
theorem w64_of_at {sp : BitVec 64} {t : Thr MachineState} {d : DataMem} {s : MachineState}
    (hat : At (RW sp) t d s) (h : W64 sp s s.data.dmem) : W64 sp t.st d :=
  w64_move hat.2 (congrArg (·.data.regs.get64 .r13) hat.1) h

/-! ## The segments to the cuts -/

section
variable {k : Nat} {sp p : BitVec 64} (hp : Placed Closure0Closure1Closure12.code k)
  (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

variable {cura q56 : BitVec 64}

theorem cut55 {u : MachineState} (hu : WAt k sp p 55 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (CutF k sp p cura q56) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ ⟨h.2.1, .inl ⟨h.1, h.2.2⟩⟩) (spin55R hp hnw hu hr)

theorem cut64 {u : MachineState} (hu : WAt k sp p 64 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h64 : W64 sp u u.data.dmem) : Eventually (WAcc sp) (CutF k sp p cura q56) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨hr', h⟩ ↦ ⟨hr', h.elim (fun h ↦ .inr (.inr (.inl h)))
    fun h ↦ h.elim .inl fun h ↦ .inr (.inr (.inr (.inr (.inl h))))⟩) (spin64R hp hnw hu hr h64)

theorem cut66 {u : MachineState} (hu : WAt k sp p 66 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (h64 : W64 sp u u.data.dmem) : Eventually (WAcc sp) (CutF k sp p cura q56) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨hr', h⟩ ↦ ⟨hr', h.elim .inl fun h ↦ .inr (.inr (.inr (.inr (.inl h))))⟩)
    (spin66R hp hnw hu hr h64)

theorem cut192 {u : MachineState} (hu : WAt k sp p 192 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (CutF k sp p cura q56) u :=
  eventually_trans _ _ _ _ (seen192R hp hnw hu hr) fun _ ⟨hr', h⟩ ↦
    h.elim (fun h ↦ cut55 hp hnw h hr') fun h ↦ .done _ ⟨hr', .inr (.inr (.inl h))⟩

theorem cut196 {u : MachineState} (hu : WAt k sp p 196 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (CutF k sp p cura q56) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨hr', h⟩ ↦ ⟨hr', h.elim (fun h ↦ .inr (.inl h))
    fun h ↦ .inr (.inr (.inr (.inr (.inr h))))⟩) (try196R hp hnw hu hr)

theorem cut206 {u : MachineState} (hu : WAt k sp p 206 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (CutF k sp p cura q56) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ ⟨h.2, .inr (.inr (.inr (.inl h.1)))⟩) (back206R hp hnw hu hr)

theorem cut208 {u : MachineState} (hu : WAt k sp p 208 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (WAcc sp) (CutF k sp p cura q56) u :=
  eventually_trans _ _ _ _ (seen208R hp hnw hu hr) fun _ ⟨hr', h⟩ ↦
    h.elim (fun h ↦ cut55 hp hnw h hr') fun h ↦ .done _ ⟨hr', .inr (.inr (.inl h))⟩

/-- After a failed join (ZF clear): to a cut. -/
theorem cut202 {u : MachineState} (hu : WAt k sp p 202 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (hz : u.data.status.zf = false) : Eventually (WAcc sp) (CutF k sp p cura q56) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨hr', h⟩ ↦ by
      rcases h with ⟨-, h | h⟩ | ⟨h, -⟩
      · exact ⟨hr', .inr (.inl h)⟩
      · exact ⟨hr', .inr (.inr (.inr (.inr (.inr h))))⟩
      · rw [hz] at h; cases h)
    (after202R hp hnw hu hr)

/-- After a successful join (ZF set): into `drain`, R12 kept. -/
theorem into202 {u : MachineState} (hu : WAt k sp p 202 u) (hr : WRegs sp cura q56 u u.data.dmem)
    (hz : u.data.status.zf = true) :
    Eventually (WAcc sp) (DrainR k sp p cura q56 (reg u.data .r12) true) u :=
  wwalkR (ret := (Host.addrOf (k + 205)).toBitVec) hp hnw after202 hu hr ⟨trivial, trivial, rfl, trivial⟩
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ _ ↦ absurd ((zf_eval hc.2.1).symm.trans hz) (by decide),
      fun _ ⟨_, hc, _⟩ _ ↦ absurd ((zf_eval hc.2.1).symm.trans hz) (by decide),
      fun st ⟨hs, _, hq1, hq2⟩ hr' ↦ .done _ ⟨⟨hq1, hq2, by
        refine (hs.regs .rsp _ rfl).trans ?_
        show sp - 8#64 + BitVec.ofInt 64 0 = sp - 8#64
        rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero], (hs.regs .rdi _ rfl).trans hu.r14,
        (hs.regs .r14 _ rfl).trans hu.r14,
        fun n hn ↦ hs.kept_ro (envW_wf hu.mapped hnw _).toWFRo _ (hu.mapped n hn)⟩, hr', fun _ ↦ hs.regs .r12 _ rfl⟩,
      trivial⟩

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
place, memory as it was, DF, RBX, RBP and R13 kept. -/
theorem load_at {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib) {sp p : BitVec 64} (hnw : NoWrap p poolBytes)
    {tb : BitVec 64} {F : BitVec 64 → Prop} {j : Nat} (hj : j ∈ [63, 191, 195, 207]) {st : MachineState}
    {d : DataMem} (hw : WReg k sp p j st) (hmG : Mapped d (p + BitVec.ofNat 64 0) 8)
    (hmE : Mapped d (p + BitVec.ofNat 64 256) 8) :
    StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) (fun _ ↦ True) (view st d)
      (fun st' ↦ WReg k sp p (j + 1) st' ∧ st'.data.dmem = d ∧ st'.data.df = st.data.df ∧
        reg st'.data .rbx = reg st.data .rbx ∧ reg st'.data .rbp = reg st.data .rbp ∧
        reg st'.data .r13 = reg st.data .r13) := by
  have hpc : view st d = ⟨(view st d).data, Host.addrOf (k + j)⟩ := by
    show (⟨_, st.pc⟩ : MachineState) = _; rw [hw.1]; rfl
  have hb : reg (view st d).data .r14 = p := hw.2.2
  have post : ∀ {g : Reg64}, g = .r12 ∨ g = .rax → ∀ st' : MachineState,
      (st'.pc = Host.addrOf (k + j + 1) ∧ st'.data.dmem = (view st d).data.dmem ∧ st'.data.df = (view st d).data.df ∧
        reg st'.data g = BitVec.ofNat 64 (wordOf (view st d).data.dmem (p + BitVec.ofNat 64 0) 8) ∧
        ∀ r, r ≠ g → reg st'.data r = reg (view st d).data r) ∨
      (st'.pc = Host.addrOf (k + j + 1) ∧ st'.data.dmem = (view st d).data.dmem ∧ st'.data.df = (view st d).data.df ∧
        reg st'.data g = BitVec.ofNat 64 (wordOf (view st d).data.dmem (p + BitVec.ofNat 64 256) 8) ∧
        ∀ r, r ≠ g → reg st'.data r = reg (view st d).data r) →
      WReg k sp p (j + 1) st' ∧ st'.data.dmem = d ∧ st'.data.df = st.data.df ∧
        reg st'.data .rbx = reg st.data .rbx ∧ reg st'.data .rbp = reg st.data .rbp ∧
        reg st'.data .r13 = reg st.data .r13 := fun hg st' h ↦ by
    rcases hg with rfl | rfl <;> rcases h with ⟨h1, h2, h3, -, h5⟩ | ⟨h1, h2, h3, -, h5⟩ <;>
      exact ⟨⟨h1, (h5 .rsp (by decide)).trans hw.2.1, (h5 .r14 (by decide)).trans hw.2.2⟩, h2, h3,
        h5 .rbx (by decide), h5 .rbp (by decide), h5 .r13 (by decide)⟩
  have hl : ∀ {S' : Sym.SState}, oneStep Closure0Closure1Closure12.code j (tWordRo 0) S' = true ∨
      oneStep Closure0Closure1Closure12.code j (tWordRo 256) S' = true → ¬ lib (view st d).pc := fun h hl ↦ by
    rw [hpc] at hl
    exact hlib _ k j hp (h.elim DrainWalk.oneStep_lt DrainWalk.oneStep_lt) hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · refine load_stepAt (hl (.inl ok63R)) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok63R hb hnw hmG)
      fun _ h ↦ h.2.1
    rw [hpc]
    exact Kraken.Effects.AllAcc.post (fun st' h ↦ post (g := .r12) (.inl rfl) st' (.inl h))
      (gen63 hp hb hnw hmG)
  · refine load_stepAt (hl (.inl ok191R)) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok191R hb hnw hmG)
      fun _ h ↦ h.2.1
    rw [hpc]
    exact Kraken.Effects.AllAcc.post (fun st' h ↦ post (g := .r12) (.inl rfl) st' (.inl h))
      (gen191 hp hb hnw hmG)
  · refine load_stepAt (hl (.inr ok195R)) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok195R hb hnw hmE)
      fun _ h ↦ h.2.1
    rw [hpc]
    exact Kraken.Effects.AllAcc.post (fun st' h ↦ post (g := .rax) (.inr rfl) st' (.inr h))
      (entry195 hp hb hnw hmE)
  · refine load_stepAt (hl (.inl ok207R)) ?_ (hpc ▸ word_nowr hp (by decide) (by decide) ok207R hb hnw hmG)
      fun _ h ↦ h.2.1
    rw [hpc]
    exact Kraken.Effects.AllAcc.post (fun st' h ↦ post (g := .r12) (.inl rfl) st' (.inl h))
      (gen207 hp hb hnw hmG)

/-- **The join keeps DF and every byte but the entry word**; the joining thread's buffer was empty. -/
theorem join_frame (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) {i : Nat} {S S' : Sys MachineState DataMem Ent G}
    {t : Thr MachineState} {p : BitVec 64} (ht : S.thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + 201)) (hl : ¬ lib (Host.addrOf (k + 201))) (hb : reg t.st.data .r14 = p)
    (hnw : NoWrap p poolBytes) (hmap : Mapped S.mem (entryAt p) 8) (hs : Step (arch lib Call Spawn) i S S') :
    S.buf i = [] ∧ ∃ l, S'.thr i = some { t with st := l } ∧ l.data.df = t.st.data.df ∧
      SameOutside S.mem S'.mem (InRange (entryAt p) 8) := by
  have hfl : FlushAt Host.exe t.st := flushAt_lock (hp.1.getElem?_of joinD_at rfl) hpc
  have hl' : ¬ lib t.st.pc := hpc ▸ hl
  have h0 := join201 (m := { t.st.data with dmem := S.mem }) hp hb hnw hmap
  rw [← hpc] at h0
  obtain ⟨l, hl'', hm, -, -, hdf, hcase⟩ := step_of_acc (a := entryAt p) hsys hsp ht hr hl' hfl h0
    (fun st ⟨_, _, h3⟩ ↦ by
      rcases h3 with ⟨-, -, -, hso, -⟩ | ⟨-, -, hd, -, -⟩
      · exact hso
      · intro q _; rw [hd]) hs
  refine ⟨(direct_step hsp ht hr hl' (fun e ↦ hl' (e ▸ hsys)) hfl hs).1, l, hl'', hdf, ?_⟩
  rw [hm]
  rcases hcase with ⟨-, -, -, hso, -⟩ | ⟨-, -, hd, -, -⟩
  · exact hso
  · intro q _; rw [hd]

/-- **The exit keeps DF and every byte but `exited`**; the exiting thread's buffer was empty. -/
theorem exit_frame (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) {i : Nat} {S S' : Sys MachineState DataMem Ent G}
    {t : Thr MachineState} {p : BitVec 64} (ht : S.thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + 205)) (hl : ¬ lib (Host.addrOf (k + 205))) (hb : reg t.st.data .r14 = p)
    (hnw : NoWrap p poolBytes) (hmap : Mapped S.mem (exitedAt p) 8) (hs : Step (arch lib Call Spawn) i S S') :
    S.buf i = [] ∧ ∃ l, S'.thr i = some { t with st := l } ∧ l.data.df = t.st.data.df ∧
      SameOutside S.mem S'.mem (InRange (exitedAt p) 8) := by
  have hfl : FlushAt Host.exe t.st := flushAt_lock (hp.1.getElem?_of exitD_at rfl) hpc
  have hl' : ¬ lib t.st.pc := hpc ▸ hl
  have h0 := exit205 (m := { t.st.data with dmem := S.mem }) hp hb hnw hmap
  rw [← hpc] at h0
  obtain ⟨l, hl'', hm, -, -, hdf, -, hso, -⟩ := step_of_acc (a := exitedAt p) hsys hsp ht hr hl' hfl h0
    (fun st h ↦ h.2.2.2.1) hs
  exact ⟨(direct_step hsp ht hr hl' (fun e ↦ hl' (e ▸ hsys)) hfl hs).1, l, hl'', hdf, hm ▸ hso⟩

/-- A locked step's frame: with the buffer empty before and after, and memory the same off a pool word, the view
agrees on the worker's frame. -/
theorem rw_locked {sp p : BitVec 64} (ha : Apart (wframe sp) 80 p poolBytes) (hnw : NoWrap p poolBytes)
    (hw : NoWrap (wframe sp) 80) {S S' : Sys MachineState DataMem Ent G} {i : Nat} {a : BitVec 64}
    (hwa : ∀ q, InRange a 8 q → WordByte p q) (hb : S.buf i = []) (hb' : S'.buf i = [])
    (hso : SameOutside S.mem S'.mem (InRange a 8)) :
    RW sp (S.view (arch lib Call Spawn) i) (S'.view (arch lib Call Spawn) i) := by
  have hv : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, Arch.view, hb]
  have hv' : S'.view (arch lib Call Spawn) i = S'.mem := by simp [Sys.view, Arch.view, hb']
  intro q hq
  rw [hv, hv']
  have hq' : InRange (wframe sp) 80 q := hq.elim id id
  exact (hso q fun h ↦ words_not_wframe ha hnw hw (hwa q h) hq').symm

/-- **A locked step keeps every byte off its word**: with the buffer empty before and after, and memory the same off
the word at `a`, the view keeps every byte of `X` apart from it. -/
theorem keeps_locked {S S' : Sys MachineState DataMem Ent G} {i : Nat} {a : BitVec 64} {X : BitVec 64 → Prop}
    (hX : ∀ q, X q → ¬ InRange a 8 q) (hb : S.buf i = []) (hb' : S'.buf i = [])
    (hso : SameOutside S.mem S'.mem (InRange a 8)) :
    Lift.Keeps X (S.view (arch lib Call Spawn) i) (S'.view (arch lib Call Spawn) i) := by
  have hv : S.view (arch lib Call Spawn) i = S.mem := by simp [Sys.view, Arch.view, hb]
  have hv' : S'.view (arch lib Call Spawn) i = S'.mem := by simp [Sys.view, Arch.view, hb']
  intro q hq
  rw [hv, hv']
  exact hso q (hX q hq)

/-! ## The worker's places in a run -/

/-- **`drain`, entered with `x`, has ended for `t`**: at its return, RSP and the callee-saved registers as `drain`
leaves them, or in the stop set `Stp` (one that reads no memory, `DrainWalk.NoMem`; within `AtStop` where the pool's
invariant needs it). -/
def EndedT (x : MachineData) (Stp : MachineState → Prop) (t : Thr MachineState) : Prop :=
  (t.st.pc = retOf x ∧ rspOf t.st.data = rspOf x + 8#64 ∧
    (∀ g, calleeSaved g = true → reg t.st.data g = reg x g) ∧ t.st.data.df = false) ∨ Stp t.st

/-- Thread `i` stands at `m` where `drain`, entered with `x`, has ended (at its return or in `Stp`). -/
def Ended (r : Run (arch lib Call Spawn)) (i : Nat) (x : MachineData) (Stp : MachineState → Prop) (m : Nat) : Prop :=
  ∃ t, (r.s m).thr i = some t ∧ t.mode = .run ∧ EndedT x Stp t

theorem ended_of {r : Run (arch lib Call Spawn)} {i : Nat} {x : MachineData} {J : DataMem → Prop}
    {Stp : MachineState → Prop} {m : Nat}
    {t : Thr MachineState} (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (h : DrainWalk.EndsAt x J Stp t ((r.s m).view (arch lib Call Spawn) i)) : Ended r i x Stp m :=
  ⟨t, ht, hr, h.imp (fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h1, h2, h3, h4⟩) id⟩

/-- Thread `i` stands at a stop entry at `n`. -/
def StopAt (r : Run (arch lib Call Spawn)) (i n : Nat) : Prop :=
  ∃ t, (r.s n).thr i = some t ∧ AtStop t.st

/-- **A step of the worker's loop**: within `RW`, writing only its loop frame and reading only it, no library call
(`W` empty). -/
abbrev WA (lib : Int64 → Prop) (Call : LibCalls G)
    (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop) (tb sp : BitVec 64) :
    MachineState → (MachineState → Prop) → Prop :=
  Lift.StepA lib Call Spawn tb (fun q ↦ ¬ InRange (wframe sp) 80 q) (fun _ ↦ False) (InRange (wframe sp) 80) (RW sp)
    (fun _ ↦ True)

/-- **The words at `m`** on worker `i`'s view: `CURRENT` (at `cura`) holds `cv` (the `Thread` plus 16), and the
`Thread`'s count (at `cv - 16`) is a base `x` of at least 2 (the workers' array's handle and `CURRENT`'s reference)
with room below `2 ^ 63`. What a parking (69) needs of them (`ParkHyp.cura0`, `cnt0`). -/
def XAt (r : Run (arch lib Call Spawn)) (i : Nat) (cura cv : BitVec 64) (m : Nat) : Prop :=
  WordAt ((r.s m).view (arch lib Call Spawn) i) cura 8 cv.toNat ∧
    ∃ x, WordAt ((r.s m).view (arch lib Call Spawn) i) (cv - 16#64) 8 x ∧ 2 ≤ x ∧ x + 3 < 2 ^ 63

/-- The words' bytes: `CURRENT` and the `Thread`'s count. -/
def XB (cura cv q : BitVec 64) : Prop := InRange cura 8 q ∨ InRange (cv - 16#64) 8 q

/-- **The words move** to a moment whose view keeps their bytes. -/
theorem XAt.keep {r : Run (arch lib Call Spawn)} {i : Nat} {cura cv : BitVec 64} {m m' : Nat}
    (h : XAt r i cura cv m)
    (hk : Lift.Keeps (XB cura cv) ((r.s m).view (arch lib Call Spawn) i) ((r.s m').view (arch lib Call Spawn) i)) :
    XAt r i cura cv m' :=
  let ⟨h1, x, h2, h3, h4⟩ := h
  ⟨h1.of_agree fun _ hj ↦ hk _ (.inl (in_lt hj (by decide))),
    x, h2.of_agree fun _ hj ↦ hk _ (.inr (in_lt hj (by decide))), h3, h4⟩

/-- **The words after a step quiet on `F`**, `F` holding their bytes and the library after it owning none. -/
theorem XAt.quiet {r : Run (arch lib Call Spawn)} {i : Nat} {cura cv : BitVec 64} {m : Nat} {F : BitVec 64 → Prop}
    (h : XAt r i cura cv m) (hq : Lift.QuietAt r i F m) (hF : ∀ q, XB cura cv q → F q)
    (hown : ∀ q, XB cura cv q → ¬ Call.own (r.s (m + 1)).lib q) : XAt r i cura cv (m + 1) :=
  h.keep fun q hq' ↦ hq.1 q ⟨hF q hq', hown q hq'⟩

/-- **The words along a run of moves from `n₁`**: each step of the worker quiet on `F` (holding their bytes), each
other move keeping them, the library owning none of them. -/
theorem XAt.run {r : Run (arch lib Call Spawn)} {i : Nat} {cura cv : BitVec 64} {F : BitVec 64 → Prop} {n₁ : Nat}
    (h : XAt r i cura cv n₁) (hF : ∀ q, XB cura cv q → F q)
    (hown : ∀ m q, XB cura cv q → ¬ Call.own (r.s m).lib q) :
    ∀ d, (∀ m, n₁ ≤ m → m < n₁ + d → (IS r i m → Lift.QuietAt r i F m) ∧
      (¬ IS r i m → Lift.Keeps (XB cura cv) ((r.s m).view (arch lib Call Spawn) i)
        ((r.s (m + 1)).view (arch lib Call Spawn) i))) → XAt r i cura cv (n₁ + d)
  | 0, _ => h
  | d + 1, hs => by
    have h' := XAt.run h hF hown d fun m h1 h2 ↦ hs m h1 (by omega)
    by_cases hIS : IS r i (n₁ + d)
    · exact h'.quiet ((hs _ (by omega) (by omega)).1 hIS) hF (hown _)
    · exact h'.keep ((hs _ (by omega) (by omega)).2 hIS)

/-- **At moment 0 the worker stands at a walked place of its loop** (a run's start has no history): running, in a
segment of the loop on the way to a cut (`WPos.free`'s facts), at a load of a pool word with `WRegs` (and `W64` at
63; `WPos.load`'s facts), or at the join with RCX one more than RAX (`WPos.join`'s facts: a window re-based at a
wait's end may start with a worker there, its join to fail on the closed entry word). A worker that stands at moment
0 at such a place with its words (`XAt`) is walked from there; every other one (before or inside its start, at its end
at 51, on the parking path, even at a place of this shape without the words: a parking path holding its clone, re-based
at a window's start) is on a path not walked (`OffFrom`'s first case). -/
def Walked0 (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 : BitVec 64) (i : Nat) : Prop :=
  (∃ t s mid, (r.s 0).thr i = some t ∧ t.mode = .run ∧ At (RW sp) t ((r.s 0).view (arch lib Call Spawn) i) s ∧
    WA lib Call Spawn t.tb sp s mid ∧ ∀ s', mid s' → Eventually (WA lib Call Spawn t.tb sp) (CutF k sp p cura q56) s') ∨
  (∃ t j, (r.s 0).thr i = some t ∧ t.mode = .run ∧ j ∈ [63, 191, 195, 207] ∧ WReg k sp p j t.st ∧
    WRegs sp cura q56 t.st ((r.s 0).view (arch lib Call Spawn) i) ∧
    (j = 63 → W64 sp t.st ((r.s 0).view (arch lib Call Spawn) i))) ∨
  ∃ t, (r.s 0).thr i = some t ∧ t.mode = .run ∧ WReg k sp p 201 t.st ∧
    (reg t.st.data .rcx).toNat = (reg t.st.data .rax).toNat + 1 ∧ (reg t.st.data .rax).toNat < 2 ^ 63 ∧
    WRegs sp cura q56 t.st ((r.s 0).view (arch lib Call Spawn) i)

/-- **Where a path not walked starts**: the run's start, the worker not at a walked place with its words there
(`Walked0`, `XAt`), or the parking (69), there with the loop's RSP `sp`, the pool `p` in R14, the loop's fixed
registers and frame words (`WRegs`) and the word at `sp + 64` R13 on its view (what PoolOff's `ParkAt` asks,
`parkAt_of`), its buffer naming only its loop frame and `Bo`, and the words (`XAt`, `CURRENT` holding `cv`). -/
def OffFrom (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 cv : BitVec 64) (Bo : BitVec 64 → Prop)
    (i n : Nat) : Prop :=
  (n = 0 ∧ ¬ (Walked0 k r p sp cura q56 i ∧ XAt r i cura cv 0)) ∨ ∃ t, (r.s n).thr i = some t ∧ WReg k sp p 69 t.st ∧
    WRegs sp cura q56 t.st ((r.s n).view (arch lib Call Spawn) i) ∧
    W64 sp t.st ((r.s n).view (arch lib Call Spawn) i) ∧ BufIn r i n (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) ∧
    XAt r i cura cv n

/-- An `OffFrom` with any `Bo` is one with every byte. -/
theorem OffFrom.any {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {Bo : BitVec 64 → Prop}
    {i n : Nat} (h : OffFrom k r p sp cura q56 cv Bo i n) : OffFrom k r p sp cura q56 cv (fun _ ↦ True) i n :=
  h.imp id fun ⟨t, ht, h1, h2, h3, h4, h5⟩ ↦
    ⟨t, ht, h1, h2, h3, h4.mono fun _ h ↦ h.imp id fun _ ↦ trivial, h5⟩

/-- **Where a path not walked comes back to the loop**: the spin's head (55), its count check (66), the entry
word's load (195). -/
def Back (k : Nat) (r : Run (arch lib Call Spawn)) (i m : Nat) : Prop :=
  ∃ t, (r.s m).thr i = some t ∧
    (t.st.pc = Host.addrOf (k + 55) ∨ t.st.pc = Host.addrOf (k + 66) ∨ t.st.pc = Host.addrOf (k + 195))

/-- **No worker has stood at a stop entry before `M`**: the pool's invariant is proved up to the first stop. -/
def NoStopBefore (r : Run (arch lib Call Spawn)) (T M : Nat) : Prop :=
  ∀ m < M, ∀ i, 1 ≤ i → i < T → ¬ StopAt r i m

/-- **Thread `i` arrived at `n` by its own step**: the move before `n` is a step of it. A thread that stands at a
place for several moves arrives there once. -/
def Arr (r : Run (arch lib Call Spawn)) (i n : Nat) : Prop := ∃ m, n = m + 1 ∧ IS r i m

/-- R12 of thread `i` at moment `s` (`0` if it has no thread there): at a worker's join, the generation it joins
on. -/
def r12At (r : Run (arch lib Call Spawn)) (i s : Nat) : BitVec 64 :=
  ((r.s s).thr i).elim 0 fun t ↦ reg t.st.data .r12

theorem r12At_of {r : Run (arch lib Call Spawn)} {i s : Nat} {t : Thr MachineState} (ht : (r.s s).thr i = some t) :
    r12At r i s = reg t.st.data .r12 := by
  simp only [r12At, ht, Option.elim]

/-- **Worker `i` arrives at `drain`'s entry from the loop at `n`, as after its join at `s`**: by its own step
(`Arr`), at `drain`'s entry with the loop's fixed registers and frame words (`WRegs`) and R12 as at the join. -/
def EntArr (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 : BitVec 64) (i s n : Nat) : Prop :=
  ∃ t, (r.s n).thr i = some t ∧ AtDrain k sp p (view t.st ((r.s n).view (arch lib Call Spawn) i)) ∧
    WRegs sp cura q56 t.st ((r.s n).view (arch lib Call Spawn) i) ∧ reg t.st.data .r12 = r12At r i s ∧ Arr r i n

/-- **`n` is worker `i`'s first arrival at `drain`'s entry after a join**: it joined at `s < n`, arrives at `n`
(`EntArr`), and did not arrive in between. So a worker's first arrivals map one to one into its joins. -/
def FirstArr (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 : BitVec 64) (i n : Nat) : Prop :=
  ∃ s < n, JoinsAt r p i s ∧ EntArr k r p sp cura q56 i s n ∧ ∀ l, s < l → l < n → ¬ EntArr k r p sp cura q56 i s l

theorem FirstArr.arr {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 : BitVec 64} {i n : Nat}
    (h : FirstArr k r p sp cura q56 i n) : Arr r i n :=
  let ⟨_, _, _, ⟨_, _, _, _, _, h⟩, _⟩ := h; h

/-- **No arrival while another thread moves**: a thread arrives only by its own step. -/
theorem not_entArr_other {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 : BitVec 64} {i s m : Nat}
    (hIS : ¬ IS r i m) : ¬ EntArr k r p sp cura q56 i s (m + 1) :=
  fun ⟨_, _, _, _, _, m', e, h⟩ ↦ hIS (by rwa [show m = m' by omega])

/-- **What a worker's places need**, worker `i` of the loop at `k` with the loop's RSP `sp`, the pool `p`, the loop's
frame words `cura` (at `sp + 16`) and `q56` (at `sp + 56`), `T` threads:
- `nwF`, `apart`: its loop frame does not wrap and is apart from the pool;
- `frame`: no move but its own steps changes its loop frame on its view (its stack is its own), before the first
  stop entry of a worker and below the horizon `N`;
- `mapF`, `mapG`, `mapE`: its loop frame, the generation and the entry word are mapped on its view;
- `drain`: from each entry of `drain`, joined there, its buffer naming only its loop frame, `drain` is safe
  (`drain_safe`) up to every moment up to the horizon `N`, before the first stop entry of a worker, up to which the
  pool's invariant holds and before which `drain` has not ended (the site's obligation: `site_feet`'s `hDr`);
- `off` (OPEN, the paths not walked: from the worker's start through `__tls_get_addr`, the thread handle and the
  `OnceLock` to the spin, 0-54; the parking, 69-188, with `Thread::new`, `pthread_setspecific` and the futex): from
  the start and from each parking, until the worker first stands again at 55, 66 or 195 and while it has not stood
  at a stop entry, and before the first stop entry of any worker (`NoStopBefore`; after it the pool's invariant is
  not claimed and nothing is said), its steps avoid the two
  words, and there it runs with the loop's RSP, the pool in R14 and the loop's fixed registers and frame words
  (`WRegs`), at 66 with the word at `sp + 64` R13; below the horizon `N` (the pool's joint induction over time knows
  the other threads' footprints, whence this comes, only below the move it is at). Its code accesses the pool only at
  the generation (offset 0) and
  at the parked flag (`576(%r14)`'s array), never the entry word (256) or `exited` (384); the functions it calls take
  no pointer to the pool. Each parking starts where PoolOff's `ParkAt` holds (`OffFrom`);
- `drainW`: the steps of `drain`, from each entry as `drain`'s, until it has ended and below `N`, keep the loop's two
  frame words of `WRegs` on its view (`drain` writes below the loop's frame; the site's obligation);
- the words (`XAt`, `CURRENT` holding `cv`): their bytes apart from the loop frame and the pool's two words (`xF`),
  no library state's (`xown`), kept by the others' moves before the first stop and below `N` (`kx`), and by
  `drain`'s steps (`drainX`, the site's obligation, named: `drain` keeps `CURRENT` and the count); `off` gives them
  back where a path not walked comes back to the loop. -/
structure WorkerHyp (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 cv : BitVec 64) (T i N : Nat) : Prop where
  nwF : (wframe sp).toNat + 80 ≤ 2 ^ 64
  apart : Apart (wframe sp) 80 p poolBytes
  frame : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ IS r i m →
    RW sp ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)
  mapF : ∀ m, m ≤ N → Mapped ((r.s m).view (arch lib Call Spawn) i) (wframe sp) 80
  mapG : ∀ m, m ≤ N → Mapped ((r.s m).view (arch lib Call Spawn) i) (p + BitVec.ofNat 64 0) 8
  mapE : ∀ m, m ≤ N → Mapped ((r.s m).view (arch lib Call Spawn) i) (p + BitVec.ofNat 64 256) 8
  drain : ∀ n t, (r.s n).thr i = some t → t.mode = .run →
    AtDrain k sp p (view t.st ((r.s n).view (arch lib Call Spawn) i)) → FirstArr k r p sp cura q56 i n →
    JoinedH r p i n →
    BufIn r i n (InRange (wframe sp) 80) → ∀ M, n ≤ M → M ≤ N → NoStopBefore r T M → (∀ m, m < M → PoolAt r p T m) →
    (∀ n', n ≤ n' → n' < M → ¬ Ended r i (view t.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n') →
    ∃ J, DrainWalk.SafeAt r i n (F := WordByte p) (view t.st ((r.s n).view (arch lib Call Spawn) i)).data J AtStop M
  off : ∀ n₀, OffFrom k r p sp cura q56 cv (fun _ ↦ True) i n₀ → ∀ m, n₀ ≤ m →
    (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
    (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') → NoStopBefore r T (m + 1) → m < N →
    (IS r i m → Lift.QuietAt r i (WordByte p) m) ∧
    (Back k r i (m + 1) → ∃ t, (r.s (m + 1)).thr i = some t ∧ t.mode = .run ∧ rspOf t.st.data = sp ∧
      reg t.st.data .r14 = p ∧ WRegs sp cura q56 t.st ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
      (t.st.pc = Host.addrOf (k + 66) → W64 sp t.st ((r.s (m + 1)).view (arch lib Call Spawn) i)) ∧
      XAt r i cura cv (m + 1))
  drainW : ∀ n t, (r.s n).thr i = some t → t.mode = .run →
    AtDrain k sp p (view t.st ((r.s n).view (arch lib Call Spawn) i)) → FirstArr k r p sp cura q56 i n →
    JoinedH r p i n →
    BufIn r i n (InRange (wframe sp) 80) → ∀ m, n ≤ m → m < N →
    (∀ n', n ≤ n' → n' ≤ m → ¬ Ended r i (view t.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n') → IS r i m →
    ∀ q, FWordByte sp q →
      ((r.s (m + 1)).view (arch lib Call Spawn) i).get? q = ((r.s m).view (arch lib Call Spawn) i).get? q
  /-- The pool's two words are no library bytes on its view. -/
  lw : WordsOff r p i N
  xF : ∀ q, XB cura cv q → ¬ InRange (wframe sp) 80 q ∧ ¬ WordByte p q
  xown : ∀ m q, m ≤ N → XB cura cv q → ¬ Call.own (r.s m).lib q
  kx : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ IS r i m →
    Lift.Keeps (XB cura cv) ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)
  drainX : ∀ n t, (r.s n).thr i = some t → t.mode = .run →
    AtDrain k sp p (view t.st ((r.s n).view (arch lib Call Spawn) i)) → FirstArr k r p sp cura q56 i n →
    JoinedH r p i n →
    BufIn r i n (InRange (wframe sp) 80) → ∀ m, n ≤ m → m < N →
    (∀ n', n ≤ n' → n' ≤ m → ¬ Ended r i (view t.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n') → IS r i m →
    Lift.Keeps (XB cura cv) ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i)

/-- **What the paths not walked leave buffered** (`Bo`, beside the loop frame): from the worker's start and from each
parking, up to the moment it stands again at 55, 66 or 195, while it has not stood at a stop entry, before the first
stop entry of any of the `T` threads' workers, up to the horizon `N` (PoolOff's `off_foot` is to give it). With `Bo`
every byte it is trivial (`offBuf_all`). -/
def OffBuf (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 cv : BitVec 64) (i : Nat)
    (Bo : BitVec 64 → Prop) (T N : Nat) : Prop :=
  ∀ n₀, OffFrom k r p sp cura q56 cv Bo i n₀ → ∀ m, n₀ ≤ m → (∀ m', n₀ < m' → m' < m → ¬ Back k r i m') →
    (∀ m', n₀ ≤ m' → m' < m → ¬ StopAt r i m') → NoStopBefore r T m → m ≤ N →
    BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)

theorem offBuf_all {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {i T N : Nat} :
    OffBuf k r p sp cura q56 cv i (fun _ ↦ True) T N :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ .inr trivial

/-- **Worker `i` came back from a `drain` entered from its loop**: entered at `n` (arrived at `drain`'s entry from
the loop, `AtDrain`, `Arr`), first ended at `e ≤ m`, and no step of it from `e` to `m`. -/
def RetFrom (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 : BitVec 64) (i m : Nat) : Prop :=
  ∃ n e t₀, n ≤ e ∧ e ≤ m ∧ (r.s n).thr i = some t₀ ∧
    AtDrain k sp p (view t₀.st ((r.s n).view (arch lib Call Spawn) i)) ∧ FirstArr k r p sp cura q56 i n ∧
    (∀ n', n ≤ n' → n' < e → ¬ Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n') ∧
    ∀ m', e ≤ m' → m' < m → ¬ IS r i m'

/-- **Where worker `i` stands at `m`**, ready for its next step. Out of `drain` and the paths not walked, its buffer
names only its loop frame and `Bo` (what the paths not walked may leave buffered). At the places of its loop it keeps
the loop's fixed registers and frame words (`WRegs`, the loop's `cura` and `q56`), at the generation's load in the
spin (63) the word at `sp + 64` R13; in `drain` it kept them at the entry, and the two frame words since. Out of the
paths not walked the words hold (`XAt`, `CURRENT` holding `cv`); a path not walked from a parking starts with them
(`OffFrom`). -/
inductive WPos (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 cv : BitVec 64) (Bo : BitVec 64 → Prop)
    (i m : Nat) : Prop
  /-- In a segment of its loop, not joined, on the way to a cut. -/
  | free (t : Thr MachineState) (s : MachineState) (mid : MachineState → Prop) :
      (r.s m).thr i = some t → t.mode = .run → At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s →
      WA lib Call Spawn t.tb sp s mid →
      (∀ s', mid s' → Eventually (WA lib Call Spawn t.tb sp) (CutF k sp p cura q56) s') →
      BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) → ¬ JoinedH r p i m → XAt r i cura cv m →
      WPos k r p sp cura q56 cv Bo i m
  /-- At a load of a pool word, not joined. -/
  | load (t : Thr MachineState) (j : Nat) :
      (r.s m).thr i = some t → t.mode = .run → j ∈ [63, 191, 195, 207] → WReg k sp p j t.st →
      WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i) →
      (j = 63 → W64 sp t.st ((r.s m).view (arch lib Call Spawn) i)) →
      BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) → ¬ JoinedH r p i m → XAt r i cura cv m →
      WPos k r p sp cura q56 cv Bo i m
  /-- At the join, not joined. -/
  | join (t : Thr MachineState) :
      (r.s m).thr i = some t → t.mode = .run → WReg k sp p 201 t.st →
      (reg t.st.data .rcx).toNat = (reg t.st.data .rax).toNat + 1 → (reg t.st.data .rax).toNat < 2 ^ 63 →
      WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i) →
      BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) → ¬ JoinedH r p i m → XAt r i cura cv m →
      WPos k r p sp cura q56 cv Bo i m
  /-- After a successful join at `sj`, joined, on the way into `drain` with R12 as at the join, writing and reading
  only its loop frame, its buffer naming only that, not arrived at `drain`'s entry since the join (`EntArr`). -/
  | into (t : Thr MachineState) (s : MachineState) (mid : MachineState → Prop) (sj : Nat) :
      (r.s m).thr i = some t → t.mode = .run → At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s →
      WA lib Call Spawn t.tb sp s mid →
      (∀ s', mid s' → Eventually (WA lib Call Spawn t.tb sp) (DrainR k sp p cura q56 (r12At r i sj) true) s') →
      BufIn r i m (InRange (wframe sp) 80) → JoinedH r p i m → XAt r i cura cv m →
      sj < m → JoinsAt r p i sj → (∀ l, sj < l → l ≤ m → ¬ EntArr k r p sp cura q56 i sj l) →
      WPos k r p sp cura q56 cv Bo i m
  /-- In `drain` since its entry at `n`, its first arrival there after a join, joined there, its buffer there naming
  only its loop frame, quiet since, not ended. -/
  | drain (n : Nat) (t₀ : Thr MachineState) :
      n ≤ m → (r.s n).thr i = some t₀ → t₀.mode = .run →
      AtDrain k sp p (view t₀.st ((r.s n).view (arch lib Call Spawn) i)) → FirstArr k r p sp cura q56 i n →
      JoinedH r p i n →
      BufIn r i n (InRange (wframe sp) 80) →
      Lift.Quiet r i (WordByte p) n m →
      (∀ n', n ≤ n' → n' ≤ m → ¬ Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n') →
      WRegs sp cura q56 t₀.st ((r.s n).view (arch lib Call Spawn) i) →
      FWords sp cura q56 ((r.s m).view (arch lib Call Spawn) i) → XAt r i cura cv m →
      WPos k r p sp cura q56 cv Bo i m
  /-- Back from `drain` at the exit, joined, the `drain` it came back from remembered (`RetFrom`). -/
  | ret (t : Thr MachineState) :
      (r.s m).thr i = some t → t.mode = .run → WReg k sp p 205 t.st →
      WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i) → JoinedH r p i m → XAt r i cura cv m →
      RetFrom k r p sp cura q56 i m → WPos k r p sp cura q56 cv Bo i m
  /-- At or after a stop entry. -/
  | stop (n₀ : Nat) : n₀ ≤ m → StopAt r i n₀ → WPos k r p sp cura q56 cv Bo i m
  /-- On a path not walked, since `n₀`, not back yet, not joined. -/
  | off (n₀ : Nat) : n₀ ≤ m → OffFrom k r p sp cura q56 cv Bo i n₀ → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
      ¬ JoinedH r p i m → WPos k r p sp cura q56 cv Bo i m

omit [Host] in
/-- The frame words of `WRegs` lie in the loop's frame. -/
theorem fw_in {sp q : BitVec 64} (h : FWordByte sp q) : InRange (wframe sp) 80 q := by
  unfold FWordByte InRange wframe at *; rcases h with h | h <;> bv_omega

section
variable {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {T i : Nat}
  {Bo : BitVec 64 → Prop}
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
  (hnw : NoWrap p poolBytes) {N : Nat} (W : WorkerHyp k r p sp cura q56 cv T i N)

omit [Host] in
theorem rw_refl (d : DataMem) : RW sp d d := fun _ _ ↦ rfl

omit [Host] in
theorem rw_trans {a b c : DataMem} (h₁ : RW sp a b) (h₂ : RW sp b c) : RW sp a c := Ag.trans h₁ h₂

include hlib in
/-- A run of the loop's frame is a run within `RW` writing and reading only the frame. -/
theorem wsegA {tb : BitVec 64} {Q : MachineState → Prop} {s : MachineState} (h : Eventually (WAcc sp) Q s) :
    Eventually (WA lib Call Spawn tb sp) Q s :=
  Lift.eventually_stepA (fun _ _ h ↦ h) (fun _ _ _ _ h h₁ h₂ hag ↦ Lift.ag_resp h h₁ h₂ hag)
    (fun _ h ↦ mem_bytesOf h) (fun _ hq ↦ hq) (Eventually.offLib hlib h)

/-- **Ready from a segment to a cut**, not joined. -/
theorem ready_seg {m : Nat} {t : Thr MachineState} {s : MachineState} (ht : (r.s m).thr i = some t)
    (hr : t.mode = .run) (hat : At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s)
    (he : Eventually (WA lib Call Spawn t.tb sp) (CutF k sp p cura q56) s)
    (hb : BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)) (hn : ¬ JoinedH r p i m)
    (hx : XAt r i cura cv m) :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i m := by
  cases he with
  | step _ mid hs hrest => exact .free t s mid ht hr hat hs hrest hb hn hx
  | done _ hQ =>
    obtain ⟨hR, hQ⟩ := hQ
    have hR' := wregs_of_at hat hR
    rcases hQ with ⟨h, h64⟩ | h | h | h | ⟨h, h64⟩ | h
    · exact .load t 63 ht hr (by decide) (wreg_of_wat hat h) hR' (fun _ ↦ w64_of_at hat h64) hb hn hx
    · exact .load t 191 ht hr (by decide) (wreg_of_wat hat h) hR' (fun h ↦ absurd h (by decide)) hb hn hx
    · exact .load t 195 ht hr (by decide) (wreg_of_wat hat h) hR' (fun h ↦ absurd h (by decide)) hb hn hx
    · exact .load t 207 ht hr (by decide) (wreg_of_wat hat h) hR' (fun h ↦ absurd h (by decide)) hb hn hx
    · exact .off m (Nat.le_refl _) (.inr ⟨t, ht, wreg_of_wat hat h, hR', w64_of_at hat h64, hb, hx⟩)
        (fun _ h1 h2 ↦ absurd h2 (by omega)) hn
    · obtain ⟨-, hrg, -⟩ := at_regs hat
      refine .join t ht hr (wreg_of_wat hat h.1) ?_ ?_ hR' hb hn hx
      · show (t.st.data.regs.get64 .rcx).toNat = (t.st.data.regs.get64 .rax).toNat + 1
        rw [hrg]; exact h.2.1
      · show (t.st.data.regs.get64 .rax).toNat < 2 ^ 63
        rw [hrg]; exact h.2.2

include hp hlib W in
/-- **Ready from the loop's place `j`** on the worker's own state, not joined: at 55, 64, 66, 192, 196, 206, 208
by the walks, or at a load; with `WRegs`, and at 64 and 66 `W64`. -/
theorem ready_at {m : Nat} {t : Thr MachineState} (ht : (r.s m).thr i = some t) (hr : t.mode = .run) {j : Nat}
    (hj : j ∈ [55, 64, 66, 192, 196, 206, 208]) (hw : WReg k sp p j t.st)
    (hR : WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i))
    (h64 : j = 64 ∨ j = 66 → W64 sp t.st ((r.s m).view (arch lib Call Spawn) i))
    (hb : BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)) (hn : ¬ JoinedH r p i m)
    (hx : XAt r i cura cv m) (hmN : m ≤ N) :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i m := by
  have hat : At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) (view t.st ((r.s m).view (arch lib Call Spawn) i)) :=
    ⟨rfl, rw_refl _⟩
  have hu := wat_of_wreg hw (W.mapF m hmN)
  refine ready_seg ht hr hat (wsegA hlib ?_) hb hn hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut55 hp W.nwF hu hR
  · exact cut64 hp W.nwF hu hR (h64 (.inl rfl))
  · exact cut66 hp W.nwF hu hR (h64 (.inr rfl))
  · exact cut192 hp W.nwF hu hR
  · exact cut196 hp W.nwF hu hR
  · exact cut206 hp W.nwF hu hR
  · exact cut208 hp W.nwF hu hR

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

/-- **Ready in `drain`**: ended at `m` (back at the exit, the fixed registers kept, or at a stop entry), or still in
it. -/
theorem ready_drain {N : Nat} (hlw : WordsOff r p i N) {m n : Nat} {t₀ : Thr MachineState} (hnm : n ≤ m)
    (ht₀ : (r.s n).thr i = some t₀)
    (hr₀ : t₀.mode = .run) (hd : AtDrain k sp p (view t₀.st ((r.s n).view (arch lib Call Spawn) i)))
    (har : FirstArr k r p sp cura q56 i n) (hjn : JoinedH r p i n)
    (hbn : BufIn r i n (InRange (wframe sp) 80)) (hq : Lift.Quiet r i (WordByte p) n m)
    (hne : ∀ n', n ≤ n' → n' < m → ¬ Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop n')
    (hR₀ : WRegs sp cura q56 t₀.st ((r.s n).view (arch lib Call Spawn) i))
    (hW : FWords sp cura q56 ((r.s m).view (arch lib Call Spawn) i)) (hx : XAt r i cura cv m) (hmN : m ≤ N) :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i m := by
  by_cases hE : Ended r i (view t₀.st ((r.s n).view (arch lib Call Spawn) i)).data AtStop m
  · obtain ⟨t, ht, hr, ⟨hpc, hrsp, hcs, hdf⟩ | hst⟩ := hE
    · have hJ := joinedH_stays hlw hjn (m - n) (by omega) (by rwa [Nat.add_sub_cancel' hnm])
      rw [Nat.add_sub_cancel' hnm] at hJ
      refine .ret t ht hr ⟨hpc.trans hd.2.1, ?_, (hcs .r14 rfl).trans hd.2.2.2.2.1⟩
        ⟨(hcs .rbx rfl).trans hR₀.1, (hcs .rbp rfl).trans hR₀.2.1, hdf, hW.1, hW.2⟩ hJ hx
        ⟨n, m, t₀, hnm, Nat.le_refl _, ht₀, hd, har, hne, fun _ h1 h2 ↦ absurd h2 (by omega)⟩
      rw [hrsp, hd.2.2.1, BitVec.sub_add_cancel]
    · exact .stop m (Nat.le_refl _) ⟨t, ht, hst⟩
  · exact .drain n t₀ hnm ht₀ hr₀ hd har hjn hbn hq (fun n' h1 h2 ↦ by
      rcases Nat.lt_or_ge n' m with h | h
      · exact hne n' h1 h
      · rw [show n' = m by omega]; exact hE) hR₀ hW hx

/-- `drain`'s entry reached by a walk, on the thread's own state: `DrainR` transported through `At`. -/
theorem drainR_of_at {t : Thr MachineState} {s : MachineState} {d : DataMem} {g : BitVec 64}
    (hat : At (RW sp) t d s) (h : DrainR k sp p cura q56 g true s) (hm : Mapped d (wframe sp) 80) :
    AtDrain k sp p (view t.st d) ∧ WRegs sp cura q56 t.st d ∧ reg t.st.data .r12 = g := by
  obtain ⟨-, hrg, -⟩ := at_regs hat
  exact ⟨atDrain_of hat h.1 hm, wregs_of_at hat h.2.1, by
    show t.st.data.regs.get64 .r12 = g; rw [hrg]; exact h.2.2 rfl⟩

/-- **Before the first arrival after the join at `sj`, at `m`**: either the worker arrives at `m` (`drain`'s entry,
its first arrival), or it has not arrived up to `m`. -/
theorem arrive_or {m sj : Nat} {t : Thr MachineState} (ht : (r.s m).thr i = some t) (har : Arr r i m)
    (hsj : sj < m) (hjs : JoinsAt r p i sj) (hno : ∀ l, sj < l → l < m → ¬ EntArr k r p sp cura q56 i sj l) :
    (AtDrain k sp p (view t.st ((r.s m).view (arch lib Call Spawn) i)) ∧
      WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i) ∧ reg t.st.data .r12 = r12At r i sj ∧
      FirstArr k r p sp cura q56 i m) ∨
    ((¬ (AtDrain k sp p (view t.st ((r.s m).view (arch lib Call Spawn) i)) ∧
      WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i) ∧ reg t.st.data .r12 = r12At r i sj)) ∧
      ∀ l, sj < l → l ≤ m → ¬ EntArr k r p sp cura q56 i sj l) := by
  by_cases hE : AtDrain k sp p (view t.st ((r.s m).view (arch lib Call Spawn) i)) ∧
      WRegs sp cura q56 t.st ((r.s m).view (arch lib Call Spawn) i) ∧ reg t.st.data .r12 = r12At r i sj
  · exact .inl ⟨hE.1, hE.2.1, hE.2.2, sj, hsj, hjs, ⟨t, ht, hE.1, hE.2.1, hE.2.2, har⟩, hno⟩
  · refine .inr ⟨hE, fun l h1 h2 ↦ ?_⟩
    rcases Nat.lt_or_ge l m with h | h
    · exact hno l h1 h
    · obtain rfl : l = m := by omega
      rintro ⟨t', ht', h1, h2, h3, -⟩
      obtain rfl : t = t' := Option.some.inj (ht.symm.trans ht')
      exact hE ⟨h1, h2, h3⟩

include W in
/-- **Ready on the way into `drain`**, joined since its join at `sj`, not arrived since: at `drain`'s entry now (its
first arrival), or still on the way. -/
theorem ready_into {m sj : Nat} {t : Thr MachineState} {s : MachineState} (ht : (r.s m).thr i = some t)
    (hr : t.mode = .run) (hat : At (RW sp) t ((r.s m).view (arch lib Call Spawn) i) s)
    (he : Eventually (WA lib Call Spawn t.tb sp) (DrainR k sp p cura q56 (r12At r i sj) true) s)
    (hb : BufIn r i m (InRange (wframe sp) 80)) (hj : JoinedH r p i m) (hx : XAt r i cura cv m)
    (har : Arr r i m) (hsj : sj < m) (hjs : JoinsAt r p i sj)
    (hno : ∀ l, sj < l → l < m → ¬ EntArr k r p sp cura q56 i sj l) (hmN : m ≤ N) :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i m := by
  rcases arrive_or ht har hsj hjs hno with ⟨hd, hR, -, hfa⟩ | ⟨hE, hno'⟩
  · exact ready_drain W.lw (Nat.le_refl _) ht hr hd hfa hj hb DrainWalk.quiet_nil
      (fun _ h1 h2 ↦ absurd h2 (by omega)) hR ⟨hR.2.2.2.1, hR.2.2.2.2⟩ hx hmN
  · cases he with
    | step _ mid hs hrest => exact .into t s mid sj ht hr hat hs hrest hb hj hx hsj hjs hno'
    | done _ hQ => exact absurd (drainR_of_at hat hQ (W.mapF m hmN)) hE

include hp hlib W in
/-- **Ready on a path not walked**: back at 55, 66 or 195 at `m`, or still on it. -/
theorem ready_off {m n₀ : Nat} (hle : n₀ ≤ m) (hfrom : OffFrom k r p sp cura q56 cv Bo i n₀)
    (hnb : ∀ m', n₀ < m' → m' < m → ¬ Back k r i m') (hns : ∀ m', n₀ ≤ m' → m' < m → ¬ StopAt r i m')
    (hN : NoStopBefore r T m) (hmN : m ≤ N)
    (hb : BufIn r i m (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)) (hn : ¬ JoinedH r p i m) :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i m := by
  by_cases hB : n₀ < m ∧ Back k r i m
  · obtain ⟨hlt, t', ht', hpc⟩ := hB
    obtain ⟨t, ht, hr, hrsp, h14, hR, h66, hx⟩ := (W.off n₀ hfrom.any (m - 1) (by omega)
      (fun m' h1 h2 ↦ hnb m' h1 (by omega)) (fun m' h1 h2 ↦ hns m' h1 (by omega))
      (by rw [show m - 1 + 1 = m by omega]; exact hN) (by omega)).2
      (by rw [show m - 1 + 1 = m by omega]; exact ⟨t', ht', hpc⟩)
    rw [show m - 1 + 1 = m by omega] at ht hR h66 hx
    rw [Option.some.inj (ht'.symm.trans ht)] at hpc
    rcases hpc with hpc | hpc | hpc
    · exact ready_at hp hlib W ht hr (by decide) ⟨hpc, hrsp, h14⟩ hR (fun h ↦ absurd h (by decide)) hb hn hx hmN
    · exact ready_at hp hlib W ht hr (by decide) ⟨hpc, hrsp, h14⟩ hR (fun _ ↦ h66 hpc) hb hn hx hmN
    · exact .load t 195 ht hr (by decide) ⟨hpc, hrsp, h14⟩ hR (fun h ↦ absurd h (by decide)) hb hn hx
  · exact .off n₀ hle hfrom (fun m' h1 h2 ↦ by
      rcases Nat.lt_or_ge m' m with h | h
      · exact hnb m' h1 h
      · rw [show m' = m by omega]; exact fun hb ↦ hB ⟨by omega, hb⟩) hn

/-- A quiet step leaves every status. -/
theorem joinedH_quiet {N : Nat} (hlw : WordsOff r p i N) {m : Nat} (hIS : IS r i m)
    (hq : Lift.QuietAt r i (WordByte p) m) (hmN : m + 1 ≤ N) : JoinedH r p i (m + 1) ↔ JoinedH r p i m :=
  let ⟨he, hx⟩ := wordsSame_of_quietAt hIS.2 hq (hlw (m + 1) · hmN)
  joinedH_same he hx

/-- The status after a move that is quiet if it is the worker's step. -/
theorem joinedH_next {N : Nat} (hlw : WordsOff r p i N) {m : Nat} (hq : IS r i m → Lift.QuietAt r i (WordByte p) m)
    (hmN : m + 1 ≤ N) : JoinedH r p i (m + 1) ↔ JoinedH r p i m := by
  by_cases hIS : IS r i m
  · exact joinedH_quiet hlw hIS (hq hIS) hmN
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
/-- **A worker's step from where it stands**, before the first stop entry of any worker (`hN`): it is a `WStep`
unless the worker has stood at a stop entry, and the worker stands somewhere after it. -/
theorem wpos_step (hob : OffBuf k r p sp cura q56 cv i Bo T N) (hl201 : ¬ lib (Host.addrOf (k + 201)))
    (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hmapE : ∀ m, m ≤ N → Mapped (r.s m).mem (entryAt p) 8) (hmapX : ∀ m, m ≤ N → Mapped (r.s m).mem (exitedAt p) 8)
    (hi : 1 ≤ i) (hT : i < T) {m : Nat} (hpool : ∀ m' ≤ m, PoolAt r p T m') (hN : NoStopBefore r T (m + 1))
    (hmN : m < N)
    (h : WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i m) :
    (IS r i m → (∀ n₀ ≤ m, ¬ StopAt r i n₀) → WStep k r p i m) ∧
      WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i (m + 1) := by
  -- the words after a step of the worker quiet off its frame, or after another's move
  have xq : ∀ {F : BitVec 64 → Prop}, (∀ q, XB cura cv q → F q) → XAt r i cura cv m → IS r i m →
      Lift.QuietAt r i F m → XAt r i cura cv (m + 1) := fun hF hx _ hq ↦ hx.quiet hq hF (W.xown (m + 1) · hmN)
  have xo : XAt r i cura cv m → ¬ IS r i m → XAt r i cura cv (m + 1) := fun hx hIS ↦ hx.keep (W.kx m hN hmN hIS)
  cases h with
  | free t s mid ht hr hat hs hrest hb hn hx =>
    by_cases hIS : IS r i m
    · obtain ⟨hqf, l, m₁, hl, hm₁, hat', -⟩ := stepAt_run hsys hsp ht hr hat hs.1 hIS
      have hq : Lift.QuietAt r i (WordByte p) m :=
        DrainWalk.quietAt_anti r i (fun q hq ↦ words_not_wframe W.apart hnw W.nwF hq) hqf
      have hb' : BufIn r i (m + 1) (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) := bufIn_next hb fun _ e he ↦
        (hqf.2 e he).imp id fun h y hy ↦ .inl (Classical.byContradiction (h y hy))
      exact ⟨fun _ _ ↦ .inl hq, ready_seg hl hr hat' (hrest _ hm₁) hb'
        (by rw [joinedH_quiet W.lw hIS hq hmN]; exact hn) (xq (fun q h ↦ (W.xF q h).1) hx hIS hqf)⟩
    · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
      exact ⟨fun h _ ↦ absurd h hIS, .free t s mid ht' hr
        (Lift.At.move (R := RW sp) (fun _ _ _ h₁ h₂ ↦ rw_trans h₁ h₂) hat (W.frame m hN hmN hIS)) hs hrest
        (bufIn_next hb fun h ↦ absurd h hIS) (by rw [joinedH_other hIS]; exact hn) (xo hx hIS)⟩
  | load t j ht hr hj hw hR h64 hb hn hx =>
    by_cases hIS : IS r i m
    · have hs := load_at (lib := lib) (Call := Call) (Spawn := Spawn) (tb := t.tb)
        (F := fun q ↦ WordByte p q ∨ ¬ (InRange (wframe sp) 80 q ∨ Bo q)) hp hlib hnw hj hw (W.mapG m hmN.le)
        (W.mapE m hmN.le)
      have hat : At (fun d₁ d₂ ↦ d₂ = d₁) t ((r.s m).view (arch lib Call Spawn) i)
          (view t.st ((r.s m).view (arch lib Call Spawn) i)) := ⟨rfl, rfl⟩
      obtain ⟨hqf, l, m₁, hl, ⟨hw', hmem, hdf, hbx, hbp, h13⟩, hat', hrg⟩ := stepAt_run hsys hsp ht hr hat hs hIS
      have hq : Lift.QuietAt r i (WordByte p) m := DrainWalk.quietAt_anti r i (fun _ hq ↦ .inl hq) hqf
      have hb' : BufIn r i (m + 1) (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) := bufIn_next hb fun _ e he ↦
        (hqf.2 e he).imp id fun h y hy ↦ Classical.byContradiction fun hn ↦ h y hy (.inr hn)
      have hn' : ¬ JoinedH r p i (m + 1) := by rw [joinedH_quiet W.lw hIS hq hmN]; exact hn
      have hwl : WReg k sp p (j + 1) l := ⟨hw'.1, by
        show l.data.regs.get64 .rsp = sp; rw [hrg]; exact hw'.2.1, by
        show l.data.regs.get64 .r14 = p; rw [hrg]; exact hw'.2.2⟩
      have hV' : (r.s (m + 1)).view (arch lib Call Spawn) i = (r.s m).view (arch lib Call Spawn) i :=
        hat'.2.trans hmem
      have hV : RW sp ((r.s m).view (arch lib Call Spawn) i) ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
        fun q _ ↦ by rw [hV']
      have hR' : WRegs sp cura q56 l ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
        wregs_move hV ((congrArg (·.get64 .rbx) hrg).trans hbx) ((congrArg (·.get64 .rbp) hrg).trans hbp)
          ((congrArg (·.data.df) hat'.1).trans hdf) hR
      have h64' : j = 63 → W64 sp l ((r.s (m + 1)).view (arch lib Call Spawn) i) := fun hj63 ↦
        w64_move hV ((congrArg (·.get64 .r13) hrg).trans h13) (h64 hj63)
      have hx' : XAt r i cura cv (m + 1) := hx.keep fun q _ ↦ by rw [hV']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact ⟨fun _ _ ↦ .inl hq, ready_at hp hlib W hl hr (by decide) hwl hR' (fun _ ↦ h64' rfl) hb' hn' hx' hmN⟩
      · exact ⟨fun _ _ ↦ .inl hq, ready_at hp hlib W hl hr (by decide) hwl hR' (fun h ↦ absurd h (by decide))
          hb' hn' hx' hmN⟩
      · exact ⟨fun _ _ ↦ .inl hq, ready_at hp hlib W hl hr (by decide) hwl hR' (fun h ↦ absurd h (by decide))
          hb' hn' hx' hmN⟩
      · exact ⟨fun _ _ ↦ .inl hq, ready_at hp hlib W hl hr (by decide) hwl hR' (fun h ↦ absurd h (by decide))
          hb' hn' hx' hmN⟩
    · exact ⟨fun h _ ↦ absurd h hIS, .load t j ((Lift.not_step_keeps r hIS).2 t ht hr) hr hj hw
        (wregs_move (W.frame m hN hmN hIS) rfl rfl rfl hR) (fun h ↦ w64_move (W.frame m hN hmN hIS) rfl (h64 h))
        (bufIn_next hb fun h ↦ absurd h hIS) (by rw [joinedH_other hIS]; exact hn) (xo hx hIS)⟩
  | join t ht hr hw hcx hax hR hb0 hn hx =>
    by_cases hIS : IS r i m
    · refine ⟨fun _ _ ↦ .inr (.inl ⟨t, ht, hr, hw.1, hw.2.2, hcx, hax, hn⟩), ?_⟩
      obtain ⟨-, l, hl, hpc', hrg, hcase⟩ :=
        join_step hsys hsp hp ht hr hw.1 hl201 hw.2.2 hnw (hmapE m hmN.le) hcx hIS.2
      obtain ⟨hbe, l', hl', hdf, hso⟩ := join_frame hsys hsp hp ht hr hw.1 hl201 hw.2.2 hnw (hmapE m hmN.le) hIS.2
      have hll : l' = l := congrArg Thr.st (Option.some.inj (hl'.symm.trans hl))
      subst hll
      have hwl : WReg k sp p 202 l' :=
        ⟨hpc', (hrg .rsp (by decide)).trans hw.2.1, (hrg .r14 (by decide)).trans hw.2.2⟩
      have hu := wat_of_wreg hwl (W.mapF (m + 1) hmN)
      have hat : At (RW sp) { t with st := l' } ((r.s (m + 1)).view (arch lib Call Spawn) i)
          (view l' ((r.s (m + 1)).view (arch lib Call Spawn) i)) := ⟨rfl, rw_refl _⟩
      -- the join drains the buffer
      have h0 := direct_empty hsp ht hr (by rw [hw.1]; exact hl201)
        (fun e ↦ hl201 (by rw [← hw.1, e]; exact hsys)) (flushAt_lock (hp.1.getElem?_of joinD_at rfl) hw.1)
        (show Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)) from hIS.2)
      have hb : ∀ B, BufIn r i (m + 1) B := by
        intro B e he; rw [h0] at he; cases he
      have hR' : WRegs sp cura q56 l' ((r.s (m + 1)).view (arch lib Call Spawn) i) :=
        wregs_move (rw_locked W.apart hnw W.nwF (fun _ h ↦ .inl h) hbe h0 hso) (hrg .rbx (by decide))
          (hrg .rbp (by decide)) hdf hR
      have hx' : XAt r i cura cv (m + 1) :=
        hx.keep (keeps_locked (fun q h h' ↦ (W.xF q h).2 (.inl h')) hbe h0 hso)
      rcases hcase with ⟨hz, -, he, -⟩ | ⟨hz, hmem⟩
      · have e12 : reg (view l' ((r.s (m + 1)).view (arch lib Call Spawn) i)).data .r12 = r12At r i m :=
          (hrg .r12 (by decide)).trans (r12At_of ht).symm
        have hwk := wsegA (lib := lib) (Call := Call) (Spawn := Spawn) (tb := t.tb) hlib (into202 hp W.nwF hu hR' hz)
        rw [e12] at hwk
        exact ready_into W hl hr hat hwk (hb _) (joinedH_join hIS he) hx' ⟨m, rfl, hIS⟩ (Nat.lt_succ_self m)
          ⟨hIS, by omega⟩ (fun _ h1 h2 ↦ absurd h2 (by omega)) hmN
      · have hj : JoinedH r p i (m + 1) ↔ JoinedH r p i m :=
          joinedH_same (by simp only [wordsAt, hmem]) (by simp only [wordsAt, hmem])
        exact ready_seg hl hr hat (wsegA hlib (cut202 hp W.nwF hu hR' hz)) (hb _) (by rw [hj]; exact hn) hx'
    · exact ⟨fun h _ ↦ absurd h hIS, .join t ((Lift.not_step_keeps r hIS).2 t ht hr) hr hw hcx hax
        (wregs_move (W.frame m hN hmN hIS) rfl rfl rfl hR)
        (bufIn_next hb0 fun h ↦ absurd h hIS) (by rw [joinedH_other hIS]; exact hn) (xo hx hIS)⟩
  | into t s mid sj ht hr hat hs hrest hb hj hx hsj hjs hno =>
    by_cases hIS : IS r i m
    · obtain ⟨hqf, l, m₁, hl, hm₁, hat', -⟩ := stepAt_run hsys hsp ht hr hat hs.1 hIS
      have hq : Lift.QuietAt r i (WordByte p) m :=
        DrainWalk.quietAt_anti r i (fun q hq ↦ words_not_wframe W.apart hnw W.nwF hq) hqf
      have hb' : BufIn r i (m + 1) (InRange (wframe sp) 80) := bufIn_next hb fun _ e he ↦
        (hqf.2 e he).imp id fun h y hy ↦ Classical.byContradiction (h y hy)
      exact ⟨fun _ _ ↦ .inl hq, ready_into W hl hr hat' (hrest _ hm₁) hb'
        (by rw [joinedH_quiet W.lw hIS hq hmN]; exact hj) (xq (fun q h ↦ (W.xF q h).1) hx hIS hqf) ⟨m, rfl, hIS⟩
        (by omega) hjs (fun l h1 h2 ↦ hno l h1 (by omega)) hmN⟩
    · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
      exact ⟨fun h _ ↦ absurd h hIS, .into t s mid sj ht' hr
        (Lift.At.move (R := RW sp) (fun _ _ _ h₁ h₂ ↦ rw_trans h₁ h₂) hat (W.frame m hN hmN hIS)) hs hrest
        (bufIn_next hb fun h ↦ absurd h hIS) (by rw [joinedH_other hIS]; exact hj) (xo hx hIS) (by omega) hjs
        fun l h1 h2 ↦ by
          rcases Nat.lt_or_ge l (m + 1) with h | h
          · exact hno l h1 (by omega)
          · rw [show l = m + 1 by omega]; exact not_entArr_other hIS⟩
  | drain n t₀ hnm ht₀ hr₀ hd har hjn hbn hq hne hR₀ hW hx =>
    obtain ⟨J, hsafe⟩ := W.drain n t₀ ht₀ hr₀ hd har hjn hbn (m + 1) (by omega) hmN hN (fun m' h ↦ hpool m' (by omega))
      fun n' h1 h2 ↦ hne n' h1 (by omega)
    have hq' : Lift.Quiet r i (WordByte p) n (m + 1) := by
      rcases hsafe with ⟨hq', -⟩ | ⟨n', h1, h2, hq', -, t', ht', hr', hend⟩
      · exact hq'
      · rcases Nat.lt_or_ge m n' with h | h
        · rwa [show n' = m + 1 by omega] at hq'
        · exact absurd (ended_of ht' hr' hend) (hne n' h1 h)
    have hW' : FWords sp cura q56 ((r.s (m + 1)).view (arch lib Call Spawn) i) := by
      by_cases hIS : IS r i m
      · exact fwords_move (W.drainW n t₀ ht₀ hr₀ hd har hjn hbn m hnm (by omega) hne hIS) hW
      · exact fwords_move (fun q hq ↦ (W.frame m hN hmN hIS q (.inl (fw_in hq))).symm) hW
    have hx' : XAt r i cura cv (m + 1) := by
      by_cases hIS : IS r i m
      · exact hx.keep (W.drainX n t₀ ht₀ hr₀ hd har hjn hbn m hnm (by omega) hne hIS)
      · exact xo hx hIS
    exact ⟨fun hIS _ ↦ .inl (hq' m hnm (Nat.lt_succ_self m) hIS),
      ready_drain W.lw (by omega) ht₀ hr₀ hd har hjn hbn hq' (fun n' h1 h2 ↦ hne n' h1 (by omega)) hR₀ hW' hx' hmN⟩
  | ret t ht hr hw hR hj hX hF =>
    by_cases hIS : IS r i m
    · refine ⟨fun _ _ ↦ .inr (.inr ⟨t, ht, hr, hw.1, hw.2.2, hj⟩), ?_⟩
      obtain ⟨-, ⟨l, hl, hpc', hrg⟩, he, hx⟩ := exit_step hsys hsp hp ht hr hw.1 hl205 hw.2.2 hnw (hmapX m hmN.le)
        (exited_lt hi hT hj (hpool m (Nat.le_refl _))) hIS.2
      obtain ⟨hbe, l', hl', hdf, hso⟩ := exit_frame hsys hsp hp ht hr hw.1 hl205 hw.2.2 hnw (hmapX m hmN.le) hIS.2
      have hll : l' = l := congrArg Thr.st (Option.some.inj (hl'.symm.trans hl))
      subst hll
      -- the exit drains the buffer
      have h0 := direct_empty hsp ht hr (by rw [hw.1]; exact hl205)
        (fun e ↦ hl205 (by rw [← hw.1, e]; exact hsys)) (flushAt_lock (hp.1.getElem?_of exitD_at rfl) hw.1)
        (show Step (arch lib Call Spawn) i (r.s m) (r.s (m + 1)) from hIS.2)
      have hb : BufIn r i (m + 1) (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q) := by
        intro e he; rw [h0] at he; cases he
      exact ready_at hp hlib W hl hr (by decide) ⟨hpc', (hrg .rsp).trans hw.2.1, (hrg .r14).trans hw.2.2⟩
        (wregs_move (rw_locked W.apart hnw W.nwF (fun _ h ↦ .inr h) hbe h0 hso) (hrg .rbx) (hrg .rbp) hdf hR)
        (fun h ↦ absurd h (by decide)) hb (joinedH_exit hIS he hx)
        (hX.keep (keeps_locked (fun q h h' ↦ (W.xF q h).2 (.inr h')) hbe h0 hso)) hmN
    · exact ⟨fun h _ ↦ absurd h hIS, .ret t ((Lift.not_step_keeps r hIS).2 t ht hr) hr hw
        (wregs_move (W.frame m hN hmN hIS) rfl rfl rfl hR) (by rw [joinedH_other hIS]; exact hj) (xo hX hIS)
        (let ⟨n, e, t₀, h1, h2, h3, h4, har, h5, h6⟩ := hF
        ⟨n, e, t₀, h1, by omega, h3, h4, har, h5, fun m' g1 g2 ↦ by
          rcases Nat.lt_or_ge m' m with h | h
          · exact h6 m' g1 h
          · obtain rfl : m' = m := by omega
            exact hIS⟩)⟩
  | stop n₀ hle hst =>
    exact ⟨fun _ hns ↦ absurd hst (hns n₀ hle), .stop n₀ (by omega) hst⟩
  | off n₀ hle hfrom hnb hn =>
    by_cases hS : ∃ m', n₀ ≤ m' ∧ m' ≤ m ∧ StopAt r i m'
    · obtain ⟨m', -, h2, hst⟩ := hS
      exact ⟨fun _ hns ↦ absurd hst (hns m' h2), .stop m' (by omega) hst⟩
    have hns : ∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m' := fun m' h1 h2 h ↦ hS ⟨m', h1, h2, h⟩
    have hq := (W.off n₀ hfrom.any m hle hnb hns hN hmN).1
    exact ⟨fun hIS _ ↦ .inl (hq hIS), ready_off hp hlib W (by omega) hfrom
      (fun m' h1 h2 ↦ hnb m' h1 (by omega)) (fun m' h1 h2 ↦ hns m' h1 (by omega)) hN hmN
      (hob n₀ hfrom (m + 1) (by omega) (fun m' h1 h2 ↦ hnb m' h1 (by omega)) (fun m' h1 h2 ↦ hns m' h1 (by omega))
        hN hmN)
      (by rw [joinedH_next W.lw hq hmN]; exact hn)⟩

/-- **Where the worker stands at moment 0**: at a walked place with its words (`Walked0`, `XAt`), its buffer naming
only its loop frame and `Bo`, or on a path not walked from there (`OffFrom`'s first case); not joined (no history). -/
theorem wpos_zero (hb0 : BufIn r i 0 (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)) :
    WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i 0 := by
  by_cases hW0 : Walked0 (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 i ∧ XAt r i cura cv 0
  · obtain ⟨hW0, hx⟩ := hW0
    rcases hW0 with ⟨t, s, mid, ht, hr, hat, hs, hrest⟩ | ⟨t, j, ht, hr, hj, hw, hR, h64⟩ |
      ⟨t, ht, hr, hw, hrc, hra, hR⟩
    · exact .free t s mid ht hr hat hs hrest hb0 id hx
    · exact .load t j ht hr hj hw hR h64 hb0 id hx
    · exact .join t ht hr hw hrc hra hR hb0 id hx
  · exact .off 0 (Nat.le_refl _) (.inl ⟨rfl, hW0⟩) (fun _ h1 h2 ↦ absurd h2 (by omega)) id

include hsys hsp hp hlib hnw W in
/-- **Where the worker stands, at every moment up to `M`** up to which the pool's invariant holds and before which no
worker has stood at a stop entry (`hN`), up to the horizon (`M ≤ N`), from where it stands at moment 0 (`wpos_zero`,
its buffer there `hb0`). -/
theorem wpos_upto (hob : OffBuf k r p sp cura q56 cv i Bo T N)
    (hb0 : BufIn r i 0 (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q))
    (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205)))
    (hmapE : ∀ m, m ≤ N → Mapped (r.s m).mem (entryAt p) 8) (hmapX : ∀ m, m ≤ N → Mapped (r.s m).mem (exitedAt p) 8)
    (hi : 1 ≤ i) (hT : i < T) {M : Nat} (hpool : ∀ m' ≤ M, PoolAt r p T m') (hN : NoStopBefore r T M)
    (hMN : M ≤ N) :
    ∀ m ≤ M, WPos (lib := lib) (Call := Call) (Spawn := Spawn) k r p sp cura q56 cv Bo i m := by
  intro m
  induction m with
  | zero => exact fun _ ↦ wpos_zero hb0
  | succ m ih =>
    intro hm
    exact (wpos_step hsys hsp hp hlib hnw W hob hl201 hl205 hmapE hmapX hi hT (fun m' h ↦ hpool m' (by omega))
      (fun m' h ↦ hN m' (by omega)) (by omega) (ih (by omega))).2

end

/-- **Every worker's step is a `WStep`** once the pool's invariant has held up to it and no worker has stood at a
stop entry up to it: the premise of `poolInv_run_workers`, and of the opening windows' moves (`Pool/Window.lean`). -/
theorem worker_wstep (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib)
    (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205))) {r : Run (arch lib Call Spawn)}
    {p : BitVec 64} {N : Nat} (hnw : NoWrap p poolBytes) (hmapE : ∀ m, m ≤ N → Mapped (r.s m).mem (entryAt p) 8)
    (hmapX : ∀ m, m ≤ N → Mapped (r.s m).mem (exitedAt p) 8) {T : Nat}
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
    (sp cura q56 cv : Nat → BitVec 64)
    (hW : ∀ i, 1 ≤ i → i < T → WorkerHyp k r p (sp i) (cura i) (q56 i) (cv i) T i N) :
    ∀ m, (∀ m' ≤ m, PoolAt r p T m') → NoStopBefore r T (m + 1) → m < N → 1 ≤ r.who m →
      Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → WStep k r p (r.who m) m :=
  fun m hpool hN hmN hi hs ↦
  (wpos_step hsys hsp hp hlib hnw (hW _ hi (hT m hs)) offBuf_all hl201 hl205 hmapE hmapX hi (hT m hs) hpool hN hmN
    (wpos_upto hsys hsp hp hlib hnw (hW _ hi (hT m hs)) offBuf_all (fun _ _ _ _ ↦ .inr trivial) hl201 hl205 hmapE
      hmapX hi (hT m hs) hpool (fun m' h ↦ hN m' (by omega)) hmN.le m (Nat.le_refl _))).1 ⟨rfl, hs⟩
    fun n₀ hn ↦ hN n₀ (by omega) _ hi (hT m hs)

/-- **The pool's invariant along a run, the workers' places tracked, up to the first stop**: it holds at every
moment `M` before which no worker has stood at a stop entry (`NoStopBefore`), when it holds at the start, every step
is by a thread below `T`, thread 0's steps below `N` keep it (the sites' obligation), every worker `i` has its premises up to
the horizon `N` (`WorkerHyp`, its loop RSP `sp i`, its frame words `cura i`, `q56 i`; then up to `M ≤ N`), and the
entry word stays below `2^63 - 1` (`JoinsBounded`, OPEN, internal). -/
theorem poolInv_run_loop (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib)
    (hl201 : ¬ lib (Host.addrOf (k + 201))) (hl205 : ¬ lib (Host.addrOf (k + 205))) (r : Run (arch lib Call Spawn))
    {p : BitVec 64} {T N : Nat} (hnw : NoWrap p poolBytes) (hmapE : ∀ m, m ≤ N → Mapped (r.s m).mem (entryAt p) 8)
    (hmapX : ∀ m, m ≤ N → Mapped (r.s m).mem (exitedAt p) 8) (hjb : JoinsBounded r p T N) (h0 : PoolAt r p T 0)
    (hT : ∀ m, Step (arch lib Call Spawn) (r.who m) (r.s m) (r.s (m + 1)) → r.who m < T)
    (hsite : ∀ m, m < N → (∀ m' ≤ m, PoolAt r p T m') →
      (∀ m', m' < m → 1 ≤ r.who m' → Step (arch lib Call Spawn) (r.who m') (r.s m') (r.s (m' + 1)) →
        WStep k r p (r.who m') m') → r.who m = 0 →
      Step (arch lib Call Spawn) 0 (r.s m) (r.s (m + 1)) → PoolAt r p T (m + 1))
    (sp cura q56 cv : Nat → BitVec 64)
    (hW : ∀ i, 1 ≤ i → i < T → WorkerHyp k r p (sp i) (cura i) (q56 i) (cv i) T i N) :
    ∀ M, NoStopBefore r T M → M ≤ N → PoolAt r p T M := fun M hM hMN ↦
  poolInv_run_workers hsys hsp hp hl201 hl205 r hnw hmapE hmapX hjb h0 hT (fun i h1 h2 ↦ (hW i h1 h2).lw) hMN
    (fun m hm ↦ hsite m (by omega))
    (fun m hm hpool hi hs ↦ worker_wstep hsys hsp hp hlib hl201 hl205 hnw hmapE hmapX hT sp cura q56 cv hW m hpool
      (fun n₀ hn ↦ hM n₀ (by omega)) (by omega) hi hs) (fun m hm j h1 h2 ↦ hM m hm j h1 h2) M (Nat.le_refl _)

end

end ProverAsm.Threads.Pool
